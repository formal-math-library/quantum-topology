/-
Official unfoldings of singular links with arcs, as singular links with resolving families.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Clasper.Vassiliev
import Canon.Lemmas.Clasper.VassilievBridge
import Canon.Lemmas.Links2.Proofs.Clasper.ProperLink
import Canon.Lemmas.Links2.Proofs.Vassiliev.ResolutionUnique

/-!
# Unfoldings and resolving families

An official unfolding is a family of curve systems over `ℝ^k`.  Its centre is a singular link with
`k` double points, and each ray through a corner of the cube is a resolving family, so that the
links at the corners are the resolutions of the centre.

## Main definitions and results

* `Published2.Links.Vassiliev.singularLink`: the centre of an unfolding.
* `Published2.Links.Vassiliev.doubleEquiv`: its double points are numbered.
* `Published2.Links.Vassiliev.isResolution_singularLink`: its resolutions.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module Canon
open Clasper (CurveParam branchParam)
open Clasper.Link.vassilievFiltration (IsUnfolding)

namespace Published2.Links.Vassiliev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {c a k : ℕ}

/-- The parameter of a curve system named by a parameter of the components. -/
def curveParam : ComponentParam c a → CurveParam a c
  | (Sum.inl j, t) => Sum.inr (j, 2 * Real.pi * t)
  | (Sum.inr i, t) => Sum.inl (i, projIcc 0 1 zero_le_one t)

/-- Both sorts of parameters name the same points. -/
theorem sameParam_curveParam_iff {p q : ComponentParam c a} (hp : p.IsValid) (hq : q.IsValid) :
    Clasper.SameParam (curveParam p) (curveParam q) ↔ p.IsSame q := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨i | i, s⟩ := p <;> obtain ⟨j | j, t⟩ := q
  · simp only [curveParam, Clasper.sameParam_inr_inr, ComponentParam.IsSame, Sum.inl.injEq,
      Sum.elim_inl]
    refine and_congr_right fun _ => ⟨fun ⟨n, hn⟩ => ⟨-n, ?_⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
    · refine mul_left_cancel₀ hπ ?_
      push_cast
      linarith
    · rw [hn]
      push_cast
      ring
  · simp [curveParam, Clasper.not_sameParam_inr_inl, ComponentParam.IsSame]
  · simp [curveParam, Clasper.not_sameParam_inl_inr, ComponentParam.IsSame]
  · have hs : s ∈ Icc (0 : ℝ) 1 := hp
    have ht : t ∈ Icc (0 : ℝ) 1 := hq
    simp only [curveParam, Clasper.sameParam_inl_inl, ComponentParam.IsSame, Sum.inr.injEq,
      Sum.elim_inr, Prod.mk.injEq, projIcc_of_mem _ hs, projIcc_of_mem _ ht, Subtype.mk.injEq]
    exact and_congr_right fun _ => eq_comm

/-- Every parameter of a curve system is named by a parameter of the components. -/
theorem exists_curveParam_eq (x : CurveParam a c) :
    ∃ p : ComponentParam c a, p.IsValid ∧ curveParam p = x := by
  obtain ⟨i, t⟩ | ⟨j, s⟩ := x
  · exact ⟨(Sum.inr i, t), t.2, by simp [curveParam]⟩
  · refine ⟨(Sum.inl j, (2 * Real.pi)⁻¹ * s), trivial, ?_⟩
    simp only [curveParam, Sum.inr.injEq, Prod.mk.injEq, true_and]
    rw [mul_inv_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

/-- The circles of a curve system, run in time one. -/
def circleOf (G : CurveParam a c → M) (j : Fin c) (t : ℝ) : M :=
  G (Sum.inr (j, 2 * Real.pi * t))

/-- The arcs of a curve system, extended to the line by their ends. -/
def arcOf (G : CurveParam a c → M) (i : Fin a) (t : ℝ) : M :=
  G (Sum.inl (i, projIcc 0 1 zero_le_one t))

omit [TopologicalSpace M] in
/-- The point of a parameter. -/
theorem point_circleOf_arcOf (G : CurveParam a c → M) (p : ComponentParam c a) :
    p.point (circleOf G) (arcOf G) = G (curveParam p) := by
  obtain ⟨i | i, t⟩ := p <;> rfl

/-- The factor by which velocities change: circles are run in time one instead of `2π`. -/
def speed (p : ComponentParam c a) : ℝ := Sum.elim (fun _ => 2 * Real.pi) (fun _ => 1) p.1

theorem speed_pos (p : ComponentParam c a) : 0 < speed p := by
  obtain ⟨i | i, t⟩ := p <;> simp [speed, Real.pi_pos]

/-- The velocity of a component at a parameter. -/
theorem velocity_circleOf_arcOf {G : CurveParam a c → M}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => G (Sum.inr (j, s))) {p : ComponentParam c a}
    (hp : p.IsValid) : p.velocity J (circleOf G) (arcOf G) =
      speed p • Clasper.velocity J G (curveParam p) := by
  obtain ⟨j | i, t⟩ := p
  · show (curveVelocity J ((fun s : ℝ => G (Sum.inr (j, s))) ∘ fun t => 2 * Real.pi * t) t : E) = _
    rw [curveVelocity_comp (h := fun t => 2 * Real.pi * t) ((hG j).mdifferentiableAt (by simp))
      (by fun_prop), deriv_const_mul_field, deriv_id'', mul_one]
    rfl
  · obtain ⟨w, rfl⟩ : ∃ w : Icc (0 : ℝ) 1, (w : ℝ) = t := ⟨⟨t, hp⟩, rfl⟩
    have h := mfderivWithin_comp_projIcc_one (I := J) (f := fun s => G (Sum.inl (i, s))) (w := w)
    have e : (curveParam (Sum.inr i, (w : ℝ)) : CurveParam a c) = Sum.inl (i, w) := by
      simp [curveParam]
    rw [e]
    refine Eq.trans ?_ (one_smul ℝ (Clasper.velocity J G (Sum.inl (i, w)))).symm
    exact h

/-- The velocity of a component at a parameter that names a given point. -/
theorem velocity_circleOf_arcOf_of_sameParam {G : CurveParam a c → M}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => G (Sum.inr (j, s)))
    (hper : ∀ x y, Clasper.SameParam x y → G x = G y) {p : ComponentParam c a} (hp : p.IsValid)
    {x : CurveParam a c} (hx : Clasper.SameParam (curveParam p) x) :
    p.velocity J (circleOf G) (arcOf G) = speed p • Clasper.velocity J G x := by
  obtain ⟨q, hq, rfl⟩ := exists_curveParam_eq x
  have hpq := (sameParam_curveParam_iff hp hq).1 hx
  have e := hpq.velocity_eq (J := J) (circle := circleOf G) (arc := arcOf G)
    (fun j => (hG j).comp (contDiff_const.mul contDiff_id).contMDiff)
    fun j t => hper _ _ ((sameParam_curveParam_iff (p := (Sum.inl j, t + 1)) (q := (Sum.inl j, t))
      trivial trivial).2 ⟨rfl, -1, by simp⟩)
  rw [e, velocity_circleOf_arcOf hG hq, speed, speed, hpq.1]

/-- Three vectors with positive factors on the first two. -/
theorem isPositiveFrame_smul_smul {o : Orientation ℝ E (Fin (finrank ℝ E))} {h : finrank ℝ E = 3}
    {u v w : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hw : IsPositiveFrame o (![u, v, w] ∘ Fin.cast h)) :
    IsPositiveFrame o (![r • u, s • v, w] ∘ Fin.cast h) := by
  obtain ⟨g, -, hg⟩ := exists_frame_functional o h
  rw [hg] at hw ⊢
  have e : ![r • u, s • v, w] = fun i => ![r, s, 1] i • ![u, v, w] i := by
    funext i
    fin_cases i <;> simp
  rw [e, g.map_smul_univ, Fin.prod_univ_three, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  positivity

variable [IsManifold J ∞ M]

/-- The official positive frames of three vectors are those of the proofs. -/
theorem isPositiveFrame_iff [FiniteDimensional ℝ E] {o : Manifold.Orientation J M} {x : M}
    {v : Fin 3 → E} :
    Clasper.IsPositiveFrame o x v ↔ ∃ h : finrank ℝ E = 3,
      IsPositiveFrame (o.toOther.orient x) (v ∘ Fin.cast h) := by
  constructor
  · rintro ⟨h, b, hb, ho⟩
    refine ⟨h, ?_⟩
    have e : v ∘ Fin.cast h = b := funext fun i => (hb i).symm
    rw [e]
    exact (isPositiveFrame_basis_iff (E := E) _ b).2 ho.symm
  · rintro ⟨h, hv⟩
    have hli : LinearIndependent ℝ (v ∘ Fin.cast h) := by
      obtain ⟨f, hf, -, hpos⟩ := hv
      by_contra hdep
      rw [f.map_linearDependent _ hdep] at hpos
      exact lt_irrefl _ hpos
    have : Nonempty (Fin (finrank ℝ E)) := ⟨Fin.cast h.symm 0⟩
    set b : Basis (Fin (finrank ℝ E)) ℝ E := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb : ⇑b = v ∘ Fin.cast h := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    refine ⟨h, b, fun i => congrFun hb i, ?_⟩
    rw [← hb] at hv
    exact ((isPositiveFrame_basis_iff (E := E) _ b).1 hv).symm

/-- A smooth proper curve system of non-zero velocity is a proper immersion. -/
theorem isProperImmersionFamily_circleOf_arcOf {G : CurveParam a c → M}
    (harc : ∀ i, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => G (Sum.inl (i, t)))
    (hcirc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => G (Sum.inr (j, s)))
    (hper : ∀ x y, Clasper.SameParam x y → G x = G y) (hvel : ∀ x, Clasper.velocity J G x ≠ 0)
    (hprop : Clasper.IsProper J G) : IsProperImmersionFamily J (circleOf G) (arcOf G) := by
  have hv : ∀ p : ComponentParam c a, p.IsValid → p.velocity J (circleOf G) (arcOf G) ≠ 0 :=
    fun p hp => by
      rw [velocity_circleOf_arcOf hcirc hp]
      exact smul_ne_zero (speed_pos p).ne' (hvel _)
  refine ⟨fun j => (hcirc j).comp (contDiff_const.mul contDiff_id).contMDiff, fun j t => ?_,
    fun j t => hv (Sum.inl j, t) trivial, fun j t => hprop.2.2 j _,
    fun i => (harc i).comp_contMDiffOn contMDiffOn_projIcc, fun i t ht => hv (Sum.inr i, t) ht,
    fun i t ht => ?_, fun i t ht hT => ?_⟩
  · refine hper _ _ ((sameParam_curveParam_iff (p := (Sum.inl j, t + 1)) (q := (Sum.inl j, t))
      trivial trivial).2 ⟨rfl, -1, by simp⟩)
  · show G (Sum.inl (i, projIcc 0 1 zero_le_one t)) ∈ J.boundary M ↔ _
    rw [hprop.1, projIcc_of_mem _ ht]
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    obtain ⟨w, rfl⟩ : ∃ w : Icc (0 : ℝ) 1, (w : ℝ) = t := ⟨⟨t, hI⟩, rfl⟩
    obtain ⟨f, hf, hf0, hne⟩ := hprop.2.1 i w ht
    refine hne (Clasper.eq_zero_of_apply_one_Icc_eq_zero _ _ ?_)
    have e : arcOf G i w = G (Sum.inl (i, w)) := by simp [arcOf]
    have hb : J.IsBoundaryPoint (G (Sum.inl (i, w))) := (hprop.1 i w).2 ht
    have h := mfderivWithin_comp_projIcc_one (I := J) (f := fun s => G (Sum.inl (i, s))) (w := w)
    rw [show (fun s => f (G (Sum.inl (i, s)))) = f ∘ fun s => G (Sum.inl (i, s)) from rfl,
      mfderiv_comp _ (hf.mdifferentiableAt (by simp)) ((harc i).mdifferentiableAt (by simp))]
    rw [e] at hT
    exact Clasper.mfderiv_apply_eq_zero_of_isTangentToBoundary hb hf hf0 (h ▸ hT)

/-! ### The centre of an unfolding -/

variable {o : Manifold.Orientation J M} {F : (Fin k → ℝ) → CurveParam a c → M}
  {A B : Fin k → CurveParam a c}

/-- The members of an unfolding are proper immersions. -/
theorem isProperImmersionFamily_of_isUnfolding (hF : IsUnfolding o F A B) (u : Fin k → ℝ) :
    IsProperImmersionFamily J (circleOf (F u)) (arcOf (F u)) :=
  isProperImmersionFamily_circleOf_arcOf
    (fun i => (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id))
    (fun j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id))
    (fun x y h => ((hF.2.2 u).2.2.2.1 x y).2 (Or.inl h)) (hF.2.2 u).1 (hF.2.2 u).2.1

/-- The coincidences of a member of an unfolding. -/
theorem point_eq_iff (hF : IsUnfolding o F A B) (u : Fin k → ℝ) {p q : ComponentParam c a}
    (hp : p.IsValid) (hq : q.IsValid) :
    p.point (circleOf (F u)) (arcOf (F u)) = q.point (circleOf (F u)) (arcOf (F u)) ↔
      p.IsSame q ∨ ∃ l b, u l = 0 ∧ Clasper.SameParam (curveParam p) (branchParam A B l b) ∧
        Clasper.SameParam (curveParam q) (branchParam A B l !b) := by
  rw [point_circleOf_arcOf, point_circleOf_arcOf, ← sameParam_curveParam_iff hp hq]
  exact Clasper.eq_iff_branchParam (fun u => (hF.2.2 u).2.2.2.1) u _ _

/-- The marked parameters of an unfolding are pairwise different points. -/
theorem branchParam_injective (hF : IsUnfolding o F A B) {l l' : Fin k} {b b' : Bool}
    (h : Clasper.SameParam (branchParam A B l b) (branchParam A B l' b')) : l = l' ∧ b = b' :=
  Clasper.branchParam_injective (fun u => (hF.2.2 u).2.2.2.1) (fun u => (hF.2.2 u).2.2.2.2) h

/-- The image of a double point of the centre. -/
theorem apply_branchParam (hF : IsUnfolding o F A B) (l : Fin k) (b : Bool) {u : Fin k → ℝ}
    (hu : u l = 0) : F u (branchParam A B l b) = F u (A l) := by
  cases b
  · exact ((hF.2.2 u).2.2.2.1 _ _).2 (Or.inr ⟨l, hu, Or.inr ⟨.refl _, .refl _⟩⟩)
  · rfl

/-- Parameters that name one point have one drift. -/
theorem drift_congr (hF : IsUnfolding o F A B) {x y : CurveParam a c}
    (h : Clasper.SameParam x y) (u : Fin k → ℝ) (l : Fin k) :
    Clasper.drift J F u l x = Clasper.drift J F u l y := by
  have e : ∀ u, F u x = F u y := fun u => ((hF.2.2 u).2.2.2.1 x y).2 (Or.inl h)
  unfold Clasper.drift
  rw [show (fun s => F (Function.update u l s) x) = fun s => F (Function.update u l s) y from
    funext fun s => e _]
  rfl

/-- At a double point of a member of an unfolding the velocities of the two branches and the
relative drift form a positive frame, whichever branch comes first. -/
theorem isPositiveFrame_branch [FiniteDimensional ℝ E] (hF : IsUnfolding o F A B)
    {u : Fin k → ℝ} {l : Fin k} (hl : u l = 0) {p q : ComponentParam c a} (hp : p.IsValid) (hq : q.IsValid)
    {b : Bool} (h1 : Clasper.SameParam (curveParam p) (branchParam A B l b))
    (h2 : Clasper.SameParam (curveParam q) (branchParam A B l !b)) :
    ∃ h : finrank ℝ E = 3, IsPositiveFrame (o.toOther.orient (F u (A l)))
      (![p.velocity J (circleOf (F u)) (arcOf (F u)), q.velocity J (circleOf (F u)) (arcOf (F u)),
        Clasper.drift J F u l (curveParam p) - Clasper.drift J F u l (curveParam q)] ∘
          Fin.cast h) := by
  obtain ⟨h, hpos⟩ := isPositiveFrame_iff.1 ((hF.2.2 u).2.2.2.2 l hl)
  refine ⟨h, ?_⟩
  have hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => F u (Sum.inr (j, s)) := fun j =>
    (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)
  have hper : ∀ x y, Clasper.SameParam x y → F u x = F u y := fun x y h =>
    ((hF.2.2 u).2.2.2.1 x y).2 (Or.inl h)
  rw [velocity_circleOf_arcOf_of_sameParam hG hper hp h1,
    velocity_circleOf_arcOf_of_sameParam hG hper hq h2, drift_congr hF h1, drift_congr hF h2]
  refine isPositiveFrame_smul_smul (speed_pos p) (speed_pos q) ?_
  cases b
  · have := hpos.swap_neg
    rwa [neg_sub] at this
  · exact hpos

/-- The centre of an unfolding, as a singular link. -/
def singularLink [FiniteDimensional ℝ E] (hF : IsUnfolding o F A B) :
    SingularProperLink J M c a where
  circle := circleOf (F 0)
  arc := arcOf (F 0)
  isProperImmersionFamily := isProperImmersionFamily_of_isUnfolding hF 0
  eq_or_eq p q r hp hq hr hpq hpr := by
    rcases (point_eq_iff hF 0 hp hq).1 hpq with h | ⟨l, b, -, h1, h2⟩
    · exact Or.inl h
    rcases (point_eq_iff hF 0 hp hr).1 hpr with h | ⟨m, e, -, h3, h4⟩
    · exact Or.inr (Or.inl h)
    obtain ⟨rfl, rfl⟩ := branchParam_injective hF (h1.symm.trans h3)
    exact Or.inr (Or.inr ((sameParam_curveParam_iff hq hr).1 (h2.trans h4.symm)))
  interior_of_double p q hp hq hpq hne := by
    rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hS := isProperImmersionFamily_of_isUnfolding hF 0
    -- points on the boundary are ends of arcs, and these do not move
    have hfix : ∀ p : ComponentParam c a, p.IsValid →
        J.IsBoundaryPoint (p.point (circleOf (F 0)) (arcOf (F 0))) → ∀ u,
        p.point (circleOf (F u)) (arcOf (F u)) = p.point (circleOf (F 0)) (arcOf (F 0)) := by
      rintro ⟨j | i, t⟩ hp hb u
      · exact absurd hb ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hS.circle_interior j t))
      · have hend := (hF.2.2 u).2.2.1 i
        rcases (hS.arc_boundary i t hp).1 hb with rfl | rfl
        · simpa [ComponentParam.point, ComponentParam.curve, arcOf] using hend.1
        · simpa [ComponentParam.point, ComponentParam.curve, arcOf] using hend.2
    have h1 := (hfix p hp hb fun _ => 1).trans (hpq.trans (hfix q hq (hpq ▸ hb) fun _ => 1).symm)
    rcases (point_eq_iff hF _ hp hq).1 h1 with h | ⟨l, b, hl, -⟩
    · exact hne h
    · exact one_ne_zero hl
  transverse p q hp hq hpq hne := by
    rcases (point_eq_iff hF 0 hp hq).1 hpq with h | ⟨l, b, hl, h1, h2⟩
    · exact absurd h hne
    · obtain ⟨h, hpos⟩ := isPositiveFrame_branch hF hl hp hq h1 h2
      exact Knot.linearIndependent_pair_of_three hpos.linearIndependent_three
  finite_doublePoints := by
    refine (finite_range fun l => F 0 (A l)).subset ?_
    rintro _ ⟨p, q, hp, hq, hne, rfl, hpq⟩
    rcases (point_eq_iff hF 0 hp hq).1 hpq.symm with h | ⟨l, b, hl, h1, -⟩
    · exact absurd h hne
    · refine ⟨l, ?_⟩
      rw [point_circleOf_arcOf]
      exact (apply_branchParam hF l b hl).symm.trans
        (((hF.2.2 0).2.2.2.1 _ _).2 (Or.inl h1.symm))

variable [FiniteDimensional ℝ E]

/-- The points at which the centre of an unfolding passes the marked parameters are its double
points. -/
theorem apply_mem_doublePoints (hF : IsUnfolding o F A B) (l : Fin k) :
    F 0 (A l) ∈ (singularLink hF).doublePoints := by
  obtain ⟨p, hp, hpA⟩ := exists_curveParam_eq (A l)
  obtain ⟨q, hq, hqB⟩ := exists_curveParam_eq (B l)
  refine (Set.Finite.mem_toFinset _).2 ⟨p, q, hp, hq, fun h => ?_, ?_, ?_⟩
  · have h1 := (sameParam_curveParam_iff hp hq).2 h
    rw [hpA, hqB] at h1
    exact Bool.false_ne_true
      (branchParam_injective (l := l) (l' := l) (b := false) (b' := true) hF h1.symm).2
  · exact (point_circleOf_arcOf _ p).trans (by rw [hpA])
  · exact (point_circleOf_arcOf _ q).trans (by
      rw [hqB]; exact apply_branchParam (u := 0) hF l false rfl)

/-- The double points of the centre of an unfolding are numbered. -/
def doubleEquiv (hF : IsUnfolding o F A B) : Fin k ≃ (singularLink hF).doublePoints :=
  Equiv.ofBijective (fun l => ⟨F 0 (A l), apply_mem_doublePoints hF l⟩) (by
    constructor
    · intro l m h
      have h' : F 0 (A l) = F 0 (A m) := congrArg Subtype.val h
      rcases (Clasper.eq_iff_branchParam (fun u => (hF.2.2 u).2.2.2.1) 0 _ _).1 h' with
        h1 | ⟨n, b, -, h1, h2⟩
      · exact (branchParam_injective (b := true) (b' := true) hF h1).1
      · exact (branchParam_injective (b := true) hF h1).1.trans
          (branchParam_injective (b := true) hF h2).1.symm
    · rintro ⟨x, hx⟩
      obtain ⟨p, q, hp, hq, hne, rfl, hpq⟩ := (Set.Finite.mem_toFinset _).1 hx
      rcases (point_eq_iff hF 0 hp hq).1 hpq.symm with h | ⟨l, b, hl, h1, -⟩
      · exact absurd h hne
      · refine ⟨l, Subtype.ext ?_⟩
        exact (apply_branchParam hF l b hl).symm.trans
          ((((hF.2.2 0).2.2.2.1 _ _).2 (Or.inl h1.symm)).trans (point_circleOf_arcOf _ p).symm))

/-- The double point with a number. -/
theorem doubleEquiv_coe (hF : IsUnfolding o F A B) (l : Fin k) :
    (doubleEquiv hF l : M) = F 0 (A l) := rfl

/-! ### The resolutions of the centre -/

omit [FiniteDimensional ℝ E] in
/-- A point of an unfolding depends smoothly on the parameters. -/
theorem contMDiff_apply (hF : IsUnfolding o F A B) (x : CurveParam a c) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) J ∞ fun u => F u x := by
  obtain ⟨i, t⟩ | ⟨j, s⟩ := x
  · exact (hF.1 i).comp (contMDiff_id.prodMk contMDiff_const)
  · exact (hF.2.1 j).comp (contMDiff_id.prodMk contMDiff_const)

variable (J F) in
/-- The rate at which a point leaves its place in the centre, for all directions. -/
def rate (x : CurveParam a c) : (Fin k → ℝ) →L[ℝ] E :=
  mfderiv 𝓘(ℝ, Fin k → ℝ) J (fun u => F u x) 0

omit [FiniteDimensional ℝ E] in
/-- The rate along a line through the centre. -/
theorem rate_apply (hF : IsUnfolding o F A B) (x : CurveParam a c) {g : ℝ → Fin k → ℝ}
    {s : ℝ} {v : Fin k → ℝ} (hs : g s = 0) (hg : HasDerivAt g v s) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun r => F (g r) x) s (1 : ℝ) : E) = rate J F x v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) J (fun u => F u x) (g s) :=
    (contMDiff_apply hF x).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp s h1 hg.differentiableAt.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin k → ℝ) g s = fderiv ℝ g s := mfderiv_eq_fderiv
  have h4 : fderiv ℝ g s 1 = v := by rw [fderiv_apply_one_eq_deriv, hg.deriv]
  show mfderiv 𝓘(ℝ, ℝ) J ((fun u => F u x) ∘ g) s (1 : ℝ) = _
  rw [h2, h3, hs]
  exact congrArg (rate J F x) h4

omit [FiniteDimensional ℝ E] in
/-- The drift in the centre is the rate along a coordinate line. -/
theorem drift_eq_rate (hF : IsUnfolding o F A B) (l : Fin k) (x : CurveParam a c) :
    Clasper.drift J F 0 l x = rate J F x (Pi.single l 1) :=
  rate_apply hF x (g := fun s => Function.update 0 l s) (s := (0 : Fin k → ℝ) l) (by simp) (by
    have h : (fun s : ℝ => Function.update (0 : Fin k → ℝ) l s) = fun s => s • Pi.single l 1 := by
      funext s m
      by_cases hm : m = l
      · subst hm
        simp
      · simp [hm]
    rw [h]
    simpa using (hasDerivAt_id ((0 : Fin k → ℝ) l)).smul_const (Pi.single l (1 : ℝ) : Fin k → ℝ))

omit [FiniteDimensional ℝ E] in
/-- The two branches at a double point separate only at the rate of its coordinate. -/
theorem rate_sub_rate (hF : IsUnfolding o F A B) {l : Fin k} {b : Bool} {x y : CurveParam a c}
    (hx : Clasper.SameParam x (branchParam A B l b))
    (hy : Clasper.SameParam y (branchParam A B l !b)) (v : Fin k → ℝ) :
    rate J F x v - rate J F y v =
      v l • (Clasper.drift J F 0 l x - Clasper.drift J F 0 l y) := by
  set w := v - v l • Pi.single l (1 : ℝ)
  have hw : w l = 0 := by simp [w]
  have e : rate J F x w = rate J F y w := by
    have hline : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    rw [← rate_apply hF x (g := fun s => s • w) (s := 0) (zero_smul _ _) hline,
      ← rate_apply hF y (g := fun s => s • w) (s := 0) (zero_smul _ _) hline]
    have h : (fun s : ℝ => F (s • w) x) = fun s => F (s • w) y := funext fun s =>
      (Clasper.eq_iff_branchParam (fun u => (hF.2.2 u).2.2.2.1) _ _ _).2
        (Or.inr ⟨l, b, by simp [hw], hx, hy⟩)
    rw [h]
    rfl
  have hv : v = w + v l • Pi.single l (1 : ℝ) := by simp [w]
  rw [drift_eq_rate hF, drift_eq_rate hF]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, e]
  module

variable [T2Space M] {P : Fin a × Bool → M}

/-- **The links at the corners of an unfolding are the resolutions of its centre**: the sign at a
double point is that of its coordinate. -/
theorem isResolution_singularLink (hF : IsUnfolding o F A B) (ε : Fin k → Bool)
    {R : Clasper.Link J M P c} (hR : R.curves = F fun l => if ε l then 1 else -1) :
    (singularLink hF).IsResolution o.toOther
      (fun x => if ε ((doubleEquiv hF).symm x) then 1 else -1) R.toProperLink.type := by
  set e : Fin k → ℝ := fun l => if ε l then 1 else -1 with he
  have he0 : ∀ l, e l ≠ 0 := fun l => by
    simp only [he]
    split_ifs <;> simp
  have hray : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 • e := contDiff_fst.smul contDiff_const
  refine ⟨fun j q => circleOf (F (q.1 • e)) j q.2, fun i q => arcOf (F (q.1 • e)) i q.2,
    ⟨fun j => ?_, fun i => ?_, fun j t => ?_, fun i t _ => ?_, fun i u _ => ?_, fun u hu => ?_,
      fun x p q hp hq hpx hqx hne => ?_⟩, R.toProperLink, fun j t => ?_, fun i t _ => ?_, rfl⟩
  · exact (hF.2.1 j).comp (hray.contMDiff.prodMk (contDiff_const.mul contDiff_snd).contMDiff)
  · exact (hF.1 i).comp_contMDiffOn (hray.contMDiff.contMDiffOn.prodMk
      (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  · show circleOf (F ((0 : ℝ) • e)) j t = circleOf (F 0) j t
    rw [zero_smul]
  · show arcOf (F ((0 : ℝ) • e)) i t = arcOf (F 0) i t
    rw [zero_smul]
  · have h := (hF.2.2 (u • e)).2.2.1 i
    constructor
    · show arcOf (F (u • e)) i 0 = arcOf (F 0) i 0
      simpa [arcOf] using h.1
    · show arcOf (F (u • e)) i 1 = arcOf (F 0) i 1
      simpa [arcOf] using h.2
  · refine isProperLinkFamily_of_forall_isSame (isProperImmersionFamily_of_isUnfolding hF (u • e))
      fun p q hp hq h => ?_
    rcases (point_eq_iff hF (u • e) hp hq).1 h with h | ⟨l, b, hl, -⟩
    · exact h
    · exact absurd hl (mul_ne_zero hu.1.ne' (he0 l))
  · rcases (point_eq_iff hF 0 hp hq).1 (hpx.trans hqx.symm) with h | ⟨l, b, hl, h1, h2⟩
    · exact absurd h hne
    obtain rfl : x = doubleEquiv hF l := Subtype.ext (hpx.symm.trans
      ((point_circleOf_arcOf _ p).trans ((((hF.2.2 0).2.2.2.1 _ _).2 (Or.inl h1)).trans
        (apply_branchParam hF l b hl))))
    have hshift : ∀ p : ComponentParam c a, p.shift J
        (fun j q => circleOf (F (q.1 • e)) j q.2) (fun i q => arcOf (F (q.1 • e)) i q.2) =
          rate J F (curveParam p) e := fun p => by
      have hline : HasDerivAt (fun s : ℝ => s • e) e 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
      rw [← rate_apply hF (curveParam p) (g := fun s => s • e) (s := 0) (zero_smul _ _) hline]
      obtain ⟨j | i, t⟩ := p <;> rfl
    obtain ⟨hd, hpos⟩ := isPositiveFrame_branch hF hl hp hq h1 h2
    refine ⟨hd, ?_⟩
    rw [hshift, hshift, rate_sub_rate hF h1 h2]
    by_cases hε : ε l
    · simp only [he, Equiv.symm_apply_apply, hε, if_true, one_smul]
      exact hpos
    · simp only [he, Equiv.symm_apply_apply, hε, if_false, neg_one_smul, Bool.false_eq_true]
      rw [if_neg (by decide)]
      exact hpos.neg_neg_third
  · show circleOf R.curves j t = circleOf (F ((1 : ℝ) • e)) j t
    rw [one_smul, hR]
  · show arcOf R.curves i t = arcOf (F ((1 : ℝ) • e)) i t
    rw [one_smul, hR]

end Published2.Links.Vassiliev
