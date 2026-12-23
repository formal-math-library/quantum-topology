/-
The curve of a nodal Riemann surface is finite over the projective line.
-/
import Canon.Lemmas.GromovWitten.PointSurface.RegularFunctions

/-!
# The curve of a nodal Riemann surface is finite over the line

The curve of a nodal Riemann surface is glued from the regular functions on two parts of it.  On
each part these are finite over the polynomials in the coordinate.  For the functions with poles of
bounded order form a space of finite dimension, as do the functions modulo the coordinate.

## Main results

* `GromovWitten.exists_eq_mul_of_order_pos`: division of regular functions.
* `GromovWitten.isFinite_linePoint`: filtered algebras that are finite over polynomials.
* `GromovWitten.LineCoordinate.isFinite_toLine`: the curve is finite over the line.
-/

open AlgebraicGeometry Filter Set StableMappingClass.Moduli FurtherNotions.StableMap
open scoped Manifold Topology

noncomputable section

universe u

namespace GromovWitten

/-- **A filtered algebra is finite over the polynomials in an element** `h` that raises the degree,
if the parts of bounded degree and the algebra modulo `h` have finite dimension. -/
theorem isFinite_linePoint {k A : Type u} [Field k] [CommRing A] [Algebra k A] {h : A}
    {V : ℕ → Submodule k A} (hV : Monotone V) (hA : ∀ f, ∃ m, f ∈ V m)
    (hfin : ∀ m, FiniteDimensional k (V m)) (hh : ∀ m f, h * f ∈ V (m + 1) → f ∈ V m)
    (W : Submodule k A) [FiniteDimensional k W] (hW : ∀ f, ∃ w ∈ W, ∃ f', f = w + h * f') :
    IsFinite (linePoint k h) := by
  classical
  let := (MvPolynomial.aeval (R := k) fun _ : Fin 1 => h).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin 1) k) A := .of_algebraMap_eq' (by
    ext x
    exact (AlgHom.commutes (MvPolynomial.aeval (R := k) fun _ : Fin 1 => h) x).symm)
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional W).2 inferInstance
  choose m hm using hA
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_finiteDimensional (V (s.sup m))).2 (hfin _)
  have hWV : W ≤ V (s.sup m) := hs ▸ Submodule.span_le.2 fun a ha => hV (Finset.le_sup ha) (hm a)
  refine (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ⟨⟨t, eq_top_iff.2 fun f _ => ?_⟩⟩)
  have hX (f : A) : (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • f = h * f :=
    congrArg (· * f) (MvPolynomial.aeval_X (fun _ : Fin 1 => h) 0)
  have h0 : V (s.sup m) ≤ (Submodule.span (MvPolynomial (Fin 1) k) (t : Set A)).restrictScalars k :=
    ht ▸ Submodule.span_le_restrictScalars k _ _
  have key (j : ℕ) : ∀ f ∈ V j, f ∈ Submodule.span (MvPolynomial (Fin 1) k) (t : Set A) := by
    induction j with
    | zero => exact fun f hf => h0 (hV (Nat.zero_le _) hf)
    | succ j ih =>
      intro f hf
      obtain hj | hj := le_or_gt (j + 1) (s.sup m)
      · exact h0 (hV hj hf)
      · obtain ⟨w, hw, f', rfl⟩ := hW f
        refine add_mem (h0 (hWV hw)) (hX f' ▸ Submodule.smul_mem _ _ (ih f' (hh _ _ ?_)))
        exact (Submodule.add_mem_iff_right _ (hV hj.le (hWV hw))).1 hf
  exact key _ f (hm f)

variable {n : ℕ} {N : NodalCurve n} {U : Set N.carrier}

/-- The regular functions that have at least the order `m` at a point of the normalisation. -/
def regularOrder (U : Set N.carrier) (x : N.carrier) (m : ℤ) :
    Submodule ℂ (regularFunctions N U) where
  carrier := {f | ∃ G : N.carrier → ℂ, RiemannSurface.MeromorphicOn G univ ∧
    (∀ y : U, G y = f.1 y) ∧ m ≤ RiemannSurface.order G x}
  add_mem' := fun ⟨F, hF, hf, h⟩ ⟨G, hG, hg, h'⟩ => ⟨F + G, fun x hx => (hF x hx).add (hG x hx),
    fun y => congrArg₂ (· + ·) (hf y) (hg y),
    (le_min h h').trans (meromorphicOrderAt_add (hF x trivial) (hG x trivial))⟩
  zero_mem' := ⟨0, fun _ _ => MeromorphicAt.const 0 _, fun _ => rfl, le_top.trans_eq
    (meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)).symm⟩
  smul_mem' := fun c _ ⟨F, hF, hf, h⟩ => by
    refine ⟨c • F, fun x hx => (hF x hx).const_smul c, fun y => congrArg (c * ·) (hf y), ?_⟩
    obtain rfl | hc := eq_or_ne c 0
    · rw [zero_smul]
      exact le_top.trans_eq (meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)).symm
    · exact h.trans_eq (meromorphicOrderAt_smul_of_ne_zero (f := F ∘ (chartAt ℂ x).symm)
        analyticAt_const hc).symm

theorem coe_add_one_le {m : ℤ} {a : WithTop ℤ} (h : m < a) : ((m + 1 : ℤ) : WithTop ℤ) ≤ a := by
  cases a with
  | top => exact le_top
  | coe a => exact WithTop.coe_le_coe.2 (WithTop.coe_lt_coe.1 h)

/-- Functions whose order at a point is bounded below have any higher order there, up to a space of
finite dimension. -/
theorem exists_le_inf_regularOrder_sup {W : Submodule ℂ (regularFunctions N U)} {x : N.carrier}
    {m : ℤ} (hW : W ≤ regularOrder U x m) (k : ℕ) : ∃ F : Submodule ℂ (regularFunctions N U),
      FiniteDimensional ℂ F ∧ W ≤ W ⊓ regularOrder U x (m + k) ⊔ F := by
  induction k with
  | zero => exact ⟨⊥, inferInstance, by simpa using hW⟩
  | succ k ih =>
    obtain ⟨F, hF, h⟩ := ih
    by_cases hφ : W ⊓ regularOrder U x (m + k) ≤ regularOrder U x (m + k + 1)
    · exact ⟨F, hF, h.trans (sup_le_sup_right (le_inf inf_le_left (by
        simpa [add_assoc] using hφ)) _)⟩
    · obtain ⟨φ, ⟨hφW, G, hG, hφG, h1⟩, h2⟩ := SetLike.not_le_iff_exists.1 hφ
      have h3 : RiemannSurface.order G x = ((m + k : ℤ) : WithTop ℤ) :=
        (h1.eq_or_lt.resolve_right fun h => h2 ⟨G, hG, hφG, coe_add_one_le h⟩).symm
      refine ⟨F ⊔ ℂ ∙ φ, inferInstance, fun f hf => ?_⟩
      obtain ⟨g, ⟨hgW, H, hH, hgH, h4⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 (h hf)
      obtain ⟨a, ha⟩ := exists_lt_meromorphicOrderAt_sub (hG x trivial) (hH x trivial) h3 h4
      refine Submodule.mem_sup.2 ⟨g - a • φ, ⟨sub_mem hgW (W.smul_mem a hφW), H - a • G,
        fun x hx => (hH x hx).sub ((hG x hx).const_smul a), fun y => congrArg₂ (· - a * ·) (hgH y)
          (hφG y), ?_⟩, v + a • φ, add_mem (Submodule.mem_sup_left hv) (Submodule.mem_sup_right
            (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self φ))), by abel⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact coe_add_one_le ha

/-- Functions whose orders at finitely many points are bounded below have any higher orders there,
up to a space of finite dimension. -/
theorem exists_le_iInf_regularOrder_sup {W : Submodule ℂ (regularFunctions N U)}
    (T : Finset N.carrier) {m : ℤ} (hW : ∀ x ∈ T, W ≤ regularOrder U x m) (k : ℕ) :
    ∃ F : Submodule ℂ (regularFunctions N U), FiniteDimensional ℂ F ∧
      W ≤ (W ⊓ ⨅ x ∈ T, regularOrder U x (m + k)) ⊔ F := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert x T hx ih =>
    obtain ⟨F, hF, h⟩ := ih fun y hy => hW y (Finset.mem_insert_of_mem hy)
    obtain ⟨F', hF', h'⟩ := exists_le_inf_regularOrder_sup (k := k)
      (inf_le_left (b := ⨅ x ∈ T, regularOrder U x (m + k)) |>.trans
        (hW x (Finset.mem_insert_self x T)))
    refine ⟨F' ⊔ F, inferInstance, h.trans ?_⟩
    rw [← sup_assoc, Finset.iInf_insert, inf_comm (regularOrder U x _), ← inf_assoc]
    exact sup_le_sup_right h' _

/-- The order of a regular function at a point that is left out. -/
theorem mem_regularOrder_iff (hU : Uᶜ.Finite) {f : regularFunctions N U} {G : N.carrier → ℂ}
    (hG : RiemannSurface.MeromorphicOn G univ) (hf : ∀ y : U, G y = f.1 y) {x : N.carrier} {m : ℤ} :
    f ∈ regularOrder U x m ↔ m ≤ RiemannSurface.order G x := by
  refine ⟨fun ⟨F, _, hF, h⟩ => h.trans_eq (RiemannSurface.order_congr ?_ x),
    fun h => ⟨G, hG, hf, h⟩⟩
  filter_upwards [compl_finite_mem_codiscreteWithin hU] with y hy
  exact (hF ⟨y, not_not.1 hy⟩).trans (hf ⟨y, not_not.1 hy⟩).symm

/-- A regular function `f` is a multiple of another one `u` if it vanishes at the zeros of `u` and
its order there is higher. -/
theorem exists_eq_mul_of_order_pos {f u : regularFunctions N U} {F V : N.carrier → ℂ}
    (hF : RiemannSurface.MeromorphicOn F univ)
    (hf : ∀ x : U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x ∧ F x = f.1 x)
    (hV : RiemannSurface.MeromorphicOn V univ)
    (hu : ∀ x : U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) V x ∧ V x = u.1 x)
    (h : ∀ x : U, u.1 x = 0 → f.1 x = 0 ∧ 0 < RiemannSurface.order (F * V⁻¹) x) :
    ∃ g, f = u * g := by
  have hm : RiemannSurface.MeromorphicOn (F * V⁻¹) univ := fun x hx => (hF x hx).mul (hV x hx).inv
  obtain ⟨H, hH, hH', hd⟩ := hm.exists_eventuallyEq
  have h1 (x : U) (hx : u.1 x ≠ 0) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H x ∧ H x = f.1 x / u.1 x := by
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F * V⁻¹) x.1 :=
      (hf x).1.mul ((hu x).1.inv ((hu x).2 ▸ hx))
    have h3 := hd x (hm.order_nonneg h2)
    refine ⟨h3, (RiemannSurface.eq_of_eventuallyEq_codiscrete hH h3 h2).trans ?_⟩
    rw [Pi.mul_apply, Pi.inv_apply, (hf x).2, (hu x).2, div_eq_mul_inv]
  have h2 (x : U) (hx : u.1 x = 0) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H x ∧ H x = 0 := by
    have h3 := hd x (h x hx).2.le
    exact ⟨h3, apply_eq_zero_of_order_pos h3
      ((h x hx).2.trans_eq (RiemannSurface.order_congr hH x).symm)⟩
  refine ⟨⟨fun x => H x, ⟨H, hH', fun x => ⟨?_, rfl⟩⟩, fun x y hxy => ?_⟩,
    Subtype.ext (funext fun x => ?_)⟩
  · by_cases hx : u.1 x = 0
    exacts [(h2 x hx).1, (h1 x hx).1]
  · have h3 := u.2.2 x y hxy
    by_cases hx : u.1 x = 0
    · exact (h2 x hx).2.trans (h2 y (h3 ▸ hx)).2.symm
    · exact (h1 x hx).2.trans ((congrArg₂ (· / ·) (f.2.2 x y hxy) h3).trans
        (h1 y (h3 ▸ hx)).2.symm)
  · change f.1 x = u.1 x * H x
    by_cases hx : u.1 x = 0
    · rw [(h x hx).1, hx, zero_mul]
    · rw [(h1 x hx).2, mul_div_cancel₀ _ hx]

namespace LineCoordinate

variable (c : LineCoordinate N) (i : Fin 2)

theorem order_add_order (x : N.carrier) : RiemannSurface.order (c.coord i) x +
    RiemannSurface.order (c.coord (i + 1)) x = 0 := by
  fin_cases i
  exacts [c.order_add x, (add_comm _ _).trans (c.order_add x)]

theorem coe_untop₀_order (x : N.carrier) :
    (RiemannSurface.order (c.coord i) x).untop₀ = RiemannSurface.order (c.coord i) x :=
  WithTop.coe_untop₀_of_ne_top fun h => by simpa [h] using c.order_add_order i x

/-- The poles of a coordinate are finitely many. -/
theorem finite_compl_part : (c.part i)ᶜ.Finite :=
  (finite_setOf_order_ne_zero (c.meromorphicOn i) fun x => c.coe_untop₀_order i x ▸
    WithTop.coe_ne_top).subset fun _ hx h => hx h.ge

/-- The regular functions with poles of bounded order form a space of finite dimension. -/
theorem finiteDimensional_of_le {V : Submodule ℂ (regularFunctions N (c.part i))} {m : ℤ}
    (hV : ∀ p ∉ c.part i, V ≤ regularOrder (c.part i) p m) : FiniteDimensional ℂ V := by
  have hP := c.finite_compl_part i
  obtain ⟨F, hF, h⟩ := exists_le_iInf_regularOrder_sup hP.toFinset
    (fun p hp => hV p (hP.mem_toFinset.1 hp)) (1 - m).toNat
  refine Submodule.finiteDimensional_of_le (h.trans (sup_le (fun f hf => ?_) le_rfl))
  suffices f = 0 from this ▸ F.zero_mem
  obtain ⟨G, hG, hGf⟩ := f.2.1
  have h1 (p) (hp : p ∉ c.part i) : 0 < RiemannSurface.order G p := by
    have h2 := (mem_regularOrder_iff hP hG fun y => (hGf y).2).1
      (iInf₂_le (α := Submodule ℂ _) p (hP.mem_toFinset.2 hp) hf.2)
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) h2
  obtain ⟨H, hH, -, hd⟩ := hG.exists_eventuallyEq
  have h2 (x) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H x := hd x (by
    by_cases hx : x ∈ c.part i
    exacts [hG.order_nonneg (hGf ⟨x, hx⟩).1, (h1 x hx).le])
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨y, hy, hyp⟩ := c.exists_order_neg i x
  have h3 : H y = 0 := apply_eq_zero_of_order_pos (h2 y)
    ((h1 y hyp.not_ge).trans_eq (RiemannSurface.order_congr hH y).symm)
  rw [← (hGf x).2, ← RiemannSurface.eq_of_eventuallyEq_codiscrete hH (h2 x) (hGf x).1]
  exact ((MDifferentiable.isLocallyConstant h2).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent hy).trans h3

/-- A regular function with zeros of high order at the zeros of the coordinate is a multiple of
it. -/
theorem exists_eq_mul {g : regularFunctions N (c.part i)} {K : ℕ}
    (hK : ∀ x, ((-K : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (c.coord (i + 1)) x)
    (hg : ∀ x ∉ c.part (i + 1), g ∈ regularOrder (c.part i) x (K + 1)) :
    ∃ f, g = ⟨fun x => c.coord i x, c.coord_mem i⟩ * f := by
  obtain ⟨G, hG, hGg⟩ := g.2.1
  refine exists_eq_mul_of_order_pos hG hGg (c.meromorphicOn i)
    (fun x => ⟨c.mdifferentiableAt x.2, rfl⟩) fun x hx => ?_
  have h1 := c.order_pos_iff.1 (((c.meromorphicOn i).order_pos_iff (c.mdifferentiableAt x.2)).2 hx)
  have h2 := (mem_regularOrder_iff (c.finite_compl_part i) hG fun y => (hGg y).2).1 (hg x h1)
  have h3 : RiemannSurface.order (G * (c.coord i)⁻¹) x =
      RiemannSurface.order G x + RiemannSurface.order (c.coord (i + 1)) x := by
    refine (meromorphicOrderAt_mul (hG x trivial) (c.meromorphicOn i x trivial).inv).trans
      (congrArg _ (meromorphicOrderAt_inv.trans ?_))
    have h4 := c.order_add_order i x
    change -RiemannSurface.order (c.coord i) x = _
    rw [← c.coe_untop₀_order i, ← c.coe_untop₀_order (i + 1)] at h4 ⊢
    norm_cast at h4 ⊢
    omega
  exact ⟨(hGg x).2.symm.trans (apply_eq_zero_of_order_pos (hGg x).1
    (lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) h2)), h3 ▸ lt_of_lt_of_le
      (by exact_mod_cast (by omega : (0 : ℤ) < (K + 1) + -K)) (add_le_add h2 (hK x))⟩

/-- The regular functions on a part whose poles have at most `m` times the order of those of the
coordinate. -/
def poleFiltration (m : ℕ) : Submodule ℂ (regularFunctions N (c.part i)) :=
  ⨅ p : ↥(c.part i)ᶜ, regularOrder (c.part i) p (m * (RiemannSurface.order (c.coord i) p).untop₀)

variable {c i} in
theorem mem_poleFiltration_iff {m : ℕ} {f : regularFunctions N (c.part i)} {G : N.carrier → ℂ}
    (hG : RiemannSurface.MeromorphicOn G univ) (hf : ∀ y : c.part i, G y = f.1 y) :
    f ∈ c.poleFiltration i m ↔ ∀ p ∉ c.part i,
      ((m * (RiemannSurface.order (c.coord i) p).untop₀ : ℤ) : WithTop ℤ) ≤
        RiemannSurface.order G p :=
  (Submodule.mem_iInf _).trans (Subtype.forall.trans (forall₂_congr fun _ _ =>
    mem_regularOrder_iff (c.finite_compl_part i) hG hf))

/-- The regular functions on a part are finite over the polynomials in the coordinate. -/
theorem isFinite_linePoint_coord : IsFinite (linePoint ℂ (c.gluing.coord i)) := by
  obtain ⟨K, hK⟩ := (c.meromorphicOn i).exists_forall_le_order
  obtain ⟨K', hK'⟩ := (c.meromorphicOn (i + 1)).exists_forall_le_order
  have hP := c.finite_compl_part i
  have hT := c.finite_compl_part (i + 1)
  have hT0 (x) (hx : x ∈ hT.toFinset) : ⊤ ≤ regularOrder (c.part i) x 0 := fun f _ => by
    obtain ⟨G, hG, hGf⟩ := f.2.1
    have hx' : x ∈ c.part i := (c.order_pos_iff.2 (hT.mem_toFinset.1 hx)).le
    exact ⟨G, hG, fun y => (hGf y).2, hG.order_nonneg (hGf ⟨x, hx'⟩).1⟩
  obtain ⟨F, hF, h⟩ := exists_le_iInf_regularOrder_sup hT.toFinset hT0 (K' + 1)
  have ha (p) (hp : p ∉ c.part i) : (RiemannSurface.order (c.coord i) p).untop₀ < 0 := by
    have : RiemannSurface.order (c.coord i) p < 0 := not_le.1 hp
    rw [← c.coe_untop₀_order] at this
    exact_mod_cast this
  have ha' (p : N.carrier) : -K ≤ (RiemannSurface.order (c.coord i) p).untop₀ := by
    have := hK p
    rw [← c.coe_untop₀_order] at this
    exact_mod_cast this
  refine isFinite_linePoint (k := ℂ) (A := regularFunctions N (c.part i)) (V := c.poleFiltration i)
    (fun m m' h f hf => ?_) (fun f => ?_)
      (fun m => c.finiteDimensional_of_le i (m := m * -K) fun p hp f hf => ?_) (fun m f h => ?_)
        F fun f => ?_
  all_goals obtain ⟨G, hG, hGf⟩ := f.2.1
  · refine (mem_poleFiltration_iff hG fun y => (hGf y).2).2 fun p hp => le_trans
      (WithTop.coe_le_coe.2 ?_) ((mem_poleFiltration_iff hG fun y => (hGf y).2).1 hf p hp)
    exact mul_le_mul_of_nonpos_right (by exact_mod_cast h) (ha p hp).le
  · obtain ⟨m, hm⟩ := hG.exists_forall_le_order
    refine ⟨m, (mem_poleFiltration_iff hG fun y => (hGf y).2).2 fun p hp => le_trans
      (WithTop.coe_le_coe.2 ?_) (hm p)⟩
    have := ha p hp
    nlinarith
  · refine (mem_regularOrder_iff hP hG fun y => (hGf y).2).2 (le_trans (WithTop.coe_le_coe.2 ?_)
      ((mem_poleFiltration_iff hG fun y => (hGf y).2).1 hf p hp))
    exact mul_le_mul_of_nonneg_left (ha' p) (Int.natCast_nonneg m)
  · refine (mem_poleFiltration_iff hG fun y => (hGf y).2).2 fun p hp => ?_
    have h1 := (mem_poleFiltration_iff (G := c.coord i * G) (fun x hx =>
      (c.meromorphicOn i x hx).mul (hG x hx)) fun y =>
        congrArg (c.coord i y * ·) (hGf y).2).1 h p hp
    have h2 : RiemannSurface.order (c.coord i * G) p =
        RiemannSurface.order (c.coord i) p + RiemannSurface.order G p :=
      meromorphicOrderAt_mul (c.meromorphicOn i p trivial) (hG p trivial)
    rw [h2, ← c.coe_untop₀_order] at h1
    cases h3 : RiemannSurface.order G p with
    | top => exact le_top
    | coe k =>
      rw [h3, WithTop.untop₀_coe] at h1
      have h4 : (m + 1 : ℕ) * (RiemannSurface.order (c.coord i) p).untop₀ ≤
          (RiemannSurface.order (c.coord i) p).untop₀ + k := by exact_mod_cast h1
      refine WithTop.coe_le_coe.2 ?_
      push_cast at h4
      linarith
  · obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.1 (h (Submodule.mem_top (x := f)))
    obtain ⟨f', rfl⟩ := c.exists_eq_mul i hK' fun x hx => by
      have := iInf₂_le (α := Submodule ℂ _) x (hT.mem_toFinset.2 hx) hg.2
      rwa [zero_add, Nat.cast_succ] at this
    exact ⟨w, hw, f', add_comm _ _⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- **The curve is finite over the projective line.** -/
theorem isFinite_toLine : IsFinite c.gluing.toLine :=
  c.gluing.toLine_of_linePoint _ c.isFinite_linePoint_coord

end LineCoordinate

end GromovWitten
