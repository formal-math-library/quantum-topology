/-
Framed loops round the axis of a slab, and their deformations into round circles.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.SlabRing

/-!
# Loops round the axis of a slab

A framed closed curve is the loose data of one annulus. The image of a horizontal ellipse round
the vertical axis, tilted out of its plane and framed along the axis, can be deformed off the axis
and near it into a round ring of the slab, run round in the same sense and framed to the same
side.

## Main definitions

* `LatticeConjectures.Skein.ringShape`: the data of one annulus.

## Main results

* `LatticeConjectures.Skein.isLooseMove_ring`: a family of closed framed curves is a loose move.
* `LatticeConjectures.Skein.exists_isLooseIsotopic_ellipse`: the deformation of the ellipses.
* `LatticeConjectures.Skein.shapeFigure_ringShape_reverse`: a reversed curve is the annulus of
  the other direction.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The angle of a parameter of period `1`. -/
abbrev ringAngle (s : ℝ) : ℝ :=
  2 * Real.pi * s

/-- The point at the parameter `s` of the ellipse with the semi-axes `a` and `b` round `w`. -/
def ellipsePoint (a b : ℝ × ℝ × ℝ) (w s : ℝ) : ℝ × ℝ × ℝ :=
  ((0 : ℝ), (0 : ℝ), w) + Real.cos (ringAngle s) • a + Real.sin (ringAngle s) • b

/-- The velocity of an ellipse. -/
theorem deriv_ellipsePoint (a b : ℝ × ℝ × ℝ) (w s : ℝ) :
    deriv (ellipsePoint a b w) s =
      (-(2 * Real.pi * Real.sin (ringAngle s))) • a +
        (2 * Real.pi * Real.cos (ringAngle s)) • b := by
  have hx : HasDerivAt (fun t : ℝ => ringAngle t) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h := ((hx.cos.smul_const a).const_add ((0 : ℝ), (0 : ℝ), w)).add (hx.sin.smul_const b)
  refine (h.congr_of_eventuallyEq (f₁ := ellipsePoint a b w) (Filter.Eventually.of_forall
    fun t => rfl)).deriv.trans ?_
  congr 1 <;> congr 1 <;> ring

/-- Two numbers that satisfy the two equations of a non-singular system are zero. -/
theorem eq_zero_of_plane_eq {a₁ a₂ b₁ b₂ A B : ℝ} (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h₁ : A * a₁ + B * b₁ = 0) (h₂ : A * a₂ + B * b₂ = 0) : A = 0 ∧ B = 0 := by
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right hΔ
    linear_combination b₂ * h₁ - b₁ * h₂
  · refine (mul_eq_zero.1 ?_).resolve_right hΔ
    linear_combination a₁ * h₂ - a₂ * h₁

/-- The axis is nowhere tangent to an ellipse round it. -/
theorem linearIndependent_ellipse {a b : ℝ × ℝ × ℝ} {κ : ℝ}
    (hΔ : a.1 * b.2.1 - a.2.1 * b.1 ≠ 0) (hκ : κ ≠ 0) (w s : ℝ) :
    LinearIndependent ℝ ![deriv (ellipsePoint a b w) s, ((0, 0, κ) : ℝ × ℝ × ℝ)] := by
  rw [deriv_ellipsePoint, LinearIndependent.pair_iff]
  intro x y h
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e := Real.sin_sq_add_cos_sq (ringAngle s)
  set cs := Real.cos (ringAngle s)
  set sn := Real.sin (ringAngle s)
  obtain ⟨hA, hB⟩ := eq_zero_of_plane_eq (A := -(2 * Real.pi * x * sn))
    (B := 2 * Real.pi * x * cs) hΔ (by linear_combination h1) (by linear_combination h2)
  have hx : x * (2 * Real.pi) = 0 := by
    linear_combination (-sn) * hA + cs * hB - x * (2 * Real.pi) * e
  have hx0 : x = 0 := by simpa [Real.pi_ne_zero] using hx
  subst hx0
  exact ⟨rfl, (mul_eq_zero.1 (by linear_combination h3)).resolve_right hκ⟩

/-- Two parameters in the unit interval with the same turning angle are equal or the ends. -/
theorem eq_or_abs_sub_eq_one {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hc : Real.cos (ringAngle s) = Real.cos (ringAngle s'))
    (hn : Real.sin (ringAngle s) = Real.sin (ringAngle s')) : s = s' ∨ |s - s'| = 1 := by
  obtain ⟨n, hn⟩ := roundStrand_eq_iff.1 (show roundStrand s = roundStrand s' by
    simp only [roundStrand, ringAngle] at hc hn ⊢
    rw [hc, hn])
  have h₁ : (-1 : ℤ) ≤ n := by exact_mod_cast (by linarith [hs.1, hs'.2] : (-1 : ℝ) ≤ n)
  have h₂ : n ≤ 1 := by exact_mod_cast (by linarith [hs.2, hs'.1] : (n : ℝ) ≤ 1)
  interval_cases n <;> norm_num at hn
  · exact Or.inr (by rw [hn]; norm_num)
  · exact Or.inl (by linarith)
  · exact Or.inr (by rw [hn]; norm_num)

/-- An ellipse has no double points. -/
theorem ellipsePoint_injective {a b : ℝ × ℝ × ℝ} (hΔ : a.1 * b.2.1 - a.2.1 * b.1 ≠ 0) {w s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : ellipsePoint a b w s = ellipsePoint a b w s') : s = s' ∨ |s - s'| = 1 := by
  simp only [ellipsePoint, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, zero_add] at h
  obtain ⟨hA, hB⟩ := eq_zero_of_plane_eq
    (A := Real.cos (ringAngle s) - Real.cos (ringAngle s'))
    (B := Real.sin (ringAngle s) - Real.sin (ringAngle s')) hΔ (by linear_combination h.1)
    (by linear_combination h.2.1)
  exact eq_or_abs_sub_eq_one hs hs' (sub_eq_zero.1 hA) (sub_eq_zero.1 hB)

/-- The part of space at distance less than `δ` and more than `0` from the axis, at height less
than `δ` from `w`. -/
def axisTube (w δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < planarNorm q ∧ planarNorm q < δ ∧ |q.2.2 - w| < δ}

/-- A point off the axis and close to the height `w` on it lies in the tube. -/
theorem mem_axisTube {w δ : ℝ} {q : ℝ × ℝ × ℝ} (h₁ : |q.1| + |q.2.1| < δ)
    (h₂ : |q.2.2 - w| < δ) (h₀ : q.1 ≠ 0 ∨ q.2.1 ≠ 0) : q ∈ axisTube w δ := by
  refine ⟨Real.sqrt_pos.2 ?_, lt_of_le_of_lt (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) h₁, h₂⟩
  · rcases h₀ with h | h <;> positivity
  · nlinarith [sq_abs q.1, sq_abs q.2.1, mul_nonneg (abs_nonneg q.1) (abs_nonneg q.2.1)]

/-- An ellipse whose semi-axes are short lies in the tube. -/
theorem ellipsePoint_mem_axisTube {a b : ℝ × ℝ × ℝ} {w δ : ℝ}
    (hΔ : a.1 * b.2.1 - a.2.1 * b.1 ≠ 0) (hδ : 2 * (‖a‖ + ‖b‖) < δ) (s : ℝ) :
    ellipsePoint a b w s ∈ axisTube w δ := by
  have hc := Real.abs_cos_le_one (ringAngle s)
  have hn := Real.abs_sin_le_one (ringAngle s)
  have hle : ∀ u v : ℝ, |u| ≤ ‖a‖ → |v| ≤ ‖b‖ →
      |Real.cos (ringAngle s) * u + Real.sin (ringAngle s) * v| ≤ ‖a‖ + ‖b‖ := fun u v hu hv => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have ha₁ : |a.1| ≤ ‖a‖ := norm_fst_le a
  have ha₂ : |a.2.1| ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
  have ha₃ : |a.2.2| ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have hb₁ : |b.1| ≤ ‖b‖ := norm_fst_le b
  have hb₂ : |b.2.1| ≤ ‖b‖ := (norm_fst_le b.2).trans (norm_snd_le b)
  have hb₃ : |b.2.2| ≤ ‖b‖ := (norm_snd_le b.2).trans (norm_snd_le b)
  refine mem_axisTube ?_ ?_ ?_ <;> simp only [ellipsePoint, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul, zero_add]
  · linarith [hle _ _ ha₁ hb₁, hle _ _ ha₂ hb₂]
  · rw [add_sub_right_comm, add_sub_cancel_left]
    linarith [hle _ _ ha₃ hb₃, norm_nonneg a, norm_nonneg b]
  · by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨hA, hB⟩ := eq_zero_of_plane_eq hΔ h.1 h.2
    simpa [hA, hB] using Real.sin_sq_add_cos_sq (ringAngle s)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data of one annulus coloured `X` with the curve `f` and the framing `ν`, directed as the
parameter when `d = true`. -/
def ringShape (X : C) (d : Bool) (f ν : ℝ → ℝ × ℝ × ℝ) : Shape C :=
  Shape.mk (annulusGraph d) ⟨fun _ => X, fun c => Fin.elim0 c⟩ (fun _ => f) (fun _ => ν)
    (fun c => Fin.elim0 c)

/-- The points of the data of an annulus are those of its curve. -/
theorem shapePoints_ringShape (X : C) (d : Bool) (f ν : ℝ → ℝ × ℝ × ℝ) :
    shapePoints (ringShape X d f ν) = f '' Icc 0 1 := by
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨r, hr⟩ := mem_iUnion.1 h
      exact hr
    · obtain ⟨c, -⟩ := mem_iUnion.1 h
      exact Fin.elim0 c
  · exact fun hp => Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), hp⟩)

/-- A smooth periodic immersed curve without double points, framed transversally, is loose. -/
theorem isLoose_ringShape (X : C) (d : Bool) {f ν : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hν : ContDiff ℝ ∞ ν) (hfp : Periodic f 1) (hνp : Periodic ν 1)
    (hli : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv f s, ν s])
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, f s = f s' → s = s' ∨ |s - s'| = 1) :
    (ringShape X d f ν).IsLoose where
  closed := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [ringShape, annulusGraph])
  strand_contDiff _ := hf
  framing_contDiff _ := hν
  plaque_contDiff c := Fin.elim0 c
  framing_independent _ := hli
  plaque_immersion c := Fin.elim0 c
  annular_periodic _ _ := ⟨hfp, hνp⟩
  strand_injective r r' s hs s' hs' h := by
    refine ⟨@Subsingleton.elim (Fin 1) _ r r', (hinj s hs s' hs' h).imp_right fun h => ⟨rfl, h⟩⟩
  plaque_injective c := Fin.elim0 c
  strand_plaque _ c := Fin.elim0 c
  legs_attached c := Fin.elim0 c

/-- A reversed curve is the annulus of the other direction. -/
theorem shapeFigure_ringShape_reverse (X : C) (d : Bool) (f ν : ℝ → ℝ × ℝ × ℝ) :
    shapeFigure (ringShape X d (fun s => f (1 - s)) fun s => ν (1 - s)) =
      shapeFigure (ringShape X (!d) f ν) := by
  have hd : ∀ s, deriv (fun t => f (1 - t)) s = -deriv f (1 - s) := fun s =>
    deriv_comp_const_sub (f := f) (1 : ℝ) s
  refine Prod.ext ?_ (Set.ext fun w => ⟨fun ⟨c, _⟩ => (id c : Fin 0).elim0,
    fun ⟨c, _⟩ => (id c : Fin 0).elim0⟩)
  ext z
  simp only [shapeFigure, ringShape, mem_ofPred_eq]
  constructor
  · rintro ⟨r, s, hs, x, hx, b, hb, c, rfl⟩
    refine ⟨r, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, x, hx, b, hb, -c, ?_⟩
    cases d <;> simp [annulusGraph, outward, hd]
  · rintro ⟨r, s, hs, x, hx, b, hb, c, rfl⟩
    refine ⟨r, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, x, hx, b, hb, -c, ?_⟩
    have e : 1 - (1 - s) = s := sub_sub_cancel 1 s
    cases d <;> simp only [annulusGraph, outward, Bool.not_false, ↓reduceIte, mul_one,
      Bool.false_eq_true, mul_neg, hd, e, smul_neg, neg_smul, neg_neg, Prod.mk.injEq, add_left_inj,
      and_true, true_and, Bool.not_true] <;>
      exact ⟨(congrArg f e).symm, congrArg (b • ·) (congrArg ν e).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- **A smooth family of closed framed curves in a chart is a loose move.** -/
theorem isLooseMove_ring (hψ : IsSpaceChart o ψ N) {X : C} {d : Bool}
    {F ν : ℝ × ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ ∞ F) (hν : ContDiff ℝ ∞ ν)
    (hFp : ∀ t, Periodic (fun s => F (t, s)) 1) (hνp : ∀ t, Periodic (fun s => ν (t, s)) 1)
    (hli : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (fun s => F (t, s)) s, ν (t, s)])
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      F (t, s) = F (t, s') → s = s' ∨ |s - s'| = 1)
    {K : Set (ℝ × ℝ × ℝ)} (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, F (t, s) ∈ K)
    (hKN : K ⊆ N) {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ
      (shapeFigure (ringShape X d (fun s => F (0, s)) fun s => ν (0, s))))
    (hT' : T'.figure = Figure.image I ψ
      (shapeFigure (ringShape X d (fun s => F (1, s)) fun s => ν (1, s)))) :
    IsLooseMove (ψ '' K) T T' := by
  let L : LooseFamily C :=
    { graph := annulusGraph d
      colouring := ⟨fun _ => X, fun c => Fin.elim0 c⟩
      strand := fun _ => F
      framing := fun _ => ν
      plaque := fun c => Fin.elim0 c
      strand_contDiff := fun _ => hF
      framing_contDiff := fun _ => hν
      plaque_contDiff := fun c => Fin.elim0 c
      isLoose := fun t ht => by
        convert isLoose_ringShape X d (hF.comp (contDiff_const.prodMk contDiff_id))
          (hν.comp (contDiff_const.prodMk contDiff_id)) (hFp t) (hνp t) (hli t ht)
          (hinj t ht) using 1
        exact congrArg (Shape.mk (C := C) _ _ _ _) (funext fun c => Fin.elim0 c) }
  have hL : ∀ t, L.shapeAt t = ringShape X d (fun s => F (t, s)) fun s => ν (t, s) := fun t =>
    congrArg (Shape.mk (C := C) _ _ _ _) (funext fun c => Fin.elim0 c)
  refine ⟨ψ, N, L, hψ, fun t ht => ?_, by rw [hL]; exact hT, by rw [hL]; exact hT'⟩
  rw [hL, shapePoints_ringShape]
  have h : (fun s => F (t, s)) '' Icc 0 1 ⊆ K := image_subset_iff.2 fun s hs => hK t ht s hs
  exact ⟨h.trans hKN, image_mono h⟩

/-- A smooth family of ellipses round the axis is a loose move in a small tube. -/
theorem isLooseMove_ellipse (hψ : IsSpaceChart o ψ N) {X : C} {d : Bool}
    {a b : ℝ → ℝ × ℝ × ℝ} {κ : ℝ → ℝ} {w δ : ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hκ : ContDiff ℝ ∞ κ)
    (hΔ : ∀ t ∈ Icc (0 : ℝ) 1, (a t).1 * (b t).2.1 - (a t).2.1 * (b t).1 ≠ 0)
    (hκ₀ : ∀ t ∈ Icc (0 : ℝ) 1, κ t ≠ 0)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) 1, 2 * (‖a t‖ + ‖b t‖) < δ) (hN : axisTube w δ ⊆ N)
    {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure
      (ringShape X d (ellipsePoint (a 0) (b 0) w) fun _ => (0, 0, κ 0))))
    (hT' : T'.figure = Figure.image I ψ (shapeFigure
      (ringShape X d (ellipsePoint (a 1) (b 1) w) fun _ => (0, 0, κ 1)))) :
    IsLooseMove (ψ '' axisTube w δ) T T' := by
  have ha' : ContDiff ℝ ∞ fun z : ℝ × ℝ => a z.1 := ha.comp contDiff_fst
  have hb' : ContDiff ℝ ∞ fun z : ℝ × ℝ => b z.1 := hb.comp contDiff_fst
  have hκ' : ContDiff ℝ ∞ fun z : ℝ × ℝ => κ z.1 := hκ.comp contDiff_fst
  refine isLooseMove_ring hψ (F := fun z => ellipsePoint (a z.1) (b z.1) w z.2)
    (ν := fun z => ((0, 0, κ z.1) : ℝ × ℝ × ℝ)) ?_ (by fun_prop)
    (fun t s => ?_) (fun t s => rfl) (fun t ht s _ => linearIndependent_ellipse (hΔ t ht)
      (hκ₀ t ht) w s)
    (fun t ht s hs s' hs' => ellipsePoint_injective (hΔ t ht) hs hs')
    (fun t ht s _ => ellipsePoint_mem_axisTube (hΔ t ht) (hsmall t ht) s) hN hT hT'
  · simp only [ellipsePoint, ringAngle]
    fun_prop
  · simp [ellipsePoint, ringAngle, mul_add]

/-- An ellipse round the axis with short semi-axes is a graph. -/
theorem exists_graph_ellipse (hψ : IsSpaceChart o ψ N) (X : C) (d : Bool) {a b : ℝ × ℝ × ℝ}
    {κ w δ : ℝ} (hΔ : a.1 * b.2.1 - a.2.1 * b.1 ≠ 0) (hκ : κ ≠ 0)
    (hsmall : 2 * (‖a‖ + ‖b‖) < δ) (hN : axisTube w δ ⊆ N) :
    ∃ T : InManifold C o, T.figure = Figure.image I ψ
      (shapeFigure (ringShape X d (ellipsePoint a b w) fun _ => (0, 0, κ))) := by
  refine exists_looseGraph hψ (isLoose_ringShape X d ?_ contDiff_const (fun s => ?_) (fun s => rfl)
    (fun s _ => linearIndependent_ellipse hΔ hκ w s)
    fun s hs s' hs' => ellipsePoint_injective hΔ hs hs') ?_
  · unfold ellipsePoint ringAngle
    fun_prop
  · simp [ellipsePoint, ringAngle, mul_add]
  · rw [shapePoints_ringShape]
    exact image_subset_iff.2 fun s _ => hN (ellipsePoint_mem_axisTube hΔ hsmall s)

/-- Orthogonal horizontal semi-axes of length `R` have at most that norm. -/
theorem norm_orthogonalAxes_le {σ R : ℝ} (hσ : |σ| = 1) (hR : 0 ≤ R) (θ : ℝ) :
    ‖((R * Real.cos θ, R * Real.sin θ, 0) : ℝ × ℝ × ℝ)‖ ≤ R ∧
      ‖((-(σ * (R * Real.sin θ)), σ * (R * Real.cos θ), 0) : ℝ × ℝ × ℝ)‖ ≤ R := by
  have h₁ := mul_le_of_le_one_right hR (Real.abs_cos_le_one θ)
  have h₂ := mul_le_of_le_one_right hR (Real.abs_sin_le_one θ)
  simp only [Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_mul, hσ, one_mul, abs_zero,
    abs_of_nonneg hR, max_le_iff]
  exact ⟨⟨h₁, h₂, hR⟩, h₂, h₁, hR⟩

/-- **An ellipse round the axis is isotopic near the axis to a round ring**: to the ring directed
as the ellipse and framed upwards when `σ = 1`, to the reversed ring framed downwards when
`σ = -1`. -/
theorem exists_isLooseIsotopic_ellipse (hψ : IsSpaceChart o ψ N) (X : C) (d : Bool)
    {a b : ℝ × ℝ × ℝ} {κ w δ : ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hΔ : 0 < σ * (a.1 * b.2.1 - a.2.1 * b.1)) (hκ : 0 < σ * κ)
    (hsmall : 8 * (‖a‖ + ‖b‖) < δ) (hN : axisTube w δ ⊆ N) {T : InManifold C o}
    (hT : T.figure = Figure.image I ψ
      (shapeFigure (ringShape X d (ellipsePoint a b w) fun _ => (0, 0, κ)))) :
    ∃ (d' : Bool) (φ : ℝ) (r : ℝ), 0 < r ∧ r < δ ∧ ∃ T' : InManifold C o,
      T'.figure = Figure.image I ψ (shapeFigure (framedRing X d' r w φ)) ∧
      IsLooseIsotopic (ψ '' axisTube w δ) T T' := by
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hκ
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set R := ‖(⟨a.1, a.2.1⟩ : ℂ)‖ with hRdef
  set α := Complex.arg ⟨a.1, a.2.1⟩
  have hc : R * Real.cos α = a.1 := Complex.norm_mul_cos_arg _
  have hn : R * Real.sin α = a.2.1 := Complex.norm_mul_sin_arg _
  have hR : 0 < R := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_mul] at hc hn
    simp [← hc, ← hn] at hΔ
  have hRa : R ≤ 2 * ‖a‖ := by
    have h := Complex.norm_le_abs_re_add_abs_im ⟨a.1, a.2.1⟩
    have h₁ : |a.1| ≤ ‖a‖ := norm_fst_le a
    have h₂ : |a.2.1| ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
    simp only at h
    linarith
  -- first the semi-axes become orthogonal in the horizontal plane, then the circle turns
  set a' : ℝ → ℝ × ℝ × ℝ := fun t => (R * Real.cos ((1 - t) * α), R * Real.sin ((1 - t) * α), 0)
  set b' : ℝ → ℝ × ℝ × ℝ :=
    fun t => (-(σ * (R * Real.sin ((1 - t) * α))), σ * (R * Real.cos ((1 - t) * α)), 0)
  have hΔ' : ∀ t, (a' t).1 * (b' t).2.1 - (a' t).2.1 * (b' t).1 = σ * R ^ 2 := fun t => by
    simp only [a', b']
    linear_combination σ * R ^ 2 * Real.sin_sq_add_cos_sq ((1 - t) * α)
  have hne : ∀ t, (a' t).1 * (b' t).2.1 - (a' t).2.1 * (b' t).1 ≠ 0 := fun t => by
    rw [hΔ']
    exact mul_ne_zero hσ0 (pow_ne_zero 2 hR.ne')
  have hsize : ∀ t, ‖a' t‖ ≤ R ∧ ‖b' t‖ ≤ R := fun t => norm_orthogonalAxes_le hσa hR.le _
  have hκ' : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * κ + t * σ ≠ 0 := fun t ht h => by
    have h' : (1 - t) * (σ * κ) + t = 0 := by linear_combination σ * h - t * hσ2
    rcases ht.1.lt_or_eq with ht0 | rfl
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hκ.le]
    · linarith
  have hsm : ∀ t, 2 * (‖a' t‖ + ‖b' t‖) < δ := fun t => by
    linarith [hsize t, (hsize t).1, (hsize t).2, norm_nonneg b]
  obtain ⟨T₁, hT₁⟩ := exists_graph_ellipse hψ X d (κ := κ) (w := w) (hne 0) hκ0 (hsm 0) hN
  obtain ⟨T₂, hT₂⟩ := exists_graph_ellipse hψ X d (κ := σ) (w := w) (hne 1) hσ0 (hsm 1) hN
  have hiso : IsLooseIsotopic (ψ '' axisTube w δ) T T₂ := by
    refine .trans _ T₁ _ (.rel _ _ (isLooseMove_ellipse hψ
      (a := fun t => (1 - t) • a + t • a' 0) (b := fun t => (1 - t) • b + t • b' 0)
      (κ := fun _ => κ) (by fun_prop) (by fun_prop) contDiff_const (fun t ht h => ?_)
      (fun _ _ => hκ0) (fun t ht => ?_) hN (by simpa using hT) (by simpa using hT₁)))
      (.rel _ _ (isLooseMove_ellipse hψ (a := a') (b := b')
        (κ := fun t => (1 - t) * κ + t * σ) (by fun_prop) (by fun_prop) (by fun_prop)
        (fun t _ => hne t) hκ' (fun t _ => hsm t) hN (by simpa using hT₁) (by simpa using hT₂)))
    · simp only [a', b', sub_zero, one_mul, hc, hn, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul] at h
      have h' : (1 - t) * (σ * (a.1 * b.2.1 - a.2.1 * b.1)) + t * (R * R) = 0 := by
        linear_combination σ * h - t * (R * R) * Real.sin_sq_add_cos_sq α
          + t * (R * Real.cos α + a.1) * hc + t * (R * Real.sin α + a.2.1) * hn
          - t * (a.1 ^ 2 + a.2.1 ^ 2) * hσ2
      rcases ht.1.lt_or_eq with ht0 | rfl
      · nlinarith [mul_pos ht0 (mul_pos hR hR), mul_nonneg (sub_nonneg.2 ht.2) hΔ.le]
      · linarith
    · have h₁ : ‖(1 - t) • a + t • a' 0‖ ≤ 2 * ‖a‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
          Real.norm_of_nonneg ht.1]
        nlinarith [mul_le_mul_of_nonneg_left ((hsize 0).1.trans hRa) ht.1, norm_nonneg a, ht.2]
      have h₂ : ‖(1 - t) • b + t • b' 0‖ ≤ ‖b‖ + 2 * ‖a‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
          Real.norm_of_nonneg ht.1]
        nlinarith [mul_le_mul_of_nonneg_left ((hsize 0).2.trans hRa) ht.1, norm_nonneg a,
          norm_nonneg b, ht.1, ht.2]
      linarith [norm_nonneg b]
  have hRδ : R < δ := by linarith [norm_nonneg b]
  rcases hσ with rfl | rfl
  · refine ⟨d, 0, R, hR, hRδ, T₂, hT₂.trans ?_, hiso⟩
    congr 2
    have e₁ : ellipsePoint (a' 1) (b' 1) w = ringStrand R w := by
      funext s
      simp [ellipsePoint, ringStrand, a', b', mul_comm R]
    have e₂ : (fun _ : ℝ => ((0, 0, 1) : ℝ × ℝ × ℝ)) = ringFraming 0 := by
      funext s
      simp [ringFraming]
    rw [e₁, e₂]
    rfl
  · refine ⟨!d, Real.pi, R, hR, hRδ, T₂, hT₂.trans ?_, hiso⟩
    congr 1
    refine .trans ?_ (shapeFigure_ringShape_reverse X d (ringStrand R w) (ringFraming Real.pi))
    congr 2
    · funext s
      simp [ellipsePoint, ringStrand, a', b', mul_sub, mul_comm R]
    · funext s
      simp [ringFraming]

end LatticeConjectures.Skein
