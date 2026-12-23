/-
How the parts of the twisted operator depend on the coefficient form.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Sections

/-!
# The dependence on the coefficient form

On a segment of coefficient forms whose curvatures vanish on the field the fibre and the
horizontal part are affine and the curvature part is constant.  The Lie derivative twisted by `Φ`
is the plain one plus the pointwise action of `Φ X`, so the star is invariant for every coefficient
form as soon as it is for the zero form.

## Main results

* `Gauge.FibreData.fibreOp_segment`, `Gauge.FibreData.horizontalOp_segment`: the affine dependence.
* `Gauge.FibreData.isStarInvariant_of_zero`: the invariance of the star.
-/

open Module Set
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

namespace CircleCalculus

variable {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module ℝ (F k)]

/-- The calculus `C` is the point `t` of the segment from `C₀` to `C₁`: the three share all but
the derivative, which is affine. -/
structure IsSegmentPoint (C C₀ C₁ : CircleCalculus F) (t : ℝ) : Prop where
  /-- The contraction of the starting point. -/
  contract_left : C₀.contract = C.contract
  /-- The contraction of the end point. -/
  contract_right : C₁.contract = C.contract
  /-- The product of the starting point. -/
  wedge_left : C₀.wedge = C.wedge
  /-- The product of the end point. -/
  wedge_right : C₁.wedge = C.wedge
  /-- The curvature product of the starting point. -/
  curv_left : C₀.curv = C.curv
  /-- The curvature product of the end point. -/
  curv_right : C₁.curv = C.curv
  /-- The star of the starting point. -/
  star_left : C₀.star = C.star
  /-- The star of the end point. -/
  star_right : C₁.star = C.star
  /-- The derivative is affine. -/
  d_apply : ∀ k β, C.d k β = C₀.d k β + t • (C₁.d k β - C₀.d k β)

/-- The curvature part depends only on the star, the curvature product and the contraction. -/
theorem curvaturePart_congr {C C' : CircleCalculus F} (hs : C'.star = C.star)
    (hc : C'.curv = C.curv) (hι : C'.contract = C.contract) :
    C'.curvaturePart = C.curvaturePart := by
  simp only [curvaturePart, hs, hc, hι]

variable {C C₀ C₁ : CircleCalculus F} {t : ℝ} (h : C.IsSegmentPoint C₀ C₁ t)

include h in
/-- The Lie derivative is affine. -/
theorem IsSegmentPoint.liePair_apply (v : F 1 × F 3) :
    C.liePair v = C₀.liePair v + t • (C₁.liePair v - C₀.liePair v) := by
  simp only [liePair, LinearMap.prodMap_apply, lie, LinearMap.add_apply, LinearMap.comp_apply,
    h.contract_left, h.contract_right, h.d_apply, map_add, map_sub, map_smul]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub] <;> module

include h in
/-- The symbol of the Lie derivative is affine. -/
theorem IsSegmentPoint.symbol_liePair_apply (v : F 1 × F 3) :
    C.symbol (C.liePair v) =
      C₀.symbol (C₀.liePair v) + t • (C₁.symbol (C₁.liePair v) - C₀.symbol (C₀.liePair v)) := by
  have h0 : C₀.symbol = C.symbol := by
    simp only [symbol, h.wedge_left, h.star_left]
  have h1 : C₁.symbol = C.symbol := by
    simp only [symbol, h.wedge_right, h.star_right]
  rw [h.liePair_apply, map_add, map_smul, map_sub, h0, h1]

include h in
/-- The horizontal part is affine. -/
theorem IsSegmentPoint.horizontalPart_apply (v : F 1 × F 3) :
    C.horizontalPart v =
      C₀.horizontalPart v + t • (C₁.horizontalPart v - C₀.horizontalPart v) := by
  simp only [horizontalPart, horizontal, horizontalZero, lie, lieZero, LinearMap.prod_apply,
    Function.prod_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, h.contract_left, h.contract_right, h.wedge_left,
    h.wedge_right, h.curv_left, h.curv_right, h.star_left, h.star_right, h.d_apply, map_add,
    map_sub, map_smul]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub] <;> module

end CircleCalculus

/-- An affine relation of endomorphisms, transported along a linear equivalence. -/
theorem conj_segment {V S : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup S]
    [Module ℝ S] (e : V ≃ₗ[ℝ] S) {f a b : Module.End ℝ V} {t : ℝ}
    (h : ∀ v, f v = a v + t • (b v - a v)) :
    e.conj f = e.conj a + t • (e.conj b - e.conj a) := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearEquiv.conj_apply_apply, h, map_add, map_sub, map_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace FibreData

variable (D : FibreData g o)
  {Φ Φ₀ Φ₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} {t : ℝ}
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ x (D.field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
  (hF₀ : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ₀ x (D.field x) v = 0)
  (hΦ₀ : Manifold.IsSmoothForm (𝓡 3) Φ₀)
  (hF₁ : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ₁ x (D.field x) v = 0)
  (hΦ₁ : Manifold.IsSmoothForm (𝓡 3) Φ₁)
  (ht : Φ = Φ₀ + t • (Φ₁ - Φ₀))

include ht in
/-- The calculi along a segment of coefficient forms. -/
theorem isSegmentPoint : (D.circleCalculus hF hΦ).IsSegmentPoint (D.circleCalculus hF₀ hΦ₀)
    (D.circleCalculus hF₁ hΦ₁) t := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k β => Subtype.ext ?_⟩
  have h1 := twistedExtDeriv_add_smul Φ₀ (Φ₁ - Φ₀) 1 β.1
  rw [one_smul, one_smul, add_sub_cancel] at h1
  change twistedExtDeriv Φ β.1 =
    twistedExtDeriv Φ₀ β.1 + t • (twistedExtDeriv Φ₁ β.1 - twistedExtDeriv Φ₀ β.1)
  rw [ht, twistedExtDeriv_add_smul, h1, add_sub_cancel_left]

include ht in
/-- **The fibre part along a segment.** -/
theorem fibreOp_segment : D.fibreOp hF hΦ =
    D.fibreOp hF₀ hΦ₀ + t • (D.fibreOp hF₁ hΦ₁ - D.fibreOp hF₀ hΦ₀) :=
  conj_segment (pairEquiv g o W).symm
    (D.isSegmentPoint hF hΦ hF₀ hΦ₀ hF₁ hΦ₁ ht).symbol_liePair_apply

include ht in
/-- **The horizontal part along a segment.** -/
theorem horizontalOp_segment : D.horizontalOp hF hΦ =
    D.horizontalOp hF₀ hΦ₀ + t • (D.horizontalOp hF₁ hΦ₁ - D.horizontalOp hF₀ hΦ₀) :=
  conj_segment (pairEquiv g o W).symm
    (D.isSegmentPoint hF hΦ hF₀ hΦ₀ hF₁ hΦ₁ ht).horizontalPart_apply

/-- The curvature part does not depend on the coefficient form. -/
theorem curvatureOp_eq : D.curvatureOp hF hΦ = D.curvatureOp hF₀ hΦ₀ :=
  congrArg (pairEquiv g o W).symm.conj
    (CircleCalculus.curvaturePart_congr (C := D.circleCalculus hF₀ hΦ₀) rfl rfl rfl)

omit [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] in
/-- The zero coefficient form has no curvature. -/
theorem twistedCurvature_zero [NormedSpace ℝ W] (x : M) (v : TangentSpace (𝓡 3) x) :
    twistedCurvature (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) x
      (D.field x) v = 0 := by
  have h : Manifold.extDeriv (𝓡 3)
      (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) = 0 := by
    have := Manifold.extDeriv_smul (I := 𝓡 3) (0 : ℝ)
      (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
    simpa using this
  simp [twistedCurvature, h]

/-- The pointwise action of the value of a coefficient form on the field. -/
abbrev fieldAction (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (k : ℕ) :=
  compForm (I := 𝓡 3) (fun x => Φ x ![D.field x]) k

/-- **The star is invariant for every coefficient form** once it is for the zero form. -/
theorem isStarInvariant_of_zero
    (h₀ : (D.circleCalculus (W := W) D.twistedCurvature_zero
      Manifold.isSmoothForm_zero).IsStarInvariant) :
    (D.circleCalculus hF hΦ).IsStarInvariant := by
  set C := D.circleCalculus hF hΦ
  set C₀ := D.circleCalculus (W := W) D.twistedCurvature_zero Manifold.isSmoothForm_zero
  have l0 : ∀ a, (C.lie 0 a).1 = (C₀.lie 0 a).1 + D.fieldAction Φ 1 a.1 := fun a => by
    change D.contractForm 1 (twistedExtDeriv Φ a.1) + twistedExtDeriv Φ (D.contractForm 0 a.1) =
      D.contractForm 1 (twistedExtDeriv 0 a.1) + twistedExtDeriv 0 (D.contractForm 0 a.1) + _
    refine oneForm_ext fun x u => ?_
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, contractForm_apply,
      twistedExtDeriv_apply_vec2, twistedExtDeriv_apply_vec1, compForm_apply, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero, zero_apply, sub_zero, add_zero]
    abel
  have lZ : ∀ h, (C.lieZero h).1 = (C₀.lieZero h).1 + D.fieldAction Φ 0 h.1 := fun h => by
    change D.contractForm 0 (twistedExtDeriv Φ h.1) =
      D.contractForm 0 (twistedExtDeriv 0 h.1) + _
    funext x
    refine ext_zero ?_
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, contractForm_apply,
      twistedExtDeriv_apply_vec1, compForm_apply, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero, zero_apply, add_zero]
  have l1 : ∀ b, (C.lie 1 b).1 = (C₀.lie 1 b).1 + D.fieldAction Φ 2 b.1 := fun b => by
    change D.contractForm 2 (twistedExtDeriv Φ b.1) + twistedExtDeriv Φ (D.contractForm 1 b.1) =
      D.contractForm 2 (twistedExtDeriv 0 b.1) + twistedExtDeriv 0 (D.contractForm 1 b.1) + _
    funext x
    obtain ⟨B, -, -, -⟩ := D.exists_frame finrank_euclideanSpace_fin x
    refine ext_two B fun i => ?_
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, contractForm_apply,
      twistedExtDeriv_apply_vec3, twistedExtDeriv_apply_vec2, compForm_apply, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero, zero_apply, sub_zero, add_zero]
    abel
  have l2 : ∀ b, (C.lie 2 b).1 = (C₀.lie 2 b).1 + D.fieldAction Φ 3 b.1 := fun b => by
    change D.contractForm 3 (twistedExtDeriv Φ b.1) + twistedExtDeriv Φ (D.contractForm 2 b.1) =
      D.contractForm 3 (twistedExtDeriv 0 b.1) + twistedExtDeriv 0 (D.contractForm 2 b.1) + _
    rw [eq_zero_of_finrank_lt finrank_euclideanSpace_fin (twistedExtDeriv Φ b.1),
      eq_zero_of_finrank_lt finrank_euclideanSpace_fin (twistedExtDeriv 0 b.1)]
    funext x
    obtain ⟨B, -, -, h0⟩ := D.exists_frame finrank_euclideanSpace_fin x
    refine ext_three B ?_
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, contractForm_apply,
      twistedExtDeriv_apply_vec3, compForm_apply, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero, zero_apply, sub_zero, add_zero, zero_add, ← h0]
    have e1 : b.1 x ![B 0, B 0, B 2] = 0 :=
      (b.1 x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)
    have e2 : b.1 x ![B 0, B 0, B 1] = 0 :=
      (b.1 x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)
    rw [e1, e2, (Φ x ![B 1]).map_zero, (Φ x ![B 2]).map_zero, sub_zero, add_zero]
  constructor
  · intro a
    refine Subtype.ext ?_
    change (C.lie 1 (C.star 1 2 a)).1 = Manifold.hodgeStar g o 2 (C.lie 0 a).1
    rw [l1, l0, map_add, hodgeStar_compForm]
    exact congrArg (· + _) (congrArg Subtype.val (h₀.lie_star_one a))
  · intro b
    refine Subtype.ext ?_
    change (C.lieZero (C.star 3 0 b)).1 = Manifold.hodgeStar g o 0 (C.lie 2 b).1
    rw [lZ, l2, map_add, hodgeStar_compForm]
    exact congrArg (· + _) (congrArg Subtype.val (h₀.lieZero_star b))

end FibreData

end Gauge

end
