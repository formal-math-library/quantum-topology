/-
Products of identified and united manifolds with a fixed one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union

/-!
# Products of unions

If a manifold is the union of two others, then its product with a manifold `Q` is the union of their
products with `Q`, in any gauges.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.prod`: products of identifications.
* `FurtherProofs.InstantonKnot.MetricFrame.IsUnion.prod`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsUnion.frame_union_prod`: products of unions.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₀ Q]
  [IsManifold I₀ ∞ Q] {m n : ℕ} {T : MetricFrame I M m} {T₁ : MetricFrame I₁ L m}
  {T₂ : MetricFrame I₂ R m} {T₀ : MetricFrame I₀ Q n} {U : MetricFrame (I.prod I₀) (M × Q) (m + n)}
  {U₁ : MetricFrame (I₁.prod I₀) (L × Q) (m + n)} {U₂ : MetricFrame (I₂.prod I₀) (R × Q) (m + n)}
  (hU : U.frame = (T.prod T₀).frame) (hU₁ : U₁.frame = (T₁.prod T₀).frame)
  (hU₂ : U₂.frame = (T₂.prod T₀).frame)

include hU hU₁ in
/-- The product of an identification with the identity. -/
theorem IsIdentification.prod {j : OpenPartialHomeomorph L M} (h : T₁.IsIdentification T j) :
    U₁.IsIdentification U (j.prod (.refl Q)) where
  contMDiffOn := h.contMDiffOn.prodMap contMDiffOn_id
  contMDiffOn_symm := h.contMDiffOn_symm.prodMap contMDiffOn_id
  mfderiv_frame i p hp := by
    rw [hU, hU₁]
    have h1 : mfderiv (I₁.prod I₀) (I.prod I₀) (Prod.map j id) p =
        (mfderiv I₁ I j p.1).prodMap (mfderiv I₀ I₀ id p.2) :=
      mfderiv_prodMap ((h.contMDiffAt hp.1).mdifferentiableAt (by simp)) mdifferentiableAt_id
    rw [mfderiv_id] at h1
    refine (congrArg (fun A : TangentSpace (I₁.prod I₀) p →L[ℝ] E × E₀ =>
      A ((T₁.prod T₀).frame i p)) h1).trans ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine (congrArg _ (productFrame_castAdd T₁.frame T₀.frame i p)).trans
        (Eq.trans ?_ (productFrame_castAdd T.frame T₀.frame i _).symm)
      exact Prod.ext (h.mfderiv_frame i p.1 hp.1) rfl
    · refine (congrArg _ (productFrame_natAdd T₁.frame T₀.frame i p)).trans
        (Eq.trans ?_ (productFrame_natAdd T.frame T₀.frame i _).symm)
      exact Prod.ext (map_zero (mfderiv I₁ I j p.1)) rfl

variable {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}
  (h : T₁.IsUnion I T₂ j j')
include hU₁ hU₂ h

omit [IsManifold I ∞ M] in
/-- The product of a union with a manifold. -/
theorem IsUnion.prod : U₁.IsUnion (I.prod I₀) U₂ (j.prod (.refl Q)) (j'.prod (.refl Q)) where
  contMDiffOn_left := h.contMDiffOn_left.prodMap contMDiffOn_id
  contMDiffOn_left_symm := h.contMDiffOn_left_symm.prodMap contMDiffOn_id
  contMDiffOn_right := h.contMDiffOn_right.prodMap contMDiffOn_id
  contMDiffOn_right_symm := h.contMDiffOn_right_symm.prodMap contMDiffOn_id
  union_target := by
    show j.target ×ˢ univ ∪ j'.target ×ˢ univ = univ
    rw [← union_prod, h.union_target, univ_prod_univ]
  isIdentification := by simpa using h.isIdentification.prod hU₂ hU₁

/-- The frame of a union of products. -/
theorem IsUnion.frame_union_prod :
    (h.prod hU₁ hU₂).union.frame = (h.union.prod T₀).frame := by
  funext i p
  rcases (h.prod hU₁ hU₂).union_target.ge (mem_univ p) with hp | hp
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (j.prod (.refl Q)).source, j.prod (.refl Q) x = p :=
      ⟨_, (j.prod (.refl Q)).map_target hp, (j.prod (.refl Q)).right_inv hp⟩
    exact ((h.prod hU₁ hU₂).isIdentification_left.mfderiv_frame i x hx).symm.trans
      ((h.isIdentification_left.prod rfl hU₁).mfderiv_frame i x hx)
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (j'.prod (.refl Q)).source, j'.prod (.refl Q) x = p :=
      ⟨_, (j'.prod (.refl Q)).map_target hp, (j'.prod (.refl Q)).right_inv hp⟩
    exact ((h.prod hU₁ hU₂).isIdentification_right.mfderiv_frame i x hx).symm.trans
      ((h.isIdentification_right.prod rfl hU₂).mfderiv_frame i x hx)

end FurtherProofs.InstantonKnot.MetricFrame
