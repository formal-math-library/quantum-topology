/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Fibre
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Corners
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Flatten
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Invariant
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Slices

/-!
# Corners of the sections of an exterior product of twistings

A finite-dimensional invariant subspace of the fibre of the second factor gives a corner of the
sections of the product.  Its sections are matrices over the sections of the first factor.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.isMatrixEquivariant_sliceHom`: these matrices are
  equivariant up to the representation on the subspace.
-/

open InnerProductSpace

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

/-- The values of the sections of the target at a frame of the second factor. -/
def reading (q : P₂) : τ.Sections →ₙₐ[ℂ] (P₁ → H →L[ℂ] H) where
  toFun c p := c (μ.frame p q)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {π : G →* unitary (H₂ →L[ℂ] H₂)}

/-- The corner of the sections that live on an invariant subspace of the second factor. -/
abbrev corner (q : P₂) (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) :
    NonUnitalSubalgebra ℂ τ.Sections :=
  fixedCorner (μ.reading q) fun _ => μ.right V.1.starProjection

/-- The criterion for lying in a corner. -/
theorem mem_corner {q : P₂} {V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)}
    {c : τ.Sections} : c ∈ μ.corner q V ↔ ∀ p,
      μ.right V.1.starProjection * c (μ.frame p q) = c (μ.frame p q) ∧
        c (μ.frame p q) * μ.right V.1.starProjection = c (μ.frame p q) :=
  ⟨fun h p => ⟨congrFun h.1 p, congrFun h.2 p⟩,
    fun h => ⟨funext fun p => (h p).1, funext fun p => (h p).2⟩⟩

/-- The slice of a product. -/
theorem slice_mul {W : G →* (H₂ →L[ℂ] H₂)} (V : FiniteInvariant W) (a b : H₂) {T T' : H →L[ℂ] H}
    (hT : T * μ.right V.1.starProjection = T) :
    μ.slice a b (T * T') = ∑ k, μ.slice a (V.vec k) T * μ.slice (V.vec k) b T' := by
  have hP : μ.right V.1.starProjection = ∑ k, (μ.insertion (V.vec k)).comp
      (ContinuousLinearMap.adjoint (μ.insertion (V.vec k))) := by
    rw [show V.1.starProjection = ∑ k, rankOne ℂ (V.vec k) (V.vec k) from
      ContinuousLinearMap.ext fun x => by simp [V.starProjection_apply], map_sum]
    exact Finset.sum_congr rfl fun k _ => μ.right_rankOne _ _
  conv_lhs => rw [← hT, hP]
  ext w
  simp [slice, mul_apply_eq_comp]

/-- The matrix of the slices of a section that lives on an invariant subspace. -/
def sliceHom (hf : IsHomeomorph f.1) (q : P₂)
    (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) :
    μ.corner q V →ₙₐ[ℂ] Matrix (Fin V.dim) (Fin V.dim) (Unitization ℂ τ₁.Sections) where
  toFun c := Matrix.of fun a b =>
    (μ.sliceSection hf q (V.vec a) (V.vec b) c : Unitization ℂ τ₁.Sections)
  map_smul' z c := Matrix.ext fun a b => (congrArg Unitization.inr (Sections.ext fun p => by
    simp [slice])).trans (Unitization.inr_smul ℂ z _)
  map_zero' := Matrix.ext fun a b => (congrArg Unitization.inr (Sections.ext fun p => by
    simp [slice])).trans (Unitization.inr_zero ℂ)
  map_add' c c' := Matrix.ext fun a b => (congrArg Unitization.inr (Sections.ext fun p => by
    simp [slice])).trans (Unitization.inr_add ℂ _ _)
  map_mul' c c' := Matrix.ext fun a b => by
    have h : μ.sliceSection hf q (V.vec a) (V.vec b) (c * c' : τ.Sections) =
        ∑ k, μ.sliceSection hf q (V.vec a) (V.vec k) c *
          μ.sliceSection hf q (V.vec k) (V.vec b) c' := Sections.ext fun p => by
      rw [← τ₁.frameEval_apply p (∑ k, _), map_sum]
      exact μ.slice_mul V _ _ (congrFun c.2.2 p)
    rw [Matrix.mul_apply]
    refine (congrArg Unitization.inr h).trans
      ((map_sum (Unitization.inrNonUnitalAlgHom ℂ τ₁.Sections) _ _).trans ?_)
    exact Finset.sum_congr rfl fun k _ => Unitization.inr_mul ℂ _ _

section Action

variable {q : P₂} (hq : ∀ g, g • q = τ₂.act q (π g))

include hq in
/-- The value of a translate at a product of frames is a conjugate. -/
theorem sectionsTranslate_frame (g : G) (c : τ.Sections) (p : P₁) :
    τ.sectionsTranslate g c (μ.frame p q) =
      μ.right (π g : H₂ →L[ℂ] H₂) * c (μ.frame (g⁻¹ • p) q) *
        μ.right (star (π g : H₂ →L[ℂ] H₂)) := by
  obtain ⟨w, hw, h⟩ := μ.frame_act_right (g⁻¹ • p) q (π g⁻¹)
  rw [sectionsTranslate_apply, ← μ.frame_smul, hq, h, c.isSection.2.2.1, hw, map_inv,
    ← Unitary.star_eq_inv, Unitary.coe_star, ← μ.right_star, star_star]

variable [IsTopologicalGroup G] [CompactSpace G]
  (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π))

include hq in
/-- The corner is invariant. -/
theorem sectionsAction_mem_corner (g : G) (c : τ.Sections) (hc : c ∈ μ.corner q V) :
    τ.sectionsAction.toFun g c ∈ μ.corner q V := by
  have hV : ∀ g, V.1.starProjection * (π g : H₂ →L[ℂ] H₂) =
      (π g : H₂ →L[ℂ] H₂) * V.1.starProjection :=
    V.starProjection_mul fun g v => Unitary.norm_map (π g) v
  have hV' : V.1.starProjection * star (π g : H₂ →L[ℂ] H₂) =
      star (π g : H₂ →L[ℂ] H₂) * V.1.starProjection := by
    rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv, hV]
  refine μ.mem_corner.2 fun p => ?_
  obtain ⟨h₁, h₂⟩ := μ.mem_corner.1 hc (g⁻¹ • p)
  show μ.right V.1.starProjection * τ.sectionsTranslate g c (μ.frame p q) =
      τ.sectionsTranslate g c (μ.frame p q) ∧
    τ.sectionsTranslate g c (μ.frame p q) * μ.right V.1.starProjection =
      τ.sectionsTranslate g c (μ.frame p q)
  rw [μ.sectionsTranslate_frame hq]
  constructor
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, hV, map_mul, mul_assoc (μ.right _) (μ.right _), h₁]
  · rw [mul_assoc _ (μ.right _) (μ.right _), ← map_mul, ← hV', map_mul, ← mul_assoc,
      mul_assoc (μ.right _) _ (μ.right _), h₂]

/-- The action on the corner. -/
def cornerAction : AlgAction G (μ.corner q V) :=
  τ.sectionsAction.fixedCornerAction fun g c hc => μ.sectionsAction_mem_corner hq V g c hc

/-- The matrices of slices are equivariant up to the representation on the subspace. -/
theorem isMatrixEquivariant_sliceHom (hf : IsHomeomorph f.1) :
    IsMatrixEquivariant (μ.cornerAction hq V).unitAction τ₁.sectionsAction.unitAction V.matrixRep
      (Unitization.lift (μ.sliceHom hf q V)) := by
  refine isMatrixEquivariant_lift_inr (fun a b c => μ.sliceSection hf q (V.vec a) (V.vec b) c)
    (fun _ _ _ => rfl) fun g c a b => Sections.ext fun p => ?_
  change _ = (∑ k, V.matrixRep g k b •
    μ.sliceSection hf q (V.vec a) (V.vec k) (τ.sectionsTranslate g c)) p
  rw [← τ₁.frameEval_apply p (∑ k, _), ← τ₁.frameEval_apply p (∑ k, _), map_sum, map_sum]
  simp only [map_smul, frameEval_apply, sliceSection_apply, μ.sectionsTranslate_frame hq]
  rw [← μ.slice_sum_right, V.sum_matrixRep_smul, μ.slice_right, ← V.sum_conj_matrixRep_smul,
    μ.slice_sum_left, star_apply_apply]
  simp only [Complex.conj_conj]
  rfl

end Action

end KTheory.CompactOperatorBundle.Pairing
