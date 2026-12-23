/-
Maps which turn the frames of four-manifolds by rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe

/-!
# Rotations of frames

Two frames at a point give the same metric and the same orientation if they differ by a rotation.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsRotationAt f x`: the map `f` turns the frame by a rotation.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.reframe`: embeddings of a piece with another frame.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace VectorField

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {f : X → Y} {g : Y → Z} {x : X}

namespace Piece

/-- Other frames on the source of an embedding which respects the spin structures. -/
theorem IsPart.reframe (hf : IsPart f) {F : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
    {hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ} {hFt : IsTwist F q}
    (h : IsSpin (X := X.reframe hF hFt) f) : IsPart (X := X.reframe hF hFt) f := by
  obtain ⟨T, hT⟩ := h
  exact hT.isPart hf.injective hf.contMDiff hf.map_smul

/-- **The frame of the target of an embedding** is pulled back to the source. -/
theorem IsPart.exists_reframe (hf : IsPart f) {E : Fin 4 → (y : Y) → TangentSpace (𝓡 4) y}
    (hE : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ E univ) (hEt : IsTwist E q) :
    ∃ (F : Fin 4 → (x : X) → TangentSpace (𝓡 4) x)
      (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ) (hFt : IsTwist F q),
      IsEmbedding (X := X.reframe hF hFt) (Y := Y.reframe hE hEt) f := by
  have h1 := hf.isLocalDiffeomorph
  refine ⟨fun i => mpullback (𝓡 4) (𝓡 4) f (E i), isLocalFrameOn_mpullback h1 hE,
    ⟨X.isTwist.contMDiff_smul, X.isTwist.eq_one_of_smul_eq, fun g i x => ?_, X.isTwist.norm_eq_one,
      X.isTwist.mul⟩, hf.injective, hf.contMDiff, hf.map_smul, fun i x => mfderiv_mpullback h1 _ x⟩
  have h2 : f ∘ (g • ·) = (g • ·) ∘ f := funext fun x => hf.map_smul g x
  refine (hf.bijective_mfderiv (g • x)).injective ?_
  have h3 := mfderiv_comp_apply x (hf.contMDiff.mdifferentiable (by simp) (g • x))
    ((X.isTwist.contMDiff_smul g).mdifferentiable (by simp) x) (mpullback (𝓡 4) (𝓡 4) f (E i) x)
  rw [← h3, h2, mfderiv_comp_apply x ((Y.isTwist.contMDiff_smul g).mdifferentiable (by simp) (f x))
    (hf.contMDiff.mdifferentiable (by simp) x), mfderiv_mpullback h1, hEt.mfderiv_smul,
    mfderiv_mpullback h1, hf.map_smul]

/-- The map turns the frame by a rotation at the point `x`. -/
def IsRotationAt (f : X → Y) (x : X) : Prop :=
  ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
    mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, A i j • Y.frame j (f x)

theorem IsEmbedding.isRotationAt (hf : IsEmbedding f) (x : X) : IsRotationAt f x :=
  ⟨1, one_mem _, fun i => by simp [hf.mfderiv_frame, Matrix.one_apply]⟩

namespace IsRotationAt

variable (hg' : IsPart g) (hf' : IsPart f)

include hg' hf'

theorem comp (hg : IsRotationAt g (f x)) (hf : IsRotationAt f x) : IsRotationAt (g ∘ f) x := by
  obtain ⟨A, hA, hA'⟩ := hf
  obtain ⟨B, hB, hB'⟩ := hg
  refine ⟨A * B, mul_mem hA hB, fun i => ?_⟩
  rw [mfderiv_comp_apply x ((hg'.contMDiff _).mdifferentiableAt (by simp))
    ((hf'.contMDiff _).mdifferentiableAt (by simp)), hA', map_sum]
  simp only [_root_.map_smul, hB']
  exact sum_smul_sum_smul A B _ i

theorem of_comp (h : IsRotationAt (g ∘ f) x) (hf : IsRotationAt f x) : IsRotationAt g (f x) := by
  obtain ⟨A, hA, hA'⟩ := hf
  obtain ⟨B, hB, hB'⟩ := h
  have hA1 : star A * A = 1 := (Matrix.mem_unitaryGroup_iff'.1 hA.1)
  refine ⟨star A * B, mul_mem (star (⟨A, hA⟩ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)).2 hB,
    fun i => ?_⟩
  have h1 : Y.frame i (f x) = ∑ j, star A i j • ∑ k, A j k • Y.frame k (f x) := by
    rw [sum_smul_sum_smul, hA1]
    simp [Matrix.one_apply]
  rw [h1]
  simp only [← hA', map_sum, _root_.map_smul]
  rw [← sum_smul_sum_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans ?_ (hB' j))
  exact (mfderiv_comp_apply x ((hg'.contMDiff _).mdifferentiableAt (by simp))
    ((hf'.contMDiff _).mdifferentiableAt (by simp)) _).symm

theorem of_comp_left (h : IsRotationAt (g ∘ f) x) (hg : IsRotationAt g (f x)) :
    IsRotationAt f x := by
  obtain ⟨A, hA, hA'⟩ := hg
  obtain ⟨B, hB, hB'⟩ := h
  have hA1 : star A * A = 1 := (Matrix.mem_unitaryGroup_iff'.1 hA.1)
  refine ⟨B * star A, mul_mem hB (star (⟨A, hA⟩ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)).2,
    fun i => (hg'.bijective_mfderiv (f x)).1 ?_⟩
  rw [map_sum]
  simp only [_root_.map_smul, hA']
  rw [sum_smul_sum_smul, mul_assoc, hA1, mul_one]
  refine Eq.trans ?_ (hB' i)
  exact (mfderiv_comp_apply x ((hg'.contMDiff _).mdifferentiableAt (by simp))
    ((hf'.contMDiff _).mdifferentiableAt (by simp)) _).symm

omit hg' in
/-- Embeddings into an open subset. -/
theorem codRestrict (h : IsRotationAt f x) {U : Opens Y} {hU : ∀ (g : G), ∀ y ∈ U, g • y ∈ U}
    (hUf : ∀ x, f x ∈ U) :
    IsRotationAt (Y := Y.restrict U hU) (fun x => (⟨f x, hUf x⟩ : U)) x :=
  of_comp_left (Y := Y.restrict U hU) (isEmbedding_val U hU).isPart
    (hf'.isPart_codRestrict U hU hUf) h ((isEmbedding_val U hU).isRotationAt _)

end IsRotationAt

end Piece

end FurtherProofs.PropertyP
