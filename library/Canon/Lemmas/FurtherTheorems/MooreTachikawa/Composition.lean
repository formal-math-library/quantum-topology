/-
The composition of correspondences is well defined and associative.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Correspondence
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Existence

/-!
# Composition of correspondences

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsComposite.isomorphic`: composition is well defined
  on isomorphism classes.
* `FurtherTheorems.MooreTachikawa.Correspondence.IsComposite.assoc`: it is associative.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa.Correspondence

variable {G H K L : ComplexAlgebraicGroup}

/-- Composites of isomorphic correspondences are isomorphic. -/
theorem IsComposite.isomorphic {X X' : Correspondence G H} {Y Y' : Correspondence H K}
    {Z Z' : Correspondence G K} (h : X.IsComposite Y Z) (hX : X.Isomorphic X')
    (hY : Y.Isomorphic Y') (h' : X'.IsComposite Y' Z') : Z.Isomorphic Z' := by
  rw [isomorphic_iff] at hX hY ⊢
  rw [isComposite_iff] at h h'
  have := (hX.tensor hY).isReduction_iff.2 h'
  rw [Prod.map_id, Prod.map_id, Set.image_id, Set.image_id] at this
  exact h.isomorphic this rfl rfl (fun _ ↦ rfl) fun _ ↦ rfl

instance (X : Correspondence G H) : IsReduced X.carrier := X.isSymplectic.isReduced

instance (X : Correspondence G H) : Algebra.FiniteType ℂ X.carrier := X.isSymplectic.finiteType

/-- A composite, up to isomorphism. -/
theorem IsComposite.of_isomorphic {X : Correspondence G H} {Y : Correspondence H K}
    {Z Z' : Correspondence G K} (h : X.IsComposite Y Z) (hZ : Z.Isomorphic Z') :
    X.IsComposite Y Z' := by
  rw [isComposite_iff] at h ⊢
  exact h.relabel (isomorphic_iff.1 hZ)

/-- Composition is associative. -/
theorem IsComposite.assoc {X : Correspondence G H} {Y : Correspondence H K}
    {W : Correspondence K L} {U : Correspondence G K} {V : Correspondence H L}
    {P : Correspondence G L} (hH : IsReductive ℂ H.functions) (hK : IsReductive ℂ K.functions)
    (hU : X.IsComposite Y U) (hV : Y.IsComposite W V) (hP : U.IsComposite W P) :
    X.IsComposite V P := by
  obtain ⟨Q, hQ⟩ := X.exists_isComposite V hH
  refine hQ.of_isomorphic (isomorphic_iff.2 ?_)
  rw [isComposite_iff] at hU hV hP hQ
  have h₁ := (hU.tensor W.toMoment).trans hP
    (((X.isHamiltonian_target.tensor Y.isHamiltonian_source).tensor
      MomentAlgebra.isHamiltonian_one).hasAverage hH (by rw [middlePoints, ← Set.range_comp]; rfl))
    (((MomentAlgebra.isHamiltonian_one.tensor Y.isHamiltonian_target).tensor
      W.isHamiltonian_source).hasAverage hK (by rw [middlePoints, ← Set.range_comp]; rfl)) ?_ ?_ ?_
  have h₂ := (hV.tensor_left X.toMoment).trans hQ
    ((MomentAlgebra.isHamiltonian_one.tensor
      (Y.isHamiltonian_target.tensor W.isHamiltonian_source)).hasAverage hK
        (by rw [middlePoints, ← Set.range_comp]; rfl))
    ((X.isHamiltonian_target.tensor
      (Y.isHamiltonian_source.tensor MomentAlgebra.isHamiltonian_one)).hasAverage hH
        (by rw [middlePoints, ← Set.range_comp]; rfl)) ?_ ?_ ?_
  · have h₃ := (MomentAlgebra.tensor_assoc X.toMoment Y.toMoment W.toMoment).isReduction_iff.2 h₂
    refine h₃.isomorphic h₁ (congrArg _ ?_) (congrArg _ ?_) (fun _ ↦ rfl) fun _ ↦ rfl
    · simp only [middlePoints, Set.image_union, ← Set.range_comp]
      exact Set.union_comm _ _
    · simp only [middleLie, Set.image_union, ← Set.range_comp]
      exact Set.union_comm _ _
  all_goals first
    | rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩ _ ⟨_, ⟨η, rfl⟩, rfl⟩
      exact ⟨_, ⟨PointDerivation.adjoint h.ofConv η, rfl⟩, by simp⟩
    | rintro _ ⟨k, rfl⟩ s
      simp [Commute, SemiconjBy]

end FurtherTheorems.MooreTachikawa.Correspondence
