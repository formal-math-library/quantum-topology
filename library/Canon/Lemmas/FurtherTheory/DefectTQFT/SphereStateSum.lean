import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.SuspendedSphere
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.StateSum.SphereValue

/-!
# The state sum of the three-sphere, whatever the dimensions

For every finite semisimple spherical category of non-zero dimension the state sum of the 3-sphere
is the inverse of the dimension, in either orientation of two triangulations.

* `FurtherTheory.relativeStateSum_sphere`: the boundary of the 4-simplex.
* `FurtherTheory.relativeStateSum_suspendedSphere`: the suspension of the boundary of a tetrahedron.
-/

noncomputable section

namespace FurtherTheory

universe w v₁ u₁

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open DefectTQFT DefectTQFT.SphereCobordism

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

section Orientation

variable {J : Set {Y : C // IsSimpleObject k Y}} (hC : IsFiniteSemisimpleSpherical k C)
  (hJ : ∀ Y : C, IsSimpleObject k Y →
    ∃! a : {Y : C // IsSimpleObject k Y}, a ∈ J ∧ Nonempty (Y ≅ (a : C)))
  (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)

include hC hJ hdim

/-- Renaming the vertices does not change the state sum. -/
theorem stateSumInvariant_map {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)}
    {P : Set (Fin 4 → Fin m)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P) {n : ℕ}
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    StateSum.invariant k J (K.map f) ((fun v => f ∘ v) '' P) = StateSum.invariant k J K P :=
  (StateSum.invariant_eq_of_orientedPLHomeomorphic hC J J hJ hJ hdim K P (K.map f) _ hK hP
    (hK.map_of_injOn hf.injOn) (hP.map_of_injOn hf.injOn)
    (orientedPLHomeomorphic_map hP K.vertices.to_countable hf.injOn)).symm

/-- Both orientations of the boundary of the 4-simplex have one state sum. -/
theorem stateSumInvariant_skeleton {P : Set (Fin 4 → Fin 5)}
    (hP : (skeleton (Fin 5) 3).IsOrientation P) :
    StateSum.invariant k J (skeleton (Fin 5) 3) P = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  have hK : (skeleton (Fin 5) 3).IsSingularManifold := isSingularManifold_skeleton (by simp)
  have h : StateSum.invariant k J (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
    have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
    have hd := IsAdditiveSpherical.categoryDim_eq_of_existsUnique J hJ
    rw [StateSum.invariant_eq_familyInvariant k J hJ hK isOrientation_skeleton, hd]
    refine StateSum.familyInvariant_sphere hC _ (fun j => j.1.2) (fun i j hij => ?_)
      (fun X hX => ?_) (hd.symm.trans_ne hdim)
    · exact Subtype.ext ((hJ _ i.1.2).unique ⟨i.2, ⟨Iso.refl _⟩⟩ ⟨j.2, hij⟩)
    · obtain ⟨a, ⟨haJ, ha⟩, -⟩ := hJ X hX
      exact ⟨⟨a, haJ⟩, ha⟩
  rcases eq_or_eq_of_isOrientation_skeleton hP with rfl | rfl
  · exact h
  · have hm := stateSumInvariant_map hC hJ hdim hK isOrientation_skeleton
      (Equiv.swap (0 : Fin 5) 1).injective
    rw [skeleton_map_equiv, image_simplexBoundaryOrientation_of_sign_eq_neg_one
      (Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide))] at hm
    exact hm.trans h

/-- Both orientations of its subdivision have that state sum. -/
theorem stateSumInvariant_stellarSphere {P : Set (Fin 4 → Fin 6)}
    (hP : stellarSphere.IsOrientation P) :
    StateSum.invariant k J stellarSphere P = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  have h : StateSum.invariant k J stellarSphere stellarSphereOrientation =
      (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
    have hs : ((skeleton (Fin 5) 3).map Fin.castSucc).IsSingularManifold :=
      (isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5)
    have ho := isOrientation_skeleton.map (Fin.castSucc_injective 5)
    unfold stellarSphere stellarSphereOrientation
    exact (StateSum.invariant_eq_of_orientedPLHomeomorphic hC J J hJ hJ hdim _ _ _ _ hs ho
      (hs.stellarSubdivisionB mem_faces_map_castSucc_sphere notMem_vertices_map_castSucc_sphere)
      (ho.stellarOrientation hs mem_faces_map_castSucc_sphere notMem_vertices_map_castSucc_sphere)
      (orientedPLHomeomorphic_stellarSubdivision hs ho mem_faces_map_castSucc_sphere
        notMem_vertices_map_castSucc_sphere)).symm.trans
          ((stateSumInvariant_map hC hJ hdim (isSingularManifold_skeleton (by simp))
            isOrientation_skeleton (Fin.castSucc_injective 5)).trans
              (stateSumInvariant_skeleton hC hJ hdim isOrientation_skeleton))
  rcases eq_or_eq_stellarSphere hP with rfl | rfl
  · exact h
  · have hm := stateSumInvariant_map hC hJ hdim isSingularManifold_stellarSphere
      isOrientation_stellarSphere (Equiv.swap (4 : Fin 6) 5).injective
    rw [stellarSphere_map_swap] at hm
    exact hm.trans h

end Orientation

/-- The complex of the boundary of the 4-simplex. -/
theorem complex_triangulation :
    triangulation.complex.toPreAbstractSimplicialComplex = skeleton (Fin 5) 3 := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun (s : Finset (Fin 5)) => ?_)
  change s.Nonempty ∧ s ≠ Finset.univ ↔ s.Nonempty ∧ s.card ≤ 3 + 1
  refine and_congr_right fun _ => ?_
  rw [Ne, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  have h5 : s.card ≤ 5 := (Finset.card_le_univ s).trans (Fintype.card_fin 5).le
  omega

section Family

variable {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] in
/-- The members of a family with one object of each isomorphism class of simple objects. -/
theorem existsUnique_mem_range (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (Y : C) (hY : IsSimpleObject k Y) : ∃! a : {Y : C // IsSimpleObject k Y},
      a ∈ Set.range S ∧ Nonempty (Y ≅ (a : C)) := by
  obtain ⟨i, hi, hu⟩ := hS Y hY
  refine ⟨S i, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  rw [hu j hj]

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] in
/-- Such a family has no repetition. -/
theorem injective_of_existsUnique
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C))) :
    Function.Injective S := fun i _ h =>
  (hS (S i) (S i).2).unique ⟨Iso.refl _⟩ ⟨eqToIso (congrArg Subtype.val h)⟩

/-- Its dimension is that of the category. -/
theorem categoryDim_eq_of_existsUnique
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C))) :
    IsAdditiveSpherical.categoryDim k C = PivotalCategoryB.categoryDim k fun i => (S i : C) := by
  rw [IsAdditiveSpherical.categoryDim_eq_of_existsUnique _ (existsUnique_mem_range hS),
    ← finsum_comp_equiv (Equiv.ofInjective S (injective_of_existsUnique hS))]
  rfl

variable (hC : IsFiniteSemisimpleSpherical k C)
  (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
  (hdim : PivotalCategoryB.categoryDim k (fun i => (S i : C)) ≠ 0)
  (c₁ c₀ : Colouring k S emptyTriangulation.complex.toPreAbstractSimplicialComplex
    fun _ => Finset.univ)

include hC hS hdim

/-- **The sphere with five vertices.** -/
theorem relativeStateSum_sphere :
    relativeStateSum k S Finset.univ triangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ) (triangulation.signedOrderings fun s => -sign s)
      emptyTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) Fin.elim0
      emptyTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) Fin.elim0
      c₁ c₀ = (PivotalCategoryB.categoryDim k fun i => (S i : C))⁻¹ := by
  have hK : triangulation.complex.toPreAbstractSimplicialComplex.IsSingularManifold :=
    complex_triangulation ▸ isSingularManifold_skeleton (Fintype.card_fin 5)
  have hP : triangulation.complex.toPreAbstractSimplicialComplex.IsOrientation
      (Manifold.sphereTriangulationOrientation 3).negSigns.positiveOrderings :=
    (Manifold.sphereTriangulationOrientation 3).negSigns.isOrientation_positiveOrderings hK
  refine (relativeStateSum_eq_invariant S (injective_of_existsUnique hS) (existsUnique_mem_range hS)
    hK triangulation.singleton_mem hP _ _ _ _).trans ?_
  rw [← categoryDim_eq_of_existsUnique hS] at hdim ⊢
  rw [complex_triangulation] at hP ⊢
  exact stateSumInvariant_skeleton hC (existsUnique_mem_range hS) hdim hP

/-- **The sphere with six vertices.** -/
theorem relativeStateSum_suspendedSphere :
    relativeStateSum k S Finset.univ suspendedSphere.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ)
      (suspendedSphere.signedOrderings fun s => -suspendedSphereOrientation.sign s)
      emptyTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) Fin.elim0
      emptyTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) Fin.elim0
      c₁ c₀ = (PivotalCategoryB.categoryDim k fun i => (S i : C))⁻¹ := by
  have hK : suspendedSphere.complex.toPreAbstractSimplicialComplex.IsSingularManifold :=
    complex_suspendedSphere ▸ isSingularManifold_stellarSphere
  refine (relativeStateSum_eq_invariant S (injective_of_existsUnique hS) (existsUnique_mem_range hS)
    (P := suspendedSphereOrientation.negSigns.positiveOrderings) hK suspendedSphere.singleton_mem
    (suspendedSphereOrientation.negSigns.isOrientation_positiveOrderings hK) _ _ _ _).trans ?_
  rw [← categoryDim_eq_of_existsUnique hS] at hdim ⊢
  rw [complex_suspendedSphere]
  exact stateSumInvariant_stellarSphere hC (existsUnique_mem_range hS) hdim
    isOrientation_suspendedSphere

end Family

end FurtherTheory

end
