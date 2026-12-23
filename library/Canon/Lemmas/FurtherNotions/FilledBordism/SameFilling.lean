import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.FamilyClass
import Canon.Lemmas.FurtherNotions.FilledBordism.Determined
import Canon.Lemmas.FurtherNotions.FilledBordism.PathData
import Canon.Lemmas.FurtherNotions.FilledBordism.PlaceUnique

/-!
# Filled surfaces with one filling are isomorphic

A filled surface is a closed surface with a filling and a place of the filling among the bordisms
with coloured boundary.  The place does not matter.

## Main results

* `FurtherNotions.IsFace.comp_diffeomorph`: a face, after a diffeomorphism that keeps the orientation.
* `FurtherNotions.FilledSurface.nonempty_iso_of_preserves`: **filled surfaces with one filling are
  isomorphic.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat FusionFieldTheory
open HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Face

variable {F : Set (Ambient × (Fin 4 → Ambient))} {A : Set Ambient} {f : Ambient → ℝ} {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) N} {N' : Type} [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace 3) N'] [IsManifold (𝓡∂ 3) ∞ N']
  {o' : Manifold.Orientation (𝓡∂ 3) N'} {r : ℕ} {j : N' → (Fin r → ℝ) × (Fin 4 → ℝ)}

/-- A face, after a diffeomorphism that keeps the orientation, is a face. -/
theorem IsFace.comp_diffeomorph (h : IsFace F A f o' j) (e : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N')
    (he : o.Preserves o' e) : IsFace F A f o (j ∘ e) := by
  refine ⟨h.1.comp e.contMDiff, h.2.1.comp e.injective, ?_, fun x => ?_⟩
  · rw [← h.2.2.1]
    exact e.surjective.range_comp fun y => extend (j y)
  · obtain ⟨b, ν, hb, hν, hF⟩ := h.2.2.2 (e x)
    obtain ⟨B, hB, hBo⟩ := (Manifold.Orientation.preserves_iff _ _ _).1 he x
    refine ⟨b.map B.symm, ν, ?_, hν, ?_⟩
    · rw [Basis.orientation_map, hb, ← hBo]
      exact (Orientation.map _ B).symm_apply_apply _
    · refine (congrArg (fun v : Fin 3 → Ambient => (extend (j (e x)),
        (Fin.cons ν v : Fin 4 → Ambient)) ∈ F) (funext fun i => congrArg extend ?_)).mp hF
      rw [mfderiv_comp_apply x (h.1.mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiableAt (by simp)), Basis.map_apply, ← hB, B.apply_symm_apply]

end Face

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

/-- The bordism under a closed 3-morphism is closed. -/
theorem hasUnitFaces_of_toCell_eq {C : ((filledBord E).obj (1 : ℕ)).Obj}
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1)).app (op ⦋0⦌) C = p) :
    closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) p := by
  refine (hasUnitFaceFamily_const_iff 3 _ _ p).1 ?_
  have h := hasUnitFaceFamily_of_notMem_Ioo (k := 3) (m := 1) p fun z hz i hi t =>
    PBordStrBdryGamma.not_mem_interval_of_closedCells C hp hz hi t
  have e : SSet.yonedaEquiv.symm p = SSet.const p :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const _).symm)
  exact e ▸ h

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- **The place of a filling does not matter**: two filled surfaces whose fillings are diffeomorphic
with their orientations are isomorphic. -/
theorem FilledSurface.nonempty_iso_of_preserves (N N' : FilledSurface hφ)
    (e : N.filling.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N'.filling.carrier)
    (he : N.filling.orientation.Preserves N'.filling.orientation e) : Nonempty (N ≅ N') := by
  have key : ∀ M : FilledSurface hφ, ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4
      4).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌)
      (hp : closedCells.HasUnitFaces 3 (n := 1)
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 1) p),
      IsFace (positiveFrames hφ (ClosedCells.obj hp) (1 / 2) (1 / 2)) univ (fun v => v.2 3)
        M.filling.orientation M.embedding ∧
      Nonempty ((hoCat.mk M.cell : hoCat ((filledBord E).obj (1 : ℕ))) ≅
        hoCat.mk (ClosedCells.obj hp)) := by
    intro M
    obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _).app (op ⦋0⦌) M.cell = p := ⟨_, rfl⟩
    have hp' := closedCells.toCell_ofCell 3 _ (zeroIndex 1) p (hasUnitFaces_of_toCell_eq hp)
    refine ⟨p, hasUnitFaces_of_toCell_eq hp, ?_, nonempty_iso_of_toCell_eq (hp.trans hp'.symm)⟩
    exact (congrArg (fun F => IsFace F univ (fun v => v.2 3) M.filling.orientation M.embedding)
      (Set.ext fun w => (mem_positiveFrames_iff hp).trans (mem_positiveFrames_iff hp').symm)).mp
        M.isFace
  obtain ⟨p, hp, hN, ⟨i⟩⟩ := key N
  obtain ⟨p', hp', hN', ⟨i'⟩⟩ := key N'
  obtain ⟨k⟩ := nonempty_iso_obj_of_isFace hφ hp hp' hN (hN'.comp_diffeomorph e he)
  exact ⟨⟨(i ≪≫ k ≪≫ i'.symm).hom, (i ≪≫ k ≪≫ i'.symm).inv, (i ≪≫ k ≪≫ i'.symm).hom_inv_id,
    (i ≪≫ k ≪≫ i'.symm).inv_hom_id⟩⟩

end FurtherNotions
