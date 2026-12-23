import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Tensor products that preserve colimits in each variable

A tensor product preserves small colimits in each variable when the functors tensoring with a
fixed object do.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet InfinityCat

namespace FurtherTheory.SimplicialModules

/-- **Tensor products preserve small colimits in each variable** when the functors tensoring with a
fixed object do. -/
theorem preservesColimitsInEachVariable_of_isTensorFunctor (C : SymmetricMonoidalInfinityCategory.{u})
    [Quasicategory (underlying C.proj : SSet.{u})]
    (hco : SSet.IsCocomplete.{w} (underlying C.proj : SSet.{u}))
    (hC : ∀ (i : Fin 2) (V : {j : Fin 2 // j ≠ i} → (underlying C.proj : SSet.{u}) _⦋0⦌)
      (G : (underlying C.proj : SSet.{u}) ⟶ underlying C.proj),
      IsCompatibleWithColimitsOfShape.IsTensorFunctor C.proj (NFin.rho 2) (NFin.fold 2) i V G →
        SSet.PreservesSmallColimits.{w} G)
    {T : _} (hT : C.IsTensorProduct T) : PreservesColimitsInEachVariable.{w} T := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  obtain ⟨B, hB, _, _, Binv, hB₁, hB₂⟩ := C.isSymmetricMonoidal.segal 2
  obtain ⟨S, hS⟩ := hc.exists_isAssociatedFunctor (NFin.fold.{u} 2)
  have key : ∀ (i : Fin 2) (V : {j : Fin 2 // j ≠ i} → (underlying C.proj : SSet.{u}) _⦋0⦌)
      (W : Fin 2 → ((underlying C.proj : SSet.{u}) ⟶ underlying C.proj)), W i = 𝟙 _ →
      (∀ j : {j : Fin 2 // j ≠ i}, W j = SSet.const (V j)) →
      SSet.PreservesSmallColimits.{w} (lift (W 0) (W 1) ≫ T) := by
    intro i V W hi hj
    let M := Pi.lift W ≫ Binv
    have hM : ∀ j, AreNaturallyEquivalent (M ≫ B j) (W j) := fun j => by
      simpa only [M, Category.assoc, Category.id_comp, Pi.lift_π] using
        (hB₂.comp_right (Pi.π _ j)).comp_left (Pi.lift W)
    have he : AreNaturallyEquivalent (lift (W 0) (W 1) ≫ T) (M ≫ S) := by
      simpa only [id_tensorHom_id, Category.id_comp, Category.comp_id] using
        C.areNaturallyEquivalent_of_isTensorProduct M (𝟙 _) W (M ≫ S)
          (fun j F hF => by
            rw [Category.comp_id]
            exact ((IsAssociatedFunctor.areNaturallyEquivalent hc rfl hF (hB j)).comp_left M).trans
              (hM j))
          (fun F hF => by
            rw [Category.comp_id]
            exact (IsAssociatedFunctor.areNaturallyEquivalent hc rfl hF hS).comp_left M) hT
    exact preservesSmallColimits_of_areNaturallyEquivalent
      (fun _ h => hasColimitsOfShape_of_isCocomplete hco h)
      (hC i V _ ⟨B, S, M, hB, hS, rfl, hi ▸ hM i, fun j => hj j ▸ hM j.1⟩) he.symm
  refine ⟨fun y => ?_, fun x => ?_⟩
  · refine key 0 (fun _ => y) ![𝟙 _, SSet.const y] rfl fun j => ?_
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  · refine key 1 (fun _ => x) ![SSet.const x, 𝟙 _] rfl fun j => ?_
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · rfl
    · exact (hj rfl).elim

end FurtherTheory.SimplicialModules
