import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The tensor product of a cocomplete category compatible with colimits

In a symmetric monoidal infinity-category with small colimits that is compatible with them, every
tensor product preserves small colimits in each variable.

See more: Lurie, *Higher algebra*, Definition 3.1.1.18.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.preservesColimitsInEachVariable_of_compatible`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- With small colimits and compatibility with them, tensor products preserve small colimits in
each variable. -/
theorem preservesColimitsInEachVariable_of_compatible
    [Quasicategory (underlying C.proj : SSet.{u})]
    (hco : SSet.IsCocomplete.{w} (underlying C.proj : SSet.{u}))
    (hK : ∀ K : SSet.{u}, (∀ m, Small.{w} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) C.proj)
    {T : _} (hT : C.IsTensorProduct T) : PreservesColimitsInEachVariable.{w} T := by
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  obtain ⟨B, hB, _, _, Binv, hB₁, hB₂⟩ := C.isSymmetricMonoidal.segal 2
  obtain ⟨S, hS⟩ := hC.exists_isAssociatedFunctor (NFin.fold.{u} 2)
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
            exact ((IsAssociatedFunctor.areNaturallyEquivalent hC rfl hF (hB j)).comp_left M).trans (hM j))
          (fun F hF => by
            rw [Category.comp_id]
            exact (IsAssociatedFunctor.areNaturallyEquivalent hC rfl hF hS).comp_left M) hT
    refine preservesSmallColimits_of_areNaturallyEquivalent
      (fun _ h => hasColimitsOfShape_of_isCocomplete hco h) ?_ he.symm
    rw [preservesSmallColimits_iff]
    intro K hKs
    refine ((isCompatibleWithColimitsOfShape_id_iff K C.proj).1 (hK K hKs)).2 2 i V _
      ⟨B, S, M, hB, hS, rfl, hi ▸ hM i, fun j => hj j ▸ hM j.1⟩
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

end InfinityCat.SymmetricMonoidalInfinityCategory
