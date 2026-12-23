import Canon.InfinityCat.SiftedComplete
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.JointPreservation

/-!
# Sifted-complete means that the tensor product preserves sifted colimits

For a symmetric monoidal infinity-category, compatibility of all `n`-fold tensor products with
colimits of the small sifted shapes, in each variable separately, is the preservation of these
colimits by the tensor product `C × C ⟶ C` jointly.  The `n`-fold tensor products are reduced to
the binary one by splitting off the last variable.

## Main results

* `FoundationalLemmas.isSiftedComplete_iff_forall_isTensorProduct`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas

open InfinityCat

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})} {K : SSet.{u}}

/-- Compatibility with colimits of a shape makes the tensor product with a fixed object, in
either of the two variables, preserve them. -/
theorem preservesColimitsOfShape_slice_of_isCompatible (hT : C.IsTensorProduct T)
    (hC : IsCompatibleWithColimitsOfShape K (𝟙 _) C.proj)
    (v : (underlying C.proj : SSet.{u}) _⦋0⦌) (i : Fin 2) :
    PreservesColimitsOfShape K
      (lift (if i = 0 then 𝟙 (underlying C.proj : SSet.{u}) else SSet.const v)
        (if i = 1 then 𝟙 _ else SSet.const v) ≫ T) := by
  have := quasicategory_underlying C
  have hp := C.isSymmetricMonoidal
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    hp.isCoCartesianFibration (NFin.fold.{u} 2)
  choose G hG using fun j => IsAssociatedFunctor.exists_of_isCoCartesianFibration
    hp.isCoCartesianFibration (NFin.rho.{u} 2 j)
  obtain ⟨W, hW⟩ := hp.exists_family_of_members hG fun j =>
    if i = j then 𝟙 (underlying C.proj : SSet.{u}) else SSet.const v
  intro h x hh
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_tensor_fold hT hF (hG 0) (hG 1) (hW 0) (hW 1)) hh.1).2 ?_
  refine ((isCompatibleWithColimitsOfShape_id_iff K C.proj).1 hC).2 2 i (fun _ => v) _
    ⟨G, F, W, hG, hF, rfl, ?_, fun j => ?_⟩ h x hh
  · simpa using hW i
  · simpa [if_neg (Ne.symm j.2)] using hW j

/-- A symmetric monoidal infinity-category is sifted-complete exactly when it has the colimits
of small sifted shape and its tensor product, as a map out of the product of two copies, keeps
them: preservation separately in each variable of all tensor products amounts to this. -/
theorem isSiftedComplete_iff_forall_isTensorProduct
    (C : SymmetricMonoidalInfinityCategory.{u + 1}) :
    IsSiftedComplete C.proj ↔ ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      HasColimitsOfShape K (underlying C.proj : SSet.{u + 1}) ∧
        ∀ T, C.IsTensorProduct T → PreservesColimitsOfShape K T := by
  have := quasicategory_underlying C
  constructor
  · intro hC K hK hs
    have hc := hC.compatible K hK hs
    have hcol := ((isCompatibleWithColimitsOfShape_id_iff K C.proj).1 hc).1
    refine ⟨hcol, fun T hT =>
      (preservesColimitsOfShape_tensor_iff_of_isSifted hs hcol hcol hcol T).2
        ⟨fun y => ?_, fun x => ?_⟩⟩
    · simpa using preservesColimitsOfShape_slice_of_isCompatible hT hc y 0
    · simpa using preservesColimitsOfShape_slice_of_isCompatible hT hc x 1
  · intro h
    refine ⟨C.isSymmetricMonoidal, fun K hK hs => ?_⟩
    obtain ⟨hcol, hpres⟩ := h K hK hs
    refine (isCompatibleWithColimitsOfShape_id_iff K C.proj).2 ⟨hcol, fun n i V G hG => ?_⟩
    obtain ⟨T, hT⟩ := exists_isTensorProduct C
    obtain ⟨hl, hr⟩ :=
      (preservesColimitsOfShape_tensor_iff_of_isSifted hs hcol hcol hcol T).1 (hpres T hT)
    obtain ⟨A, F, L, hA, hF, rfl, hLi, hLj⟩ := hG
    exact preservesColimitsOfShape_fold hT hl hr hF hA i (P := 𝟙 _)
      (fun h x hh => by simpa using hh) hLi
      fun j hj => ⟨V ⟨j, hj⟩, hLj ⟨j, hj⟩⟩

end FoundationalLemmas
