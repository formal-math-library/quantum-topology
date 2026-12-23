import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservesEquivalent
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold
import Canon.Lemmas.InfinityCat.Operators.DualTensorLimits
import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# Tensoring with several dualisable objects keeps limits

The product of a family of objects of a symmetric monoidal infinity-category, all of which are
constant and dualisable but one, keeps the limits that this member keeps.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.Operators.preservesColimitsOfShape_op_congr`: naturally equivalent functors.
* `InfinityCat.Operators.preservesColimitsOfShape_op_fold`: products of several objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Operators

variable {K A : SSet.{u}}

/-- Naturally equivalent functors keep the same limits. -/
theorem preservesColimitsOfShape_op_congr {Y : SSet.{u}} [Quasicategory Y] {F G : A ⟶ Y}
    (h : AreNaturallyEquivalent F G) (hF : PreservesColimitsOfShape K (SSet.opFunctor.map F)) :
    PreservesColimitsOfShape K (SSet.opFunctor.map G) := by
  have : Quasicategory (SSet.opFunctor.obj Y) := SSet.JoyalHorn.quasicategory_op
  exact (FoundationalLemmas.GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent h.op).2
    hF

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)

include hT

/-- Tensoring with a constant dualisable object from the right keeps limits. -/
theorem preservesColimitsOfShape_op_tensor {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : IsDualisable C.proj x) {P : A ⟶ (underlying C.proj : SSet.{u})}
    (hP : PreservesColimitsOfShape K (SSet.opFunctor.map P)) :
    PreservesColimitsOfShape K (SSet.opFunctor.map (lift P (SSet.const x) ≫ T)) := by
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre_proj C _
  refine preservesColimitsOfShape_op_congr (areNaturallyEquivalent_tensor_comm hT (SSet.const x) P)
    ?_
  rw [show lift (SSet.const x) P ≫ T = P ≫ lift (SSet.const x) (𝟙 _) ≫ T by
    rw [comp_lift_assoc, Category.comp_id, comp_const], Functor.map_comp]
  intro h z hh
  rw [← Category.assoc]
  exact preservesColimitsOfShape_op_of_isDualisable hT hx K _ _ (hP h z hh)

/-- The product of a family keeps the limits that its first member keeps, if the other members are
constant and dualisable. -/
theorem preservesColimitsOfShape_op_fold_zero {n : ℕ} {W : A ⟶ fibre C.proj (NFin.pt (n + 1))}
    {F : (fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    {G : Fin (n + 1) → ((fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hF : IsAssociatedFunctor C.proj (NFin.fold (n + 1)) F)
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho (n + 1) i) (G i))
    (h₀ : PreservesColimitsOfShape K (SSet.opFunctor.map (W ≫ G 0)))
    (h : ∀ i, i ≠ 0 →
      ∃ v, IsDualisable C.proj v ∧ AreNaturallyEquivalent (W ≫ G i) (SSet.const v)) :
    PreservesColimitsOfShape K (SSet.opFunctor.map (W ≫ F)) := by
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre_proj C _
  have hp := C.isSymmetricMonoidal
  induction n with
  | zero =>
    refine preservesColimitsOfShape_op_congr (AreNaturallyEquivalent.comp_left
      ((hG 0).areNaturallyEquivalent hp.isCoCartesianFibration ?_ hF) W) h₀
    exact congrArg (fun f => (nerve.edgeMk (C := FinPtd.{u}) f).edge)
      (funext fun j => if_pos (Subsingleton.elim (α := Fin 1) j 0))
  | succ n ih =>
    obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
      hp.isCoCartesianFibration (NFin.fold.{u} (n + 1))
    choose G' hG' using fun j => IsAssociatedFunctor.exists_of_isCoCartesianFibration
      hp.isCoCartesianFibration (NFin.rho.{u} (n + 1) j)
    obtain ⟨W', hW'⟩ := hp.exists_family_of_members hG' fun j => W ≫ G j.castSucc
    obtain ⟨v, hv, e⟩ := h (Fin.last _) (Fin.last_pos.ne')
    refine preservesColimitsOfShape_op_congr (((FoundationalLemmas.areNaturallyEquivalent_fold_succ
      hT hF hG hF' hG' fun j => (hW' j).symm).trans
        (((areNaturallyEquivalent_refl _).prod_lift e).comp_right T)).symm)
          (preservesColimitsOfShape_op_tensor hT hv (ih hF' hG'
            (preservesColimitsOfShape_op_congr (hW' 0).symm h₀) fun i hi => ?_))
    obtain ⟨w, hw, e'⟩ := h i.castSucc fun hi' => hi (Fin.castSucc_injective _ hi')
    exact ⟨w, hw, (hW' i).trans e'⟩

/-- **The product of a family keeps the limits that one member keeps**, if the other members are
constant and dualisable. -/
theorem preservesColimitsOfShape_op_fold {n : ℕ} {W : A ⟶ fibre C.proj (NFin.pt n)}
    {F : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    {G : Fin n → ((fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hF : IsAssociatedFunctor C.proj (NFin.fold n) F)
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho n i) (G i)) (i : Fin n)
    (hi : PreservesColimitsOfShape K (SSet.opFunctor.map (W ≫ G i)))
    (h : ∀ j, j ≠ i →
      ∃ v, IsDualisable C.proj v ∧ AreNaturallyEquivalent (W ≫ G j) (SSet.const v)) :
    PreservesColimitsOfShape K (SSet.opFunctor.map (W ≫ F)) := by
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre_proj C _
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let s : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of (n + 1) := fun j => some (Equiv.swap i 0 j)
    obtain ⟨S, hS⟩ : ∃ S : (fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶
        fibre C.proj (NFin.pt (n + 1)),
        IsAssociatedFunctor C.proj (nerve.edgeMk (C := FinPtd.{u}) s) S :=
      IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
    have e (j) : AreNaturallyEquivalent ((W ≫ S) ≫ G j) (W ≫ G (Equiv.swap i 0 j)) :=
      (hS.areNaturallyEquivalent_comp hq (by
        funext k
        simp [CategoryStruct.comp, s, FinPtd.rho, Equiv.swap_apply_eq_iff])
        (hG j) (hG _)).comp_left W
    have e' : AreNaturallyEquivalent ((W ≫ S) ≫ F) (W ≫ F) :=
      (hS.areNaturallyEquivalent_comp hq (by
        funext k
        simp [CategoryStruct.comp, s, FinPtd.fold]) hF hF).comp_left W
    refine preservesColimitsOfShape_op_congr e' (preservesColimitsOfShape_op_fold_zero hT hF hG
      (preservesColimitsOfShape_op_congr (e 0).symm ?_) fun j hj => ?_)
    · rwa [Equiv.swap_apply_right]
    · obtain ⟨v, hv, e''⟩ := h (Equiv.swap i 0 j) fun hj' =>
        hj ((Equiv.swap i 0).injective (hj'.trans (Equiv.swap_apply_right i 0).symm))
      exact ⟨v, hv, (e j).trans e''⟩

end InfinityCat.Operators
