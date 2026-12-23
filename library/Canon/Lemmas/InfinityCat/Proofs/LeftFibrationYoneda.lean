import Canon.Bridge.Proofs.InfinityCat.Presheaves.ArrowTotals
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictedYoneda
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionInputs
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Proofs.ClassifiedObject

/-!
# The Yoneda embedding into left fibrations

An object of an infinity-category corepresents a functor to spaces.  As a left fibration this is the
projection of the slice under the object.  So the opposite of the infinity-category is embedded
into its left fibrations.

## Main results

* `InfinityCat.exists_isFullyFaithful_leftFibrations`
-/

universe u w

open CategoryTheory MonoidalClosed Opposite Simplicial SSet Limits InfinityFoundations

noncomputable section

namespace InfinityCat

/-- A left fibration with an initial object is the slice under the image of this object. -/
theorem isClassifiedBySpaces_slice_of_leftAnodyne {B E : SSet.{w + 1}} [Quasicategory B]
    {p : E ⟶ B} {F : B ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces p F)
    {v : (Δ[0] : SSet.{w + 1}) ⟶ E} (hv : leftAnodyne v) {b : B _⦋0⦌}
    (hb : v ≫ p = SSet.yonedaEquiv.symm b) :
    IsClassifiedBySpaces (altSlice.forget (SSet.const b : (Δ[0] : SSet.{w + 1}) ⟶ B)) F := by
  obtain ⟨hp, χ, hχ⟩ := hF
  have hq := altSlice.leftFibrations_forget (SSet.const b : (Δ[0] : SSet.{w + 1}) ⟶ B)
  obtain ⟨e, he⟩ := hq.exists_isEquivalenceOver_of_leftAnodyne hp
    (HomInitial.isStronglyInitial_identity b).leftAnodyne hv (by
      rw [hb, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.yonedaEquiv_const b))
  exact ⟨hq, e ≫ χ, he.trans_of_leftFibrations hq (leftFibrations_classifiedFibration_proj _) hχ⟩

/-- The functor that a Yoneda embedding represents by an object `X`, on an infinity-category `B`
that is isomorphic to the opposite, classifies the slice under `X`. -/
theorem isClassifiedBySpaces_slice_of_isYonedaEmbedding {B C : SSet.{w + 1}} [Quasicategory B]
    [Quasicategory C] {y : C ⟶ presheaves.{w} C} (hy : IsYonedaEmbedding y) (i : B ⟶ C.op)
    [IsIso i] {x : B _⦋0⦌} {X : C _⦋0⦌} (hx : i.app _ x = opObjEquiv.symm X) :
    IsClassifiedBySpaces (altSlice.forget (SSet.const x : (Δ[0] : SSet.{w + 1}) ⟶ B))
      (homOfVertex (((pre i).app kanComplexNerve.{w}).app _ (y.app _ X))) := by
  obtain ⟨v, hv, hvX⟩ := altSliceOver.exists_leftAnodyne_op X
  have h₀ : ∀ φ : C.op ⟶ C.op, φ = 𝟙 _ → ∀ z : (presheaves.{w} C) _⦋0⦌,
      homOfVertex (((pre φ).app kanComplexNerve.{w}).app _ z) = homOfVertex z := by
    rintro _ rfl z
    exact (homOfVertex_pre _ z).trans (Category.id_comp _)
  have h : IsClassifiedBySpaces (opFunctor.map (altSliceOver.forget
      (SSet.yonedaEquiv.symm X : (Δ[0] : SSet.{w + 1}) ⟶ C))) (homOfVertex (y.app _ X)) :=
    h₀ _ (opFunctor.map_id C) (y.app _ X) ▸ hy.isClassifiedBySpaces_restriction (i := 𝟙 C) (X := X)
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := altSliceOver.forget _) ⟨by simp⟩)
  rw [homOfVertex_pre]
  refine isClassifiedBySpaces_slice_of_leftAnodyne (h.comp (a := i)
    (p' := opFunctor.map (altSliceOver.forget _) ≫ inv i)
    (IsPullback.of_horiz_isIso (fst := 𝟙 _) ⟨by simp⟩)) hv ?_
  rw [← Category.assoc, hvX, IsIso.comp_inv_eq, ← hx]
  exact (SSet.yonedaEquiv_symm_comp _ i).symm

/-- **The Yoneda embedding into left fibrations.**  The opposite of an infinity-category `S` is
embedded fully faithfully into the left fibrations over `S`, by the slices under the objects. -/
theorem exists_isFullyFaithful_leftFibrations (S : SSet.{u}) [Quasicategory S] :
    ∃ y : SSet.uliftFunctor.{u + 1}.obj S.op ⟶ leftFibrationCategory S,
      IsFullyFaithful y ∧ ∀ x : S _⦋0⦌, VertexIso (leftFibrationCategory S)
        (y.app _ (ULift.up (opObjEquiv.symm x)))
        (CoherentNerve.objVertex ⟨Over.mk (altSlice.forget (SSet.const x : Δ[0] ⟶ S)),
          altSlice.leftFibrations_forget _⟩) := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (SSet.uliftFunctor.{u + 1}.obj S) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : Quasicategory (SSet.uliftFunctor.{u + 1}.obj S.op) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  have : Quasicategory (leftFibrationCategory S) := SSet.LFib.quasicategory_nerve _
  have hS (n) : Small.{u} ((SSet.uliftFunctor.{u + 1}.obj S.op).obj n) :=
    inferInstanceAs (Small.{u} (ULift _))
  obtain ⟨y, hy⟩ := exists_isYonedaEmbedding_of_hasSmallSimplices
    (C := SSet.uliftFunctor.{u + 1}.obj S.op) fun n _ => inferInstance
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_isEquivalence_leftFibrations S
  let i : SSet.uliftFunctor.{u + 1}.obj S ⟶ (SSet.uliftFunctor.{u + 1}.obj S.op).op :=
    SSet.opFunctorCompOpFunctorIso.inv.app (SSet.uliftFunctor.{u + 1}.obj S)
  have : IsIso i :=
    inferInstanceAs (IsIso (opFunctorCompOpFunctorIso.inv.app (SSet.uliftFunctor.{u + 1}.obj S)))
  have hi : IsEquivalence i := ⟨inferInstance, SSet.JoyalHorn.quasicategory_op, inv i,
    by rw [IsIso.hom_inv_id]; exact areNaturallyEquivalent_refl _,
    by rw [IsIso.inv_hom_id]; exact areNaturallyEquivalent_refl _⟩
  refine ⟨y ≫ (pre i).app kanComplexNerve.{u} ≫ Θ, ?_, fun x => ?_⟩
  · exact isFullyFaithful_comp_of_quasicategory (isFullyFaithful_of_isYonedaEmbedding_small hy)
      (isFullyFaithful_comp_of_quasicategory (CatTransfer.isEquivalence_pre hi _).isFullyFaithful
        hΘ.isFullyFaithful)
  · obtain ⟨φ, hφ⟩ := exists_altSliceUnder_ulift_iso.{u + 1, u} x
    have h := hΘ' _ ⟨Over.mk (altSlice.forget (SSet.const x : Δ[0] ⟶ S)),
      altSlice.leftFibrations_forget _⟩ ((isClassifiedBySpaces_slice_of_isYonedaEmbedding hy i
        (x := ULift.up x) (X := ULift.up (opObjEquiv.symm x)) rfl).comp (a := 𝟙 _)
        (IsPullback.of_horiz_isIso (fst := φ.hom) ⟨by rw [Category.comp_id]; exact hφ⟩))
    rw [Category.id_comp] at h
    exact (congrArg (fun v => VertexIso (leftFibrationCategory S) (Θ.app _ v) _)
      (diagramVertex_homOfVertex_eq _)).mp h

end InfinityCat
