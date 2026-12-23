import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourSums
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# A product with a member acyclic over a set of points is acyclic there

In a category of operators with an additive tensor product the target of a universal arrow is zero
when it merges a member that is zero.  So a product of sheaves is acyclic at the dg points over a
set of points closed under maps as soon as one of its factors is.

## Main results

* `InfinityCat.Operators.isZero_of_member`
* `LanglandsTheory.homologyVanishes_of_member`
-/

universe w u u' v'

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace InfinityCat.Operators

variable {E : Type u'} [Category.{v'} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
  [Preadditive (Colours hP)] [MonoidalPreadditive (Colours hP)]

/-- **A product with a zero member is zero.** -/
theorem isZero_of_member {x : E} {z T : Colour P} {π : x ⟶ z.1} (hπ : IsUniversalArrow P π)
    {m : x ⟶ T.1} (hm : IsUniversalArrow P m)
    (hle : ∀ i, selection π i ≠ none → selection m i ≠ none)
    (hz : IsZero ((fun A : Colours hP => A) z)) : IsZero ((fun A : Colours hP => A) T) := by
  classical
  let χ : P.obj x ⟶ FinPtd.of.{w} 1 := fun i => if selection π i = none then selection m i else none
  let q := liftOp hP x χ
  have H : Disjoint (selection π) (selection q) := fun i => by
    rw [selection_liftOp]
    by_cases h : selection π i = none
    · exact Or.inl h
    · exact Or.inr (if_neg h)
  have hsel : selection (combine hP π q H) = selection m := by
    rw [selection_combine, selection_liftOp]
    funext i
    change (selection π i).or (χ i) = selection m i
    rcases h : selection π i with _ | a
    · simp [χ, h]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hle i (by simp [h]))
      simp [hb, Subsingleton.elim (α := Fin 1) a b]
  let ι := descIso (isUniversalArrow_combine hP H hπ (isUniversalArrow_liftOp hP x χ)) hm hsel
  have hzero : IsZero ((fun A : Colours hP => A) (tensorColour hP z (liftColour hP x χ))) :=
    (tensorRight ((fun A : Colours hP => A) (liftColour hP x χ))).map_isZero hz
  exact hzero.of_iso (⟨ι.inv, ι.hom, ι.inv_hom_id, ι.hom_inv_id⟩ :
    ((fun A : Colours hP => A) T) ≅
      (fun A : Colours hP => A) (tensorColour hP z (liftColour hP x χ)))

/-- Equivalences keep zero objects. -/
theorem isZero_obj_of_isEquivalence {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.IsEquivalence] {X : C} (h : IsZero X) : IsZero (F.obj X) := by
  refine ⟨fun Y => ⟨⟨⟨F.map (h.to_ (F.objPreimage Y)) ≫ (F.objObjPreimageIso Y).hom⟩, fun g => ?_⟩⟩,
    fun Y => ⟨⟨⟨(F.objObjPreimageIso Y).inv ≫ F.map (h.from_ (F.objPreimage Y))⟩, fun g => ?_⟩⟩⟩
  · obtain ⟨f, hf⟩ := F.map_surjective (g ≫ (F.objObjPreimageIso Y).inv)
    rw [h.eq_to f, Iso.eq_comp_inv] at hf
    exact hf.symm
  · obtain ⟨f, hf⟩ := F.map_surjective ((F.objObjPreimageIso Y).hom ≫ g)
    rw [h.eq_from f] at hf
    exact ((Iso.inv_comp_eq _).2 hf).symm

end InfinityCat.Operators

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- A sheaf acyclic at all dg points is zero, and conversely. -/
theorem isZero_iff_forall_homologyVanishes {Z : Prestack k} (M : qcohHo.obj (op Z)) :
    IsZero M ↔ ∀ y n a, ((valueTuple Z M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  have := quasicategory_dgAlgebra k
  exact Prestack.isZero_hoObj_iff_forall_homologyVanishes (Prestack.isStableCategory_qcoh _)
    (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange _).2.2 M.as.as

/-- **A product is zero along a map when a member is.** -/
theorem isZero_sheafPullback_of_member {Z W : Prestack k} (c : Z ⟶ W)
    {x : Truncated.HomotopyCategory ((truncation 2).obj (QCohTensor W : SSet.{u + 1}))}
    {A M : qcohHo.obj (op W)} {π : x ⟶ ((toSheafColours W).obj A).1}
    (hπ : IsUniversalArrow (homotopyIndex (sheafTensor W).proj) π)
    {m : x ⟶ ((toSheafColours W).obj M).1}
    (hm : IsUniversalArrow (homotopyIndex (sheafTensor W).proj) m)
    (hle : ∀ i, selection π i ≠ none → selection m i ≠ none)
    (hA : IsZero ((sheafPullback c).obj A)) : IsZero ((sheafPullback c).obj M) := by
  have := quasicategory_dgAlgebra k
  have hc := isCoCartesianFamily_moduleFamilyProj k
  let _ : Preadditive (sheafColours Z) := Hecke.preadditiveSheafColours hc Z
  have : MonoidalPreadditive (sheafColours Z) := Hecke.monoidalPreadditive_sheafColours hc Z
  have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
  let R := ofSymMon (isSymmetricMonoidalFunctor_pullback c)
  have hle' : ∀ {a b : FinPtd.{u + 1}} (h : a = b) (φ ψ : b ⟶ FinPtd.of 1),
      (∀ i, φ i ≠ none → ψ i ≠ none) →
        ∀ i, (eqToHom h ≫ φ) i ≠ none → (eqToHom h ≫ ψ) i ≠ none := by
    rintro a _ rfl φ ψ h i
    simpa using h i
  have key : ∀ {F : qcohHo.obj (op W) ⥤ qcohHo.obj (op Z)}
      (_ : toSheafColours W ⋙ colourPullback c ≅ F ⋙ toSheafColours Z), IsZero (F.obj A) →
      IsZero (F.obj M) := by
    intro F e hA
    have hA' : IsZero ((colourPullback c).obj ((toSheafColours W).obj A)) :=
      (isZero_obj_of_isEquivalence (toSheafColours Z) hA).of_iso (e.app A)
    have hM : IsZero ((colourPullback c).obj ((toSheafColours W).obj M)) :=
      isZero_of_member (isOperatorCategory_homotopyIndex (sheafTensor Z))
        (x := R.functor.obj x)
        (z := R.colour ((toSheafColours W).obj A))
        (T := R.colour ((toSheafColours W).obj M))
        (π := R.op π)
        (m := R.op m)
        (R.preservesUniversal π hπ)
        (R.preservesUniversal m hm)
        (selection_op R (x := (toSheafColours W).obj A) π ▸
          selection_op R (x := (toSheafColours W).obj M) m ▸ hle' (R.obj_eq x) _ _ hle) hA'
    exact IsZero.of_full_of_faithful_of_isZero (toSheafColours Z) _ (hM.of_iso (e.app M).symm)
  exact key (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback c)) hA

/-- **A product is acyclic over a set when a member is.** -/
theorem homologyVanishes_of_member {W : ClassicalPrestack k} {O : Set W.obj}
    (hO : ∀ {a b}, (a ⟶ b) → a ∈ O → b ∈ O)
    {x : Truncated.HomotopyCategory ((truncation 2).obj (QCohTensor W.deRham : SSet.{u + 1}))}
    {A M : qcohHo.obj (op W.deRham)} {π : x ⟶ ((toSheafColours W.deRham).obj A).1}
    (hπ : IsUniversalArrow (homotopyIndex (sheafTensor W.deRham).proj) π)
    {m : x ⟶ ((toSheafColours W.deRham).obj M).1}
    (hm : IsUniversalArrow (homotopyIndex (sheafTensor W.deRham).proj) m)
    (hle : ∀ i, selection π i ≠ none → selection m i ≠ none)
    (hA : ∀ y, ClassicalPrestack.classicalPointAt y ∈ O → ∀ (n : ℤ) a,
      ((valueTuple W.deRham A.as.as y).obj a).toDGModule.HomologyVanishes n)
    {y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌} (hy : ClassicalPrestack.classicalPointAt y ∈ O)
    (n : ℤ) : ∀ a, ((valueTuple W.deRham M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  let T := Kashiwara.deRhamSet W O
  have hT : ∀ a b, SSet.Edge a b → a ∈ T → b ∈ T := fun a b g ha =>
    hO (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints W))) ha
  let c := subprestackMap _ hT
  let y' : (InfinityCat.fullSubcomplex (dgPoints W.deRham : SSet.{u + 1})
      (dgPointsIn T) : SSet.{u + 1}) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
  let z := (subprestack.dgPointsIso hT).inv.app _ y'
  have hz : (dgPointsMap c).app _ z = y := by
    rw [← subprestack.dgPointsIso_hom_ι hT]
    exact congrArg Subtype.val (Iso.inv_hom_id_app_apply (subprestack.dgPointsIso hT) _ y')
  have hzero : IsZero ((sheafPullback c).obj A) :=
    (isZero_iff_forall_homologyVanishes _).2 fun w j a => by
      have hw : ClassicalPrestack.classicalPointAt ((dgPointsMap c).app _ w) ∈ O := by
        show (dgPointsMap c).app _ w ∈ dgPointsIn T
        rw [← subprestack.dgPointsIso_hom_ι hT]
        exact (vertex_mem_fullSubcomplex_iff _).1 ((subprestack.dgPointsIso hT).hom.app _ w).2
      have h := hA _ hw j
      rw [← valueTuple_pullback c A.as.as w] at h
      exact h a
  have h := fun i => (isZero_iff_forall_homologyVanishes _).1
    (isZero_sheafPullback_of_member c hπ hm hle hzero) z n i
  rw [← hz]
  rw [← valueTuple_pullback c M.as.as z]
  exact h

end LanglandsTheory

end
