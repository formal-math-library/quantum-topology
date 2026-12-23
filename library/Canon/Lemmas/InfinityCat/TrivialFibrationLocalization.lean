import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.InfinityCat.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.SegalOfLocalization

/-!
# Functors between trivial fibrations

Over a base to which both sides are trivial fibrations every functor is an equivalence.  So it is a
localisation at every class of edges over invertible ones, any two of them are equivalent, and over
pointed finite sets it is symmetric monoidal.

## Main results

* `InfinityCat.isLocalization_of_trivialFibrations`
* `InfinityCat.areNaturallyEquivalentOver_of_trivialFibrations`
* `InfinityCat.isSymMonFunctor_of_trivialFibrations`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace InfinityCat

variable {A Z S : SSet.{u}} {s : A ⟶ S} {q : Z ⟶ S}

/-- Every map to the base of a trivial fibration lifts. -/
theorem exists_comp_eq_of_trivialFibrations (hq : trivialFibrations q) (s : A ⟶ S) :
    ∃ F : A ⟶ Z, F ≫ q = s :=
  ⟨s ≫ trivialFibrationSection hq, by
    rw [Category.assoc, trivialFibrationSection_comp, Category.comp_id]⟩

/-- A functor between trivial fibrations over one base is a localisation at every class of edges
over invertible edges. -/
theorem isLocalization_of_trivialFibrations [Quasicategory S] (hs : trivialFibrations s)
    (hq : trivialFibrations q) {F : A ⟶ Z} (h : F ≫ q = s) {W : Set (A _⦋1⦌)}
    (hW : ∀ e ∈ W, S.IsInvertibleEdge (s.app _ e)) : IsLocalization F W := by
  have := quasicategory_of_trivialFibrations hs
  have := quasicategory_of_trivialFibrations hq
  have key {E : SSet.{u}} [Quasicategory E] {t : E ⟶ S} (ht : trivialFibrations t) :
      IsEquivalence t :=
    isEquivalence_of_trivialFibration t fun _ => ht _ (MorphismProperty.monomorphisms.infer_property _)
  have hs' := key hs
  have hF : IsEquivalence F := (key hq).of_comp_right (h.symm ▸ hs')
  refine isLocalization_of_isLocalizationAt_mem ?_
  have := isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_id_of_invertible
    (S := (· ∈ W)) fun e he => hs'.isInvertibleEdge_of_app (hW e he)) hF
  rwa [Category.id_comp] at this

/-- A functor between contractible quasicategories is a localisation at every class of edges. -/
theorem isLocalization_of_contractible (hA : trivialFibrations (toUnit A))
    (hZ : trivialFibrations (toUnit Z)) (F : A ⟶ Z) (W : Set (A _⦋1⦌)) : IsLocalization F W := by
  have : Quasicategory (𝟙_ SSet.{u}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  let v : (𝟙_ SSet.{u}) _⦋0⦌ := PUnit.unit
  exact isLocalization_of_trivialFibrations hA hZ (toUnit_unique _ _) fun _ _ =>
    ⟨(⟨Edge.id v, Edge.CompStruct.idComp _, Edge.CompStruct.idComp _⟩ : (Edge.id v).InvStruct).ofEq
      rfl⟩

/-- Functors with the same image in the base of a trivial fibration are naturally equivalent over
it. -/
theorem areNaturallyEquivalentOver_of_trivialFibrations (hq : trivialFibrations q) {F G : A ⟶ Z}
    (h : F ≫ q = G ≫ q) : AreNaturallyEquivalentOver q F G := by
  have : InnerFibration q := ⟨fun _ _ j hj => by
    obtain ⟨⟩ := hj
    exact hq _ (MorphismProperty.monomorphisms.infer_property _)⟩
  obtain ⟨H, h₀, h₁, hH, hi⟩ := exists_invertibleTransformation_of_comp_eq hq h
  exact areNaturallyEquivalentOver_of_transformation H h₀ h₁ hH hi

/-- A functor over pointed finite sets to a trivial fibration is symmetric monoidal. -/
theorem isSymMonFunctor_of_trivialFibrations {p : A ⟶ NFin.{u}} {q : Z ⟶ NFin.{u}}
    (hq : trivialFibrations q) {F : A ⟶ Z} (h : F ≫ q = p) : IsSymMonFunctor p q F :=
  ⟨h, fun _ _ n _ _ w _ => by
    have := hq _ (MorphismProperty.monomorphisms.infer_property (Λ[n + 2, 0].ι))
    have sq := CommSq.mk w
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- The nerve of a category in which all objects are uniquely isomorphic is contractible. -/
theorem trivialFibrations_toUnit_nerve {C : Type (u + 1)} [Category.{u} C] [Nonempty C]
    (h : ∀ a b : C, Nonempty (Unique (a ⟶ b))) : trivialFibrations (toUnit (nerve C)) := by
  let F : C ⥤ DerivedGeometry.pointCategory.{u} := (Functor.const C).obj ⟨⟩
  have : F.Full := ⟨fun {a b} _ => ⟨(h a b).some.default, Subsingleton.elim _ _⟩⟩
  have : F.Faithful := ⟨fun {a b} f g _ => (h a b).some.uniq f |>.trans ((h a b).some.uniq g).symm⟩
  have hF := trivialFibrations_nerveMap F fun _ => ⟨Classical.arbitrary C, rfl⟩
  intro A B i hi
  refine ⟨fun {f _} _ => ?_⟩
  have := hF i hi
  have sq : CommSq f i (nerveMap F) (SSet.const (nerveEquiv.symm ⟨⟩)) := ⟨NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun x => CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (Subsingleton.elim _ _))⟩
  exact ⟨⟨⟨sq.lift, sq.fac_left, toUnit_unique _ _⟩⟩⟩

end InfinityCat

end
