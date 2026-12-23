import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# Orthogonality in a larger universe

Lifting simplicial sets to a larger universe is fully faithful and keeps products, subcomplexes and
cones.  So orthogonality of a map of diagrams to a fibration, orthogonality of the base of the cone
of a cocone, and lifting of homotopies from the end `1` hold already if they hold in a larger
universe.

## Main results

* `InfinityCat.IsOrth.of_ulift`, `InfinityCat.LiftsHomotopiesFromOne.of_ulift`.
* `InfinityCat.isOrth_coneBase_of_ulift`: the base of a cone.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R C A W U : SSet.{u}} {π : R ⟶ C}

/-- The lift of a simplicial subset to a larger universe. -/
def uliftSubcomplex {N : SSet.{u}} (M : N.Subcomplex) : (uliftFunctor.{v}.obj N).Subcomplex where
  obj m := ULift.down ⁻¹' M.obj m
  map f _ hx := M.map f hx

/-- The lift of a simplicial subset is the lift of its simplicial set. -/
def uliftSubcomplexIso {N : SSet.{u}} (M : N.Subcomplex) :
    uliftFunctor.{v}.obj (M : SSet.{u}) ≅ (uliftSubcomplex.{v} M : SSet.{max u v}) :=
  Ulift.subcomplexIso (Iso.refl _) M (uliftSubcomplex M) fun _ _ => Iff.rfl

/-- A map that is orthogonal in a larger universe is orthogonal. -/
theorem IsOrth.of_ulift {p : W ⟶ C} {i : A ⟶ W}
    (h : IsOrth (uliftFunctor.{v}.map π) (uliftFunctor.{v}.map p) (uliftFunctor.{v}.map i)) :
    IsOrth π p i := by
  intro N M g₁ g₂ h₁ h₂ hc
  let e := uliftSubcomplexIso.{v} M
  obtain ⟨g', hg₁, hg₂, hg⟩ := h (uliftSubcomplex.{v} M)
    ((Ulift.tensorIso N A).inv ≫ uliftFunctor.{v}.map g₁)
    (e.inv ▷ _ ≫ (Ulift.tensorIso (M : SSet.{u}) W).inv ≫ uliftFunctor.{v}.map g₂)
    (by rw [Category.assoc, ← Functor.map_comp, h₁]; rfl)
    (by rw [Category.assoc, Category.assoc, ← Functor.map_comp, h₂]; rfl)
    (by
      have := e.inv ▷ _ ≫= (Ulift.tensorIso (M : SSet.{u}) A).inv ≫=
        congrArg SSet.uliftFunctor.{v}.map hc
      exact this)
  obtain ⟨g, hgg⟩ := Ulift.fullyFaithful.{v}.map_surjective ((Ulift.tensorIso N W).hom ≫ g')
  refine ⟨g, Ulift.fullyFaithful.{v}.map_injective ?_, Ulift.fullyFaithful.{v}.map_injective ?_,
    Ulift.fullyFaithful.{v}.map_injective ?_⟩
  · rw [Functor.map_comp, hgg]
    exact ((Ulift.tensorIso N A).hom ≫= hg₁).trans (Iso.hom_inv_id_assoc _ _)
  · rw [Functor.map_comp, hgg]
    exact ((Ulift.tensorIso (M : SSet.{u}) W).hom ≫= e.hom ▷ _ ≫= hg₂).trans rfl
  · rw [Functor.map_comp, hgg, Category.assoc, hg]
    rfl

/-- A map that lifts homotopies from the end `1` in a larger universe does so. -/
theorem LiftsHomotopiesFromOne.of_ulift (h : LiftsHomotopiesFromOne (uliftFunctor.{v}.map π)) :
    LiftsHomotopiesFromOne π := by
  intro B A H g f hg hf hgf
  let e := uliftSubcomplexIso.{v} A
  obtain ⟨L', hLg, hLf, hL⟩ := h (uliftSubcomplex.{v} A) (uliftCylinder.{v} H)
    (e.inv ▷ _ ≫ uliftCylinder.{v} g) (uliftFunctor.{v}.map f)
    (by rw [Category.assoc, ← uliftCylinder_comp, hg]; rfl)
    (by rw [← Functor.map_comp, hf, ι₁_uliftCylinder])
    (by rw [ι₁_comp_assoc, ι₁_uliftCylinder, hgf]; rfl)
  obtain ⟨L, rfl⟩ := exists_uliftCylinder_eq L'
  refine ⟨L, ?_, Ulift.fullyFaithful.{v}.map_injective ?_, ?_⟩
  · refine Ulift.fullyFaithful.{v}.map_injective
      ((cancel_epi (uliftCylinderIso (A : SSet.{u})).inv).1 ?_)
    exact (e.hom ▷ _ ≫= hLg).trans rfl
  · rw [← hLf, ι₁_uliftCylinder]
  · refine Ulift.fullyFaithful.{v}.map_injective ((cancel_epi (uliftCylinderIso B).inv).1 ?_)
    rw [← uliftCylinder, ← uliftCylinder, uliftCylinder_comp, hL]

/-- The base of the cone of a cocone is orthogonal if it is so in a larger universe. -/
theorem isOrth_coneBase_of_ulift (h : U ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x)
    (hx' : ι₁ ≫ uliftCylinder.{v} h = SSet.const (ULift.up x))
    (H : IsOrth (uliftFunctor.{v}.map π) (coneDesc (uliftCylinder.{v} h) (ULift.up x) hx')
      (coneBase (uliftFunctor.{v}.obj U))) :
    IsOrth π (coneDesc h x hx) (coneBase U) := by
  have : Limits.PreservesColimitsOfShape WalkingSpan SSet.uliftFunctor.{v, u} :=
    inferInstanceAs (Limits.PreservesColimitsOfShape WalkingSpan
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))
  have sq := (IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from U)).map SSet.uliftFunctor.{v}
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r : cone (uliftFunctor.{v}.obj U) ⟶ uliftFunctor.{v}.obj (cone U),
      pushout.inl _ _ ≫ r = (uliftCylinderIso U).inv ≫ uliftFunctor.{v}.map (pushout.inl _ _) ∧
        pushout.inr _ _ ≫ r = (Ulift.simplexIso ⦋0⦌).inv ≫ uliftFunctor.{v}.map (pushout.inr _ _) :=
    ⟨pushout.desc _ _ ((congrArg SSet.uliftFunctor.{v}.map pushout.condition).trans rfl),
      pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩
  obtain ⟨s, hs₁, hs₂⟩ : ∃ s : uliftFunctor.{v}.obj (cone U) ⟶ cone (uliftFunctor.{v}.obj U),
      SSet.uliftFunctor.{v}.map (pushout.inl _ _) ≫ s = (uliftCylinderIso U).hom ≫ pushout.inl _ _ ∧
        SSet.uliftFunctor.{v}.map (pushout.inr _ _) ≫ s =
          (Ulift.simplexIso ⦋0⦌).hom ≫ pushout.inr _ _ :=
    ⟨sq.desc _ _ ((pushout.condition (f := (ι₁ : uliftFunctor.{v}.obj U ⟶ _))
      (g := stdSimplex.isTerminalObj₀.from _)).trans rfl), sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
  have hsr : s ≫ r = 𝟙 _ := sq.hom_ext
    ((congrArg (· ≫ r) hs₁).trans (((uliftCylinderIso U).hom ≫= hr₁).trans
      (Iso.hom_inv_id_assoc _ _)))
    ((congrArg (· ≫ r) hs₂).trans (((Ulift.simplexIso ⦋0⦌).hom ≫= hr₂).trans
      (Iso.hom_inv_id_assoc _ _)))
  refine IsOrth.of_ulift.{v} (IsOrth.of_retract (Category.id_comp (𝟙 _)) hsr
    (i' := coneBase (uliftFunctor.{v}.obj U)) ?_ ?_ ?_)
  · rw [coneBase, coneBase, Functor.map_comp, Category.assoc, hs₁, Category.id_comp]
    rfl
  · rw [coneBase, coneBase, Functor.map_comp, Category.assoc, hr₁, Category.id_comp]
    rfl
  · have e : r ≫ uliftFunctor.{v}.map (coneDesc h x hx) =
        coneDesc (uliftCylinder.{v} h) (ULift.up x) hx' := by
      refine pushout.hom_ext ?_ ?_
      · rw [reassoc_of% hr₁, ← Functor.map_comp, coneDesc, pushout.inl_desc]
        exact (pushout.inl_desc _ _ _).symm
      · rw [reassoc_of% hr₂, ← Functor.map_comp, coneDesc, pushout.inr_desc]
        exact (pushout.inr_desc _ _ _).symm
    rwa [e]

end InfinityCat
