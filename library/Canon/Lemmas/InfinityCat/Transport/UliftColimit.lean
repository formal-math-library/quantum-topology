import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Colimit cocones in a larger universe

The alternative slice under a lifted diagram is the lift of the alternative slice, and lifting
keeps and reflects strongly initial vertices, so it keeps and reflects colimit cocones.

## Main definitions

* `InfinityCat.uliftCylinder`: the lift of a cylinder, out of the cylinder of the lift.
* `InfinityCat.altSlice.uliftIso`: the slice under a lifted diagram.

## Main results

* `InfinityCat.isStronglyInitial_ulift_iff`, `InfinityCat.isColimitCocone_ulift_iff`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C D : SSet.{u}}

/-- A cylinder in a larger universe is the lift of the cylinder. -/
def uliftCylinderIso (K : SSet.{u}) :
    uliftFunctor.{v}.obj (K ⊗ Δ[1]) ≅ uliftFunctor.{v}.obj K ⊗ Δ[1] :=
  Ulift.tensorIso K Δ[1] ≪≫ whiskerLeftIso _ (Ulift.simplexIso ⦋1⦌)

/-- The lift of a map out of a cylinder. -/
def uliftCylinder (h : K ⊗ Δ[1] ⟶ C) :
    uliftFunctor.{v}.obj K ⊗ Δ[1] ⟶ uliftFunctor.{v}.obj C :=
  (uliftCylinderIso K).inv ≫ uliftFunctor.{v}.map h

@[reassoc]
lemma ι₀_uliftCylinder (h : K ⊗ Δ[1] ⟶ C) :
    ι₀ ≫ uliftCylinder.{v} h = uliftFunctor.{v}.map (ι₀ ≫ h) := by
  rw [Functor.map_comp]
  rfl

@[reassoc]
lemma ι₁_uliftCylinder (h : K ⊗ Δ[1] ⟶ C) :
    ι₁ ≫ uliftCylinder.{v} h = uliftFunctor.{v}.map (ι₁ ≫ h) := by
  rw [Functor.map_comp]
  rfl

lemma uliftCylinder_comp (h : K ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    uliftCylinder.{v} (h ≫ F) = uliftCylinder.{v} h ≫ uliftFunctor.{v}.map F := by
  rw [uliftCylinder, uliftCylinder, Functor.map_comp, Category.assoc]

/-- Every map out of a cylinder on a lift into a lift is lifted. -/
lemma exists_uliftCylinder_eq (h : uliftFunctor.{v}.obj K ⊗ Δ[1] ⟶ uliftFunctor.{v}.obj C) :
    ∃ h₀ : K ⊗ Δ[1] ⟶ C, uliftCylinder.{v} h₀ = h := by
  obtain ⟨h₀, hh⟩ := Ulift.fullyFaithful.{v}.map_surjective ((uliftCylinderIso K).hom ≫ h)
  exact ⟨h₀, by rw [uliftCylinder, hh, Iso.inv_hom_id_assoc]⟩

namespace altSlice

/-- The product of a lifted shape with a simplex and an interval is a lift. -/
def uliftPrismIso (K : SSet.{u}) (n : SimplexCategory) :
    uliftFunctor.{v}.obj ((K ⊗ stdSimplex.obj n) ⊗ Δ[1]) ≅
      (uliftFunctor.{v}.obj K ⊗ stdSimplex.obj n) ⊗ Δ[1] :=
  uliftCylinderIso _ ≪≫
    whiskerRightIso (Ulift.tensorIso K _ ≪≫ whiskerLeftIso _ (Ulift.simplexIso n)) Δ[1]

/-- The product of a lifted shape with a simplex is a lift. -/
def uliftBaseIso (K : SSet.{u}) (n : SimplexCategory) :
    uliftFunctor.{v}.obj (K ⊗ stdSimplex.obj n) ≅ uliftFunctor.{v}.obj K ⊗ stdSimplex.obj n :=
  Ulift.tensorIso K _ ≪≫ whiskerLeftIso _ (Ulift.simplexIso n)

lemma ι₀_uliftPrismIso_inv (K : SSet.{u}) (n : SimplexCategory) :
    ι₀ ≫ (uliftPrismIso.{v} K n).inv = (uliftBaseIso K n).inv ≫ uliftFunctor.{v}.map ι₀ :=
  rfl

lemma ι₁_uliftPrismIso_inv (K : SSet.{u}) (n : SimplexCategory) :
    ι₁ ≫ (uliftPrismIso.{v} K n).inv = (uliftBaseIso K n).inv ≫ uliftFunctor.{v}.map ι₁ :=
  rfl

/-- A simplex of the slice under a diagram, in the slice under the lifted diagram. -/
def uliftSimplex (p : K ⟶ C) {n : SimplexCategoryᵒᵖ} (s : (altSlice p).obj n) :
    (altSlice (uliftFunctor.{v}.map p)).obj n :=
  ⟨⟨(uliftPrismIso K n.unop).inv ≫ uliftFunctor.{v}.map s.1.1,
    (Ulift.simplexIso n.unop).inv ≫ uliftFunctor.{v}.map s.1.2⟩, by
      obtain ⟨⟨G, w⟩, h₀, h₁⟩ := s
      constructor
      · refine ((ι₀_uliftPrismIso_inv K n.unop =≫ uliftFunctor.{v}.map G).trans ?_)
        rw [Category.assoc, ← Functor.map_comp]
        exact ((uliftBaseIso K n.unop).inv ≫= congrArg SSet.uliftFunctor.{v}.map h₀).trans rfl
      · refine ((ι₁_uliftPrismIso_inv K n.unop =≫ uliftFunctor.{v}.map G).trans ?_)
        rw [Category.assoc, ← Functor.map_comp]
        exact ((uliftBaseIso K n.unop).inv ≫= congrArg SSet.uliftFunctor.{v}.map h₁).trans rfl⟩

lemma uliftSimplex_bijective (p : K ⟶ C) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (uliftSimplex.{v} p (n := n)) := by
  constructor
  · intro s t h
    refine Subtype.ext (Prod.ext (Ulift.fullyFaithful.{v}.map_injective ?_)
      (Ulift.fullyFaithful.{v}.map_injective ?_))
    · exact (cancel_epi (uliftPrismIso K n.unop).inv).1 (congrArg (fun z => z.1.1) h)
    · exact (cancel_epi (Ulift.simplexIso n.unop).inv).1 (congrArg (fun z => z.1.2) h)
  · rintro ⟨⟨G, w⟩, h₀, h₁⟩
    obtain ⟨G₀, hG⟩ := Ulift.fullyFaithful.{v}.map_surjective ((uliftPrismIso K n.unop).hom ≫ G)
    obtain ⟨w₀, hw⟩ := Ulift.fullyFaithful.{v}.map_surjective ((Ulift.simplexIso n.unop).hom ≫ w)
    have hG' : (uliftPrismIso K n.unop).inv ≫ uliftFunctor.{v}.map G₀ = G := by
      rw [hG, Iso.inv_hom_id_assoc]
    have hw' : (Ulift.simplexIso n.unop).inv ≫ uliftFunctor.{v}.map w₀ = w := by
      rw [hw, Iso.inv_hom_id_assoc]
    subst hG' hw'
    refine ⟨⟨⟨G₀, w₀⟩, ?_, ?_⟩, rfl⟩
    · refine Ulift.fullyFaithful.{v}.map_injective ((cancel_epi (uliftBaseIso K n.unop).inv).1 ?_)
      rw [Functor.map_comp, ← Category.assoc, ← ι₀_uliftPrismIso_inv, Category.assoc]
      exact h₀.trans rfl
    · refine Ulift.fullyFaithful.{v}.map_injective ((cancel_epi (uliftBaseIso K n.unop).inv).1 ?_)
      rw [Functor.map_comp, ← Category.assoc, ← ι₁_uliftPrismIso_inv, Category.assoc]
      exact h₁.trans rfl

/-- The slice under a lifted diagram is the lift of the slice. -/
noncomputable def uliftIso (p : K ⟶ C) :
    uliftFunctor.{v}.obj (altSlice p) ≅ altSlice (uliftFunctor.{v}.map p) :=
  NatIso.ofComponents
    (fun n ↦ (Equiv.ulift.trans (Equiv.ofBijective _ (uliftSimplex_bijective p n))).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end altSlice

/-- A vertex is strongly initial exactly when its lift is. -/
theorem isStronglyInitial_ulift_iff {X : SSet.{u}} (x : X _⦋0⦌) :
    IsStronglyInitial (X := uliftFunctor.{v}.obj X) (ULift.up x) ↔ IsStronglyInitial x := by
  have e := fun n ↦ Ulift.boundaryArrowIso.{v, u} (n + 1)
  constructor
  · intro h n σ hσ
    obtain ⟨τ, hτ⟩ := h n ((Ulift.boundaryArrowIso (n + 1)).inv.left ≫ uliftFunctor.{v}.map σ)
      (congrArg ULift.up hσ)
    obtain ⟨τ₀, hτ₀⟩ :=
      Ulift.fullyFaithful.{v}.map_surjective ((Ulift.simplexIso ⦋n + 1⦌).hom ≫ τ)
    refine ⟨τ₀, Ulift.fullyFaithful.{v}.map_injective ?_⟩
    rw [Functor.map_comp, hτ₀]
    exact ((Ulift.boundaryArrowIso.{v} (n + 1)).hom.left ≫= hτ).trans
      (Arrow.hom_inv_id_left_assoc _ _)
  · intro h n σ hσ
    obtain ⟨σ₀, hσ₀⟩ := Ulift.fullyFaithful.{v}.map_surjective
      ((Ulift.boundaryArrowIso (n + 1)).hom.left ≫ σ)
    have hσ' : (Ulift.boundaryArrowIso (n + 1)).inv.left ≫ uliftFunctor.{v}.map σ₀ = σ := by
      rw [hσ₀, Arrow.inv_hom_id_left_assoc]
    subst hσ'
    obtain ⟨τ, hτ⟩ := h n σ₀ (congrArg ULift.down hσ)
    refine ⟨(Ulift.simplexIso ⦋n + 1⦌).inv ≫ uliftFunctor.{v}.map τ, ?_⟩
    rw [← hτ, Functor.map_comp]
    rfl

/-- A cylinder is a colimit cocone exactly when its lift is. -/
theorem isColimitCocone_ulift_iff (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) :
    IsColimitCocone (uliftCylinder.{v} h) (ULift.up x) ↔ IsColimitCocone h x := by
  have hx : ι₁ ≫ uliftCylinder.{v} h = const (ULift.up x) ↔ ι₁ ≫ h = const x := by
    rw [ι₁_uliftCylinder]
    exact ⟨fun e ↦ Ulift.fullyFaithful.map_injective e, fun e ↦ congrArg _ e⟩
  have key : ∀ (p : uliftFunctor.{v}.obj K ⟶ uliftFunctor.{v}.obj C)
      (e : p = uliftFunctor.{v}.map (ι₀ ≫ h)) (hx₁ : ι₁ ≫ h = const x) (z : (altSlice p) _⦋0⦌),
      z.1.1 = (fst _ Δ[0] ▷ Δ[1]) ≫ uliftCylinder.{v} h → z.1.2 = const (ULift.up x) →
      (IsStronglyInitial z ↔ IsStronglyInitial (altSlice.coconeVertex h x hx₁)) := by
    rintro p rfl hx₁ z hz₁ hz₂
    have : z = (altSlice.uliftIso.{v} _).hom.app _ ⟨altSlice.coconeVertex h x hx₁⟩ :=
      Subtype.ext (Prod.ext (hz₁.trans rfl) (hz₂.trans rfl))
    rw [this]
    exact (isStronglyInitial_app_iff_of_isIso (altSlice.uliftIso.{v} _).hom _).trans
      (isStronglyInitial_ulift_iff _)
  constructor
  · rintro ⟨h₁, hi⟩
    exact ⟨hx.1 h₁, (key _ (ι₀_uliftCylinder h) (hx.1 h₁) _ rfl rfl).1 hi⟩
  · rintro ⟨h₁, hi⟩
    exact ⟨hx.2 h₁, (key _ (ι₀_uliftCylinder h) h₁ _ rfl rfl).2 hi⟩

end InfinityCat
