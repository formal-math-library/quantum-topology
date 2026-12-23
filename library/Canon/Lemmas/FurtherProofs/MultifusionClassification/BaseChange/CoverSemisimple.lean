/-
Finite semisimple categories of 1-morphisms from strict 2-functors.
-/
import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.SemisimpleCover

/-!
# Semisimplicity is reflected by strict 2-functors

Let `F i` be finitely many strict 2-functors and `Q i` endomorphisms of `y`, such that the
2-morphisms `F i f ⟶ F i g` come from the 2-morphisms `f ⟶ g ≫ Q i`.

* `FurtherProofs.MultifusionClassification.isFiniteSemisimple_of_counits`: if the identity of `y`
  is a summand of the sum of the `Q i`, then the 1-morphisms `x ⟶ y` form a finite semisimple
  category.
-/

universe w u

open CategoryTheory Limits Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {o : B → C} (F : LinearTwoFun B C o)
  {y : B} {Q : y ⟶ y}

/-- A 2-morphism from an endomorphism `Q` to the identity, on the multiples by `Q`. -/
def counitEv (θ : (F.map y y).obj Q ⟶ 𝟙 (o y)) (x : B) : postcomp x Q ⋙ F.map x y ⟶ F.map x y where
  app f := eqToHom (F.map_comp f Q) ≫ (F.map x y).obj f ◁ θ ≫ (ρ_ _).hom
  naturality f g η := by
    change (F.map x y).map (η ▷ Q) ≫ eqToHom (F.map_comp g Q) ≫ (F.map x y).obj g ◁ θ ≫ (ρ_ _).hom =
      (eqToHom (F.map_comp f Q) ≫ (F.map x y).obj f ◁ θ ≫ (ρ_ _).hom) ≫ (F.map x y).map η
    rw [F.map_whiskerRight]
    simp [← whisker_exchange_assoc]

/-- A 2-morphism that splits on the values splits on the multiples. -/
theorem map_unit_counitEv {θ : (F.map y y).obj Q ⟶ 𝟙 (o y)} {κ : 𝟙 y ⟶ Q}
    (h : (F.map y y).map κ ≫ θ = eqToHom (F.map_id y)) {x : B} (f : x ⟶ y) :
    (F.map x y).map ((ρ_ f).inv ≫ f ◁ κ) ≫ (counitEv F θ x).app f = 𝟙 _ := by
  have h' := congrArg ((F.map x y).obj f ◁ ·) h
  simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom] at h'
  change _ ≫ eqToHom _ ≫ (F.map x y).obj f ◁ θ ≫ (ρ_ _).hom = _
  rw [Functor.map_comp, F.map_whiskerLeft]
  simp [reassoc_of% h', Strict.rightUnitor_eqToIso, eqToHom_map]

/-- The 1-morphisms of a linear 2-category form a finite semisimple category if those of its images
under finitely many strict 2-functors do. -/
theorem isFiniteSemisimple_of_counits {I : Type*} [Fintype I] {B : LinearTwoCat.{w, u} k}
    {C : I → LinearTwoCat.{w, u} k} {o : ∀ i, B → C i} (F : ∀ i, LinearTwoFun B (C i) (o i))
    {x y : B} (h : ∀ i, Linear.IsFiniteSemisimple k (o i x ⟶ o i y)) {Q : I → (y ⟶ y)}
    {κ : ∀ i, 𝟙 y ⟶ Q i} {κ' : ∀ i, Q i ⟶ 𝟙 y} (hκ : ∑ i, κ i ≫ κ' i = 𝟙 (𝟙 y))
    {θ : ∀ i, ((F i).map y y).obj (Q i) ⟶ 𝟙 (o i y)}
    (hθ : ∀ i, ((F i).map y y).map (κ i) ≫ θ i = eqToHom ((F i).map_id y))
    (he : ∀ (i : I) (f g : x ⟶ y), Function.Bijective fun η : f ⟶ g ≫ Q i =>
      ((F i).map x y).map η ≫ eqToHom ((F i).map_comp g (Q i)) ≫ ((F i).map x y).obj g ◁ θ i)
    (hG : ∀ (i : I) (b : o i x ⟶ o i y), ∃ g : x ⟶ y, ∀ (f : x ⟶ y)
      (t : ((F i).map x y).obj f ⟶ b), t ≠ 0 → ∃ η : f ⟶ g, η ≠ 0)
    [HasFiniteBiproducts (x ⟶ y)] [IsIdempotentComplete (x ⟶ y)] :
    Linear.IsFiniteSemisimple k (x ⟶ y) := by
  have a₁ (i : I) := ((F i).linear x y).1
  have a₂ (i : I) := ((F i).linear x y).2
  refine isFiniteSemisimple_of_cover (H := fun i => (F i).map x y) (P := fun i => postcomp x (Q i))
    (c := fun i => (rightUnitorNatIso x y).inv ≫ (postcomposing x y y).map (κ i))
    (r := fun i => (postcomposing x y y).map (κ' i) ≫ (rightUnitorNatIso x y).hom)
    (e := fun i => counitEv (F i) (θ i) x) h ?_ (fun i f => map_unit_counitEv (F i) (hθ i) f)
    ?_ hG
  · intro f
    have a₃ : (precomp y f).Additive :=
      ⟨fun {_ _ _ _} => LocallyLinear.whiskerLeft_add (k := k) f _ _⟩
    change ∑ i, ((ρ_ f).inv ≫ f ◁ κ i) ≫ f ◁ κ' i ≫ (ρ_ f).hom = 𝟙 f
    have h₁ : ∑ i, f ◁ (κ i ≫ κ' i) = 𝟙 (f ≫ 𝟙 y) := by
      refine ((precomp y f).map_sum _ _).symm.trans ?_
      rw [hκ]
      exact (precomp y f).map_id _
    have h₂ (i : I) : ((ρ_ f).inv ≫ f ◁ κ i) ≫ f ◁ κ' i ≫ (ρ_ f).hom =
        (ρ_ f).inv ≫ f ◁ (κ i ≫ κ' i) ≫ (ρ_ f).hom := by simp
    rw [Finset.sum_congr rfl fun i _ => h₂ i, ← Preadditive.comp_sum, ← Preadditive.sum_comp, h₁]
    simp
  · intro i f g
    have h₁ (η : f ⟶ g ≫ Q i) : (((F i).map x y).map η ≫ eqToHom ((F i).map_comp g (Q i)) ≫
        ((F i).map x y).obj g ◁ θ i) ≫ (ρ_ (((F i).map x y).obj g)).hom =
          ((F i).map x y).map η ≫ (counitEv (F i) (θ i) x).app g := by
      rw [Category.assoc, Category.assoc]
      rfl
    exact (funext h₁ : _ = _) ▸
      (ρ_ (((F i).map x y).obj g)).homToEquiv.bijective.comp (he i f g)

end FurtherProofs.MultifusionClassification
