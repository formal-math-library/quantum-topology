/-
Symmetric monoidal functors from a commutative monoid and cocycles.
-/
import Canon.Lemmas.FurtherNotions.HoTensorStructure.UnitFunctor
import Canon.FurtherNotions.HoTensorStructure

/-!
# Tensor structures and cocycles

A commutative monoid is a symmetric monoidal Segal space with only identity morphisms. A tensor
structure on the functor that sends each of its elements to the unit is a symmetric cocycle with
values in the automorphisms of the unit.

## Main definitions

* `FurtherNotions.HoTensorStructure.ofCocycle b`: the tensor structure of a symmetric cocycle.
-/

universe w v u

open CategoryTheory MonoidalCategory HigherCat

noncomputable section

namespace FurtherNotions.HoTensorStructure

variable {M : Type u} [AddCommMonoid M] {C : Type v} [Category.{w} C] [MonoidalCategory C]

/-- The comparison along a morphism from `⟨m⟩` to `⟨2⟩`. -/
theorem tensorIsoAt_unitFunctor
    (τ : (hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 2 0)) ⋙ unitFunctor M C).prod'
        (hoCat.map ((gammaOne M).map (SegalGamma.segalMorphism 2 1)) ⋙ unitFunctor M C) ⋙
          tensor C ≅
      hoCat.map ((gammaOne M).map (SegalGamma.ofFun ![1, 1])) ⋙ unitFunctor M C)
    {m : SegalGamma} (f : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat ((gammaOne M).obj m)) :
    (tensorIsoAt (gammaOne M) τ f ha hb hc T).hom =
      τ.hom.app ((hoCat.map ((gammaOne M).map f)).obj T) := by
  simp [tensorIsoAt]

variable [SymmetricCategory C]

/-- The tensor structure of a symmetric cocycle. -/
def ofCocycle (b : M → M → (𝟙_ C ≅ 𝟙_ C))
    (hassoc : ∀ x y z, (b y z).hom ≫ (b x (y + z)).hom = (b x y).hom ≫ (b (x + y) z).hom)
    (hsymm : ∀ x y, b x y = b y x) : HoTensorStructure (gammaOne M) (unitFunctor M C) where
  tensorIso := cocycleIso b
  unitIso := NatIso.ofComponents (fun _ => (b 0 0).symm) (by simp)
  associativity T := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := gammaPush_triple (entries T)
    simp only [tensorIsoAt_unitFunctor]
    refine (associator_leftUnitor_iff _ _ _ _).2 ?_
    change (b (gammaPush _ (entries T) 0) (gammaPush _ (entries T) 1)).hom ≫
      (b (gammaPush _ (entries T) 0) (gammaPush _ (entries T) 1)).hom =
      (b (gammaPush _ (entries T) 0) (gammaPush _ (entries T) 1)).hom ≫
        (b (gammaPush _ (entries T) 0) (gammaPush _ (entries T) 1)).hom
    rw [h₁, h₂, h₃, h₄]
    exact hassoc _ _ _
  braiding T := by
    obtain ⟨h, -⟩ := gammaPush_exchange (entries T) fun _ => 0
    rw [tensorIsoAt_unitFunctor]
    change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ≫
        (b (gammaPush _ (entries T) 0) (gammaPush _ (entries T) 1)).hom =
      (λ_ (𝟙_ C)).hom ≫ (b (entries T 0) (entries T 1)).hom
    rw [h, braiding_leftUnitor_assoc, unitors_equal]
    exact congrArg (fun t : 𝟙_ C ≅ 𝟙_ C => (ρ_ (𝟙_ C)).hom ≫ t.hom) (hsymm _ _)
  unitality X := by
    obtain ⟨-, h⟩ := gammaPush_exchange 0 (entries X)
    have h₀ : ∀ z, (b 0 z).hom = (b 0 0).hom := fun z => by
      have := hassoc 0 0 z
      rw [zero_add, zero_add, cancel_mono] at this
      exact this
    rw [tensorIsoAt_unitFunctor]
    change (λ_ (𝟙_ C)).hom = (((b 0 0).inv ≫ 𝟙 _) ⊗ₘ 𝟙 _) ≫ ((λ_ (𝟙_ C)).hom ≫
      (b (gammaPush _ (entries X) 0) (gammaPush _ (entries X) 1)).hom) ≫ 𝟙 _
    rw [h, Category.comp_id, Category.comp_id, tensorHom_id, ← Category.assoc,
      whiskerRight_leftUnitor, Category.assoc]
    refine ((congrArg (fun t => (λ_ (𝟙_ C)).hom ≫ (b 0 0).inv ≫ t) (h₀ _)).trans ?_).symm
    simp

/-- A family of automorphisms of the unit is a tensor structure exactly when it is a symmetric
cocycle. -/
theorem exists_tensorIso_iff (b : M → M → (𝟙_ C ≅ 𝟙_ C)) :
    (∃ S : HoTensorStructure (gammaOne M) (unitFunctor M C), ∀ x y : M,
      S.tensorIso.hom.app (hoCat.mk (X := (gammaOne M).obj (2 : ℕ)) ![x, y]) =
        (λ_ (𝟙_ C)).hom ≫ (b x y).hom) ↔
      (∀ x y z, (b y z).hom ≫ (b x (y + z)).hom = (b x y).hom ≫ (b (x + y) z).hom) ∧
        ∀ x y, b x y = b y x := by
  refine ⟨fun ⟨S, hS⟩ => ?_, fun h => ⟨ofCocycle b h.1 h.2, fun x y => rfl⟩⟩
  have key (T : hoCat ((gammaOne M).obj (2 : ℕ))) {x y : M} (h : entries T = ![x, y]) :
      S.tensorIso.hom.app T = (λ_ (𝟙_ C)).hom ≫ (b x y).hom := by
    obtain ⟨t⟩ := T
    obtain rfl : t = ![x, y] := h
    exact hS x y
  refine ⟨fun x y z => ?_, fun x y => ?_⟩
  · have h := S.associativity (hoCat.mk (X := (gammaOne M).obj (3 : ℕ)) ![x, y, z])
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := gammaPush_triple ![x, y, z]
    rw [tensorIsoAt_unitFunctor, tensorIsoAt_unitFunctor, tensorIsoAt_unitFunctor,
      tensorIsoAt_unitFunctor, key _ h₁, key _ h₂, key _ h₃, key _ h₄] at h
    exact (associator_leftUnitor_iff _ _ _ _).1 h
  · have h := S.braiding (hoCat.mk (X := (gammaOne M).obj (2 : ℕ)) ![x, y])
    obtain ⟨h₁, -⟩ := gammaPush_exchange ![x, y] fun _ => 0
    rw [tensorIsoAt_unitFunctor, key _ h₁, key _ rfl] at h
    refine Iso.ext ((cancel_epi (λ_ (𝟙_ C)).hom).1 (h.symm.trans ?_))
    exact (braiding_leftUnitor_assoc _ _).trans (congrArg (· ≫ _) unitors_equal.symm)

end FurtherNotions.HoTensorStructure
