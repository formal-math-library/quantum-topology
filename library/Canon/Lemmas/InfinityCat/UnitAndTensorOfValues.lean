import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Unit objects and tensor products from values of a diagram

Let `C` be symmetric monoidal with fibres equivalent to given infinity-categories `V n`, such
that functors associated to the edges into `{*, 1}` correspond to given functors.  Then the unit
object is the value of the given nullary functor and the tensor product is, up to the equivalences,
the given binary functor.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_isUnitObject_of_values`
* `InfinityCat.SymmetricMonoidalInfinityCategory.areNaturallyEquivalent_of_isTensorProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Natural equivalences of the two components give one of the maps into the product. -/
theorem AreNaturallyEquivalent.prod_lift {A X Y : SSet.{u}} {f f' : A ⟶ X} {g g' : A ⟶ Y}
    (h : AreNaturallyEquivalent f f') (h' : AreNaturallyEquivalent g g') :
    AreNaturallyEquivalent (lift f g) (lift f' g') := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨H', h₀', h₁', hH'⟩ := h'
  refine ⟨lift H H', by rw [comp_lift, h₀, h₀'], by rw [comp_lift, h₁, h₁'], fun k => ?_⟩
  exact isInvertibleEdge_of_edge_eq rfl (IsInvertibleEdge.of_prod
    (e := Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ lift H H')))
    (isInvertibleEdge_of_edge_eq rfl (hH k)) (isInvertibleEdge_of_edge_eq rfl (hH' k)))

/-- Naturally equivalent maps have equivalent values. -/
theorem AreNaturallyEquivalent.exists_edge {A X : SSet.{u}} {f g : A ⟶ X}
    (h : AreNaturallyEquivalent f g) (a : A _⦋0⦌) :
    ∃ e : Edge (f.app _ a) (g.app _ a), IsInvertibleEdge e := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨MapEdge.component H h₀ h₁ a, isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ H))) rfl (hH a)⟩

namespace SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The value of the given nullary functor is, up to equivalence, a unit object. -/
theorem exists_isUnitObject_of_values {V₀ V₁ : SSet.{u}}
    (ε₀ : V₀ ⟶ (fibre C.proj (NFin.pt 0) : SSet.{u}))
    (ε₁ : V₁ ⟶ (underlying C.proj : SSet.{u})) (φ : V₀ ⟶ V₁)
    (hφ : ∀ F, IsAssociatedFunctor C.proj (NFin.fold 0) F →
      AreNaturallyEquivalent (ε₀ ≫ F) (φ ≫ ε₁)) (v : V₀ _⦋0⦌) :
    ∃ x, C.IsUnitObject x ∧ ∃ e : Edge x (ε₁.app _ (φ.app _ v)), IsInvertibleEdge e := by
  obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 0)
  exact ⟨F.app _ (ε₀.app _ v), ⟨F, ε₀.app _ v, hF, rfl⟩, (hφ F hF).exists_edge v⟩

/-- A tensor product is, along the equivalences, the given binary functor. -/
theorem areNaturallyEquivalent_of_isTensorProduct
    [Quasicategory (underlying C.proj : SSet.{u})] {V₂ V₁ : SSet.{u}}
    (ε₂ : V₂ ⟶ (fibre C.proj (NFin.pt 2) : SSet.{u}))
    (ε₁ : V₁ ⟶ (underlying C.proj : SSet.{u})) (r : Fin 2 → (V₂ ⟶ V₁)) (φ : V₂ ⟶ V₁)
    (hr : ∀ i F, IsAssociatedFunctor C.proj (NFin.rho 2 i) F →
      AreNaturallyEquivalent (ε₂ ≫ F) (r i ≫ ε₁))
    (hφ : ∀ F, IsAssociatedFunctor C.proj (NFin.fold 2) F →
      AreNaturallyEquivalent (ε₂ ≫ F) (φ ≫ ε₁))
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T) :
    AreNaturallyEquivalent (lift (r 0) (r 1) ≫ (ε₁ ⊗ₘ ε₁) ≫ T) (φ ≫ ε₁) := by
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  have h₁ := (hFG.comp_left ε₂).symm.trans (hφ F hF)
  refine AreNaturallyEquivalent.trans ?_ h₁
  have h₂ := ((hr 0 (G 0) (hG 0)).prod_lift (hr 1 (G 1) (hG 1))).comp_right T
  rw [← comp_lift, Category.assoc, ← lift_map (r 0) (r 1), Category.assoc] at h₂
  exact h₂.symm

end SymmetricMonoidalInfinityCategory

end InfinityCat
