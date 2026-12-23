import Canon.Lemmas.InfinityCat.BarContraction.Composite
import Canon.Lemmas.InfinityCat.BarContraction.Transport
import Canon.Lemmas.InfinityCat.EquivalenceOverBase

/-!
# Transports along a composite of transformations

For a coCartesian fibration over a category, a transport along a transformation followed by one
along a second transformation is joined to a single transport along their composite.

See more: Lurie, *Higher topos theory*, Section 2.4.4.

## Main results

* `FurtherNotions.exists_transport_trans`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions

/-- **Transports along two transformations compose** to one along their composite. -/
theorem exists_transport_trans {C D : Type u} [Category.{0} C] [Category.{0} D] {K X : SSet.{u}}
    {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) {F₀ F₁ F₂ : C ⥤ D} (f : F₀ ⟶ F₁)
    (g : F₁ ⟶ F₂) (c : K ⟶ nerve C) {a b : K ⊗ Δ[1] ⟶ X}
    (hap : a ≫ p = c ▷ Δ[1] ≫ nerveHomotopy f)
    (ha : ∀ v : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ a)))
    (hbp : b ≫ p = c ▷ Δ[1] ≫ nerveHomotopy g)
    (hb : ∀ v : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ b)))
    (hab : ι₀ ≫ b = ι₁ ≫ a) :
    ∃ w : K ⊗ Δ[1] ⟶ X, w ≫ p = c ▷ Δ[1] ≫ nerveHomotopy (f ≫ g) ∧ ι₀ ≫ w = ι₀ ≫ a ∧
      ι₁ ≫ w = ι₁ ≫ b ∧ ∀ v : K _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ w)) := by
  obtain ⟨k, kp, k₀, kc⟩ := hp.exists_coCartesian_homotopy (ι₀ ≫ a)
    (c ▷ Δ[1] ≫ nerveHomotopy (f ≫ g))
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, Category.assoc, hap, ι₀_comp_assoc,
      ι₀_nerveHomotopy])
  obtain ⟨m, m₀, m₁, mp, mi⟩ := hp.exists_invertible_transport_trans f g (f ≫ g) rfl c hap ha kp kc
    hbp hb k₀ hab
  obtain ⟨w, w₀, w₁, wp, wc⟩ := exists_coCartesian_composite hp.1 k m m₀.symm
    (by rw [mp, kp, ι₁_comp_assoc, ι₁_nerveHomotopy]) kc
    fun v => isCoCartesianEdge_component_of_isInvertibleTransformation hp mi v
  exact ⟨w, wp.trans kp, w₀.trans k₀, w₁.trans m₁, wc⟩

end FurtherNotions
