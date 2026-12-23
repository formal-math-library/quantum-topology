/-
The example maps of the proofs as bouquets and polygons.
-/
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.Basic
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialMap.Examples
import Canon.Published2.RibbonGraph.Bouquet
import Canon.Published2.RibbonGraph.Polygon

/-!
# The example maps of the proofs and the official ones

The point, the loop and the two loops on the sphere are the official bouquets with no, one and two
loops. The segment, the torus and the octagon are official polygons with two, four and eight sides,
each side glued to the opposite one.

## Main statements

* `Published2.Links.CombinatorialMap.isIsomorphic_point`,
  `Published2.Links.CombinatorialMap.isIsomorphic_loop`,
  `Published2.Links.CombinatorialMap.isIsomorphic_twoLoops`: the bouquets.
* `Published2.Links.CombinatorialMap.isIsomorphic_segment`,
  `Published2.Links.CombinatorialMap.isIsomorphic_torus`,
  `Published2.Links.CombinatorialMap.isIsomorphic_octagon`: the polygons.
-/

open Equiv.Perm Canon.CombinatorialMap

namespace Published2.Links.CombinatorialMap

variable {m : Canon.CombinatorialMap} {V H : Type*} [Finite V] [Finite H]

/-- A combinatorial map of the proofs and an official ribbon graph are isomorphic: there are
bijections of the darts and of the vertices that respect the rotation, the involution and the vertex
of a dart. -/
def IsIsomorphic (m : Canon.CombinatorialMap) (Γ : Combinatorics.RibbonGraph V H) : Prop :=
  ∃ (δ : m.Dart ≃ H) (ν : m.Vertex ≃ V), (∀ d, δ (m.rotation d) = Γ.next (δ d)) ∧
    (∀ d, δ (m.edgeFlip d) = Γ.flip (δ d)) ∧ ∀ d, ν (m.vertexOf d) = Γ.vert (δ d)

/-- A bijection of the darts that respects the rotation and the involution gives an isomorphism, if
every vertex of the ribbon graph has a dart. -/
theorem isIsomorphic_of_dart [Nonempty m.Dart] {Γ : Combinatorics.RibbonGraph V H}
    (hΓ : Function.Surjective Γ.vert) (δ : m.Dart ≃ H)
    (hr : ∀ d, δ (m.rotation d) = Γ.next (δ d)) (hf : ∀ d, δ (m.edgeFlip d) = Γ.flip (δ d)) :
    IsIsomorphic m Γ := by
  have hpow : ∀ (n : ℕ) d, δ ((m.rotation ^ n) d) = (Γ.next ^ n) (δ d) := fun n d => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply, mul_apply, hr, ih]
  have hvert : ∀ (n : ℕ) h, Γ.vert ((Γ.next ^ n) h) = Γ.vert h := fun n h => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply, Γ.vert_next, ih]
  obtain ⟨ν, hν⟩ := exists_equiv_of_eq_iff (f := m.vertexOf) (g := fun d => Γ.vert (δ d))
    (toMap m).vert_surjective (hΓ.comp δ.surjective) fun d d' => by
      refine ((toMap m).vert_eq_iff d d').trans ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
        exact (hvert n _).symm.trans (congrArg Γ.vert (hpow n d).symm)
      · obtain ⟨n, hn⟩ := Γ.exists_pow_next_eq _ _ h
        exact ⟨n, δ.injective ((hpow n d).trans hn)⟩
  exact ⟨δ, ν, hr, hf, hν⟩

/-- The point on the sphere is the official bouquet without loops. -/
theorem isIsomorphic_point : IsIsomorphic Examples.point (RibbonGraph.bouquet 0) := by
  have : Unique Examples.point.Vertex := ⟨⟨Sum.inr ⟨inferInstanceAs (IsEmpty (Fin 0))⟩⟩, fun v => by
    obtain q | ⟨⟨_⟩⟩ := v
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact d.elim0
    · rfl⟩
  exact ⟨⟨fun d => d.elim0, fun h => h.1, fun d => d.elim0, fun h => h.1.elim0⟩,
    Equiv.ofUnique _ _, fun d => d.elim0, fun d => d.elim0, fun d => d.elim0⟩

/-- The loop on the sphere is the official bouquet with one loop. -/
theorem isIsomorphic_loop : IsIsomorphic Examples.loop (RibbonGraph.bouquet 1) :=
  isIsomorphic_of_dart (fun _ => ⟨(0, false), rfl⟩)
    ⟨![(0, false), (0, true)], fun h => cond h.2 1 0, by decide, by decide⟩ (by decide) (by decide)

/-- The two loops on the sphere are the official bouquet with two loops. -/
theorem isIsomorphic_twoLoops : IsIsomorphic Examples.twoLoops (RibbonGraph.bouquet 2) :=
  isIsomorphic_of_dart (fun _ => ⟨(0, false), rfl⟩)
    ⟨![(0, false), (0, true), (1, false), (1, true)], fun h => cond h.2 (![1, 3] h.1) (![0, 2] h.1),
      by decide, by decide⟩ (by decide) (by decide)

/-- In a polygon with its sides glued in pairs, every vertex is the beginning of a side. -/
theorem vert_polygon_surjective {n : ℕ} [NeZero n] (τ : Equiv.Perm (ZMod n)) (h : ∀ i, τ (τ i) = i)
    (h' : ∀ i, τ i ≠ i) : Function.Surjective (RibbonGraph.polygon τ h h').vert := by
  rintro (q | ⟨⟨hn⟩⟩)
  · obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨i, rfl⟩
  · exact (hn.false 0).elim

/-- The segment on the sphere is the official polygon with two sides, glued to each other. -/
theorem isIsomorphic_segment : IsIsomorphic Examples.segment
    (RibbonGraph.polygon (Equiv.addRight (1 : ZMod 2)) (by decide) (by decide)) :=
  isIsomorphic_of_dart (vert_polygon_surjective _ _ _) (Equiv.refl (Fin 2)) (by decide) (by decide)

/-- The torus is the official square with opposite sides glued. -/
theorem isIsomorphic_torus : IsIsomorphic Examples.torus
    (RibbonGraph.polygon (Equiv.addRight (2 : ZMod 4)) (by decide) (by decide)) :=
  isIsomorphic_of_dart (vert_polygon_surjective _ _ _) (Equiv.refl (Fin 4)) (by decide) (by decide)

/-- The surface of genus 2 is the official octagon with opposite sides glued. The `i`th dart at the
vertex is the beginning of the side `3 * i`. -/
theorem isIsomorphic_octagon : IsIsomorphic Examples.octagon
    (RibbonGraph.polygon (Equiv.addRight (4 : ZMod 8)) (by decide) (by decide)) :=
  isIsomorphic_of_dart (vert_polygon_surjective _ _ _)
    (⟨(3 * ·), (3 * ·), by decide, by decide⟩ : Fin 8 ≃ Fin 8) (by decide) (by decide)

end Published2.Links.CombinatorialMap
