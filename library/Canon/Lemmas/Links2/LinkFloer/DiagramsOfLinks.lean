/-
Heegaard diagrams of links in the three-sphere from grid presentations, with renumbered basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Grid.PresentedDiagram
import Canon.Lemmas.Links2.LinkFloer.EmbeddedDiagram

/-!
# Heegaard diagrams of a given link

The basepoints of the second kind of a Heegaard diagram of a link can be renumbered, and then every
one of them lies on the same component of the link as the basepoint of the first kind with the same
number. Every grid presentation of an oriented link in the three-sphere gives a Heegaard diagram of
it on a torus.

## Main results

* `Published2.LinkFloer.LinkDiagram.renumber`: the diagram with the points `z` renumbered.
* `Published2.LinkFloer.LinkDiagram.exists_renumber`
* `Published2.LinkFloer.LinkDiagram.exists_embedding_of_presentsAt`
-/

open Set Metric HeegaardFloer

open scoped Manifold ContDiff

namespace Published2.LinkFloer

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g k l : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
  {L : Knot.Link I M l}

/-- The basepoints of a pointed diagram can be renumbered. -/
theorem isPointedHeegaardDiagram_comp (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β z)
    (σ : Equiv.Perm (Fin k)) : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β (z ∘ σ) :=
  { h with
    basepoint_injective := h.basepoint_injective.comp σ.injective
    basepoint_mem := fun i => h.basepoint_mem (σ i)
    lower_component := fun x hx => (σ.bijective.existsUnique_iff).1 (h.lower_component x hx)
    upper_component := fun x hx => (σ.bijective.existsUnique_iff).1 (h.upper_component x hx) }

/-- The basepoints of the second kind of a diagram of a link can be renumbered. -/
theorem isLinkDiagram_comp (h : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L)
    (σ : Equiv.Perm (Fin k)) : Manifold3.IsLinkDiagram g k H₁ H₂ α β w (z ∘ σ) L := by
  refine ⟨⟨h.isPointed.1, isPointedHeegaardDiagram_comp h.isPointed.2 σ⟩, fun i => ?_, ?_, ?_,
    h.lower_arcs, h.upper_arcs⟩
  · obtain ⟨c, _, s, _, ε, hε, hs, _, hu⟩ := h.crosses i
    obtain ⟨_, d, _, t, ε', hε', _, ht, hu'⟩ := h.crosses (σ i)
    exact ⟨c, d, s, t, min ε ε', lt_min hε hε', hs, ht, fun u h =>
      ⟨(hu u ⟨h.1, h.2.trans_le (min_le_left _ _)⟩).1,
        (hu u ⟨h.1, h.2.trans_le (min_le_left _ _)⟩).2.1,
        (hu' u ⟨h.1, h.2.trans_le (min_le_right _ _)⟩).2.2⟩⟩
  · rw [σ.surjective.range_comp]
    exact h.disjoint_basepoints
  · rw [σ.surjective.range_comp]
    exact h.carrier_inter

end

namespace LinkDiagram

/-- The diagram with its basepoints of the second kind renumbered. -/
@[reducible] def renumber (D : LinkDiagram) (σ : Equiv.Perm (Fin D.k)) : LinkDiagram where
  toPointedDiagram := D.toPointedDiagram
  z := D.z ∘ σ
  basepoint_injective := by
    have h := D.basepoint_injective.comp
      (Function.Injective.sumMap Function.injective_id σ.injective)
    rwa [Sum.elim_comp_map, Function.comp_id] at h
  lower_component_z p hp := (σ.bijective.existsUnique_iff).1 (D.lower_component_z p hp)
  upper_component_z p hp := (σ.bijective.existsUnique_iff).1 (D.upper_component_z p hp)

/-- The basepoints of the second kind can be numbered so that the points `w i` and `z i` lie on the
same component of the link. -/
theorem exists_renumber (D : LinkDiagram) : ∃ σ : Equiv.Perm (Fin D.k),
    ∀ i, (D.renumber σ).componentOfW i = (D.renumber σ).componentOfZ i := by
  have hw : ∀ i, D.w i ∉ ⋃ l, range (D.lower l) := fun i h => D.w_notMem i (Or.inl h)
  choose σ hσ using fun i => (D.lower_component_z (D.w i) (hw i)).exists
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 fun i j h => ?_), fun i =>
    Quot.sound ⟨i, i, rfl, rfl, Or.inl (hσ i)⟩⟩
  refine (D.lower_component (D.w i) (hw i)).unique (mem_connectedComponentIn (hw i)) ?_
  rw [connectedComponentIn_eq (hσ i), h, ← connectedComponentIn_eq (hσ j)]
  exact mem_connectedComponentIn (hw j)

/-- A grid presentation of an oriented link in the three-sphere gives a Heegaard diagram of the link
on a torus, with as many basepoints of each kind as the grid has columns. -/
theorem exists_embedding_of_presentsAt {n l : ℕ} (hn : n ≠ 0) {G : Grid.Diagram n}
    {start : Fin l → Fin n} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hK : G.PresentsAt start K) :
    ∃ (D : LinkDiagram) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ι : D.Surface → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), D.genus = 1 ∧ D.k = n ∧
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι ∧
      Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ D.z) K := by
  obtain ⟨φ, -, h, hL⟩ := FloerAnalysis.Grid.exists_linkDiagram_of_presentsAt hn hK
  let D : LinkDiagram := ofComplex h (by omega)
    (a := fun i => FloerAnalysis.Grid.horizontal n (Fin.cast (Nat.add_sub_cancel_left 1 n) i))
    (b := fun i => FloerAnalysis.Grid.vertical n (Fin.cast (Nat.add_sub_cancel_left 1 n) i))
    (w' := FloerAnalysis.Grid.whitePoint G.transpose)
    (z' := fun i => FloerAnalysis.Grid.squareCentre n i (G.transpose.X i))
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) hL
  exact ⟨D, _, _, φ ∘ FloerAnalysis.Grid.cliffordInclusion, rfl, rfl, h, hL⟩

end LinkDiagram

end Published2.LinkFloer
