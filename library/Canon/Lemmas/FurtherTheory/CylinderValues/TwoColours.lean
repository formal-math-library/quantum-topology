/-
Diagrams with one vertex on fewer than three colours vanish.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BorromeanValue

/-!
# One vertex needs three colours

Legs of one colour are unordered, so a graph with two legs of one colour at a vertex is its own
mirror image and vanishes.  On fewer than three colours every diagram with a single vertex is such
a graph, or has a loop.  So a series on two colours has no part of internal degree one.

## Main results

* `FurtherTheory.CylinderValues.of_eq_zero_of_legs`.
* `FurtherTheory.CylinderValues.keep_one_vertex_eq_zero`.
* `FurtherTheory.CylinderValues.iDegreePart_one_eq_zero`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations Jacobi

variable {C : Type}

/-- **Two legs of one colour at a vertex kill a graph**, by AS. -/
theorem of_eq_zero_of_legs {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C)
    {v : V} {i j : Fin 3} (hij : i ≠ j) {l m : L} (hl : G.pair (Sum.inl (v, i)) = Sum.inr l)
    (hm : G.pair (Sum.inl (v, j)) = Sum.inr m) (hc : col l = col m) :
    DiagramSpace.of ℚ G col = 0 := by
  classical
  have hl' : G.pair (Sum.inr l) = Sum.inl (v, i) := by rw [← hl, G.pair_pair]
  have hm' : G.pair (Sum.inr m) = Sum.inl (v, j) := by rw [← hm, G.pair_pair]
  have e : G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) =
      G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.refl (Fin 3)))
        (Equiv.swap l m)) := by
    have he : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl V) (Equiv.refl (Fin 3)))
        (Equiv.swap l m) = Equiv.swap (Sum.inr l : HalfEdge V L) (Sum.inr m) := by
      ext (x | x)
      · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
        rfl
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_def, Sum.inr.injEq]
        split_ifs <;> rfl
    rw [he]
    refine Diagram.ext fun x => ?_
    rw [Diagram.map_pair, Diagram.map_pair, Equiv.symm_swap, Equiv.symm_swap]
    have hs : (Sum.inl (v, i) : HalfEdge V L) ≠ Sum.inl (v, j) := fun h =>
      hij (congrArg Prod.snd (Sum.inl_injective h))
    by_cases h1 : x = Sum.inl (v, i)
    · subst h1
      rw [Equiv.swap_apply_left, hm, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, hl, Equiv.swap_apply_left]
    by_cases h2 : x = Sum.inl (v, j)
    · subst h2
      rw [Equiv.swap_apply_right, hl, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, hm, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    by_cases h3 : x = Sum.inr l
    · subst h3
      rw [Equiv.swap_apply_left, hl', hm', Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
    by_cases h4 : x = Sum.inr m
    · subst h4
      rw [Equiv.swap_apply_right, hl', hm', Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
    rw [Equiv.swap_apply_of_ne_of_ne h3 h4,
      Equiv.swap_apply_of_ne_of_ne (fun h => h3 (by rw [← G.pair_pair x, h, hl]))
        (fun h => h4 (by rw [← G.pair_pair x, h, hm])),
      Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [← G.pair_pair x, h, hl']))
        (fun h => h2 (by rw [← G.pair_pair x, h, hm']))]
  have h := DiagramSpace.of_swap_slots (k := ℚ) G col v hij
  rw [e, DiagramSpace.of_map G (Equiv.refl V) (Equiv.swap l m) col col fun x => ?_] at h
  · linear_combination (norm := module) (2⁻¹ : ℚ) • h
  · rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp_all

/-- **On fewer than three colours no diagram with one vertex is left.** -/
theorem keep_one_vertex_eq_zero (hC : ∀ f : Fin 3 → C, ¬ Function.Injective f)
    (x : DiagramSpace ℚ C) : DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 1) x = 0 := by
  classical
  refine LinearMap.congr_fun (f := DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 1))
    (g := 0) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  rw [DiagramSpace.keep_of, LinearMap.zero_apply]
  split_ifs with hn
  swap
  · rfl
  obtain rfl : n = 1 := by simpa using hn
  by_cases hloop : ∃ i j, G.pair (Sum.inl (0, i)) = Sum.inl (0, j)
  · obtain ⟨i, j, h⟩ := hloop
    exact of_eq_zero_of_loop G col h
  have hslot : ∀ i : Fin 3, ∃ l, G.pair (Sum.inl (0, i)) = Sum.inr l := fun i => by
    rcases h : G.pair (Sum.inl (0, i)) with ⟨w, j⟩ | l
    · obtain rfl : w = 0 := Subsingleton.elim _ _
      exact absurd ⟨i, j, h⟩ hloop
    · exact ⟨l, rfl⟩
  choose f hf using hslot
  obtain ⟨i, j, he, hij⟩ : ∃ i j, col (f i) = col (f j) ∧ i ≠ j := by
    simpa [Function.Injective] using hC (col ∘ f)
  exact of_eq_zero_of_legs G col hij (hf i) (hf j) he

/-- **On fewer than three colours a series has no part of internal degree one.** -/
theorem iDegreePart_one_eq_zero (hC : ∀ f : Fin 3 → C, ¬ Function.Injective f)
    (x : JacobiSeries ℚ C) : JacobiSeries.iDegreePart ℚ C 1 x = 0 :=
  GradedCompletion.ext fun d => by
    rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, map_zero,
      keep_one_vertex_eq_zero hC]

end FurtherTheory.CylinderValues

end
