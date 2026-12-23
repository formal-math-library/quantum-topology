/-
The walk rule of the completed orthogonal fusion label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedLabels
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Leaf
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Orthogonal
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthogonalEffective

/-!
# The walk rule of the completed orthogonal label set

The orthogonal fusion category of `O(N)` at level `M` has one simple object more than
`orthogonalLabels N M` has diagrams. Under the one-box rule it is the diagram
`[M - 1, 2, 1 ^ (N - 3)]`, the hook `[M - 1, 1 ^ (N - 2)]` with a box added in its second row.

* `FurtherTheory.AssociatedFusion.exists_completedRule`: the walk rule with this diagram.
-/

open TubaWenzl YoungDiagram

namespace FurtherTheory.AssociatedFusion

universe u

variable {N M : ℕ}

/-- The diagram `[M - 1, 2, 1 ^ (N - 3)]` from the hook `[M - 1, 1 ^ (N - 2)]`, by the lengths of
its rows and columns. -/
theorem addRow_hook (hN : 3 ≤ N) (hM : 3 ≤ M) :
    1 ∈ addRows (hookShape (M - 2) (N - 2)) ∧
      (addRow (hookShape (M - 2) (N - 2)) 1).rowLen 0 = M - 1 ∧
      (addRow (hookShape (M - 2) (N - 2)) 1).rowLen 1 = 2 ∧
      (addRow (hookShape (M - 2) (N - 2)) 1).colLen 0 = N - 1 ∧
      (addRow (hookShape (M - 2) (N - 2)) 1).colLen 1 = 2 := by
  obtain ⟨ha, hA, hb, -⟩ := lengths_hook hN hM
  have h : 1 ∈ addRows (hookShape (M - 2) (N - 2)) := by
    rw [mem_addRows, Nat.sub_self, ha, hb]
    omega
  exact ⟨h, by rw [rowLen_addRow h, if_neg zero_ne_one, ha],
    by rw [rowLen_addRow h, if_pos rfl, hb], by rw [colLen_addRow h, hb, if_neg zero_ne_one, hA],
    by rw [colLen_addRow h, hb, if_pos rfl]⟩

/-- The completed label set has this diagram beside those within the bounds. -/
theorem completedLabels_eq_insert_addRow (hN : 3 ≤ N) (hM : 3 ≤ M) :
    completedLabels N M =
      insert (addRow (hookShape (M - 2) (N - 2)) 1) (orthogonalLabels N M) := by
  obtain ⟨-, h0, h1, hc0, hc1⟩ := addRow_hook hN hM
  rw [completedLabels_eq_insert hN hM, ← (eq_extraLabel_iff hN hM).2 ⟨hc0, hc1, h0, h1⟩]

/-- The only label next to `[M - 1, 2, 1 ^ (N - 3)]` is the hook. -/
theorem eq_hook_of_adjacent (hN : 3 ≤ N) (hM : 3 ≤ M) {μ : YoungDiagram}
    (hμ : μ ∈ orthogonalLabels N M)
    (h : TubaWenzl.Adjacent (addRow (hookShape (M - 2) (N - 2)) 1) μ) :
    μ = hookShape (M - 2) (N - 2) := by
  obtain ⟨-, h0, h1, hc0, hc1⟩ := addRow_hook hN hM
  obtain ⟨hc, hr⟩ := hμ
  rcases h with ⟨hle, -⟩ | ⟨hle, hcard⟩
  · have := colLen_mono hle 0
    have := colLen_mono hle 1
    omega
  · obtain ⟨i, hi, e⟩ := exists_eq_addRow hle hcard
    rw [e, rowLen_addRow hi] at h0 h1
    rw [e, colLen_addRow hi] at hc0 hc1
    have := μ.rowLen_anti 0 1 (Nat.zero_le 1)
    refine eq_hookShape_of_lengths hN hM ⟨hc, hr⟩ ?_ ?_ <;> split_ifs at h0 h1 hc0 hc1 <;>
      (try subst i) <;> omega

/-- **The walk rule of the completed orthogonal label set** for `r = q ^ (N - 1)` and `q ^ 2` of
order `N + M - 2`, with `q ^ (N + M - 2) = -1` for even `M`. -/
theorem exists_completedRule {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (hN : 3 ≤ N) (hM : 3 ≤ M)
    {P : Param k} (hq : IsPrimitiveRoot ((P.q : k) ^ 2) (N + M - 2))
    (hr : (P.r : k) = (P.q : k) ^ (N - 1)) (hs : Even M → (P.q : k) ^ (N + M - 2) = -1) :
    ∃ (Γ : WalkRule P) (f : Γ.V → YoungDiagram), Γ.IsBoxRule (completedLabels N M) f := by
  have h := isRegularInside_orthogonalLabels hN hM hq hr hs h2
  have he := hook_mem_orthogonalLabels hN hM
  obtain ⟨hadd, h0, h1, hc0, hc1⟩ := addRow_hook hN hM
  have hbox : oneBox ≤ hookShape (M - 2) (N - 2) := fun ⟨i, j⟩ hij => by
    rw [oneBox, ← mem_cells] at hij
    simp [YoungDiagram.ofRowLens, YoungDiagram.cellsOfRowLens] at hij
    rw [mem_hookShape]
    omega
  obtain ⟨Γ, f, hΓ, -⟩ := h.exists_leafRule h2 (d := addRow (hookShape (M - 2) (N - 2)) 1) he
    (fun e => by
      have := (lengths_hook hN hM).1
      rw [e, rowLen_bot] at this
      omega)
    (fun hd => by have := hd.1; omega) (Or.inl ⟨le_addRow hadd, card_addRow hadd⟩)
    (card_addRow hadd) (fun μ hμ => eq_hook_of_adjacent hN hM hμ)
    (fun μ hμ hadj => (adjacent_hook hN hM hq hr hμ hadj).1)
    (fun μ hμ hadj => (adjacent_hook hN hM hq hr hμ hadj).2)
    (fun μ hμ hne => exists_isEffective_orthogonal hN hM hq hr hs hμ hne)
    (exists_isEffective_hook hN hM hq hr (h.stepGain_oneBox h2 (h.lower _ he _ hbox)))
    (ratio_hook hN hM hq hr)
  rw [completedLabels_eq_insert_addRow hN hM]
  exact ⟨Γ, f, hΓ⟩

end FurtherTheory.AssociatedFusion
