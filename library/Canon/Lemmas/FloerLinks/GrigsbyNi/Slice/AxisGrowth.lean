/-
Lemmas only: the top total gradings of a word with its axis and many full twists.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisReverse
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisTop
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.SlackCount

/-!
# Opposite twists

Let numbers attached to the words with `N` full twists and either direction of the axis read the
top total gradings of their grids and grow at most `n - 1` for each unit of the class `n N ± 1`.
The extreme slice bounds them from below with the same slope, so eventually the tops are reached
in the extreme slice, and then the numbers of opposite twists and directions add up to
`2 (n - 1) (N n + 1)`.

## Main results

* `FloerLinks.GrigsbyNi.exists_forall_axisTop_add_eq`
-/

open Finset Grid Grid.BraidGrid

namespace FloerLinks.GrigsbyNi

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {hnm : n ≤ m}

/-- **Opposite twists.**  Numbers `x N rev` that read the tops of the word with `N` full twists
and the axis and grow at most `n - 1` a unit of the class `n N ± 1` have, for opposite twists and
directions and all large `N`, the sum `2 (N n + 1) (n - 1)`. -/
theorem exists_forall_axisTop_add_eq (hn : 0 < n)
    (hcut : ∀ u, (∀ a ∈ u, (a.1 : ℕ) + 1 < n) → ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram (w ++ u) (crossings (w ++ u))).comp c =
        (diagram (w ++ u) (crossings (w ++ u))).comp (colIdx (w ++ u) (.left k)))
    (hone : ∀ u, (∀ a ∈ u, (a.1 : ℕ) + 1 < n) → HasOneMarkClass (w ++ u) n)
    (tw : ℤ → List (Fin (m - 1) × Bool)) (htw : ∀ N, ∀ a ∈ tw N, (a.1 : ℕ) + 1 < n)
    (hexp : ∀ N, Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
      (Braid.BraidGroup.mk m (FreeGroup.mk (tw N)))) = N * (n * ((n : ℤ) - 1)))
    (x : ℤ → Bool → ℤ)
    (hgrowth : ∀ N N' r r', x N' r' ≤ x N r + |(n * N' + if r' then -1 else 1) -
      (n * N + if r then -1 else 1)| * ((n : ℤ) - 1))
    (hgrid : ∀ N r, ∃ g,
      2 * g = x N r +
        Fintype.card (axisDiagram (w ++ tw N) hnm (crossings (w ++ tw N)) (!r)).Component ∧
      ∀ S, (axisDiagram (w ++ tw N) hnm (crossings (w ++ tw N)) (!r)).IsTopTotalGrading ℚ
        (SignAssignment.sign S) Finset.univ g) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      x N false + x (-N) true = 2 * (N * n + 1) * ((n : ℤ) - 1) := by
  have hcutw := hcut [] (by simp)
  have honew := hone [] (by simp)
  rw [List.append_nil] at hcutw honew
  obtain ⟨s₀, hs₀⟩ := exists_isSliceTop w hnm false hn hcutw honew
  set P : ℤ := 2 * s₀ - Fintype.card (axisDiagram w hnm (crossings w) false).Component with hP
  have hplace : ∀ N, ∃ s, IsSliceTop (w ++ tw N) n hnm false s ∧
      2 * s - Fintype.card (axisDiagram (w ++ tw N) hnm (crossings (w ++ tw N)) false).Component =
        P - N * (n * ((n : ℤ) - 1)) := fun N => by
    obtain ⟨s, hs⟩ := exists_isSliceTop (w ++ tw N) hnm false hn (hcut _ (htw N)) (hone _ (htw N))
    refine ⟨s, hs, ?_⟩
    rw [← hexp]
    exact IsSliceTop.two_mul_append w hnm false hn _ (htw N) hcutw (hcut _ (htw N)) honew
      (hone _ (htw N)) hs₀ hs
  have hlow : ∀ N : ℕ, P + 2 * n + N * (n * ((n : ℤ) - 1)) ≤ x (-N) true := fun N => by
    obtain ⟨s, hs, e⟩ := hplace (-N)
    obtain ⟨S⟩ := nonempty_signAssignment (size (w ++ tw (-N)) + 2)
    obtain ⟨g, hxg, hg⟩ := hgrid (-N) true
    simp only [Bool.not_true] at hg hxg
    have := le_top_axis hs (hg S)
    linarith
  have hlow' : ∀ N : ℕ, -P - 2 + N * (n * ((n : ℤ) - 1)) ≤ x N false := fun N => by
    obtain ⟨s, hs, e⟩ := hplace N
    obtain ⟨g, hxg, hg⟩ := hgrid N false
    simp only [Bool.not_false] at hg hxg
    have := hs.le_top_true hg
    rw [← card_component_axisDiagram (w ++ tw N) hnm _ false true] at e
    linarith
  have hstep : |((n : ℤ) - 2)| * ((n : ℤ) - 1) = ((n : ℤ) - 2) * ((n : ℤ) - 1) := by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h
    · norm_num
    · rw [abs_of_nonneg (by omega)]
  obtain ⟨N₁, -, hgap⟩ := exists_forall_eq_add_of_slack (N₁ := 0)
    (a := fun N => x (-N) true) (b := fun N => x (-N) false)
    (p := 2 * ((n : ℤ) - 1)) (q := ((n : ℤ) - 2) * ((n : ℤ) - 1)) (C := P + 2 * n)
    (fun N _ => (hgrowth (-N) (-N) false true).trans (le_of_eq (by norm_num)))
    (fun N _ => (hgrowth (-N) (-((N + 1 : ℕ) : ℤ)) true false).trans (le_of_eq (by
      rw [← hstep, ← abs_neg]
      simp only [Bool.false_eq_true, if_true, if_false]
      push_cast
      ring_nf)))
    fun N _ => le_trans (le_of_eq (by ring)) (hlow N)
  obtain ⟨N₁', -, hgap'⟩ := exists_forall_eq_add_of_slack (N₁ := 0)
    (a := fun N => x N false) (b := fun N => x N true)
    (p := 2 * ((n : ℤ) - 1)) (q := ((n : ℤ) - 2) * ((n : ℤ) - 1)) (C := -P - 2)
    (fun N _ => (hgrowth N N true false).trans (le_of_eq (by norm_num)))
    (fun N _ => (hgrowth N ((N + 1 : ℕ) : ℤ) false true).trans (le_of_eq (by
      rw [← hstep]
      simp only [Bool.false_eq_true, if_true, if_false]
      push_cast
      ring_nf)))
    fun N _ => le_trans (le_of_eq (by ring)) (hlow' N)
  refine ⟨max N₁ N₁', fun N hN => ?_⟩
  obtain ⟨s, hs, e⟩ := hplace (-N)
  obtain ⟨s', hs', e'⟩ := hplace N
  obtain ⟨S⟩ := nonempty_signAssignment (size (w ++ tw (-N)) + 2)
  obtain ⟨gf, hxf, hgf⟩ := hgrid (-N) true
  obtain ⟨gt, hxt, hgt⟩ := hgrid (-N) false
  obtain ⟨gf', hxf', hgf'⟩ := hgrid N true
  obtain ⟨gt', hxt', hgt'⟩ := hgrid N false
  simp only [Bool.not_true, Bool.not_false] at hgf hxf hgt hxt hgf' hxf' hgt' hxt'
  have h := hgap N ((le_max_left _ _).trans hN)
  have h' := hgap' N ((le_max_right _ _).trans hN)
  rw [card_component_axisDiagram (w ++ tw (-N)) hnm _ false true] at hxt
  rw [← card_component_axisDiagram (w ++ tw N) hnm _ false true] at hxf'
  have hf := top_axis_eq_of_gap hs (hgf S) (hgt S) (by linarith)
  have ht := hs'.top_true_eq hgf' hgt' (by linarith)
  rw [← card_component_axisDiagram (w ++ tw N) hnm _ false true] at e'
  subst hf ht
  linarith

end FloerLinks.GrigsbyNi
