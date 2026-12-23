/-
Slabs of a compact set in a product with an interval that are so thin that a path avoids each.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Thin slabs

A compact set `K` of `X × ℝ` stands for a cobordism.  If at every height some admissible path
avoids the slice of `K`, then the interval can be cut, at heights from any given dense set, into
slabs so thin that in each of them one admissible path avoids the whole slab.

* `Lasagna.Pole.exists_thin_slabs`: the cutting heights and the paths.
-/

open Set Filter
open scoped Topology

namespace Lasagna.Pole

variable {X : Type*} [TopologicalSpace X]

/-- A path that avoids one slice of a closed set avoids all slices close to it. -/
theorem exists_pos_forall_notMem {K : Set (X × ℝ)} (hK : IsClosed K) {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc 0 1)) {t : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, (γ s, t) ∉ K) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t', |t' - t| < δ → (γ s, t') ∉ K := by
  have hsub : (γ '' Icc 0 1) ×ˢ ({t} : Set ℝ) ⊆ Kᶜ := by
    rintro ⟨x, t'⟩ ⟨⟨s, hs, rfl⟩, rfl⟩
    exact h s hs
  obtain ⟨U, V, -, hV, hU, htV, hUV⟩ := generalized_tube_lemma
    (isCompact_Icc.image_of_continuousOn hγ) (isCompact_singleton (x := t)) hK.isOpen_compl hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV t (htV rfl)
  exact ⟨δ, hδ, fun s hs t' ht' =>
    hUV ⟨hU (mem_image_of_mem γ hs), hball (by simpa [Real.dist_eq] using ht')⟩⟩

/-- **Thin slabs.**  If at every height between `0` and `1` some admissible path avoids the slice
of the closed set `K`, then there are heights `0 = c 0 < ⋯ < c n = 1`, those strictly between
from the dense set `G`, such that in each slab `c j ≤ t ≤ c (j + 1)` one admissible path avoids
all slices of `K`. -/
theorem exists_thin_slabs {K : Set (X × ℝ)} (hK : IsClosed K) {P : (ℝ → X) → Prop}
    (hP : ∀ γ, P γ → ContinuousOn γ (Icc 0 1))
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, ∃ γ, P γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, (γ s, t) ∉ K)
    {G : Set ℝ} (hG : Dense G) :
    ∃ (n : ℕ) (c : ℕ → ℝ), 0 < n ∧ c 0 = 0 ∧ c n = 1 ∧ (∀ j < n, c j < c (j + 1)) ∧
      (∀ j, 0 < j → j < n → c j ∈ G) ∧
      ∀ j < n, ∃ γ, P γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (c j) (c (j + 1)), (γ s, t) ∉ K := by
  obtain ⟨γ₀, -, -⟩ := hpath 0 (left_mem_Icc.2 zero_le_one)
  have : Nonempty (ℝ → X) := ⟨γ₀⟩
  choose! γ hγP hγ using hpath
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t', |t' - t| < δ →
      (γ t s, t') ∉ K :=
    fun t ht => exists_pos_forall_notMem hK (hP _ (hγP t ht)) (hγ t ht)
  choose! δ hδ hδK using hex
  obtain ⟨ε, hε, hcov⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun i : Icc (0 : ℝ) 1 => Metric.ball (i : ℝ) (δ i)) isCompact_Icc
    (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ x hx)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hstep : 2 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hn
    linarith
  have hpick : ∀ j : ℕ, ∃ g ∈ G, ((j : ℝ) - 1 / 3) / n < g ∧ g < ((j : ℝ) + 1 / 3) / n := fun j => by
    obtain ⟨g, hg⟩ := hG.exists_between
      (show ((j : ℝ) - 1 / 3) / n < ((j : ℝ) + 1 / 3) / n by gcongr; linarith)
    exact ⟨g, hg.1, hg.2⟩
  choose g hgG hgl hgu using hpick
  let c : ℕ → ℝ := fun j => if j = 0 then 0 else if j = n then 1 else g j
  have hbound : ∀ j, j ≤ n →
      ((j : ℝ) - 1 / 3) / n < c j ∧ c j < ((j : ℝ) + 1 / 3) / n := fun j hj => by
    simp only [c]
    split_ifs with h0 h1
    · subst h0
      constructor
      · exact div_neg_of_neg_of_pos (by norm_num) hn0
      · exact div_pos (by norm_num) hn0
    · subst h1
      constructor
      · rw [div_lt_iff₀ hn0]
        linarith
      · rw [lt_div_iff₀ hn0]
        linarith
    · exact ⟨hgl j, hgu j⟩
  have hmono : ∀ j < n, c j < c (j + 1) := fun j hj => by
    refine (hbound j hj.le).2.trans (lt_trans ?_ (hbound (j + 1) hj).1)
    gcongr
    push_cast
    linarith
  have hmem : ∀ j, j ≤ n → c j ∈ Icc (0 : ℝ) 1 := fun j hj => by
    by_cases h0 : j = 0
    · simp [c, h0]
    by_cases h1 : j = n
    · simp [c, hnpos.ne', h1]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast lt_of_le_of_ne hj h1
    constructor
    · exact le_trans (div_nonneg (sub_nonneg.2 (le_trans (by norm_num) hj1)) hn0.le)
        (hbound j hj).1.le
    · exact le_trans (hbound j hj).2.le (by rw [div_le_one hn0]; exact
        (add_le_add le_rfl (by norm_num)).trans hjn)
  refine ⟨n, c, hnpos, by simp [c], by simp [c, hnpos.ne'], hmono, fun j h0 h1 => by
    simp [c, h0.ne', h1.ne, hgG], fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := hcov (c j) (hmem j hj.le)
  refine ⟨γ i, hγP i i.2, fun s hs t ht => hδK i i.2 s hs t ?_⟩
  have hdist : dist t (c j) < ε := by
    have h1 := (hbound j hj.le).1
    have h2 := (hbound (j + 1) hj).2
    push_cast at h2
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    refine lt_trans ?_ hstep
    have h3 : ((j : ℝ) + 1 + 1 / 3) / n - ((j : ℝ) - 1 / 3) / n = (5 / 3) / n := by ring
    have h4 : (5 / 3 : ℝ) / n < 2 / n := by gcongr; norm_num
    linarith [ht.2]
  simpa [Real.dist_eq] using hi (Metric.mem_ball.2 hdist)

end Lasagna.Pole
