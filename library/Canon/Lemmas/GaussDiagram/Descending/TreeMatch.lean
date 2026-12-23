/-
Making two plane curves of descending diagrams agree near the whole prohibited tree.
-/
import Canon.Lemmas.GaussDiagram.Descending.EdgeMatch
import Canon.Lemmas.GaussDiagram.Descending.CrossMatch

/-!
# Matching the prohibited tree

Chord by chord, in the order of the left ends, two curves of descending diagrams with the same
chord ends and signs are made to agree near the prohibited tree: first along the edge that ends at
the new double point, then near the second branch there.

## Main result

* `Descending.exists_treeMatch`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Descending

variable {k : ℕ} {τ : ChordTimes k} {ε : Fin k → ℝ} {M δ η : ℝ} {p q : ℝ → ℝ × ℝ}

/-- Curves that agree near one part of the tree are connected to curves that agree near the next
one. -/
theorem exists_treeMatch_step (hp : IsDescPlane τ ε M η p) (hq : IsDescPlane τ ε M η q)
    (hgap : τ.IsGap M δ) (hηδ : 2 * η < δ) (i : Fin k) {ρ : ℝ} (hρ : 0 < ρ) (hρη : ρ ≤ η)
    (h : EqOn p q (τ.thick M ρ i)) :
    ∃ (ρ' : ℝ) (p' q' : ℝ → ℝ × ℝ), 0 < ρ' ∧ ρ' ≤ η ∧ IsDescPlane τ ε M η p' ∧
      IsDescPlane τ ε M η q' ∧ Connected τ ε p p' ∧ Connected τ ε q q' ∧
      EqOn p' q' (τ.thick M ρ' (i + 1)) := by
  obtain ⟨p₁, hp₁, hc₁, hA, hB⟩ := exists_edgeMatch hp hq hgap hρ (by linarith) hρη i h
  set B := Icc (τ.prev M i - ρ / 8) (τ.L i + ρ / 8) with hBdef
  have hLB : ∀ᶠ t in 𝓝 (τ.L i), p₁ t = q t := by
    have hmem : Ioo (τ.prev M i) (τ.L i + ρ / 8) ∈ 𝓝 (τ.L i) :=
      isOpen_Ioo.mem_nhds ⟨τ.prev_lt hp.within i, by linarith⟩
    filter_upwards [hmem] with t ht
    exact hB ⟨by linarith [ht.1], ht.2.le⟩
  -- a window about the second parameter that misses what agrees already
  set S := τ.thick M (ρ / 8) i ∪ B with hS
  have hSc : IsClosed S := (τ.isClosed_thick M _ i).union isClosed_Icc
  have hRS : τ.R i ∉ S := by
    rintro (hR | hR)
    · exact (τ.thick_bounds hgap hp.within (by linarith) hR).2 rfl
    · have := hgap.add_le (τ.mem_ends.2 ⟨i, Or.inl rfl⟩) (τ.mem_ends.2 ⟨i, Or.inr rfl⟩) (τ.lt i)
      linarith [hR.2]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl _ hRS
  obtain ⟨w, p₂, q₂, hw, hwr, hp₂, hq₂, hc₂, hd₂, hout, hin⟩ :=
    exists_crossMatch hp₁ hq hgap i hLB.self_of_nhds (Filter.EventuallyEq.deriv_eq hLB) hr
  refine ⟨min (ρ / 8) (w / 2), p₂, q₂, lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans (by linarith), hp₂, hq₂, hc₁.trans _ _ _ hc₂, hd₂, fun t ht => ?_⟩
  have hfix : ∀ t ∈ S, p₂ t = q₂ t := fun t ht => by
    have hfar : w ≤ |t - τ.R i| := by
      by_contra hlt
      exact hball (show t ∈ Metric.ball (τ.R i) r by
        rw [Metric.mem_ball, Real.dist_eq]; linarith [not_le.1 hlt]) ht
    rw [(hout t hfar).1, (hout t hfar).2]
    rcases ht with ht | ht
    · exact hA ht
    · exact hB ht
  rw [τ.thick_succ] at ht
  rcases ht with ht | ht | ht
  · exact hfix t (Or.inl (τ.thick_mono (min_le_left _ _) i ht))
  · exact hfix t (Or.inr ⟨by linarith [ht.1, min_le_left (ρ / 8) (w / 2)],
      by linarith [ht.2, min_le_left (ρ / 8) (w / 2)]⟩)
  · refine hin t (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [ht.1, ht.2, min_le_right (ρ / 8) (w / 2)]

/-- **Matching the tree.**  Two curves of descending diagrams with the same chord ends and signs
are connected to two such curves that agree near the prohibited tree. -/
theorem exists_treeMatch {η₁ η₂ : ℝ} {M₁ M₂ : ℝ} (hp : IsDescPlane τ ε M₁ η₁ p)
    (hq : IsDescPlane τ ε M₂ η₂ q) :
    ∃ (M δ η ρ : ℝ) (p' q' : ℝ → ℝ × ℝ), τ.IsGap M δ ∧ 2 * η < δ ∧ 0 < ρ ∧ ρ ≤ η ∧
      IsDescPlane τ ε M η p' ∧ IsDescPlane τ ε M η q' ∧ Connected τ ε p p' ∧
      Connected τ ε q q' ∧ EqOn p' q' (τ.thick M ρ k) := by
  set M := max M₁ M₂ + 1 with hM
  obtain ⟨δ, hgap⟩ := τ.exists_isGap M
  set η := min (min η₁ η₂) (min 1 (δ / 3)) with hη
  have hη0 : 0 < η :=
    lt_min (lt_min hp.pos hq.pos) (lt_min one_pos (div_pos hgap.1 (by norm_num)))
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : 2 * η < δ := by
    have : η ≤ δ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hgap.1]
  have h1 := le_max_left M₁ M₂
  have h2 := le_max_right M₁ M₂
  have hp' := hp.mono (M' := M) (by linarith) ((min_le_left _ _).trans (min_le_left _ _)) hη0
  have hq' := hq.mono (M' := M) (by linarith) ((min_le_left _ _).trans (min_le_right _ _)) hη0
  have key : ∀ j ≤ k, ∃ (ρ : ℝ) (p' q' : ℝ → ℝ × ℝ), 0 < ρ ∧ ρ ≤ η ∧ IsDescPlane τ ε M η p' ∧
      IsDescPlane τ ε M η q' ∧ Connected τ ε p p' ∧ Connected τ ε q q' ∧
      EqOn p' q' (τ.thick M ρ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨η, p, q, hη0, le_rfl, hp', hq', Relation.EqvGen.refl _, Relation.EqvGen.refl _,
        fun t ht => ?_⟩
      rcases ht with ht | ⟨i, hi, -⟩
      · rw [hp.eq_axis t (le_trans (by linarith) (neg_le_abs t)),
          hq.eq_axis t (le_trans (by linarith) (neg_le_abs t))]
      · exact absurd hi (Nat.not_lt_zero _)
    | succ j ih =>
      intro hj
      obtain ⟨ρ, p', q', hρ, hρη, hp'', hq'', hc, hd, he⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨ρ', p'', q'', hρ', hρη', hp3, hq3, hc', hd', he'⟩ :=
        exists_treeMatch_step hp'' hq'' hgap hηδ ⟨j, hj⟩ hρ hρη he
      exact ⟨ρ', p'', q'', hρ', hρη', hp3, hq3, hc.trans _ _ _ hc', hd.trans _ _ _ hd', he'⟩
  obtain ⟨ρ, p', q', hρ, hρη, hp3, hq3, hc, hd, he⟩ := key k le_rfl
  exact ⟨M, δ, η, ρ, p', q', hgap, hηδ, hρ, hρη, hp3, hq3, hc, hd, he⟩

end Descending
