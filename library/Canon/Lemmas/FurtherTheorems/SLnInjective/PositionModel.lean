/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionDescent

/-!
# Standard position of webs over the half-space

A web over the open half-space which near the boundary plane consists of straight strands through
the ports is isotopic, with compact support, to one with all vertices at the bottom and the rest in
a bounded region.

## Main results

* `FurtherTheorems.SLnInjective.exists_forall_bottom`: all vertices can be brought to the bottom.
* `FurtherTheorems.SLnInjective.HasBottom.exists_squeeze`: the web can be squeezed.
* `FurtherTheorems.SLnInjective.HasBottom.exists_standard`: standard position.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {A : Set (TangentPair (𝓡 3) Space)} {V : Set Space}
  {w : Fin 3 → List Bool} {v : List Bool} {c : ℝ}

/-- A vertex above the bottom part can be brought to the bottom. -/
theorem HasBottom.exists_append (hA : IsHalfWeb n A V) (h : HasBottom n w v 1 A V) {p : Space}
    (hp : p ∈ V) (hp1 : 1 ≤ p 0) :
    ∃ A' V' b, IsMoved A V A' V' ∧ HasBottom n w (v ++ [b]) (1 / 4) A' V' := by
  obtain ⟨A₁, V₁, hm, hB, b, y, z, r, hy, hz, hq, hfan, hcol⟩ :=
    h.exists_fan hA hp hp1 (vertexPlace v.length)
  obtain ⟨Θ, hΘ, hfr, hV⟩ := exists_descent (hm.isHalfWeb hA) hy hz hq hfan hcol (by
    rintro _ ⟨x, hx, rfl⟩ h2
    exact le_of_mem_bottomPicture (hB.frames.subset ⟨hx, h2⟩).1)
  refine ⟨_, _, b, hm.trans ⟨Θ, hΘ, rfl, rfl⟩, ?_, ?_, by norm_num, .inr (by norm_num)⟩
  · rw [hfr, bottomPicture_append]
    ext x
    constructor
    · rintro ⟨hx | hx, h4⟩
      · have h1 := hB.frames.subset ⟨hx, lt_trans (show x.1 0 < 1 / 4 from h4) (by norm_num)⟩
        exact ⟨.inl h1.1, h1.2.1, h4⟩
      · refine ⟨.inr hx, ?_, h4⟩
        rw [oriented_upFan] at hx
        obtain ⟨j, hx⟩ := mem_iUnion.1 hx
        obtain ⟨t, hx⟩ := mem_iUnion.1 hx
        rw [fst_of_mem_upRay hx]
        exact lt_of_lt_of_le (by norm_num) (show (1 / 16 : ℝ) ≤ t from t.2)
    · rintro ⟨hx | hx, h0, h4⟩
      · exact ⟨.inl (hB.frames.symm.subset ⟨hx, h0, h4.trans (by norm_num)⟩).1, h4⟩
      · exact ⟨.inr hx, h4⟩
  · rw [hV, bottomVertices_append, ← hB.vertices]
    congr 1
    ext p
    constructor
    · rintro ⟨hp, h4⟩
      exact ⟨hp, lt_trans (show p 0 < 1 / 4 from h4) (by norm_num)⟩
    · rintro ⟨hp, h2⟩
      refine ⟨hp, ?_⟩
      obtain ⟨i, -, rfl⟩ := hB.vertices.subset ⟨hp, h2⟩
      show (1 / 16 : ℝ) < 1 / 4
      norm_num

/-- The number of vertices of the picture at the bottom. -/
theorem ncard_bottomVertices (v : List Bool) : (bottomVertices v).ncard = v.length := by
  have h1 : bottomVertices v =
      (fun i : ℕ => (!₂[1 / 16, vertexPlace i, 0] : Space)) '' (Finset.range v.length : Set ℕ) := by
    ext p
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by simpa using hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by simpa using hi, rfl⟩
  rw [h1, ncard_image_of_injective _ fun i j hij => ?_, ncard_coe_finset, Finset.card_range]
  have h2 : vertexPlace i = vertexPlace j := congrArg (fun p : Space => p 1) hij
  simp only [vertexPlace] at h2
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- **All vertices can be brought to the bottom.** -/
theorem exists_forall_bottom (w : Fin 3 → List Bool) (k : ℕ) :
    ∀ {A : Set (TangentPair (𝓡 3) Space)} {V : Set Space} {v : List Bool} {c : ℝ}, IsHalfWeb n A V →
      HasBottom n w v c A V → V.ncard = v.length + k →
        ∃ A' V' v', IsMoved A V A' V' ∧ HasBottom n w v' 1 A' V' ∧ V' = bottomVertices v' := by
  induction k with
  | zero =>
    intro A V v c hA h hk
    obtain ⟨A', V', hm, h'⟩ := h.exists_raise hA
    refine ⟨A', V', v, hm, h', (eq_of_subset_of_ncard_le
      (h'.vertices.symm.subset.trans inter_subset_left) ?_ (hm.isHalfWeb hA).finite).symm⟩
    rw [hm.ncard, hk, ncard_bottomVertices]
    exact le_rfl
  | succ k ih =>
    intro A V v c hA h hk
    obtain ⟨A', V', hm, h'⟩ := h.exists_raise hA
    obtain ⟨p, hp, hp1⟩ : ∃ p ∈ V', 1 ≤ p 0 := by
      by_contra! hc
      have h1 := ncard_bottomVertices v
      rw [← h'.vertices, inter_eq_left.2 (show V' ⊆ {p : Space | p 0 < 1} from fun p hp => hc p hp),
         hm.ncard, hk] at h1
      omega
    obtain ⟨A₁, V₁, b, hm₁, h₁⟩ := h'.exists_append (hm.isHalfWeb hA) hp hp1
    obtain ⟨A₂, V₂, v₂, hm₂, h₂, hV₂⟩ := ih (hm₁.isHalfWeb (hm.isHalfWeb hA)) h₁ (by
      rw [hm₁.ncard, hm.ncard, hk, List.length_append, List.length_singleton]
      omega)
    exact ⟨A₂, V₂, v₂, (hm.trans hm₁).trans hm₂, h₂, hV₂⟩

/-- The points of the picture at the bottom. -/
theorem eq_zero_of_mem_bottomPicture {x : TangentPair (𝓡 3) Space} (hx : x ∈ bottomPicture n w v) :
    x.1 2 = 0 ∧ x.1 1 < 3 := by
  rcases hx with hx | hx
  · obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    rw [oriented_upLine] at hx
    obtain ⟨t, hx⟩ := mem_iUnion.1 hx
    rw [fst_of_mem_upRay hx]
    refine ⟨rfl, ?_⟩
    have h1 := abs_le.1 (abs_strandPos_le j)
    have h2 : portPlace k ≤ 2 := by
      fin_cases k <;> norm_num [portPlace]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, strandPlace]
    linarith
  · obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    rw [oriented_upFan] at hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, hx⟩ := mem_iUnion.1 hx
    rw [fst_of_mem_upRay hx]
    refine ⟨rfl, ?_⟩
    have h2 : |fan (16 * t - 1)| ≤ 1 := abs_fan_le (by linarith [show (1 / 16 : ℝ) ≤ t from t.2])
    have h3 : |strandPos n j * fan (16 * t - 1)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_strandPos_le j) (abs_nonneg _) h2
    have h4 := Nat.cast_nonneg (α := ℝ) (i : ℕ)
    have h5 := abs_le.1 h3
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, fanGraph, vertexPlace]
    linarith

/-- **The web can be squeezed** into the region `|x₂| < 1`, `x₁ < 3`. -/
theorem HasBottom.exists_squeeze (hA : IsHalfWeb n A V) (h : HasBottom n w v 1 A V) :
    ∃ Θ, IsSupportedFamily {p : Space | 1 / 4 < p 0} Θ ∧
      ∀ p ∈ Sigma.fst '' A, |Θ 1 p 2| < 1 ∧ Θ 1 p 1 < 3 := by
  have hK := hA.isCompact (1 / 4) (by norm_num)
  obtain ⟨M, hM0, hM⟩ := hK.isBounded.exists_pos_norm_le
  have hc : Continuous fun p : Space => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous
  have h01 : (3 / 8 : ℝ) < 1 / 2 := by norm_num
  let σ : ℝ → ℝ := step (3 / 8) (1 / 2)
  have hσ : ContDiff ℝ ∞ (uncurry fun _ x : ℝ => σ x) := (contDiff_step _ _).comp contDiff_snd
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => Real.smoothTransition.nonneg _
  have hσ1 : ∀ x, σ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  let η : ℝ := M / (M + 1)
  have hη : 0 < η ∧ η < 1 := ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  let α : ℝ → ℝ → ℝ := fun s x => -(s * M * σ x)
  let δ : ℝ → ℝ → ℝ := fun s x => 1 - s * η * σ x
  have hs : ContDiff ℝ ∞ (uncurry fun s _ : ℝ => s) := contDiff_fst
  have hδpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, 0 < δ s x := fun s hs x => by
    have h1 := mul_le_of_le_one_left hη.1.le hs.2
    have h2 := mul_le_of_le_one_right (mul_nonneg hs.1 hη.1.le) (hσ1 x)
    show 0 < 1 - s * η * σ x
    linarith [hη.2]
  have hfix : ∀ s, ∀ p ∈ {p : Space | p 0 < 3 / 8} ∩ univ,
      fibreMap (fun x => x) (α s) (fun _ => 1) (fun _ => 0) (δ s) p = p := fun s p hp => by
    have h0 : σ (p 0) = 0 := step_of_le h01 (show p 0 < 3 / 8 from hp.1).le
    ext i
    fin_cases i <;> simp [fibreMap, α, δ, h0]
  obtain ⟨Θ, hΘ, hΘK⟩ := exists_family_fibreMap (μ := fun _ x => x) (α := α) (β := fun _ _ => 1)
    (γ := fun _ _ => 0) (δ := δ) contDiff_snd ((hs.mul contDiff_const).mul hσ).neg
    contDiff_const contDiff_const (contDiff_const.sub ((hs.mul contDiff_const).mul hσ))
    (fun s hs x => ⟨by simp, one_pos, hδpos s hs x⟩) hK isOpen_univ (subset_univ _)
    (fun p _ => by ext i; fin_cases i <;> simp [fibreMap, α, δ])
    (isOpen_lt continuous_const hc : IsOpen {p : Space | 1 / 4 < p 0})
    (isOpen_lt hc continuous_const : IsOpen {p : Space | p 0 < 3 / 8}) hfix (fun s hs p hp => by
      rcases lt_or_ge (p 0) (3 / 8) with h2 | h2
      · exact .inr h2
      · exact .inl (show (1 / 4 : ℝ) < p 0 by linarith))
  refine ⟨Θ, hΘ, fun p hp => ?_⟩
  have hzone : p 0 < 1 → p 2 = 0 ∧ p 1 < 3 := fun h1 => by
    obtain ⟨x, hx, rfl⟩ := hp
    exact eq_zero_of_mem_bottomPicture (h.frames.subset ⟨hx, h1⟩).1
  rcases lt_or_ge (p 0) (1 / 4) with h4 | h4
  · rw [hΘ.eq_of_notMem 1 fun h => lt_asymm h h4]
    obtain ⟨h1, h2⟩ := hzone (by linarith)
    exact ⟨by simp [h1], h2⟩
  · rw [(hΘK.filter_mono (nhds_le_nhdsSet (show p ∈ _ ∩ _ from ⟨hp, h4⟩))).self_of_nhds]
    show |0 + (1 - 1 * η * σ (p 0)) * p 2| < 1 ∧ -(1 * M * σ (p 0)) + 1 * p 1 < 3
    rcases lt_or_ge (p 0) 1 with h5 | h5
    · obtain ⟨h1, h2⟩ := hzone h5
      have := mul_nonneg hM0.le (hσ0 (p 0))
      exact ⟨by simp [h1], by linarith⟩
    · have h6 := hM p ⟨hp, h4⟩
      have h7 := (PiLp.norm_apply_le p 2).trans h6
      have h8 := (le_abs_self _).trans ((PiLp.norm_apply_le p 1).trans h6)
      rw [show σ (p 0) = 1 from step_of_ge h01 (by linarith)]
      refine ⟨?_, by linarith⟩
      have h9 : 0 + (1 - 1 * η * 1) * p 2 = p 2 / (M + 1) := by
        simp only [η]
        field_simp
        ring
      rw [h9, abs_div, abs_of_pos (show 0 < M + 1 by linarith), div_lt_one (by linarith)]
      exact lt_of_le_of_lt h7 (by linarith)

/-- **Webs over the half-space have a standard position**: a web which near the boundary plane
consists of straight strands through the ports is isotopic to one with all vertices at the bottom,
in the region `|x₂| < 1`, `x₁ < 3`. -/
theorem HasBottom.exists_standard (hA : IsHalfWeb n A V) (h : HasBottom n w [] c A V) :
    ∃ v A' V', IsMoved A V A' V' ∧ HasBottom n w v (1 / 4) A' V' ∧ V' = bottomVertices v ∧
      ∀ p ∈ Sigma.fst '' A', |p 2| < 1 ∧ p 1 < 3 := by
  obtain ⟨A₁, V₁, v, hm, h₁, hV₁⟩ := exists_forall_bottom w V.ncard hA h (by simp)
  obtain ⟨Θ, hΘ, hreg⟩ := h₁.exists_squeeze (hm.isHalfWeb hA)
  refine ⟨v, _, _, hm.trans ⟨Θ, hΘ.mono fun p hp => ?_, rfl, rfl⟩,
    h₁.image (by norm_num) (by norm_num) hΘ, ?_, ?_⟩
  · exact lt_trans (by norm_num) (show (1 / 4 : ℝ) < p 0 from hp)
  · rw [hV₁]
    have hid : ∀ p ∈ bottomVertices v, Θ 1 p = p := by
      rintro _ ⟨i, -, rfl⟩
      refine hΘ.eq_of_notMem 1 fun h => ?_
      have : (1 / 4 : ℝ) < 1 / 16 := h
      norm_num at this
    rw [image_congr hid, image_id']
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hreg x.1 (mem_image_of_mem _ hx)

end FurtherTheorems.SLnInjective
