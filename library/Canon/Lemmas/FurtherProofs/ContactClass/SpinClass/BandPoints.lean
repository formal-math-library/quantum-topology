/-
The places of the bands of an open book: far from the binding, at the crossings, and the basepoint.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram

/-!
# Points of the bands

The bands of the strips for two half turns of the pages agree but on the turned strips far from the
binding.  The lines of the bands miss the basepoint, and the lines off the circles also miss the
points of the distinguished generator.

## Main results

* `FurtherProofs.ContactClass.turnBand_eventuallyEq_or`: two half turns.
* `FurtherProofs.ContactClass.turnBand_ne_basepoint`: the basepoint.
* `FurtherProofs.ContactClass.eq_zero_of_turnBand_eq`: the crossings.
-/

open Set Function Filter FarFloer.Contact
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {κ : Type*} {θ : M → ℂ} {T : Knot.Tube L} {δ : ℝ}
  {F : κ → ℝ × ℝ → M} {K K' : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- Two half turns agree on the straight parts of the strips. -/
theorem turn_eq_turn (h : IsStripSystem θ T δ F) (hK : IsHalfTurn θ T K) (hK' : IsHalfTurn θ T K')
    (i : κ) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h1 : p.1 < δ ∨ 1 - δ < p.1) :
    K (F i p) = K' (F i p) := by
  have key : ∀ (j : Fin n) (t k s : ℝ), 0 < k → k ≤ 1 → s ∈ Icc (0 : ℝ) 1 →
      K (T j (t, ((-(k * s) : ℝ) : ℂ))) = K' (T j (t, ((-(k * s) : ℝ) : ℂ))) := by
    intro j t k s hk hk1 hs
    have h2 : ‖((-(k * s) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hk.le hs.1)]
      exact mul_le_one₀ hk1 hs.1 hs.2
    exact (hK.tube j (t, _) h2).trans (hK'.tube j (t, _) h2).symm
  rcases h1 with h1 | h1
  · obtain ⟨j, t, c, k, -, hk, hk1, he⟩ := h.exists_end_zero i
    rw [show p = (p.1, p.2) from rfl, he p.1 ⟨hp.1.1, h1.le⟩ p.2 hp.2]
    exact key _ _ _ _ hk hk1 hp.1
  · obtain ⟨j, t, c, k, -, hk, hk1, he⟩ := h.exists_end_one i
    rw [show p = (p.1, p.2) from rfl, he p.1 ⟨h1.le, hp.1.2⟩ p.2 hp.2]
    exact key _ _ _ _ hk hk1 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩

/-- **Two half turns** give lines that agree near an angle or run far from the binding. -/
theorem turnBand_eventuallyEq_or (h : IsStripSystem θ T δ F) (hK : IsHalfTurn θ T K)
    (hK' : IsHalfTurn θ T K') (i : κ) (x v : ℝ) :
    (fun t => turnBand (F i) K' (t, v)) =ᶠ[𝓝 x] (fun t => turnBand (F i) K (t, v)) ∨
      turnBand (F i) K (x, v) ∈ K '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)) ∧
        turnBand (F i) K' (x, v) ∈ K' '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)) := by
  have hs : Continuous fun t => Real.arccos (Real.cos t) / π := by fun_prop
  by_cases hx : 0 < Real.sin x ∨ Real.arccos (Real.cos x) / π < δ ∨
      1 - δ < Real.arccos (Real.cos x) / π
  · left
    have ho : IsOpen {t | 0 < Real.sin t ∨ Real.arccos (Real.cos t) / π < δ ∨
        1 - δ < Real.arccos (Real.cos t) / π} :=
      (isOpen_lt continuous_const Real.continuous_sin).union
        ((isOpen_lt hs continuous_const).union (isOpen_lt continuous_const hs))
    filter_upwards [ho.mem_nhds hx] with t ht
    simp only [turnBand]
    split_ifs with h0
    · rfl
    · exact turn_eq_turn h hK' hK i (mem_box (t, v)) (ht.resolve_left fun h => h0 h.le)
  · right
    simp only [not_or, not_lt] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have h0 : ¬ 0 ≤ Real.sin x := fun h4 => by
      have hpos := h.pos
      rcases Real.sin_eq_zero_iff_cos_eq.1 (le_antisymm h1 h4) with e | e
      · rw [e, Real.arccos_one, zero_div] at h2
        linarith
      · rw [e, Real.arccos_neg_one, div_self Real.pi_ne_zero] at h3
        linarith
    have hmem := mem_image_of_mem (F i) (x := (Real.arccos (Real.cos x) / π, stripHeight v))
      (show _ ∈ Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1 from ⟨⟨h2, h3⟩, (mem_box (x, v)).2⟩)
    rw [turnBand, turnBand, if_neg h0, if_neg h0]
    exact ⟨mem_image_of_mem K hmem, mem_image_of_mem K' hmem⟩

/-- The turned strips far from the binding are compact. -/
theorem isCompact_turned (h : IsStripSystem θ T δ F) (K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (i : κ) :
    IsCompact (K '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1))) :=
  ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((h.continuousOn i).mono
    (prod_mono_left (Icc_subset_Icc h.pos.le (by linarith [h.pos]))))).image K.continuous

/-- They lie in the page of angle `0`. -/
theorem turned_subset (h : IsStripSystem θ T δ F) (hK : IsHalfTurn θ T K) (i : κ) :
    K '' (F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)) ⊆ {q | q ∉ ⋃ i, range (L i) ∧ θ q = 1} := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hpos := h.pos
  obtain ⟨h1, h2⟩ := h.mem_page i p ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  exact ⟨hK.notMem _ h2, hK.angle _ h2 h1⟩

/-- **The lines miss the basepoint.** -/
theorem turnBand_ne_basepoint (h : IsStripSystem θ T δ F) (hK : IsHalfTurn θ T K) {z : M}
    (hz : z ∈ ({q | θ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (i : κ) {p : ℝ × ℝ} (hp : |p.2| < 1) : turnBand (F i) K p ≠ z := by
  rintro rfl
  rcases turnBand_mem h hK i p with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, -, h1⟩
  · exact hz.1.2 h1
  · refine hz.2 (mem_iUnion.2 ⟨i, _, ⟨(mem_box p).1, ?_⟩, (if_pos h1.le).symm⟩)
    obtain ⟨h2, h3⟩ := abs_lt.1 (abs_stripHeight_lt_half hp)
    exact ⟨by linarith, h3.le⟩
  · have h2 : θ (turnBand (F i) K p) = -1 := hz.1.1
    rw [h1] at h2
    norm_num [Complex.ext_iff] at h2

/-- **The lines off the circles miss the crossings** of the climbing with the level arcs. -/
theorem eq_zero_of_turnBand_eq (h : IsStripSystem θ T δ F) (hK : IsHalfTurn θ T K) {c : ℝ}
    (hc : |c| < 1 / 4) {k f : ℝ → ℝ} (hk : Injective k) (hk0 : k 0 = c)
    (hf : ∀ t, k (f t) = -Real.cos t / 2) {i j : κ} {t l e : ℝ}
    (he : turnBand (F i) K (t, k (l * f t + e)) = F j (crossTime c, stripHeight c)) : e = 0 := by
  have hct : crossTime c ∈ Icc (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec hc).2.1.le (mem_image_of_mem _ (by norm_num))
  obtain ⟨-, h1, m, hm⟩ := turnBand_injective h hK (he.trans (turnBand_pi_mul h hK j hct c).1.symm)
  have h2 : f t = 0 := hk (by
    rw [hf, hk0, show t = π * crossTime c + m * (2 * π) by linarith [hm],
      Real.cos_add_int_mul_two_pi]
    exact strictMono_stripHeight.injective (climb_crossTime hc))
  have h3 := hk (h1.trans hk0.symm)
  rwa [h2, mul_zero, zero_add] at h3

end FurtherProofs.ContactClass
