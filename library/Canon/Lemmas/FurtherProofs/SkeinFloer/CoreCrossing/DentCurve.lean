/-
Curves of a tube moved across its core.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.StrandMoves
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Moving a curve across the core of a tube

## Main definitions and results

* `FurtherProofs.SkeinFloer.dentCurve`: a curve of a tube, moved towards the graph of a dent.
* `FurtherProofs.SkeinFloer.exists_lift_window`: a curve of a three-manifold which runs through a
  tube, lifted to the tube along a window.
* `FurtherProofs.SkeinFloer.exists_clear_box`: clear space about the core of a tube.
-/

open Set TopologicalSpace Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

/-- The amount by which a point with last coordinate `e y` is moved to the dent: it is `1` for
`|y| ≤ 3` and `0` for `|y| ≥ 4`. -/
def dentWeight (y : ℝ) : ℝ :=
  Real.smoothTransition ((16 - y ^ 2) / 7)

/-- The weight is smooth. -/
theorem contDiff_dentWeight : ContDiff ℝ ∞ dentWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- The weight lies between `0` and `1`. -/
theorem dentWeight_mem (y : ℝ) : dentWeight y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight is `1` on `[-3, 3]`. -/
theorem dentWeight_of_abs_le {y : ℝ} (h : |y| ≤ 3) : dentWeight y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := sq_abs y
  have := abs_nonneg y
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-- The weight is `0` outside `(-4, 4)`. -/
theorem dentWeight_of_le_abs {y : ℝ} (h : 4 ≤ |y|) : dentWeight y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := sq_abs y
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)

/-- The curve `P` of space moved, by the amount `u`, towards the graph `x = a * hill (y / e)` in the
plane of the points with first coordinate `t`.  The motion keeps the last coordinate `y`; for
`u = 1` it is complete where `|y| ≤ 3 * e`, and there is none where `|y| ≥ 4 * e`. -/
def dentCurve (P : ℝ → EuclideanSpace ℝ (Fin 3)) (t e a u τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  P τ + (u * dentWeight (P τ 2 / e)) • (!₂[t, a * hill (P τ 2 / e), P τ 2] - P τ)

variable {P : ℝ → EuclideanSpace ℝ (Fin 3)} {t e a u τ : ℝ}

/-- The first coordinate of the moved curve. -/
theorem dentCurve_apply_zero : dentCurve P t e a u τ 0 =
    P τ 0 + u * dentWeight (P τ 2 / e) * (t - P τ 0) := by
  simp [dentCurve]

/-- The second coordinate of the moved curve. -/
theorem dentCurve_apply_one : dentCurve P t e a u τ 1 =
    P τ 1 + u * dentWeight (P τ 2 / e) * (a * hill (P τ 2 / e) - P τ 1) := by
  simp [dentCurve]

/-- The last coordinate does not change. -/
theorem dentCurve_apply_two : dentCurve P t e a u τ 2 = P τ 2 := by
  simp [dentCurve]

/-- The motion starts at the curve `P`. -/
theorem dentCurve_zero : dentCurve P t e a 0 τ = P τ := by
  simp [dentCurve]

/-- The motion ends at the dent. -/
theorem dentCurve_one (he : 0 < e) (h : |P τ 2| ≤ 3 * e) :
    dentCurve P t e a 1 τ = !₂[t, a * hill (P τ 2 / e), P τ 2] := by
  have h1 : |P τ 2 / e| ≤ 3 := by rwa [abs_div, abs_of_pos he, div_le_iff₀ he]
  rw [dentCurve, dentWeight_of_abs_le h1]
  simp

/-- Far from the dent nothing moves. -/
theorem dentCurve_of_le_abs (he : 0 < e) (h : 4 * e ≤ |P τ 2|) : dentCurve P t e a u τ = P τ := by
  have h1 : 4 ≤ |P τ 2 / e| := by rwa [abs_div, abs_of_pos he, le_div_iff₀ he]
  rw [dentCurve, dentWeight_of_le_abs h1]
  simp

/-- Outside the dent the moved curve does not depend on the depth of the dent. -/
theorem dentCurve_congr (he : 0 < e) (h : e ≤ |P τ 2|) (a' : ℝ) :
    dentCurve P t e a u τ = dentCurve P t e a' u τ := by
  have h1 : 1 ≤ |P τ 2 / e| := by rwa [abs_div, abs_of_pos he, one_le_div he]
  simp only [dentCurve, hill_of_one_le h1, mul_zero]

/-- The motion is smooth. -/
theorem contDiff_dentCurve (hP : ContDiff ℝ ∞ P) (t e a : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => dentCurve P t e a p.1 p.2 := by
  have h2 : ContDiff ℝ ∞ fun τ => P τ 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hP
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.2 2 := h2.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun τ =>
      (!₂[t, a * hill (P τ 2 / e), P τ 2] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact contDiff_const
    · exact contDiff_const.mul (contDiff_hill.comp (h2.div_const e))
    · exact h2
  exact (hP.comp contDiff_snd).add
    ((contDiff_fst.mul (contDiff_dentWeight.comp (h3.div_const e))).smul
      ((h4.comp contDiff_snd).sub (hP.comp contDiff_snd)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Lifting a curve to a tube.**  Near a parameter at which the last normal coordinate of a smooth
curve of a three-manifold is regular, the curve lifts to the tube, and the last coordinate of the
lift is strictly monotone. -/
theorem exists_lift_window [IsManifold I ∞ M] (hE : Module.finrank ℝ E = 3)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π tubeLattice) {f : ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) {s₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 3)} (hp : f s₀ = π p₀)
    (htr : deriv (fun s => (tubeNormal π (f s)).2) s₀ ≠ 0) :
    ∃ (P : ℝ → EuclideanSpace ℝ (Fin 3)) (r ε : ℝ), ContDiff ℝ ∞ P ∧ P s₀ = p₀ ∧ 0 < r ∧
      r < 1 / 4 ∧ |ε| = 1 ∧ ∀ τ ∈ Icc (s₀ - 2 * r) (s₀ + 2 * r), f τ = π (P τ) ∧
        0 < ε * deriv (fun τ => P τ 2) τ ∧ ∀ k, |P τ k - p₀ k| ≤ 1 / 8 := by
  have hloc := hπ.isLocalDiffeomorphAt hE p₀
  have hsrc : ∀ᶠ τ in 𝓝 s₀, f τ ∈ hloc.localInverse.source := by
    refine hf.continuous.continuousAt.eventually (hloc.localInverse.open_source.mem_nhds ?_)
    rw [hp]
    exact hloc.localInverse_mem_source
  have hsm : ∀ᶠ τ in 𝓝 s₀, ContDiffAt ℝ ∞ (fun τ => hloc.localInverse (f τ)) τ := by
    filter_upwards [hsrc] with τ hτ
    exact contMDiffAt_iff_contDiffAt.1 ((hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse.open_source.mem_nhds hτ)).comp τ hf.contMDiffAt)
  obtain ⟨P, hP, hPe⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hsm
  have hlift : ∀ᶠ τ in 𝓝 s₀, f τ = π (P τ) := by
    filter_upwards [hsrc, hPe] with τ h1 h2
    rw [h2]
    exact (hloc.localInverse_right_inv h1).symm
  have hP0 : P s₀ = p₀ := by
    refine hPe.self_of_nhds.trans ?_
    beta_reduce
    rw [hp]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hY : deriv (fun τ => P τ 2) s₀ ≠ 0 := by
    have h : (fun s => (tubeNormal π (f s)).2) =ᶠ[𝓝 s₀] fun τ => P τ 2 := by
      filter_upwards [hlift] with τ hτ
      rw [hτ, tubeNormal_apply hπ.2.2.2]
    rwa [h.deriv_eq] at htr
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * deriv (fun τ => P τ 2) s₀ := by
    rcases hY.lt_or_gt with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have hPk : ∀ k : Fin 3, ContDiff ℝ ∞ fun τ => P τ k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hP
  have hev1 : ∀ᶠ τ in 𝓝 s₀, 0 < ε * deriv (fun τ => P τ 2) τ :=
    (continuous_const.mul ((hPk 2).continuous_deriv (by simp))).continuousAt.eventually_const_lt hε0
  have hev2 : ∀ᶠ τ in 𝓝 s₀, ∀ k, |P τ k - p₀ k| ≤ 1 / 8 := by
    refine eventually_all.2 fun k => ?_
    have hc : ContinuousAt (fun τ => |P τ k - p₀ k|) s₀ :=
      ((hPk k).continuous.sub continuous_const).abs.continuousAt
    exact (hc.eventually_lt_const (by simp [hP0])).mono fun τ h => h.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hlift.and hev1).and hev2)
  refine ⟨P, min (δ / 4) (1 / 8), ε, hP, hP0, by positivity,
    (min_le_right _ _).trans_lt (by norm_num), hε, fun τ hτ => ?_⟩
  have h1 := min_le_left (δ / 4) (1 / 8)
  have h2 := hball (y := τ) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2])
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

omit [ChartedSpace H M] in
/-- The cores of the bands `h i`, without the piece of the core of `h i₀` along a window, form a
compact set. -/
theorem isCompact_farCore {n : ℕ} {h : Fin n → ℝ × ℝ → M} (hcont : ∀ i, Continuous (h i))
    (hper : ∀ i s t, h i (s + 1, t) = h i (s, t)) (i₀ : Fin n) (α β : ℝ) :
    IsCompact {x | ∃ (i : Fin n) (τ : ℝ), (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo α β) ∧
      h i (τ, 0) = x} := by
  have hcl : ∀ i, IsClosed {τ : ℝ | i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo α β} := fun i => by
    by_cases hi : i = i₀
    · have e : {τ : ℝ | i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo α β} =
          ⋂ k : ℤ, (fun τ : ℝ => τ + (k : ℝ)) ⁻¹' (Ioo α β)ᶜ := by
        ext τ
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff]
        exact ⟨fun h => h.resolve_left (not_not.2 hi), Or.inr⟩
      rw [e]
      exact isClosed_iInter fun k => isOpen_Ioo.isClosed_compl.preimage (by fun_prop)
    · simp [hi]
  have hU := isCompact_iUnion fun i => ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
    (hcl i)).image ((hcont i).comp (by fun_prop : Continuous fun τ : ℝ => (τ, (0 : ℝ))))
  convert hU using 1
  ext x
  simp only [mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq, comp_apply]
  constructor
  · rintro ⟨i, τ, hf, rfl⟩
    refine ⟨i, Int.fract τ, ⟨⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩,
      hf.imp id fun hk k => ?_⟩, ?_⟩
    · have h1 := hk (k - ⌊τ⌋)
      rw [Int.fract]
      push_cast at h1
      rwa [show τ - (⌊τ⌋ : ℝ) + k = τ + ((k : ℝ) - ⌊τ⌋) by ring]
    · have h1 := apply_add_int_of_periodic (hper i) ⌊τ⌋ (Int.fract τ) 0
      rwa [Int.fract_add_floor, eq_comm] at h1
  · rintro ⟨i, τ, ⟨-, hf⟩, rfl⟩
    exact ⟨i, τ, hf, rfl⟩

/-- **Clear space about the core of a tube.**  A compact set which misses the core of the tube `π`
and the segment from the core to the point `(t₀, x₀, 0)` has a neighbourhood which misses a tube
about the core and a box about the segment. -/
theorem exists_clear_box [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π tubeLattice) {C : Set M} (hC : IsCompact C) {t₀ x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (h1 : ∀ x ∈ Icc 0 x₀, π !₂[t₀, x, 0] ∉ C) (h2 : ∀ t, π !₂[t, 0, 0] ∉ C) :
    ∃ (d : ℝ) (O : Set M), 0 < d ∧ IsOpen O ∧ C ⊆ O ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - t₀| ≤ d → p 1 ∈ Icc (-d) (x₀ + d) → |p 2| ≤ d →
        π p ∉ O) ∧ ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ d → |p 2| ≤ d → π p ∉ O := by
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun x : ℝ => !₂[t₀, x, 0]) '' Icc 0 x₀ ∪ (fun t : ℝ => !₂[t, 0, 0]) '' Icc 0 1 with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)
    · fun_prop
    · fun_prop
  have hdis : Disjoint C (π '' K) := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨p, hp | hp, rfl⟩
    · obtain ⟨x, hx', rfl⟩ := hp
      exact h1 x hx' hx
    · obtain ⟨t, -, rfl⟩ := hp
      exact h2 t hx
  obtain ⟨O, O', hO, hO', hCO, hKO', hOO'⟩ :=
    SeparatedNhds.of_isCompact_isCompact hC (hKc.image hπ.1.continuous) hdis
  obtain ⟨δ, hδ, hth⟩ := hKc.exists_thickening_subset_open (hO'.preimage hπ.1.continuous)
    (image_subset_iff.1 hKO')
  have key : ∀ p : EuclideanSpace ℝ (Fin 3), ∀ q ∈ K, (∀ k, |p k - q k| ≤ δ / 3) → π p ∉ O := by
    intro p q hq hpq hp
    refine disjoint_left.1 hOO' hp (hth (Metric.mem_thickening_iff.2 ⟨q, hq, ?_⟩))
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
    have h3 : ∀ k, dist (p k) (q k) ^ 2 ≤ (δ / 3) ^ 2 := fun k => by
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpq k) 2
    nlinarith [h3 0, h3 1, h3 2]
  refine ⟨δ / 3, O, by positivity, hO, hCO, fun p hp0 hp1 hp2 => ?_, fun p hp1 hp2 => ?_⟩
  · refine key p !₂[t₀, max 0 (min x₀ (p 1)), 0]
      (Or.inl ⟨_, ⟨le_max_left _ _, ?_⟩, rfl⟩) fun k => ?_
    · exact max_le hx₀ (min_le_left _ _)
    · fin_cases k
      · exact hp0
      · show |p 1 - max 0 (min x₀ (p 1))| ≤ δ / 3
        rcases le_total (p 1) 0 with h3 | h3
        · rw [min_eq_right (h3.trans hx₀), max_eq_left h3, abs_le]
          constructor <;> linarith [hp1.1]
        · rcases le_total (p 1) x₀ with h4 | h4
          · rw [min_eq_right h4, max_eq_right h3, sub_self, abs_zero]
            positivity
          · rw [min_eq_left h4, max_eq_right hx₀, abs_le]
            constructor <;> linarith [hp1.2]
      · simpa using hp2
  · set p' : EuclideanSpace ℝ (Fin 3) := p + (-⌊p 0⌋) • EuclideanSpace.single 0 1 with hp'
    have h3 : π p = π p' := (hπ.2.2.2 _ _).2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨⌊p 0⌋, by rw [hp', neg_smul]; abel⟩)
    rw [h3]
    refine key p' !₂[Int.fract (p 0), 0, 0]
      (Or.inr ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩) fun k => ?_
    fin_cases k
    · have h4 : p' 0 = p 0 + -(⌊p 0⌋ : ℝ) := by simp [hp']
      show |p' 0 - Int.fract (p 0)| ≤ δ / 3
      rw [h4, ← Int.self_sub_floor, sub_eq_add_neg (p 0), sub_self, abs_zero]
      positivity
    · simpa [hp'] using hp1
    · simpa [hp'] using hp2

end FurtherProofs.SkeinFloer
