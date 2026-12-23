/-
A connected part of the level of a map to the circle, away from a side.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context

/-!
# Connected parts of a level

Let a map `E` to the circle turn outside a side, and let its level `-1` there be connected.  Then
everything in the level at a given distance from the side lies in a connected relatively open part
that keeps a smaller distance.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.exists_isPreconnected`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {E : N → ℂ}

/-- Near a point where a function has a differential its level is connected. -/
theorem exists_isPreconnected_level {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : N}
    (hx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {U : Set N} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ {y | f y = f x}) := by
  obtain ⟨φ, -, hxφ, hφU, hφ⟩ :=
    Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hU hxU hf.contMDiffOn hx
  obtain ⟨r, hr, hrφ⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hxφ)
  refine ⟨φ.symm '' Metric.ball (φ x) r, ?_, φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    hrφ, ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hxφ⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hφU (φ.map_target (hrφ hz))
  have h1 : φ.symm '' Metric.ball (φ x) r ∩ {y | f y = f x} =
      φ.symm '' (Metric.ball (φ x) r ∩ {z | z 0 = f x}) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      have := hφ _ (φ.map_target (hrφ hz))
      rw [φ.right_inv (hrφ hz)] at this
      exact this.trans hy
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      have := hφ _ (φ.map_target (hrφ hz))
      rw [φ.right_inv (hrφ hz)] at this
      exact this.symm.trans hz0
  rw [h1]
  have h2 : Convex ℝ {z : EuclideanSpace ℝ (Fin 3) | z 0 = f x} := by
    intro z hz w hw a b ha hb hab
    show a * z 0 + b * w 0 = f x
    rw [show z 0 = f x from hz, show w 0 = f x from hw, ← add_mul, hab, one_mul]
  exact ((convex_ball _ _).inter h2).isPreconnected.image _
    (φ.continuousOn_symm.mono fun z hz => hrφ hz.1)

variable [CompactSpace N]

/-- **A connected part of the level.** -/
theorem TurnsOutside.exists_isPreconnected (hE : TurnsOutside h E)
    (hA : IsPreconnected {x | h x < 0 ∧ E x = -1}) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set N, ∃ δ > 0, IsOpen W ∧ (∀ x ∈ W, h x < -δ) ∧ IsPreconnected (W ∩ {x | E x = -1}) ∧
      ∀ x, h x ≤ -ε → E x = -1 → x ∈ W := by
  have hh := hE.isCompactSide.contMDiff.continuous
  have hEc := hE.contMDiff.continuous
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hE.contMDiff
  -- parts that contain a given point, and their unions
  let Q : Set N → ℝ → Prop := fun W δ => 0 < δ ∧ IsOpen W ∧ (∀ x ∈ W, h x < -δ) ∧
    IsPreconnected (W ∩ {x | E x = -1})
  have hQ : ∀ {W W' δ δ'} x, E x = -1 → x ∈ W → x ∈ W' → Q W δ → Q W' δ' →
      Q (W ∪ W') (min δ δ') := fun {W W' δ δ'} x hx h1 h2 h3 h4 => by
    refine ⟨lt_min h3.1 h4.1, h3.2.1.union h4.2.1, ?_, ?_⟩
    · rintro y (hy | hy)
      · exact (h3.2.2.1 y hy).trans_le (neg_le_neg (min_le_left _ _))
      · exact (h4.2.2.1 y hy).trans_le (neg_le_neg (min_le_right _ _))
    · rw [union_inter_distrib_right]
      exact h3.2.2.2.union x ⟨h1, hx⟩ ⟨h2, hx⟩ h4.2.2.2
  have hloc : ∀ x, h x < 0 → E x = -1 → ∃ W δ, Q W δ ∧ x ∈ W := fun x hx hx1 => by
    have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (E y).im) x ≠ 0 := fun h0 => by
      obtain ⟨v, hv, -⟩ := hE.exists_turn x hx.le
      have h1 : rateAlong (fun _ => v) (fun y => (E y).im) x = 0 := by
        rw [rateAlong, h0]
        rfl
      rw [turnRate, h1, hx1] at hv
      simp at hv
    obtain ⟨W, hWU, hW, hxW, hWc⟩ := exists_isPreconnected_level him hd
      (U := {y | h y < h x / 2} ∩ {y | (E y).re < 0})
      ((isOpen_lt hh continuous_const).inter
        (isOpen_lt (Complex.continuous_re.comp hEc) continuous_const))
      ⟨by simp only [mem_ofPred_eq]; linarith, by simp [hx1]⟩
    refine ⟨W, -(h x / 2), ⟨by linarith, hW, fun y hy => by simpa using (hWU hy).1, ?_⟩, hxW⟩
    convert hWc using 1
    ext y
    refine and_congr_right fun hy => ?_
    have hy1 : (E y).re < 0 := (hWU hy).2
    show E y = -1 ↔ (E y).im = (E x).im
    rw [hx1]
    constructor
    · intro h1
      rw [h1]
    · intro h1
      rw [Complex.neg_im, Complex.one_im, neg_zero] at h1
      have h2 : (E y).re * (E y).re + (E y).im * (E y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hE.norm_eq_one, one_pow]
      refine Complex.ext ?_ (by simpa using h1)
      rw [h1] at h2
      simp only [Complex.neg_re, Complex.one_re]
      nlinarith
  have hP : ∀ x y, (h x < 0 ∧ E x = -1) → (h y < 0 ∧ E y = -1) →
      ∃ W δ, Q W δ ∧ x ∈ W ∧ y ∈ W := fun x y hx hy => by
    refine hA.induction₂ (fun x y => ∃ W δ, Q W δ ∧ x ∈ W ∧ y ∈ W) (fun x hx => ?_)
      (fun x y z _ hy _ => ?_) (fun x y _ _ => ?_) hx hy
    · obtain ⟨W, δ, h1, h2⟩ := hloc x hx.1 hx.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.2.1.mem_nhds h2)] with y hy
      exact ⟨W, δ, h1, h2, hy⟩
    · rintro ⟨W, δ, h1, h2, h3⟩ ⟨W', δ', h1', h2', h3'⟩
      exact ⟨_, _, hQ y hy.2 h3 h2' h1 h1', Or.inl h2, Or.inr h3'⟩
    · rintro ⟨W, δ, h1, h2, h3⟩
      exact ⟨W, δ, h1, h3, h2⟩
  -- a compact part of the level is covered by one of them
  set K : Set N := {x | h x ≤ -ε ∧ E x = -1}
  have hK : IsCompact K :=
    ((isClosed_le hh continuous_const).inter (isClosed_eq hEc continuous_const)).isCompact
  rcases K.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨∅, 1, one_pos, isOpen_empty, fun x hx => hx.elim, by simp [isPreconnected_empty],
      fun x h1 h2 => (h0.subset ⟨h1, h2⟩ : x ∈ ∅)⟩
  have hK0 : ∀ x ∈ K, h x < 0 ∧ E x = -1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨W, δ, ⟨hδ, hW, hW1, hW2⟩, -, hKW⟩ := hK.induction_on
    (p := fun s => ∃ W δ, Q W δ ∧ x₀ ∈ W ∧ s ⊆ W) (by
      obtain ⟨W, δ, h1, h2⟩ := hloc x₀ (hK0 x₀ hx₀).1 (hK0 x₀ hx₀).2
      exact ⟨W, δ, h1, h2, empty_subset _⟩)
    (fun s t hst ⟨W, δ, h1, h2, h3⟩ => ⟨W, δ, h1, h2, hst.trans h3⟩)
    (fun s t ⟨W, δ, h1, h2, h3⟩ ⟨W', δ', h1', h2', h3'⟩ =>
      ⟨_, _, hQ x₀ hx₀.2 h2 h2' h1 h1', Or.inl h2, union_subset_union h3 h3'⟩)
    fun x hx => by
      obtain ⟨W, δ, h1, h2, h3⟩ := hP x₀ x (hK0 x₀ hx₀) (hK0 x hx)
      exact ⟨W, mem_nhdsWithin_of_mem_nhds (h1.2.1.mem_nhds h3), W, δ, h1, h2, Subset.rfl⟩
  exact ⟨W, δ, hδ, hW, hW1, hW2, fun x h1 h2 => hKW ⟨h1, h2⟩⟩

end FurtherProofs.PropertyP

end
