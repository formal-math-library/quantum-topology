/-
Curves that tend to cylinders, and the rates at the ends of discs that converge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearDiscs

/-!
# Ends of curves

Discs that converge at all points become near their limit with their derivatives, at each end and at
the rate of the setting, after dilations about the punctures that tend to the identity.

## Main definitions

* `KnotContact.Gluing.HasCylinderAt 𝒯 L R V i x f`: curves that tend to a cylinder at a puncture.
* `KnotContact.Gluing.HasCylinderAtTop 𝒯 L R V i f`: curves that tend to one at infinity.

## Main results

* `KnotContact.Compactness.TendstoDisc.exists_rate`,
  `KnotContact.Compactness.TendstoDisc.exists_rate_top`: the rates.
-/

open Set Filter Topology Metric Bornology Asymptotics

namespace KnotContact.Gluing

open Compactness (Cylinders IsBoundedCurve IsEndDisc IsSetting Target TendstoDisc isOpen_forall_ne
  relDist)

variable {ι κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {i : ι} {x : ℝ}
  {f : ℂ → Phase}

/-- Near the real point `x` the map `f` is a curve that tends to a translate of the cylinder `i`. -/
def HasCylinderAt (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (i : ι) (x : ℝ)
    (f : ℂ → Phase) : Prop :=
  ∃ T ∈ 𝒯, ∃ r > 0, IsBoundedCurve T L R upperHalf (ball (x : ℂ) r \ {(x : ℂ)}) f ∧
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (f z) (scaleFibre s (V.map i (z - x))))
      (𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ)) (𝓝 0)

/-- Near infinity the map `f` is a curve that tends to a translate of the cylinder `i`. -/
def HasCylinderAtTop (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (i : ι)
    (f : ℂ → Phase) : Prop :=
  ∃ T ∈ 𝒯, ∃ r > 0, IsBoundedCurve T L R upperHalf (closedBall 0 r)ᶜ f ∧
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (f z) (scaleFibre s (V.map i z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)

section Discs

variable [Finite κ] {T : Target} {b : κ → ℝ} {c : ι} {e : κ → ι}

theorem _root_.KnotContact.Compactness.IsEndDisc.hasCylinderAt (hw : IsEndDisc T L R V b c e f)
    (hT : T ∈ 𝒯) (j : κ) : HasCylinderAt 𝒯 L R V (e j) (b j) f := by
  obtain ⟨r, hr, hrb⟩ : ∃ r : ℝ, (∀ l, l ≠ j → r ≤ |b l - b j|) ∧ 0 < r := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ l, l ≠ j → r ≤ |b l - b j| := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : l = j
      · exact .of_forall fun _ h => absurd hl h
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 (hw.1.ne hl)))] with r hr _
      exact hr.2.le
    exact (h1.and self_mem_nhdsWithin).exists
  refine ⟨T, hT, r, hrb, hw.isBoundedCurve.mono (isOpen_ball.sdiff isClosed_singleton)
    fun z hz l hl => ?_, hw.exists_end j⟩
  by_cases hlj : l = j
  · exact hz.2 (hlj ▸ hl)
  · have h1 := mem_ball_iff_norm.1 hz.1
    rw [hl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.not_ge (hr l hlj)

theorem _root_.KnotContact.Compactness.IsEndDisc.hasCylinderAtTop (hw : IsEndDisc T L R V b c e f)
    (hT : T ∈ 𝒯) : HasCylinderAtTop 𝒯 L R V c f := by
  obtain ⟨r, hr⟩ := Finite.exists_le fun l => |b l|
  refine ⟨T, hT, max r 1, by positivity, hw.isBoundedCurve.mono isClosed_closedBall.isOpen_compl
    fun z hz l hl => hz ?_, hw.exists_top⟩
  rw [hl, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact (hr l).trans (le_max_left _ _)

end Discs

/-- Curves that tend to a cylinder, in affine coordinates and with scaled covectors. -/
theorem HasCylinderAt.comp_affine (h : HasCylinderAt 𝒯 L R V i x f) (hV : IsSetting 𝒯 L R V)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (y : ℝ) :
    HasCylinderAt 𝒯 L R V i y fun z => scaleFibre c (f (x + d * (z - y))) := by
  obtain ⟨T, hT, r, hr, hf, s, hs, hfs⟩ := h
  obtain ⟨α, hα⟩ := hV.map_mul i
  refine ⟨_, hV.isFamily.scale_mem T hT c⁻¹ (inv_pos.2 hc), r / d, div_pos hr hd, ?_,
    c * (s * d ^ α), by positivity, tendsto_relDist_affine hα hc hd hfs⟩
  have h1 := hf.comp_affine hV.isFamily hV.isLagrangianCone hT hd (x - d * y) hc
  have h2 (z : ℂ) : ((x - d * y : ℝ) : ℂ) + d * z = x + d * (z - y) := by
    push_cast
    ring
  simp only [h2] at h1
  refine h1.mono (isOpen_ball.sdiff isClosed_singleton) fun z hz => ⟨?_, fun h => hz.2 ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hd.le, ← lt_div_iff₀' hd]
    exact mem_ball_iff_norm.1 hz.1
  · have h3 : (d : ℂ) * (z - y) = 0 := add_eq_left.1 h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 hd.ne'))

variable {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ} {w : ℂ → Phase} {δ : ℝ}

/-- **Rates at a puncture** of discs that converge. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.exists_rate (h : TendstoDisc D a u b w)
    (hV : IsSetting 𝒯 L R V) (hr : HasRate 𝒯 L R V δ) (j : κ)
    (hD : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝[upperHalf \ {(a n j : ℂ)}] (a n j : ℂ), z ∈ D n)
    (hu : ∀ n, HasCylinderAt 𝒯 L R V i (a n j) (u n)) (hw : HasCylinderAt 𝒯 L R V i (b j) w) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧ ∀ n, 0 < d n ∧
      (fun z : ℂ => jetDist ‖z - b j‖ w (fun y => u n (a n j + d n * (y - b j))) z)
        =O[𝓝[upperHalf \ {(b j : ℂ)}] (b j : ℂ)] fun z => ‖z - b j‖ ^ δ := by
  obtain ⟨α, hα0, hα⟩ := hV.exists_exponent i
  have hu' := hu
  choose T hT r hr0 hc hu using hu
  obtain ⟨T', hT', r', hr', hw, s, hs, hws⟩ := hw
  obtain ⟨d, hd, hd'⟩ := h.exists_matched j hα hα0 (fun z => hV.map_snd_ne_zero i) hs hD hu hws
  refine ⟨d, hd, fun n => ⟨(hd' n).1, ?_⟩⟩
  obtain ⟨T₁, hT₁, r₁, hr₁, h1, -⟩ := (hu' n).comp_affine hV one_pos (hd' n).1 (b j)
  have h2 (z : ℂ) :
      scaleFibre 1 (u n (a n j + d n * (z - b j))) = u n (a n j + d n * (z - b j)) := by
    simp [scaleFibre]
  simp only [h2] at h1
  have h3 (ρ : ℝ) : IsOpen (ball (b j : ℂ) ρ \ {(b j : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
  exact hr.isBigO_jetDist hV hT' hT₁ (lt_min hr' hr₁) hs
    (hw.mono (h3 _) (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))))
    (h1.mono (h3 _) (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _)))) hws (hd' n).2

/-- **Rates at infinity** of discs that converge. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.exists_rate_top [Finite κ]
    (h : TendstoDisc D a u b w) (hV : IsSetting 𝒯 L R V) (hr : HasRate 𝒯 L R V δ)
    (hD : ∀ᶠ n in atTop, ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ D n)
    (hu : ∀ n, HasCylinderAtTop 𝒯 L R V i (u n)) (hw : HasCylinderAtTop 𝒯 L R V i w) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧ ∀ n, 0 < d n ∧
      (fun z : ℂ => jetDist ‖z‖ w (fun y => u n (d n * y)) z)
        =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ) := by
  obtain ⟨α, hα0, hα⟩ := hV.exists_exponent i
  choose T hT r hr0 hc hu using hu
  obtain ⟨T', hT', r', hr', hw, s, hs, hws⟩ := hw
  obtain ⟨d, hd, hd'⟩ := h.exists_matched_top hα hα0 (fun z => hV.map_snd_ne_zero i) hs hD hu hws
  refine ⟨d, hd, fun n => ⟨(hd' n).1, ?_⟩⟩
  have h1 := (hc n).comp_affine hV.isFamily hV.isLagrangianCone (hT n) (hd' n).1 0 one_pos
  have h2 (z : ℂ) : scaleFibre 1 (u n ((0 : ℝ) + d n * z)) = u n (d n * z) := by
    simp [scaleFibre]
  simp only [h2] at h1
  have h3 (ρ : ℝ) : IsOpen (closedBall (0 : ℂ) ρ)ᶜ := isClosed_closedBall.isOpen_compl
  refine hr.isBigO_jetDist_top hV hT' (hV.isFamily.scale_mem _ (hT n) _ (by norm_num))
    (lt_max_of_lt_left hr') hs (hw.mono (h3 _) (compl_subset_compl.2
      (closedBall_subset_closedBall (le_max_left r' (r n / d n))))) (h1.mono (h3 _) fun z hz => ?_)
    hws (hd' n).2
  have h4 : r n / d n < ‖z‖ :=
    (le_max_right _ _).trans_lt (not_le.1 (mt mem_closedBall_zero_iff.2 hz))
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le]
  rw [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd' n).1.le]
  exact (div_lt_iff₀' (hd' n).1).1 h4

end KnotContact.Gluing
