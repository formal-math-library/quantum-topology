/-
Existence of band sums: a band sum of two knots written down from a chart of the band; the
corners of a band.
-/
import Canon.Kirby.BandSum
import Canon.Lemmas.Kirby.Stadium
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A band sum from a chart of the band

Let `b : ℝ × ℝ → M` be a band from the knot `K₁` to the knot `K₂` (`Kirby.IsBand`) whose two
vertical lines parametrize the knots: `b (0, y) = K₁ (π y)` and `b (1, y) = K₂ (c - π y)` for all
real `y`.  Composing `b` with the stadium curve of `Canon.Lemmas.Kirby.Stadium` gives a knot
`Kirby.bandSumKnot` which is a band sum of `K₁` and `K₂` along `b`
(`Kirby.isBandSum_bandSumKnot`).  It runs along `K₁` and along `K₂` in the direction of their
parametrizations (`Kirby.bandSumKnot_apply_left`, `Kirby.bandSumKnot_apply_right`).

The stadium curve leaves the unit square of the chart through its upper side, so the upper arch is
read one sheet lower (`Kirby.stadiumPath`); on the two vertical lines this changes nothing because
the knots are periodic.

The last section is about any band: a band sum passes through the corners `b (0, 0)` and
`b (1, 0)` of the band (`Kirby.IsBandSum.corner_left_mem`, `Kirby.IsBandSum.corner_right_mem`).
-/

open scoped Manifold ContDiff
open Real

namespace Kirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Membership in the closed unit square of the plane, coordinate by coordinate. -/
theorem mem_unitSquare {p : ℝ × ℝ} :
    p ∈ Set.Icc (0 : ℝ × ℝ) 1 ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [Set.mem_Icc, Prod.le_def, Prod.le_def]
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
  tauto

/-- The image of a knot is the range of its single component. -/
theorem carrier_knot (K : Knot.Link I M 1) : K.carrier = Set.range (K 0) := by
  ext x
  rw [Knot.Link.mem_carrier, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, rfl⟩

/-- Every point of a knot belongs to its image. -/
theorem knot_mem_carrier (K : Knot.Link I M 1) (t : ℝ) : K 0 t ∈ K.carrier := by
  rw [carrier_knot]
  exact Set.mem_range_self t

/-- A knot with one point removed is connected. -/
theorem isPreconnected_carrier_diff_singleton (K : Knot.Link I M 1) (x : M) :
    IsPreconnected (K.carrier \ {x}) := by
  by_cases hx : x ∈ K.carrier
  · rw [carrier_knot] at hx ⊢
    obtain ⟨θ, rfl⟩ := hx
    have heq : Set.range (K 0) \ {K 0 θ} = K 0 '' Set.Ioo θ (θ + 2 * π) := by
      ext y
      constructor
      · rintro ⟨⟨u, rfl⟩, hne⟩
        have hmem := toIocMod_mem_Ioc two_pi_pos θ u
        have hval : K 0 (toIocMod two_pi_pos θ u) = K 0 u := by
          rw [toIocMod, (K.periodic 0).sub_zsmul_eq]
        refine ⟨toIocMod two_pi_pos θ u, ⟨hmem.1, lt_of_le_of_ne hmem.2 fun heq => hne ?_⟩, hval⟩
        rw [Set.mem_singleton_iff, ← hval, heq]
        exact K.periodic 0 θ
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨u, rfl⟩, fun heq => ?_⟩
        obtain ⟨-, k, hk⟩ := K.injective (Set.mem_singleton_iff.1 heq)
        have h1 : (0 : ℝ) < k * (2 * π) := by rw [← hk]; linarith [hu.1]
        have h2 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by rw [← hk]; linarith [hu.2]
        have h3 : (0 : ℝ) < k := (mul_pos_iff_of_pos_right two_pi_pos).1 h1
        have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h2 two_pi_pos.le
        have h5 : (0 : ℤ) < k := by exact_mod_cast h3
        have h6 : k < 1 := by exact_mod_cast h4
        omega
    rw [heq]
    exact isPreconnected_Ioo.image _ (K.contMDiff 0).continuous.continuousOn
  · rw [Set.sdiff_singleton_eq_self hx, carrier_knot]
    exact isPreconnected_range (K.contMDiff 0).continuous

/-- The reflection `(s, t) ↦ (1 - s, t)` of the plane maps the closed unit square to itself. -/
theorem reflect_mem_unitSquare {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    ((1 - p.1, p.2) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
  rw [mem_unitSquare] at hp ⊢
  exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

/-- The derivative of the reflection `(s, t) ↦ (1 - s, t)` of the plane. -/
theorem hasFDerivAt_reflect (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => 1 - q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub 1
  exact h1.prodMk hasFDerivAt_snd

omit [TopologicalSpace M] in
/-- A map of the plane and its composition with the reflection `(s, t) ↦ (1 - s, t)` have the
same image of the closed unit square. -/
theorem image_reflect_unitSquare (b : ℝ × ℝ → M) :
    (fun p : ℝ × ℝ => b (1 - p.1, p.2)) '' Set.Icc (0 : ℝ × ℝ) 1 = b '' Set.Icc (0 : ℝ × ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, reflect_mem_unitSquare hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(1 - p.1, p.2), reflect_mem_unitSquare hp, by simp⟩

omit [TopologicalSpace M] in
/-- Composition with the reflection `(s, t) ↦ (1 - s, t)` exchanges the images of the open
segments `s = c` and `s = 1 - c` of the unit square. -/
theorem image_reflect_edge (b : ℝ × ℝ → M) (c : ℝ) :
    (fun p : ℝ × ℝ => b (1 - p.1, p.2)) '' {p | p.1 = c ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} =
      b '' {p | p.1 = 1 - c ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨(1 - p.1, p.2), ⟨by simp [hp1], hp2⟩, rfl⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨(1 - p.1, p.2), ⟨by simp [hp1], hp2⟩, by simp⟩

/-- The height by which the stadium curve is lowered on its upper half: `2` where the sine of the
parameter is positive and `0` elsewhere. -/
noncomputable def stadiumShift (α : ℝ) : ℝ := if 0 < sin α then 2 else 0

/-- The stadium curve with its upper arch moved down into the unit square. -/
noncomputable def stadiumPath (α : ℝ) : ℝ × ℝ := (stadiumX α, stadiumY α - stadiumShift α)

theorem stadiumShift_add_two_pi (α : ℝ) : stadiumShift (α + 2 * π) = stadiumShift α := by
  simp [stadiumShift]

theorem stadiumPath_add_two_pi (α : ℝ) : stadiumPath (α + 2 * π) = stadiumPath α := by
  simp [stadiumPath, stadiumX_add_two_pi, stadiumY_add_two_pi, stadiumShift_add_two_pi]

theorem stadiumShift_eq (α : ℝ) : stadiumShift α = 0 ∨ stadiumShift α = 2 := by
  unfold stadiumShift
  split_ifs <;> simp

/-- On the two closed arches the lowered stadium curve lies in the closed unit square. -/
theorem stadiumPath_mem_unitSquare {α : ℝ} (h : (√2 * cos α) ^ 2 ≤ 1) :
    stadiumPath α ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
  rw [mem_unitSquare]
  refine ⟨⟨stadiumX_nonneg α, stadiumX_le_one α⟩, ?_⟩
  rcases lt_or_gt_of_ne (sin_ne_zero_of_arch h) with hs | hs
  · have h1 := stadiumY_lower h hs
    have h2 : stadiumShift α = 0 := by simp [stadiumShift, not_lt.2 hs.le]
    simp only [stadiumPath, h2]
    constructor <;> linarith [h1.1, h1.2]
  · have h1 := stadiumY_upper h hs
    have h2 : stadiumShift α = 2 := by simp [stadiumShift, hs]
    simp only [stadiumPath, h2]
    constructor <;> linarith [h1.1, h1.2]

/-- On the two open arches the lowered stadium curve lies strictly between the lines `x = 0` and
`x = 1`. -/
theorem stadiumPath_fst_mem_Ioo {α : ℝ} (h : (√2 * cos α) ^ 2 < 1) :
    0 < (stadiumPath α).1 ∧ (stadiumPath α).1 < 1 := by
  have h1 : -1 < √2 * cos α ∧ √2 * cos α < 1 := by
    constructor <;> nlinarith
  exact ⟨stadiumX_pos h1.2, stadiumX_lt_one h1.1⟩

/-- Every real parameter lies on the left segment, on the right segment, or on an open arch. -/
theorem stadium_cases (α : ℝ) :
    1 ≤ √2 * cos α ∨ √2 * cos α ≤ -1 ∨ (√2 * cos α) ^ 2 < 1 := by
  rcases le_or_gt 1 (√2 * cos α) with h | h
  · exact Or.inl h
  rcases le_or_gt (√2 * cos α) (-1) with h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (by nlinarith))

section Chart

variable {b : ℝ × ℝ → M} {K₁ K₂ : Knot.Link I M 1} {c : ℝ}

/-- On the left segment the chart composed with the stadium curve follows the first knot. -/
theorem chart_stadiumPath_left (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) {α : ℝ}
    (h : 1 ≤ √2 * cos α) : b (stadiumPath α) = K₁ 0 (π * stadiumY α) := by
  have hx : stadiumX α = 0 := stadiumX_eq_zero_iff.2 h
  unfold stadiumPath
  rw [hx, h₀]
  rcases stadiumShift_eq α with hs | hs <;> rw [hs]
  · rw [sub_zero]
  · have : π * (stadiumY α - 2) = π * stadiumY α - 2 * π := by ring
    rw [this]
    exact (K₁.periodic 0).sub_eq _

/-- On the right segment the chart composed with the stadium curve follows the second knot. -/
theorem chart_stadiumPath_right (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ}
    (h : √2 * cos α ≤ -1) : b (stadiumPath α) = K₂ 0 (c - π * stadiumY α) := by
  have hx : stadiumX α = 1 := stadiumX_eq_one_iff.2 h
  unfold stadiumPath
  rw [hx, h₁]
  rcases stadiumShift_eq α with hs | hs <;> rw [hs]
  · rw [sub_zero]
  · have : c - π * (stadiumY α - 2) = c - π * stadiumY α + 2 * π := by ring
    rw [this]
    exact K₂.periodic 0 _

/-- Near a parameter with positive sine the lowered stadium curve is the stadium curve moved down
by `2`. -/
theorem stadiumPath_eventuallyEq_of_pos {α : ℝ} (h : 0 < sin α) :
    stadiumPath =ᶠ[nhds α] fun β => (stadiumX β, stadiumY β - 2) := by
  have h1 : ∀ᶠ β in nhds α, 0 < sin β := continuous_sin.continuousAt.eventually (lt_mem_nhds h)
  filter_upwards [h1] with β hβ
  simp [stadiumPath, stadiumShift, hβ]

/-- Near a parameter with negative sine the lowered stadium curve is the stadium curve. -/
theorem stadiumPath_eventuallyEq_of_neg {α : ℝ} (h : sin α < 0) :
    stadiumPath =ᶠ[nhds α] fun β => (stadiumX β, stadiumY β - 0) := by
  have h1 : ∀ᶠ β in nhds α, sin β < 0 := continuous_sin.continuousAt.eventually (gt_mem_nhds h)
  filter_upwards [h1] with β hβ
  simp [stadiumPath, stadiumShift, not_lt.2 hβ.le]

/-- The stadium curve moved down by a constant is a smooth curve in the plane. -/
theorem contDiff_stadium_sub (s : ℝ) :
    ContDiff ℝ ∞ fun β : ℝ => (stadiumX β, stadiumY β - s) :=
  contDiff_stadiumX.prodMk (contDiff_stadiumY.sub contDiff_const)

/-- The velocity of the stadium curve moved down by a constant vanishes nowhere. -/
theorem deriv_stadium_sub_ne_zero (s α : ℝ) :
    deriv (fun β : ℝ => (stadiumX β, stadiumY β - s)) α ≠ 0 := by
  have hX : HasDerivAt stadiumX (deriv stadiumX α) α :=
    (contDiff_stadiumX.differentiable (by simp) α).hasDerivAt
  have hY : HasDerivAt (fun β => stadiumY β - s) (deriv stadiumY α) α :=
    ((contDiff_stadiumY.differentiable (by simp) α).hasDerivAt).sub_const s
  have hXY : HasDerivAt (fun β : ℝ => (stadiumX β, stadiumY β - s))
      (deriv stadiumX α, deriv stadiumY α) α := HasDerivAt.prodMk hX hY
  rw [hXY.deriv]
  intro h0
  rcases stadium_deriv_ne_zero α with h | h
  · exact h (congrArg Prod.fst h0)
  · exact h (congrArg Prod.snd h0)

/-- A curve in the plane with non-zero velocity is carried by a map with injective differential
to a curve with non-zero differential. -/
theorem mfderiv_comp_path_ne_zero {q : ℝ → ℝ × ℝ} {t : ℝ}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I b (q t)) (hq : DifferentiableAt ℝ q t)
    (hq' : deriv q t ≠ 0) (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (q t))) :
    mfderiv 𝓘(ℝ, ℝ) I (b ∘ q) t ≠ 0 := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (b ∘ q) t =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (q t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t) :=
    mfderiv_comp t hb hq.mdifferentiableAt
  intro h0
  rw [h1] at h0
  have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (q t)) ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t) (1 : ℝ)) = 0 :=
    congrArg (fun φ => φ (1 : ℝ)) h0
  have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t) (1 : ℝ) = deriv q t := by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t = fderiv ℝ q t := mfderiv_eq_fderiv
    exact (congrArg (fun φ : ℝ →L[ℝ] ℝ × ℝ => φ (1 : ℝ)) e).trans fderiv_apply_one_eq_deriv
  rw [h3] at h2
  exact hq' (hinj (h2.trans (map_zero _).symm))

/-- A curve with non-zero differential stays so after a change of parameter with non-zero
derivative. -/
theorem mfderiv_comp_reparam_ne_zero {f : ℝ → M} {g : ℝ → ℝ} {g' t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (g t)) (hg : HasDerivAt g g' t) (hg' : g' ≠ 0)
    (h : mfderiv 𝓘(ℝ, ℝ) I f (g t) ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I (f ∘ g) t ≠ 0 := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ g) t =
      (mfderiv 𝓘(ℝ, ℝ) I f (g t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t) :=
    mfderiv_comp t hf hg.differentiableAt.mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t = g' • ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    ext
    simp
  intro h0
  rw [h1, h2] at h0
  apply h
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 : (mfderiv 𝓘(ℝ, ℝ) I f (g t)) ((g' • ContinuousLinearMap.id ℝ ℝ) (g'⁻¹ • v)) = 0 :=
    congrArg (fun φ => φ (g'⁻¹ • v)) h0
  have h4 : (g' • ContinuousLinearMap.id ℝ ℝ) (g'⁻¹ • v) = v := by
    change g' • (g'⁻¹ • (v : ℝ)) = v
    rw [smul_smul, mul_inv_cancel₀ hg', one_smul]
  rw [h4] at h3
  exact h3

/-- Near a parameter of the open left segment the chart composed with the stadium curve is a
reparametrization of the first knot. -/
theorem chart_stadiumPath_eventuallyEq_left (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) {α : ℝ}
    (h : 1 < √2 * cos α) :
    (fun β => b (stadiumPath β)) =ᶠ[nhds α] K₁ 0 ∘ fun β => π * stadiumY β := by
  have h1 : ∀ᶠ β in nhds α, 1 < √2 * cos β :=
    (continuous_const.mul continuous_cos).continuousAt.eventually (lt_mem_nhds h)
  filter_upwards [h1] with β hβ
  exact chart_stadiumPath_left h₀ hβ.le

/-- Near a parameter of the open right segment the chart composed with the stadium curve is a
reparametrization of the second knot. -/
theorem chart_stadiumPath_eventuallyEq_right (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ}
    (h : √2 * cos α < -1) :
    (fun β => b (stadiumPath β)) =ᶠ[nhds α] K₂ 0 ∘ fun β => c - π * stadiumY β := by
  have h1 : ∀ᶠ β in nhds α, √2 * cos β < -1 :=
    (continuous_const.mul continuous_cos).continuousAt.eventually (gt_mem_nhds h)
  filter_upwards [h1] with β hβ
  exact chart_stadiumPath_right h₁ hβ.le

/-- Where the sine vanishes, `√2 cos α` is larger than `1` or smaller than `-1`. -/
theorem sqrt_two_mul_cos_of_sin_eq_zero {α : ℝ} (h : sin α = 0) :
    1 < √2 * cos α ∨ √2 * cos α < -1 := by
  have h1 := sin_sq_add_cos_sq α
  rw [h] at h1
  have h2 := one_lt_sqrt_two
  have h3 : (cos α - 1) * (cos α + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left
    have : cos α = 1 := by linarith
    rw [this]
    linarith
  · right
    have : cos α = -1 := by linarith
    rw [this]
    linarith

/-- The chart composed with the lowered stadium curve is a smooth curve. -/
theorem contMDiff_chart_stadiumPath (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun α => b (stadiumPath α) := by
  intro α
  have hsub : ∀ s : ℝ, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun β : ℝ => b (stadiumX β, stadiumY β - s) :=
    fun s => hb.comp (contDiff_stadium_sub s).contMDiff
  rcases lt_trichotomy (sin α) 0 with hs | hs | hs
  · have h1 : (fun β => b (stadiumPath β)) =ᶠ[nhds α]
        fun β => b (stadiumX β, stadiumY β - 0) := by
      filter_upwards [stadiumPath_eventuallyEq_of_neg hs] with β hβ
      rw [hβ]
    exact ((hsub 0) α).congr_of_eventuallyEq h1
  · rcases sqrt_two_mul_cos_of_sin_eq_zero hs with hc | hc
    · have h2 : ContMDiff 𝓘(ℝ, ℝ) I ∞ (K₁ 0 ∘ fun β => π * stadiumY β) :=
        (K₁.contMDiff 0).comp (contDiff_const.mul contDiff_stadiumY).contMDiff
      exact (h2 α).congr_of_eventuallyEq (chart_stadiumPath_eventuallyEq_left h₀ hc)
    · have h2 : ContMDiff 𝓘(ℝ, ℝ) I ∞ (K₂ 0 ∘ fun β => c - π * stadiumY β) :=
        (K₂.contMDiff 0).comp (contDiff_const.sub (contDiff_const.mul contDiff_stadiumY)).contMDiff
      exact (h2 α).congr_of_eventuallyEq (chart_stadiumPath_eventuallyEq_right h₁ hc)
  · have h1 : (fun β => b (stadiumPath β)) =ᶠ[nhds α]
        fun β => b (stadiumX β, stadiumY β - 2) := by
      filter_upwards [stadiumPath_eventuallyEq_of_pos hs] with β hβ
      rw [hβ]
    exact ((hsub 2) α).congr_of_eventuallyEq h1

/-- The chart of a band composed with the lowered stadium curve has nowhere vanishing
differential. -/
theorem mfderiv_chart_stadiumPath_ne_zero (hb : IsBand b K₁ K₂)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) (α : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun α => b (stadiumPath α)) α ≠ 0 := by
  have h0 := sqrt_two_pos
  rcases lt_or_ge 1 (√2 * cos α) with h | h
  · rw [(chart_stadiumPath_eventuallyEq_left h₀ h).mfderiv_eq]
    refine mfderiv_comp_reparam_ne_zero ((K₁.contMDiff 0).mdifferentiableAt (by simp))
      ((hasDerivAt_stadiumY α).const_mul π) ?_ (K₁.mfderiv_ne_zero 0 _)
    have hc : cos α ≠ 0 := by
      intro hc
      rw [hc] at h
      linarith
    exact mul_ne_zero pi_ne_zero (div_ne_zero hc h0.ne')
  rcases lt_or_ge (√2 * cos α) (-1) with h' | h'
  · rw [(chart_stadiumPath_eventuallyEq_right h₁ h').mfderiv_eq]
    refine mfderiv_comp_reparam_ne_zero ((K₂.contMDiff 0).mdifferentiableAt (by simp))
      (((hasDerivAt_stadiumY α).const_mul π).const_sub c) ?_ (K₂.mfderiv_ne_zero 0 _)
    have hc : cos α ≠ 0 := by
      intro hc
      rw [hc] at h'
      linarith
    exact neg_ne_zero.2 (mul_ne_zero pi_ne_zero (div_ne_zero hc h0.ne'))
  · have hsq : (√2 * cos α) ^ 2 ≤ 1 := by nlinarith
    have hmem := stadiumPath_mem_unitSquare hsq
    have key : ∀ s : ℝ, stadiumPath =ᶠ[nhds α] (fun β => (stadiumX β, stadiumY β - s)) →
        mfderiv 𝓘(ℝ, ℝ) I (fun α => b (stadiumPath α)) α ≠ 0 := by
      intro s hs
      have h2 : (fun β => b (stadiumPath β)) =ᶠ[nhds α]
          b ∘ fun β => (stadiumX β, stadiumY β - s) := by
        filter_upwards [hs] with β hβ
        simp only [Function.comp_apply]
        rw [hβ]
      have hq : (stadiumX α, stadiumY α - s) = stadiumPath α := hs.self_of_nhds.symm
      rw [h2.mfderiv_eq]
      refine mfderiv_comp_path_ne_zero ?_ ((contDiff_stadium_sub s).differentiable (by simp) α)
        (deriv_stadium_sub_ne_zero s α) ?_
      · rw [hq]
        exact hb.1.mdifferentiableAt (by simp)
      · rw [hq]
        exact hb.2.2.1 _ hmem
    rcases lt_or_gt_of_ne (sin_ne_zero_of_arch hsq) with hs | hs
    · exact key 0 (stadiumPath_eventuallyEq_of_neg hs)
    · exact key 2 (stadiumPath_eventuallyEq_of_pos hs)

/-- On the left segment the chart composed with the stadium curve lies on the first knot. -/
theorem chart_stadiumPath_mem_left (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) {α : ℝ}
    (h : 1 ≤ √2 * cos α) : b (stadiumPath α) ∈ K₁.carrier := by
  rw [chart_stadiumPath_left h₀ h]
  exact knot_mem_carrier K₁ _

/-- On the right segment the chart composed with the stadium curve lies on the second knot. -/
theorem chart_stadiumPath_mem_right (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ}
    (h : √2 * cos α ≤ -1) : b (stadiumPath α) ∈ K₂.carrier := by
  rw [chart_stadiumPath_right h₁ h]
  exact knot_mem_carrier K₂ _

/-- On the open arches the chart of a band composed with the stadium curve lies on neither
knot. -/
theorem chart_stadiumPath_notMem (hb : IsBand b K₁ K₂) {α : ℝ} (h : (√2 * cos α) ^ 2 < 1) :
    b (stadiumPath α) ∉ K₁.carrier ∧ b (stadiumPath α) ∉ K₂.carrier := by
  have hmem := stadiumPath_mem_unitSquare h.le
  have hx := stadiumPath_fst_mem_Ioo h
  constructor
  · intro h1
    have := (hb.2.2.2.1 _ hmem).1 h1
    linarith [hx.1]
  · intro h1
    have := (hb.2.2.2.2 _ hmem).1 h1
    linarith [hx.2]

/-- An integer whose double has absolute value at most `1` vanishes. -/
theorem int_eq_zero_of_two_mul {k : ℤ} {u : ℝ} (h : u = k * 2) (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    k = 0 := by
  have h3 : (k : ℝ) < 1 := by linarith
  have h4 : (-1 : ℝ) < k := by linarith
  have h5 : k < 1 := by exact_mod_cast h3
  have h6 : -1 < k := by exact_mod_cast h4
  omega

/-- The chart of a band composed with the lowered stadium curve is injective modulo `2π`. -/
theorem chart_stadiumPath_injective (hb : IsBand b K₁ K₂)
    (hdisj : Disjoint K₁.carrier K₂.carrier) (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y))
    (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α β : ℝ}
    (h : b (stadiumPath α) = b (stadiumPath β)) : ∃ k : ℤ, α - β = k * (2 * π) := by
  have hdis : ∀ x, x ∈ K₁.carrier → x ∈ K₂.carrier → False := fun x hx1 hx2 =>
    Set.disjoint_left.1 hdisj hx1 hx2
  rcases stadium_cases α with ha | ha | ha <;> rcases stadium_cases β with hβ | hβ | hβ
  · -- both on the left segment
    have e := h
    rw [chart_stadiumPath_left h₀ ha, chart_stadiumPath_left h₀ hβ] at e
    obtain ⟨k, hk⟩ := (K₁.injective e).2
    have hya := stadiumY_mem_Icc (α := α) (by nlinarith)
    have hyb := stadiumY_mem_Icc (α := β) (by nlinarith)
    have hk' : stadiumY α - stadiumY β = k * 2 := by
      have hpi := pi_pos
      have : π * (stadiumY α - stadiumY β) = π * (k * 2) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have hk0 := int_eq_zero_of_two_mul hk' (by linarith [hya.1, hyb.2]) (by linarith [hya.2, hyb.1])
    rw [hk0] at hk'
    have hy : stadiumY α = stadiumY β := by
      norm_num at hk'
      linarith
    refine stadium_injective ?_ hy
    rw [stadiumX_eq_zero_iff.2 ha, stadiumX_eq_zero_iff.2 hβ]
  · exact (hdis _ (chart_stadiumPath_mem_left h₀ ha)
      (h ▸ chart_stadiumPath_mem_right h₁ hβ)).elim
  · exact ((chart_stadiumPath_notMem hb hβ).1 (h ▸ chart_stadiumPath_mem_left h₀ ha)).elim
  · exact (hdis _ (h ▸ chart_stadiumPath_mem_left h₀ hβ)
      (chart_stadiumPath_mem_right h₁ ha)).elim
  · -- both on the right segment
    have e := h
    rw [chart_stadiumPath_right h₁ ha, chart_stadiumPath_right h₁ hβ] at e
    obtain ⟨k, hk⟩ := (K₂.injective e).2
    have hya := stadiumY_mem_Icc (α := α) (by nlinarith)
    have hyb := stadiumY_mem_Icc (α := β) (by nlinarith)
    have hk' : stadiumY β - stadiumY α = k * 2 := by
      have hpi := pi_pos
      have : π * (stadiumY β - stadiumY α) = π * (k * 2) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have hk0 := int_eq_zero_of_two_mul hk' (by linarith [hya.2, hyb.1]) (by linarith [hya.1, hyb.2])
    rw [hk0] at hk'
    have hy : stadiumY α = stadiumY β := by
      norm_num at hk'
      linarith
    refine stadium_injective ?_ hy
    rw [stadiumX_eq_one_iff.2 ha, stadiumX_eq_one_iff.2 hβ]
  · exact ((chart_stadiumPath_notMem hb hβ).2 (h ▸ chart_stadiumPath_mem_right h₁ ha)).elim
  · exact ((chart_stadiumPath_notMem hb ha).1 (h.symm ▸ chart_stadiumPath_mem_left h₀ hβ)).elim
  · exact ((chart_stadiumPath_notMem hb ha).2 (h.symm ▸ chart_stadiumPath_mem_right h₁ hβ)).elim
  · -- both on the arches
    have e : stadiumPath α = stadiumPath β :=
      hb.2.1 (stadiumPath_mem_unitSquare ha.le) (stadiumPath_mem_unitSquare hβ.le) h
    have ex : stadiumX α = stadiumX β := congrArg Prod.fst e
    have ey : stadiumY α - stadiumShift α = stadiumY β - stadiumShift β := congrArg Prod.snd e
    refine stadium_injective ex ?_
    rcases lt_or_gt_of_ne (sin_ne_zero_of_arch ha.le) with hsa | hsa <;>
      rcases lt_or_gt_of_ne (sin_ne_zero_of_arch hβ.le) with hsb | hsb
    · simp only [stadiumShift, not_lt.2 hsa.le, not_lt.2 hsb.le, if_false] at ey
      linarith
    · simp only [stadiumShift, not_lt.2 hsa.le, hsb, if_false, if_true] at ey
      have h1 := stadiumY_lower ha.le hsa
      have h2 := stadiumY_upper hβ.le hsb
      linarith [h1.1, h2.2]
    · simp only [stadiumShift, not_lt.2 hsb.le, hsa, if_false, if_true] at ey
      have h1 := stadiumY_upper ha.le hsa
      have h2 := stadiumY_lower hβ.le hsb
      linarith [h1.2, h2.1]
    · simp only [stadiumShift, hsa, hsb, if_true] at ey
      linarith

/-- The band sum of the knots `K₁` and `K₂` read off a chart `b` of a band whose vertical lines
parametrize the two knots, `b (0, y) = K₁ (π y)` and `b (1, y) = K₂ (c - π y)`: the chart composed
with the lowered stadium curve.  It runs along both knots in the direction of their
parametrizations. -/
noncomputable def bandSumKnot (b : ℝ × ℝ → M) (K₁ K₂ : Knot.Link I M 1) (c : ℝ)
    (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) :
    Knot.Link I M 1 where
  isManifold := K₁.isManifold
  t2Space := K₁.t2Space
  toFun _ α := b (stadiumPath α)
  contMDiff' _ := contMDiff_chart_stadiumPath hb.1 h₀ h₁
  periodic' _ α := by
    change b (stadiumPath (α + 2 * π)) = b (stadiumPath α)
    rw [stadiumPath_add_two_pi]
  mfderiv_ne_zero' _ α := mfderiv_chart_stadiumPath_ne_zero hb h₀ h₁ α
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, chart_stadiumPath_injective hb hdisj h₀ h₁ h⟩

theorem bandSumKnot_apply (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) (i : Fin 1)
    (α : ℝ) : bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ i α = b (stadiumPath α) := rfl

/-- On the left segment of the stadium curve the band sum runs along the first knot, in the
direction of its parametrization. -/
theorem bandSumKnot_apply_left (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ}
    (h : 1 ≤ √2 * cos α) :
    bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0 α = K₁ 0 (π * stadiumY α) :=
  chart_stadiumPath_left h₀ h

/-- On the right segment of the stadium curve the band sum runs along the second knot, in the
direction of its parametrization. -/
theorem bandSumKnot_apply_right (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ}
    (h : √2 * cos α ≤ -1) :
    bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0 α = K₂ 0 (c - π * stadiumY α) :=
  chart_stadiumPath_right h₁ h

/-- A point of the first knot off the open edge of the band is `K₁ (π y)` for a height `y` in
`[1, 2]`. -/
theorem exists_height_left (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) {t : ℝ}
    (hx : K₁ 0 t ∉ b '' {p | p.1 = 0 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}) :
    ∃ y ∈ Set.Icc (1 : ℝ) 2, K₁ 0 (π * y) = K₁ 0 t := by
  have hpi := pi_pos
  set u : ℝ := toIcoMod two_pi_pos 0 t with hu
  have hmem : u ∈ Set.Ico (0 : ℝ) (0 + 2 * π) := toIcoMod_mem_Ico two_pi_pos 0 t
  have hKu : K₁ 0 u = K₁ 0 t := by
    rw [hu, ← self_sub_toIcoDiv_zsmul]
    exact (K₁.periodic 0).sub_zsmul_eq _
  have hy : π * (u / π) = u := mul_div_cancel₀ u hpi.ne'
  rcases lt_or_ge (u / π) 1 with h1 | h1
  · rcases hmem.1.eq_or_lt with h2 | h2
    · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [← hKu, ← h2]
      have : π * 2 = 0 + 2 * π := by ring
      rw [this]
      exact K₁.periodic 0 0
    · exfalso
      apply hx
      refine ⟨(0, u / π), ⟨rfl, div_pos h2 hpi, h1⟩, ?_⟩
      rw [h₀, hy, hKu]
  · refine ⟨u / π, ⟨h1, ?_⟩, by rw [hy, hKu]⟩
    rw [div_le_iff₀ hpi]
    linarith [hmem.2]

/-- A point of the second knot off the open edge of the band is `K₂ (c - π y)` for a height `y`
in `[1, 2]`. -/
theorem exists_height_right (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {t : ℝ}
    (hx : K₂ 0 t ∉ b '' {p | p.1 = 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}) :
    ∃ y ∈ Set.Icc (1 : ℝ) 2, K₂ 0 (c - π * y) = K₂ 0 t := by
  have hpi := pi_pos
  set u : ℝ := toIcoMod two_pi_pos 0 (c - t) with hu
  have hmem : u ∈ Set.Ico (0 : ℝ) (0 + 2 * π) := toIcoMod_mem_Ico two_pi_pos 0 (c - t)
  have hKu : K₂ 0 (c - u) = K₂ 0 t := by
    have h2 : c - u = t + toIcoDiv two_pi_pos 0 (c - t) • (2 * π) := by
      rw [hu, ← self_sub_toIcoDiv_zsmul]
      ring
    rw [h2]
    exact ((K₂.periodic 0).zsmul _) t
  have hy : π * (u / π) = u := mul_div_cancel₀ u hpi.ne'
  rcases lt_or_ge (u / π) 1 with h1 | h1
  · rcases hmem.1.eq_or_lt with h2 | h2
    · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [← hKu, ← h2]
      have : c - 0 = c - π * 2 + 2 * π := by ring
      rw [this]
      exact (K₂.periodic 0 _).symm
    · exfalso
      apply hx
      refine ⟨(1, u / π), ⟨rfl, div_pos h2 hpi, h1⟩, ?_⟩
      rw [h₁, hy, hKu]
  · refine ⟨u / π, ⟨h1, ?_⟩, by rw [hy, hKu]⟩
    rw [div_le_iff₀ hpi]
    linarith [hmem.2]

/-- No integer lies strictly between `0` and `1`. -/
theorem int_double_not_mem_Ioo {k : ℤ} {u : ℝ} (h : u = k * 2) (h1 : 0 < u) (h2 : u < 2) :
    False := by
  have h3 : (0 : ℝ) < k := by linarith
  have h4 : (k : ℝ) < 1 := by linarith
  have h5 : 0 < k := by exact_mod_cast h3
  have h6 : k < 1 := by exact_mod_cast h4
  omega

/-- The knot `bandSumKnot` is a band sum of `K₁` and `K₂` along the band `b`. -/
theorem isBandSum_bandSumKnot (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) :
    IsBandSum b K₁ K₂ (bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁) := by
  have hpi := pi_pos
  have hdis : ∀ x, x ∈ K₁.carrier → x ∈ K₂.carrier → False := fun x hx1 hx2 =>
    Set.disjoint_left.1 hdisj hx1 hx2
  refine ⟨hb, hdisj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [carrier_knot] at hx
    obtain ⟨α, rfl⟩ := hx
    change b (stadiumPath α) ∈ _
    rcases stadium_cases α with h | h | h
    · exact Or.inl (Or.inl (chart_stadiumPath_mem_left h₀ h))
    · exact Or.inr (chart_stadiumPath_mem_right h₁ h)
    · exact Or.inl (Or.inr ⟨_, stadiumPath_mem_unitSquare h.le, rfl⟩)
  · rintro x ⟨hx1, hx2⟩
    rw [carrier_knot] at hx1 ⊢
    obtain ⟨t, rfl⟩ := hx1
    obtain ⟨y, hy, hyx⟩ := exists_height_left h₀ hx2
    obtain ⟨α, hα, hαy⟩ := exists_stadium_left hy
    refine ⟨α, ?_⟩
    change b (stadiumPath α) = _
    rw [chart_stadiumPath_left h₀ hα, hαy, hyx]
  · rintro x ⟨hx1, hx2⟩
    rw [carrier_knot] at hx1 ⊢
    obtain ⟨t, rfl⟩ := hx1
    obtain ⟨y, hy, hyx⟩ := exists_height_right h₁ hx2
    obtain ⟨α, hα, hαy⟩ := exists_stadium_right hy
    refine ⟨α, ?_⟩
    change b (stadiumPath α) = _
    rw [chart_stadiumPath_right h₁ hα, hαy, hyx]
  · rw [Set.disjoint_left]
    rintro x hx ⟨p, ⟨hp1, hp2⟩, hpx⟩
    rw [carrier_knot] at hx
    obtain ⟨α, hα⟩ := hx
    change b (stadiumPath α) = x at hα
    rw [← hpx] at hα
    have hpsq : p ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
      rw [mem_unitSquare]
      refine ⟨?_, hp2.1.le, hp2.2.le⟩
      rcases hp1 with h | h <;> rw [h] <;> norm_num
    have hp0 : p.1 = 0 → b p = K₁ 0 (π * p.2) := by
      intro h
      rw [← h₀]
      exact congrArg b (Prod.ext h rfl)
    have hp1' : p.1 = 1 → b p = K₂ 0 (c - π * p.2) := by
      intro h
      rw [← h₁]
      exact congrArg b (Prod.ext h rfl)
    rcases stadium_cases α with h | h | h
    · have hya := stadiumY_mem_Icc (α := α) (by nlinarith)
      rcases hp1 with hp | hp
      · rw [chart_stadiumPath_left h₀ h, hp0 hp] at hα
        obtain ⟨k, hk⟩ := (K₁.injective hα).2
        have hk' : stadiumY α - p.2 = k * 2 := by
          have : π * (stadiumY α - p.2) = π * (k * 2) := by linarith
          exact mul_left_cancel₀ hpi.ne' this
        exact int_double_not_mem_Ioo hk' (by linarith [hya.1, hp2.2]) (by linarith [hya.2, hp2.1])
      · exact hdis _ (chart_stadiumPath_mem_left h₀ h)
          (by rw [hα, hp1' hp]; exact knot_mem_carrier K₂ _)
    · have hya := stadiumY_mem_Icc (α := α) (by nlinarith)
      rcases hp1 with hp | hp
      · exact hdis _ (by rw [hα, hp0 hp]; exact knot_mem_carrier K₁ _)
          (chart_stadiumPath_mem_right h₁ h)
      · rw [chart_stadiumPath_right h₁ h, hp1' hp] at hα
        obtain ⟨k, hk⟩ := (K₂.injective hα).2
        have hk' : p.2 - stadiumY α = k * 2 := by
          have : π * (p.2 - stadiumY α) = π * (k * 2) := by linarith
          exact mul_left_cancel₀ hpi.ne' this
        have hk'' : stadiumY α - p.2 = (-k : ℤ) * 2 := by
          push_cast
          linarith
        exact int_double_not_mem_Ioo hk'' (by linarith [hya.1, hp2.2])
          (by linarith [hya.2, hp2.1])
    · have e : stadiumPath α = p := hb.2.1 (stadiumPath_mem_unitSquare h.le) hpsq hα
      have hx := stadiumPath_fst_mem_Ioo h
      rw [e] at hx
      rcases hp1 with hp | hp <;> rw [hp] at hx <;> linarith [hx.1, hx.2]

end Chart

/-! ### The corners of a band

The corner `b (0, 0)` of a band from `K₁` to `K₂` lies on `K₁` and is not a point of the open
attaching arc `b ({0} × (0, 1))`; likewise the corner `b (1, 0)` lies on `K₂`.  A band sum
therefore passes through both corners: it shares a point with each of the two knots. -/

section Corner

variable {b : ℝ × ℝ → M} {K₁ K₂ K : Knot.Link I M 1}

/-- The corner `(0, 0)` lies in the unit square. -/
theorem corner_left_mem_unitSquare : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
  rw [mem_unitSquare]
  norm_num

/-- The corner `(1, 0)` lies in the unit square. -/
theorem corner_right_mem_unitSquare : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
  rw [mem_unitSquare]
  norm_num

/-- The corner `b (0, 0)` of a band lies on the first knot. -/
theorem IsBand.corner_left_mem (hb : IsBand b K₁ K₂) : b (0, 0) ∈ K₁.carrier :=
  (hb.2.2.2.1 (0, 0) corner_left_mem_unitSquare).2 rfl

/-- The corner `b (1, 0)` of a band lies on the second knot. -/
theorem IsBand.corner_right_mem (hb : IsBand b K₁ K₂) : b (1, 0) ∈ K₂.carrier :=
  (hb.2.2.2.2 (1, 0) corner_right_mem_unitSquare).2 rfl

/-- The corner `b (0, 0)` of a band is not a point of the open attaching arc on the first
knot. -/
theorem IsBand.corner_left_notMem (hb : IsBand b K₁ K₂) :
    b (0, 0) ∉ b '' {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
  rintro ⟨q, ⟨hq1, hq2⟩, hq⟩
  have hqm : q ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
    rw [mem_unitSquare]
    exact ⟨⟨hq1.ge, by rw [hq1]; norm_num⟩, hq2.1.le, hq2.2.le⟩
  have h := hb.2.1 hqm corner_left_mem_unitSquare hq
  have h2 : q.2 = 0 := congrArg Prod.snd h
  exact hq2.1.ne' h2

/-- The corner `b (1, 0)` of a band is not a point of the open attaching arc on the second
knot. -/
theorem IsBand.corner_right_notMem (hb : IsBand b K₁ K₂) :
    b (1, 0) ∉ b '' {p : ℝ × ℝ | p.1 = 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
  rintro ⟨q, ⟨hq1, hq2⟩, hq⟩
  have hqm : q ∈ Set.Icc (0 : ℝ × ℝ) 1 := by
    rw [mem_unitSquare]
    exact ⟨⟨by rw [hq1]; norm_num, hq1.le⟩, hq2.1.le, hq2.2.le⟩
  have h := hb.2.1 hqm corner_right_mem_unitSquare hq
  have h2 : q.2 = 0 := congrArg Prod.snd h
  exact hq2.1.ne' h2

/-- A band sum passes through the corner `b (0, 0)` of the band, a point of the first knot. -/
theorem IsBandSum.corner_left_mem (h : IsBandSum b K₁ K₂ K) : b (0, 0) ∈ K.carrier :=
  h.2.2.2.1 ⟨h.1.corner_left_mem, h.1.corner_left_notMem⟩

/-- A band sum passes through the corner `b (1, 0)` of the band, a point of the second knot. -/
theorem IsBandSum.corner_right_mem (h : IsBandSum b K₁ K₂ K) : b (1, 0) ∈ K.carrier :=
  h.2.2.2.2.1 ⟨h.1.corner_right_mem, h.1.corner_right_notMem⟩

/-- Whether a knot is a band sum of two knots along a band depends on the three knots only
through their images: their parametrizations and orientations play no part. -/
theorem IsBandSum.of_carrier_eq {K₁' K₂' K' : Knot.Link I M 1} (h : IsBandSum b K₁ K₂ K)
    (h₁ : K₁'.carrier = K₁.carrier) (h₂ : K₂'.carrier = K₂.carrier)
    (h₃ : K'.carrier = K.carrier) : IsBandSum b K₁' K₂' K' := by
  unfold IsBandSum IsBand at h ⊢
  rw [h₁, h₂, h₃]
  exact h

end Corner

/-! ### Images of bands -/

/-- The image of a band under a smooth injective immersion is a band between any two knots whose
sets of points are the images of those of the two knots. -/
theorem IsBand.map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] {b : ℝ × ℝ → M} {K₁ K₂ : Knot.Link I M 1} (hb : IsBand b K₁ K₂)
    {f : M → M'} (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) {K₁' K₂' : Knot.Link I' M' 1}
    (h₁ : K₁'.carrier = f '' K₁.carrier) (h₂ : K₂'.carrier = f '' K₂.carrier) :
    IsBand (f ∘ b) K₁' K₂' := by
  obtain ⟨hs, hi, hm, hK₁, hK₂⟩ := hb
  refine ⟨hf.comp hs, hinj.comp_injOn hi, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 : MDifferentiableAt I I' f (b p) := (hf.mdifferentiable (by simp)) _
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I b p := (hs.mdifferentiable (by simp)) _
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I' (f ∘ b) p =
        (mfderiv I I' f (b p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I b p) := mfderiv_comp p h1 h2
    intro v w hvw
    rw [h3] at hvw
    exact hm p hp (hd (b p) hvw)
  · rw [h₁, Function.comp_apply, hinj.mem_set_image]
    exact hK₁ p hp
  · rw [h₂, Function.comp_apply, hinj.mem_set_image]
    exact hK₂ p hp

end Kirby
