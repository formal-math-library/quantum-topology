/-
Nearby cycles of a holomorphic function as the direct image from the fibre of a tube.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LogSheets
import Canon.Lemmas.FurtherNotions.VanishingExt.Fibre
import Canon.Lemmas.FurtherNotions.VanishingExt.NearbyCycles
import Mathlib.Analysis.Calculus.Implicit

/-!
# Nearby cycles as the direct image from a fibre

Let `f` be holomorphic near a zero `x`, with a tube about its zeros and no critical points in the
tube off the zeros.  Near `x` the nearby cycles of `f` are the derived direct image of the constant
sheaf of the fibre of the tube under its collapse to the zeros.

## Main definitions

* `FurtherNotions.VanishingExt.Tube.footMap`: the map from the logarithms to the fibre.
* `FurtherNotions.VanishingExt.Tube.collapse`: the map from the fibre to the ball about the centre.
* `FurtherNotions.VanishingExt.Tube.nearbyFibreIso`: nearby cycles as a direct image.

## Main results

* `FurtherNotions.VanishingExt.Tube.isHomotopyEquivNear_fst`,
  `FurtherNotions.VanishingExt.Tube.isHomotopyEquivNear_snd`: the map to the fibre is a homotopy
  equivalence near a zero.
* `FurtherNotions.VanishingExt.exists_contractible_opens_le_of_chart`: a coordinate subspace is locally
  contractible.
-/

open CategoryTheory TopologicalSpace Filter Topology Metric TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FarTopology.CochainSheaf

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### The foot of a logarithm

Let `F` be the fibre of a tube about the zeros of `f`.  A logarithm `s` of the value of `f` at a
point `b` near the centre comes from a point of `F`, its foot: the flow towards the zeros takes `s`
to the sector, from where the flows lead to `F`.  Near a zero `p` of `f` the foot is a homotopy
equivalence from the logarithms to the points of `F` whose limit is near `p`: the flow takes the
logarithms to the sector, and the logarithms in the sector with small real part form a convex
set. -/

namespace Tube

variable {E : Type} [NormedAddCommGroup E] {f : E → ℂ} {x : E} (T : Tube f x) (η ρ : ℝ)

/-- The time that a logarithm needs to come to the sector. -/
def delay (η : ℝ) (s : ℂ) : ℝ := min 0 (Real.log η - |s.im| - s.re)

/-- The delay is continuous. -/
theorem continuous_delay : Continuous (delay η) := by
  unfold delay
  fun_prop

/-- The flow goes towards the zeros. -/
theorem delay_nonpos (s : ℂ) : delay η s ≤ 0 := min_le_left _ _

/-- After the delay the logarithm lies in the sector. -/
theorem add_delay_mem_sector (s : ℂ) : s + delay η s ∈ sector η := by
  have : delay η s ≤ Real.log η - |s.im| - s.re := min_le_right _ _
  simp only [sector, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]
  linarith

/-- In the sector there is no delay. -/
theorem delay_of_mem_sector {s : ℂ} (hs : s ∈ sector η) : delay η s = 0 :=
  min_eq_left (by have : s.re + |s.im| ≤ Real.log η := hs; linarith)

/-- The delay that is left after a part of it. -/
theorem delay_add_mul_delay (s : ℂ) {t : ℝ} (ht : t ≤ 1) :
    delay η (s + (t * delay η s : ℝ)) = (1 - t) * delay η s := by
  rcases le_total 0 (Real.log η - |s.im| - s.re) with h | h
  · have : delay η s = 0 := min_eq_left h
    simp [this]
  · have h' : delay η s = Real.log η - |s.im| - s.re := min_eq_right h
    rw [delay]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [show Real.log η - |s.im| - (s.re + t * delay η s) = (1 - t) * delay η s by rw [h']; ring]
    exact min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by linarith) (delay_nonpos η s))

/-- The logarithms of the sector with small real part form a convex set. -/
theorem path_mem_sector {s : ℂ} (hs : s ∈ sector η) {m : ℝ} (hm : m ≤ Real.log η) (hsm : s.re ≤ m)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : ((1 - t : ℝ) * s + (t * m : ℝ) : ℂ) ∈ sector η ∧
      ((1 - t : ℝ) * s + (t * m : ℝ) : ℂ).re ≤ m := by
  have hs : s.re + |s.im| ≤ Real.log η := hs
  have h₁' : 0 ≤ 1 - t := by linarith
  simp only [sector, Set.mem_ofPred_eq, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, abs_mul, abs_of_nonneg h₁']
  constructor <;> nlinarith

/-- The point of the fibre that a logarithm `s` of the value at `b` comes from: the flow towards the
zeros takes `s` to the sector, from where the flows lead to the fibre. -/
def logFoot (b : E) (s : ℂ) : E :=
  T.foot η (T.stretch (delay η s) b) (s + delay η s)

/-- The foot is continuous. -/
theorem continuous_logFoot : Continuous fun p : E × ℂ => T.logFoot η p.1 p.2 := by
  have h : Continuous fun p : E × ℂ => delay η p.2 := (continuous_delay η).comp continuous_snd
  exact (T.continuous_foot η).comp ((T.continuous_stretch.comp (h.prodMk continuous_fst)).prodMk
    (continuous_snd.add (Complex.continuous_ofReal.comp h)))

/-- The flows lead back from the foot. -/
theorem point_logFoot (b : E) (s : ℂ) :
    T.point η (T.logFoot η b s) (s + delay η s) = T.stretch (delay η s) b :=
  T.point_foot η _ _

variable {η} in
/-- The foot of a point that comes from the fibre. -/
theorem logFoot_point (a : E) {s : ℂ} (hs : s ∈ sector η) : T.logFoot η (T.point η a s) s = a := by
  rw [logFoot, delay_of_mem_sector η hs, T.stretch_zero, Complex.ofReal_zero, add_zero,
    T.foot_point]

/-- The foot does not change under the flow towards the sector. -/
theorem logFoot_stretch (b : E) (s : ℂ) {t : ℝ} (ht : t ≤ 1) :
    T.logFoot η (T.stretch (t * delay η s) b) (s + (t * delay η s : ℝ)) = T.logFoot η b s := by
  rw [logFoot, delay_add_mul_delay η s ht, ← T.stretch_add, add_assoc, ← Complex.ofReal_add,
    ← add_mul, ← add_mul, sub_add_cancel, add_sub_cancel, one_mul, logFoot]

/-- The reach is not negative. -/
theorem reach_nonneg (hη : 0 < η) : 0 ≤ T.reach η := by
  have := T.κ_pos
  have := T.K_nonneg
  rw [reach]
  positivity

section Complete

variable [CompleteSpace E] {η ρ} (hη : 0 < η) (hρ : ρ + 2 * T.reach η ≤ T.r)
include hη hρ

/-- The foot of a logarithm near the centre lies in the fibre. -/
theorem logFoot_mem_fibre {b : E} {s : ℂ} (hb : T.weight b < ρ) (hs : Complex.exp s = f b) :
    T.logFoot η b s ∈ T.fibre η (ρ + T.reach η) := by
  have h0 := T.reach_nonneg η hη
  have hb' : b ∈ T.core := hb.trans_le (by linarith)
  refine foot_mem_fibre hη (by linarith) le_rfl
    ((weight_stretch_le (delay_nonpos η s) hb').trans_lt hb) (add_delay_mem_sector η s) ?_
  rw [map_stretch_of_nonpos (delay_nonpos η s) hb', ← hs, Complex.ofReal_exp, ← Complex.exp_add,
    add_comm]

/-- Near a zero of `f` the flows move points only a little. -/
theorem eventually_logFoot {p : E} (hp : p ∈ ball x ρ) (hp0 : f p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m ≤ Real.log η, (∀ a ∈ T.fibre η (ρ + T.reach η), ∀ s ∈ sector η, s.re ≤ m →
        ‖T.point η a s - T.limit a‖ < ε) ∧
      ∀ᶠ b in 𝓝 p, b ∈ ball x T.r ∧ T.weight b < ρ ∧ (∀ t ≤ 0, ‖T.stretch t b - b‖ < ε) ∧
        ∀ s, Complex.exp s = f b → s.re ≤ m ∧ ‖T.limit (T.logFoot η b s) - b‖ < 2 * ε := by
  obtain ⟨m, hm⟩ := exists_norm_point_sub_limit_lt hη
    (by linarith : ρ + T.reach η + T.reach η ≤ T.r) hε
  have h0 := T.reach_nonneg η hη
  refine ⟨min m (Real.log η), min_le_right _ _, fun a ha s hs h => hm a ha s hs
    (h.trans (min_le_left _ _)), ?_⟩
  have hp' : p ∈ ball x T.r := ball_subset_ball (by linarith) hp
  have h1 : Tendsto (fun b => ‖f b‖) (𝓝 p) (𝓝 0) := by
    have := (T.continuousOn.continuousAt (isOpen_ball.mem_nhds hp')).norm
    rwa [ContinuousAt, hp0, norm_zero] at this
  have h2 : Tendsto (fun b => T.K * ‖f b‖ ^ T.κ) (𝓝 p) (𝓝 0) := by
    have := (h1.rpow_const (p := T.κ) (Or.inr T.κ_pos.le)).const_mul T.K
    rwa [Real.zero_rpow T.κ_pos.ne', mul_zero] at this
  have h3 : Tendsto T.weight (𝓝 p) (𝓝 ‖p - x‖) := by
    have := ((continuous_sub_right x).norm.tendsto p).add h2
    rwa [add_zero] at this
  filter_upwards [isOpen_ball.mem_nhds hp', h3.eventually_lt_const (mem_ball_iff_norm.1 hp),
    h2.eventually_lt_const hε, h1.eventually_lt_const (Real.exp_pos (min m (Real.log η)))]
    with b hbr hb hb₂ hb₁
  have h4 (t : ℝ) (ht : t ≤ 0) : ‖T.stretch t b - b‖ < ε := by
    have := norm_stretch_sub_le_of_nonpos ht (hb.trans_le (by linarith) : b ∈ T.core)
    have : 0 ≤ T.K * ‖f (T.stretch t b)‖ ^ T.κ := mul_nonneg T.K_nonneg (by positivity)
    linarith
  refine ⟨hbr, hb, h4, fun s hs => ?_⟩
  have h5 : s.re ≤ min m (Real.log η) := by
    rw [← hs, Complex.norm_exp] at hb₁
    exact (Real.exp_lt_exp.1 hb₁).le
  have h6 := hm _ (T.logFoot_mem_fibre hη hρ hb hs) _ (add_delay_mem_sector η s) (by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [delay_nonpos η s, min_le_left m (Real.log η)])
  rw [T.point_logFoot, norm_sub_rev] at h6
  have h7 := norm_add_le (T.limit (T.logFoot η b s) - T.stretch (delay η s) b)
    (T.stretch (delay η s) b - b)
  rw [sub_add_sub_cancel] at h7
  exact ⟨h5, by linarith [h4 _ (delay_nonpos η s)]⟩

end Complete

/-! ### The maps between the spaces -/

/-- The values of `f` on a subset. -/
abbrev valuesOn (f : E → ℂ) (U : Set E) : TopCat.of U → ℂ := fun b => f b

/-- The point and the logarithm of a point of the cover. -/
def pointAndLog (U : Set E) : C(expCover (valuesOn f U), E × ℂ) :=
  ⟨fun z => (z.1.1, z.1.2), (continuous_subtype_val.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)⟩

/-- The cover consists of pairs of a point and a logarithm. -/
theorem injective_pointAndLog (U : Set E) : Function.Injective (pointAndLog (f := f) U) :=
  fun _ _ h => Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (congrArg (fun p : E × ℂ => p.2) h))

/-- The logarithms of the values of `f` at the points near the centre, with a limit near it. -/
def nearLogs (U : Set E) : TopCat.{0} :=
  TopCat.of {z : expCover (valuesOn f U) // T.weight (pointAndLog U z).1 < ρ ∧
    T.limit (T.logFoot η (pointAndLog U z).1 (pointAndLog U z).2) ∈ ball x ρ}

/-- Their inclusion in the cover by logarithms. -/
def nearLogsIncl (U : Set E) : T.nearLogs η ρ U ⟶ expCover (valuesOn f U) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Pairs of points near a given point lie in a given neighbourhood. -/
theorem exists_pair_mem {U D : Set E} {W' : Opens (TopCat.of (U × D))} {b₀ : U} {z₀ : D}
    (h : ((b₀, z₀) : U × D) ∈ W') : ∃ ε > 0, ∀ (b : U) (z : D), ‖(b : E) - b₀‖ < ε →
      ‖(z : E) - z₀‖ < ε → ((b, z) : U × D) ∈ W' := by
  obtain ⟨ε, hε, h'⟩ := (Metric.isOpen_iff (α := U × D)).1 W'.2 _ h
  refine ⟨ε, hε, fun b z hb hz => h' ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
    dist_eq_norm]
  exact ⟨hb, hz⟩

section Maps

variable [CompleteSpace E]

/-- The collapse of the fibre to the zeros in the ball. -/
def collapse : TopCat.of (T.fibre η ρ) ⟶ TopCat.of (ball x ρ) :=
  TopCat.ofHom ⟨fun a => ⟨T.limit a, a.2.2.2⟩,
    (continuousOn_limit.comp_continuous continuous_subtype_val fun a => a.2.1).subtype_mk _⟩

variable {η ρ} (hη : 0 < η) (hρ : ρ + 2 * T.reach η ≤ T.r) {U : Set E}

/-- The foot of a logarithm, as a point of the fibre. -/
def footMap (U : Set E) : T.nearLogs η ρ U ⟶ TopCat.of (T.fibre η ρ) :=
  TopCat.ofHom ⟨fun z => ⟨T.logFoot η z.1.1.1 z.1.1.2,
    have h := T.logFoot_mem_fibre hη hρ z.2.1 z.1.2
    ⟨h.1, h.2.1, z.2.2⟩⟩, ((T.continuous_logFoot η).comp ((pointAndLog U).continuous.comp
        (T.nearLogsIncl η ρ U).hom.continuous)).subtype_mk _⟩

/-- A continuous choice of logarithms. -/
def toNearLogs {X : Type*} [TopologicalSpace X] (b : C(X, E × ℂ)) (hb : ∀ y, (b y).1 ∈ U)
    (he : ∀ y, Complex.exp (b y).2 = f (b y).1) (hw : ∀ y, T.weight (b y).1 < ρ)
    (hl : ∀ y, T.limit (T.logFoot η (b y).1 (b y).2) ∈ ball x ρ) : C(X, T.nearLogs η ρ U) :=
  ⟨fun y => ⟨⟨⟨⟨(b y).1, hb y⟩, (b y).2⟩, he y⟩, hw y, hl y⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
      (Continuous.subtype_mk ?_ _) ?_) _) _
    · fun_prop
    · fun_prop⟩

/-- The cover by logarithms has the same points near a zero as its part near the centre. -/
theorem isHomotopyEquivNear_fst {b₀ : U} {z₀ : ball x ρ} (h : (z₀ : E) = b₀) (h0 : f b₀ = 0) :
    IsHomotopyEquivNear (pairMap_fst (valuesOn f U) (T.collapse η ρ) (T.nearLogsIncl η ρ U)
      (T.footMap hη hρ U)) ((b₀, z₀) : U × ball x ρ) := by
  intro W' hW'
  obtain ⟨ε₁, hε₁, hW⟩ := exists_pair_mem hW'
  obtain ⟨ε₂, hε₂, hρ'⟩ := Metric.isOpen_iff.1 isOpen_ball _ z₀.2
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m, hm, hT, hp'⟩ := T.eventually_logFoot hη hρ (p := b₀) (h ▸ z₀.2) h0
    (show 0 < ε / 4 by linarith)
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1
    (hp'.and (ball_mem_nhds (b₀ : E) (half_pos hε)))
  have hO' (b : E) (s : ℂ) (hb : b ∈ O) (hs : Complex.exp s = f b) :
      ‖b - b₀‖ < ε₁ ∧ ‖T.limit (T.logFoot η b s) - z₀‖ < ε := by
    obtain ⟨⟨-, h1, h2, h3⟩, h4⟩ := hO b hb
    have h5 := (h3 s hs).2
    have h6 := norm_add_le (T.limit (T.logFoot η b s) - b) (b - b₀)
    rw [sub_add_sub_cancel] at h6
    rw [dist_eq_norm] at h4
    exact ⟨by linarith, by rw [h]; linarith⟩
  let V : Opens (TopCat.of U) := ⟨Subtype.val ⁻¹' O, hOo.preimage continuous_subtype_val⟩
  let σ : C((Opens.map (expProjection (valuesOn f U))).obj V,
      (Opens.map (pairMap (valuesOn f U) (T.collapse η ρ) (T.nearLogsIncl η ρ U)
        (T.footMap hη hρ U))).obj W') :=
    ⟨fun y => ⟨T.toNearLogs ((pointAndLog U).comp ⟨Subtype.val, continuous_subtype_val⟩)
      (fun y => y.1.1.1.2) (fun y => y.1.2) (fun y => (hO _ y.2).1.2.1)
      (fun y => hρ' (mem_ball_iff_norm.2 ((hO' _ _ y.2 y.1.2).2.trans_le hε₂))) y,
        hW _ _ (hO' _ _ y.2 y.1.2).1 ((hO' _ _ y.2 y.1.2).2.trans_le hε₁)⟩,
      (ContinuousMap.continuous _).subtype_mk _⟩
  exact ⟨V, W' ⊓ (Opens.map TopCat.prodFst).obj V, inf_le_left, inf_le_right, σ, ⟨hW', hpO⟩,
    fun _ => rfl, .refl _⟩

/-- The fibre has the homotopy type of the part of the cover by logarithms near a zero. -/
theorem isHomotopyEquivNear_snd (hU : ball x T.r ⊆ U) {b₀ : U} {z₀ : ball x ρ} (h : (z₀ : E) = b₀)
    (h0 : f b₀ = 0) : IsHomotopyEquivNear (pairMap_snd (valuesOn f U) (T.collapse η ρ)
      (T.nearLogsIncl η ρ U) (T.footMap hη hρ U)) ((b₀, z₀) : U × ball x ρ) := by
  intro W' hW'
  obtain ⟨ε₁, hε₁, hW⟩ := exists_pair_mem hW'
  have hρ₁ : ρ ≤ T.r := by linarith [T.reach_nonneg η hη]
  -- points near the zero lie near the centre
  obtain ⟨m₀, -, -, hw⟩ := T.eventually_logFoot hη hρ (p := b₀) (h ▸ z₀.2) h0 one_pos
  obtain ⟨ε₂, hε₂, hw⟩ := Metric.eventually_nhds_iff.1
    (hw.and (isOpen_ball.mem_nhds (h ▸ z₀.2 : (b₀ : E) ∈ ball x ρ)))
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  have hw' (b : E) (hb : ‖b - b₀‖ < ε) := hw (y := b) (by
    rw [dist_eq_norm]
    linarith)
  obtain ⟨m, hm, hT, hp'⟩ := T.eventually_logFoot hη hρ (p := b₀) (h ▸ z₀.2) h0 (half_pos hε)
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1
    (hp'.and (ball_mem_nhds (b₀ : E) (half_pos hε)))
  let V : Opens (TopCat.of (ball x ρ)) :=
    ⟨Subtype.val ⁻¹' ball (b₀ : E) (ε / 2), isOpen_ball.preimage continuous_subtype_val⟩
  let O' : Opens (TopCat.of U) := ⟨Subtype.val ⁻¹' O, hOo.preimage continuous_subtype_val⟩
  -- a continuous choice of logarithms near the zero gives a map
  let mk {X : Type} [TopologicalSpace X] (b : C(X, E × ℂ))
      (he : ∀ y, Complex.exp (b y).2 = f (b y).1) (h₁ : ∀ y, ‖(b y).1 - b₀‖ < ε)
      (h₂ : ∀ y, ‖T.limit (T.logFoot η (b y).1 (b y).2) - b₀‖ < ε) :
      C(X, (Opens.map (pairMap (valuesOn f U) (T.collapse η ρ) (T.nearLogsIncl η ρ U)
        (T.footMap hη hρ U))).obj W') :=
    ⟨fun y => ⟨T.toNearLogs b (fun y => hU (hw' _ (h₁ y)).1.1) he (fun y => (hw' _ (h₁ y)).1.2.1)
      (fun y => (hw' _ (h₂ y)).2) y,
      hW _ _ ((h₁ y).trans_le hε₁) (by rw [h]; exact (h₂ y).trans_le hε₁)⟩,
      (ContinuousMap.continuous _).subtype_mk _⟩
  -- so does a point of the fibre with a logarithm in the sector
  have hρ₂ : ρ + T.reach η ≤ T.r := by linarith [T.reach_nonneg η hη]
  let mkPoint {X : Type} [TopologicalSpace X] (a : C(X, T.fibre η ρ)) (c : C(X, ℂ))
      (hc : ∀ y, c y ∈ sector η) (hm : ∀ y, (c y).re ≤ m)
      (ha : ∀ y, ‖T.limit (a y) - b₀‖ < ε / 2) :=
    mk (X := X) ⟨fun y => (T.point η (a y) (c y), c y), ((T.continuous_point η).comp
        ((continuous_subtype_val.comp a.continuous).prodMk c.continuous)).prodMk c.continuous⟩
      (fun y => (map_point_and_norm_sub_le hη hρ₂ (a y).2 (hc y)).1.symm)
      (fun y => by
        have h1 := hT (a y) ⟨(a y).2.1, (a y).2.2.1,
          ball_subset_ball (by linarith [T.reach_nonneg η hη]) (a y).2.2.2⟩ _ (hc y) (hm y)
        have h2 := norm_add_le (T.point η (a y) (c y) - T.limit (a y)) (T.limit (a y) - b₀)
        rw [sub_add_sub_cancel] at h2
        exact h2.trans_lt (by linarith [ha y]))
      (fun y => by
        simpa only [ContinuousMap.coe_mk, T.logFoot_point _ (hc y)] using
          (ha y).trans (half_lt_self hε))
  have hms : (m : ℂ) ∈ sector η := by simpa [sector] using hm
  have hV (z : ball x ρ) (hz : z ∈ V) : ‖(z : E) - b₀‖ < ε / 2 := mem_ball_iff_norm.1 hz
  let σ := mkPoint (X := (Opens.map (T.collapse η ρ)).obj V) ⟨Subtype.val, continuous_subtype_val⟩
    (.const _ (m : ℂ)) (fun _ => hms) (fun _ => le_rfl) (fun y => hV _ y.2)
  refine ⟨V, W' ⊓ ((Opens.map TopCat.prodFst).obj O' ⊓ (Opens.map TopCat.prodSnd).obj V),
    inf_le_left, inf_le_right.trans inf_le_right, σ, ⟨hW', hpO, ?_⟩,
    fun y => Subtype.ext (T.logFoot_point _ hms), ?_⟩
  · exact mem_ball_iff_norm.2 (by simpa [h] using half_pos hε)
  -- the two homotopies
  let g' := pairMap (valuesOn f U) (T.collapse η ρ) (T.nearLogsIncl η ρ U) (T.footMap hη hρ U)
  let X := (Opens.map g').obj
    (W' ⊓ ((Opens.map TopCat.prodFst).obj O' ⊓ (Opens.map TopCat.prodSnd).obj V))
  let q : C(X, E × ℂ) := (pointAndLog U).comp ((T.nearLogsIncl η ρ U).hom.comp
    ⟨Subtype.val, continuous_subtype_val⟩)
  have hqO (y : X) : (q y).1 ∈ O := y.2.2.1
  have hqe (y : X) : Complex.exp (q y).2 = f (q y).1 := y.1.1.2
  have hqV (y : X) : ‖T.limit (T.logFoot η (q y).1 (q y).2) - b₀‖ < ε / 2 := hV _ y.2.2.2
  have hqd : Continuous fun y : X => delay η (q y).2 :=
    (continuous_delay η).comp (continuous_snd.comp q.continuous)
  have hqt (t : unitInterval) (y : X) : (t : ℝ) * delay η (q y).2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos t.2.1 (delay_nonpos η _)
  have hqt' : Continuous fun z : unitInterval × X => (z.1 : ℝ) * delay η (q z.2).2 :=
    (continuous_subtype_val.comp continuous_fst).mul (hqd.comp continuous_snd)
  have hqs (y : X) : ((q y).2 + delay η (q y).2 : ℂ).re ≤ m := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [((hO _ (hqO y)).1.2.2.2 _ (hqe y)).1, delay_nonpos η (q y).2]
  let H₁ := mk (X := unitInterval × X) ⟨fun z => (T.stretch (z.1 * delay η (q z.2).2) (q z.2).1,
      (q z.2).2 + (z.1 * delay η (q z.2).2 : ℝ)), (T.continuous_stretch.comp (hqt'.prodMk
        (continuous_fst.comp (q.continuous.comp continuous_snd)))).prodMk
          ((continuous_snd.comp (q.continuous.comp continuous_snd)).add
            (Complex.continuous_ofReal.comp hqt'))⟩
    (fun z => by
      simp only [ContinuousMap.coe_mk]
      rw [map_stretch_of_nonpos (hqt _ _) ((hO _ (hqO z.2)).1.2.1.trans_le hρ₁), ← hqe,
        Complex.ofReal_exp, ← Complex.exp_add, add_comm])
    (fun z => by
      have h1 := (hO _ (hqO z.2)).1.2.2.1 _ (hqt z.1 z.2)
      have h2 := mem_ball_iff_norm.1 (hO _ (hqO z.2)).2
      have h3 := norm_add_le (T.stretch (z.1 * delay η (q z.2).2) (q z.2).1 - (q z.2).1)
        ((q z.2).1 - b₀)
      rw [sub_add_sub_cancel] at h3
      simp only [ContinuousMap.coe_mk]
      linarith)
    (fun z => by
      simp only [ContinuousMap.coe_mk]
      rw [T.logFoot_stretch η _ _ z.1.2.2]
      exact (hqV z.2).trans (half_lt_self hε))
  let H₂ := mkPoint (X := unitInterval × X)
    ((T.footMap hη hρ U).hom.comp ⟨fun z => z.2.1, continuous_subtype_val.comp continuous_snd⟩)
    ⟨fun z => (1 - z.1 : ℝ) * ((q z.2).2 + delay η (q z.2).2) + (z.1 * m : ℝ), by
      have h1 : Continuous fun z : unitInterval × X => (q z.2).2 + (delay η (q z.2).2 : ℂ) :=
        (continuous_snd.comp (q.continuous.comp continuous_snd)).add
          (Complex.continuous_ofReal.comp (hqd.comp continuous_snd))
      fun_prop⟩
    (fun z => (path_mem_sector η (add_delay_mem_sector η _) hm (hqs z.2) z.1.2.1 z.1.2.2).1)
    (fun z => (path_mem_sector η (add_delay_mem_sector η _) hm (hqs z.2) z.1.2.1 z.1.2.2).2)
    (fun z => hqV z.2)
  have hext (z₁ z₂ : (Opens.map g').obj W') (h : pointAndLog U z₁.1.1 = pointAndLog U z₂.1.1) :
      z₁ = z₂ := Subtype.ext (Subtype.ext (injective_pointAndLog U h))
  let y₀ : C(X, unitInterval × X) := ⟨fun y => (1, y), by fun_prop⟩
  refine .symm (.trans (g := H₁.comp y₀) ⟨⟨H₁, fun y => hext _ _ (Prod.ext ?_ ?_), fun y => rfl⟩⟩
    ⟨⟨H₂, fun y => hext _ _ ?_, fun y => hext _ _ ?_⟩⟩)
  · exact (congrArg (fun t => T.stretch t (q y).1) (zero_mul _)).trans (T.stretch_zero _)
  · refine (congrArg (fun t : ℝ => (q y).2 + (t : ℂ)) (zero_mul _)).trans ?_
    rw [Complex.ofReal_zero, add_zero]
    rfl
  · have h : ((1 - (0 : unitInterval) : ℝ) * ((q y).2 + delay η (q y).2) +
        ((0 : unitInterval) * m : ℝ) : ℂ) = (q y).2 + delay η (q y).2 := by simp
    refine (congrArg (fun c : ℂ => (T.point η (T.logFoot η (q y).1 (q y).2) c, c)) h).trans ?_
    exact Prod.ext ((T.point_logFoot η _ _).trans
      (congrArg (fun t => T.stretch t (q y).1) (one_mul _).symm))
      (congrArg (fun t : ℝ => (q y).2 + (t : ℂ)) (one_mul _).symm)
  · have h : ((1 - (1 : unitInterval) : ℝ) * ((q y).2 + delay η (q y).2) +
        ((1 : unitInterval) * m : ℝ) : ℂ) = m := by simp
    exact congrArg (fun c : ℂ => (T.point η (T.logFoot η (q y).1 (q y).2) c, c)) h

end Maps

end Tube

/-! ### Nearby cycles -/

attribute [local instance] HasDerivedCategory.standard

/-- A set that is a coordinate subspace near a point has small contractible neighbourhoods. -/
theorem exists_contractible_opens_le_of_chart {E B K : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [SeminormedAddCommGroup K] [NormedSpace ℝ K]
    (φ : OpenPartialHomeomorph E (B × K)) {S : Set E} {a : S} (ha : (a : E) ∈ φ.source)
    (hS : ∀ᶠ b in 𝓝 (a : E), b ∈ S ↔ (φ b).1 = (φ a).1) (V : Opens S) (hV : a ∈ V) :
    ∃ W : Opens S, W ≤ V ∧ a ∈ W ∧ ContractibleSpace W := by
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 V.2
  have hOV (b : S) : (b : E) ∈ O ↔ b ∈ V := Set.ext_iff.1 hOV b
  obtain ⟨N, hN, hNo, haN⟩ := _root_.eventually_nhds_iff.1 hS
  let T : Set (B × K) := φ.target ∩ φ.symm ⁻¹' (N ∩ O)
  have hT : IsOpen T := φ.isOpen_inter_preimage_symm (hNo.inter hO)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hT.preimage (Continuous.prodMk_right (φ a).1))
    (φ a).2 ⟨φ.map_source ha, by simpa [φ.left_inv ha] using ⟨haN, (hOV a).2 hV⟩⟩
  let A : Set E := φ.source ∩ φ ⁻¹' (Prod.snd ⁻¹' ball (φ a).2 r)
  have hA : IsOpen A := φ.isOpen_inter_preimage (isOpen_ball.preimage continuous_snd)
  let W : Opens S := ⟨Subtype.val ⁻¹' (A ∩ (N ∩ O)),
    (hA.inter (hNo.inter hO)).preimage continuous_subtype_val⟩
  have hφ (w : ball (φ a).2 r) : φ (φ.symm ((φ a).1, (w : K))) = ((φ a).1, (w : K)) :=
    φ.right_inv (hball w.2).1
  let e : W ≃ₜ ball (φ a).2 r :=
    { toFun b := ⟨(φ b).2, b.2.1.2⟩
      invFun w := ⟨⟨φ.symm ((φ a).1, (w : K)), (hN _ (hball w.2).2.1).2 (by rw [hφ])⟩,
        ⟨φ.map_target (hball w.2).1, by
          rw [Set.mem_preimage, hφ]
          exact w.2⟩, (hball w.2).2⟩
      left_inv b := Subtype.ext (Subtype.ext (by
        simp only
        rw [← (hN _ b.2.2.1).1 b.1.2, φ.left_inv b.2.1.1]))
      right_inv w := Subtype.ext (by
        simp only
        rw [hφ])
      continuous_toFun := (continuous_snd.comp (φ.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun b => b.2.1.1)).subtype_mk _
      continuous_invFun := ((φ.continuousOn_symm.comp_continuous
        ((Continuous.prodMk_right _).comp continuous_subtype_val)
          fun w => (hball w.2).1).subtype_mk _).subtype_mk _ }
  have := (convex_ball (φ a).2 r).contractibleSpace ⟨_, mem_ball_self hr⟩
  exact ⟨W, fun b hb => (hOV b).1 hb.2.2, ⟨⟨ha, mem_ball_self hr⟩, haN, (hOV a).2 hV⟩,
    e.contractibleSpace⟩

namespace Tube

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : E → ℂ} {x : E}
  {T : Tube f x} {η ρ : ℝ}

/-- The fibre of a tube has small contractible open sets. -/
theorem exists_contractible_opens_le_fibre (hη : 0 < η)
    (hd : ∀ b ∈ ball x T.r, f b ≠ 0 → AnalyticAt ℂ f b ∧ fderiv ℂ f b ≠ 0) (a : T.fibre η ρ)
    (V : Opens (T.fibre η ρ)) (hV : a ∈ V) :
    ∃ W : Opens (T.fibre η ρ), W ≤ V ∧ a ∈ W ∧ ContractibleSpace W := by
  obtain ⟨ha, hda⟩ := hd a (T.core_subset_ball a.2.1) (by
    rw [a.2.2.1]
    exact_mod_cast hη.ne')
  have hs := ha.hasStrictFDerivAt
  have hr : (fderiv ℂ f a).range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective fun h => hda (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v))
  refine exists_contractible_opens_le_of_chart (hs.implicitToOpenPartialHomeomorph f _ hr)
    (hs.mem_implicitToOpenPartialHomeomorph_source hr) ?_ V hV
  filter_upwards [(isOpen_core_inter_limit (T := T)).mem_nhds ⟨a.2.1, a.2.2.2⟩] with b hb
  rw [hs.implicitToOpenPartialHomeomorph_fst, hs.implicitToOpenPartialHomeomorph_fst, a.2.2.1]
  exact ⟨fun h => h.2.1, fun h => ⟨hb.1, h, hb.2⟩⟩

/-- **Nearby cycles as the direct image from a fibre**, on a space `P` over the zeros of `f` near
the centre. -/
def nearbyFibreIso (k : Type) [CommRing k] (hη : 0 < η) (hρ : ρ + 2 * T.reach η ≤ T.r)
    (hd : ∀ b ∈ ball x T.r, f b ≠ 0 → AnalyticAt ℂ f b ∧ fderiv ℂ f b ≠ 0) {U : Set E}
    (hU : ball x T.r ⊆ U) (hUo : IsOpen U) (hf : ContinuousOn f U) {P : TopCat.{0}}
    (i : P ⟶ TopCat.of U) (u : P ⟶ TopCat.of (ball x ρ)) (hiu : ∀ p, (u p).1 = (i p).1)
    (h0 : ∀ p, f (i p).1 = 0) :
    DerivedCategory.Q.obj ((nearbyCycles k (valuesOn f U) i).obj
      ((CochainComplex.singleFunctor _ 0).obj (unitSheaf k (TopCat.of U)))) ≅
    DerivedCategory.Plus.ι.obj ((inverseImagePlus k u).obj
      ((directImagePlus k (T.collapse η ρ)).obj (constantPlus k (TopCat.of (T.fibre η ρ))))) := by
  haveI : MetrizableSpace (expCover (valuesOn f U)) :=
    inferInstanceAs (MetrizableSpace {p : U × ℂ // Complex.exp p.2 = f p.1})
  haveI : MetrizableSpace (T.nearLogs η ρ U) :=
    (IsEmbedding.subtypeVal : IsEmbedding (T.nearLogsIncl η ρ U)).metrizableSpace
  haveI : MetrizableSpace (TopCat.of (T.fibre η ρ)) :=
    inferInstanceAs (MetrizableSpace (T.fibre η ρ))
  have hUc (b : TopCat.of U) : ∃ e : OpenPartialHomeomorph (TopCat.of U) E, b ∈ e.source :=
    haveI : Nonempty (TopCat.of U) := ⟨b⟩
    ⟨(hUo.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _, trivial⟩
  have hc : Continuous (valuesOn f U) := hf.domRestrict
  exact nearbyCyclesIso k i u paracompactSpace_opens (exists_contractible_opens_le
    (exists_chart_expCover hc hUc)) paracompactSpace_opens
    (exists_contractible_opens_le_fibre hη hd) paracompactSpace_opens
    (fun p => T.isHomotopyEquivNear_fst hη hρ (hiu p) (h0 p))
    (fun p => T.isHomotopyEquivNear_snd hη hρ hU (hiu p) (h0 p))

end Tube

end FurtherNotions.VanishingExt

end
