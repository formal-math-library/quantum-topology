/-
A connected sum of knots is isotopic to a stack of Morse knots.
-/
import Canon.Lemmas.Kontsevich.Sum.Stacked
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Diagram.CrossinglessDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The sum position, turned upright

Three knots in sum position (`Knot.IsSumPosition`) share arcs of the unit circle of the plane
`z = 0`, and the plane `x = 0` separates the two summands.  The linear map
`(x, y, z) ↦ (y, z, x + a y + b z)` turns the first coordinate into the height and shears it.
For small slopes `a`, `b` the images of the three knots are stacked along the level `0`
(`Kontsevich.Invariance.IsStacked`): the circle becomes a round curve with the height
`cos t + a sin t`, whose two halves are the cap of the lower knot and the cup of the upper
knot.  For almost all slopes the three images are Morse knots.  Hence a connected sum of knots
is presented, up to isotopy, by pictures in the relation `Picture.IsSum`
(`Kontsevich.Invariance.exists_isSum_of_isConnectedSum`).

## Main definitions

* `Kontsevich.Invariance.upright`: a knot turned upright and sheared.

## Main statements

* `Kontsevich.Invariance.isStacked_of_round`: knots that follow a round curve near the level
  are stacked.
* `Kontsevich.Invariance.exists_small_shear_isMorse`: small shears that make finitely many
  knots Morse knots.
* `Kontsevich.Invariance.exists_isStacked_of_isConnectedSum`: the knots of a connected sum are
  isotopic to stacked Morse knots.
* `Kontsevich.Invariance.exists_isSum_of_isConnectedSum`: the pictures of a connected sum.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### The round curve -/

/-- The height `cos t + a sin t` of the unit circle of the plane `z = 0`, turned upright and
sheared with the slope `a`. -/
def roundHeight (a t : ℝ) : ℝ := Real.cos t + a * Real.sin t

/-- The height of the round curve is a cosine, shifted by `arctan a`. -/
theorem roundHeight_eq (a t : ℝ) :
    roundHeight a t = Real.sqrt (1 + a ^ 2) * Real.cos (t - Real.arctan a) := by
  have hr : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
  unfold roundHeight
  field_simp

/-- The derivative of the height of the round curve. -/
theorem hasDerivAt_roundHeight (a t : ℝ) :
    HasDerivAt (roundHeight a) (-(Real.sqrt (1 + a ^ 2) * Real.sin (t - Real.arctan a))) t := by
  have hr : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h : HasDerivAt (roundHeight a) (-Real.sin t + a * Real.cos t) t :=
    (Real.hasDerivAt_cos t).add ((Real.hasDerivAt_sin t).const_mul a)
  convert h using 1
  rw [Real.sin_sub, Real.cos_arctan, Real.sin_arctan]
  field_simp
  ring

/-- Where the round curve is not below the level `0`, the cosine is larger than `-|a|`. -/
theorem neg_abs_le_cos_of_roundHeight_nonneg {a t : ℝ} (h : 0 ≤ roundHeight a t) :
    -|a| ≤ Real.cos t := by
  have h1 : |a * Real.sin t| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one t)
  have h2 := le_abs_self (a * Real.sin t)
  unfold roundHeight at h
  linarith

/-- Where the round curve is not above the level `0`, the cosine is smaller than `|a|`. -/
theorem cos_le_abs_of_roundHeight_nonpos {a t : ℝ} (h : roundHeight a t ≤ 0) :
    Real.cos t ≤ |a| := by
  have h1 : |a * Real.sin t| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one t)
  have h2 := neg_abs_le (a * Real.sin t)
  unfold roundHeight at h
  linarith

/-- **Knots along a round curve are stacked.**  Let the height of the lower knot `Jl` be that of
the round curve where `cos t > c₁` and negative elsewhere, let the height of the upper knot `Ju`
be that of the round curve where `cos t < c₂` and positive elsewhere, and let `J` follow `Ju`
where `cos t > c₁` and `Jl` where `cos t < c₂`.  If `|a| < -c₁` and `|a| < c₂` the three knots
are stacked along the level `0`. -/
theorem isStacked_of_round {Jl Ju J : Knot3} {a c₁ c₂ : ℝ} (hc₁ : |a| < -c₁) (hc₂ : |a| < c₂)
    (hl_round : ∀ t, c₁ < Real.cos t → Jl.height 0 t = roundHeight a t)
    (hu_round : ∀ t, Real.cos t < c₂ → Ju.height 0 t = roundHeight a t)
    (hl_body : ∀ t, Real.cos t ≤ c₁ → Jl.height 0 t < 0)
    (hu_body : ∀ t, c₂ ≤ Real.cos t → 0 < Ju.height 0 t)
    (hJu : ∀ t, c₁ < Real.cos t → J 0 t = Ju 0 t)
    (hJl : ∀ t, Real.cos t < c₂ → J 0 t = Jl 0 t) :
    IsStacked Jl Ju J (Real.arctan a - Real.pi / 2) (Real.arctan a + Real.pi / 2)
      (Real.arctan a) (Real.arctan a + Real.pi) 0 := by
  have hpi := Real.pi_pos
  set t₀ := Real.arctan a with ht₀
  set r := Real.sqrt (1 + a ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hg : ∀ t, roundHeight a t = r * Real.cos (t - t₀) := roundHeight_eq a
  -- the sign of the round height on the two arcs
  have hup_nonneg : ∀ t ∈ Icc (t₀ - Real.pi / 2) (t₀ + Real.pi / 2), 0 ≤ roundHeight a t := by
    intro t ht
    rw [hg]
    exact mul_nonneg hr0.le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hup_pos : ∀ t ∈ Ioo (t₀ - Real.pi / 2) (t₀ + Real.pi / 2), 0 < roundHeight a t := by
    intro t ht
    rw [hg]
    exact mul_pos hr0 (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hlo_nonpos : ∀ t ∈ Icc (t₀ + Real.pi / 2) (t₀ - Real.pi / 2 + 2 * Real.pi),
      roundHeight a t ≤ 0 := by
    intro t ht
    rw [hg]
    exact mul_nonpos_of_nonneg_of_nonpos hr0.le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
  have hlo_neg : ∀ t ∈ Ioo (t₀ + Real.pi / 2) (t₀ - Real.pi / 2 + 2 * Real.pi),
      roundHeight a t < 0 := by
    intro t ht
    rw [hg]
    exact mul_neg_of_pos_of_neg hr0
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2]))
  -- the arcs lie in the parts where the knots are round
  have hup_c : ∀ t ∈ Icc (t₀ - Real.pi / 2) (t₀ + Real.pi / 2), c₁ < Real.cos t := fun t ht =>
    by linarith [neg_abs_le_cos_of_roundHeight_nonneg (hup_nonneg t ht)]
  have hlo_c : ∀ t ∈ Icc (t₀ + Real.pi / 2) (t₀ - Real.pi / 2 + 2 * Real.pi),
      Real.cos t < c₂ := fun t ht =>
    by linarith [cos_le_abs_of_roundHeight_nonpos (hlo_nonpos t ht)]
  -- the derivatives of the heights where the knots are round
  have hdl : ∀ t, c₁ < Real.cos t →
      deriv (Jl.height 0) t = -(r * Real.sin (t - t₀)) := by
    intro t ht
    have hev : Jl.height 0 =ᶠ[𝓝 t] roundHeight a := by
      filter_upwards [(isOpen_lt continuous_const Real.continuous_cos).mem_nhds ht] with s hs
        using hl_round s hs
    rw [hev.deriv_eq, (hasDerivAt_roundHeight a t).deriv]
  have hdu : ∀ t, Real.cos t < c₂ →
      deriv (Ju.height 0) t = -(r * Real.sin (t - t₀)) := by
    intro t ht
    have hev : Ju.height 0 =ᶠ[𝓝 t] roundHeight a := by
      filter_upwards [(isOpen_lt Real.continuous_cos continuous_const).mem_nhds ht] with s hs
        using hu_round s hs
    rw [hev.deriv_eq, (hasDerivAt_roundHeight a t).deriv]
  refine
    { lt := by linarith
      lt_period := by linarith
      eq_upper := fun t ht => hJu t (hup_c t ht)
      eq_lower := fun t ht => hJl t (hlo_c t ht)
      deriv_upper := ?_
      deriv_lower := ?_
      upper_gt := ?_
      upper_ge := ?_
      upper_le := ?_
      lower_lt := ?_
      lower_le := ?_
      lower_ge := ?_
      cup_mem := ⟨by linarith, by linarith⟩
      cup_deriv := ?_
      cup_crit := ?_
      cap_mem := ⟨by linarith, by linarith⟩
      cap_deriv := ?_
      cap_crit := ?_ }
  · intro t ht
    have hev : J.height 0 =ᶠ[𝓝 t] Ju.height 0 := by
      filter_upwards [(isOpen_lt continuous_const Real.continuous_cos).mem_nhds (hup_c t ht)]
        with s hs using height_eq_of_eq (hJu s hs)
    exact hev.deriv_eq
  · intro t ht
    have hev : J.height 0 =ᶠ[𝓝 t] Jl.height 0 := by
      filter_upwards [(isOpen_lt Real.continuous_cos continuous_const).mem_nhds (hlo_c t ht)]
        with s hs using height_eq_of_eq (hJl s hs)
    exact hev.deriv_eq
  · intro t ht
    by_cases hc : Real.cos t < c₂
    · rw [hu_round t hc]
      exact hup_pos t ht
    · exact hu_body t (not_lt.1 hc)
  · intro t ht
    by_cases hc : Real.cos t < c₂
    · rw [hu_round t hc]
      exact hup_nonneg t ht
    · exact (hu_body t (not_lt.1 hc)).le
  · intro t ht
    rw [hu_round t (hlo_c t ht)]
    exact hlo_nonpos t ht
  · intro t ht
    by_cases hc : c₁ < Real.cos t
    · rw [hl_round t hc]
      exact hlo_neg t ht
    · exact hl_body t (not_lt.1 hc)
  · intro t ht
    by_cases hc : c₁ < Real.cos t
    · rw [hl_round t hc]
      exact hlo_nonpos t ht
    · exact (hl_body t (not_lt.1 hc)).le
  · intro t ht
    rw [hl_round t (hup_c t ht)]
    exact hup_nonneg t ht
  · rw [hdu _ (hlo_c _ ⟨by linarith, by linarith⟩), add_sub_cancel_left, Real.sin_pi, mul_zero,
      neg_zero]
  · intro t ht hd
    rw [hdu t (hlo_c t ht), neg_eq_zero] at hd
    have hsin : Real.sin (t - t₀) = 0 := by
      rcases mul_eq_zero.1 hd with h0 | h0
      · exact absurd h0 hr0.ne'
      · exact h0
    have hsin' : Real.sin (t - t₀ - Real.pi) = 0 := by
      rw [Real.sin_sub_pi, hsin, neg_zero]
    have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])).1 hsin'
    linarith
  · rw [hdl _ (hup_c _ ⟨by linarith, by linarith⟩), sub_self, Real.sin_zero, mul_zero, neg_zero]
  · intro t ht hd
    rw [hdl t (hup_c t ht), neg_eq_zero] at hd
    have hsin : Real.sin (t - t₀) = 0 := by
      rcases mul_eq_zero.1 hd with h0 | h0
      · exact absurd h0 hr0.ne'
      · exact h0
    have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])).1 hsin
    linarith

/-! ### Turning a knot upright -/

/-- The knot `k` turned upright and sheared: the image of `k` under the linear map
`(x, y, z) ↦ (y, z, x + a y + b z)`, so that the first coordinate becomes the height, up to the
shear with the slopes `a` and `b`. -/
def upright (k : Knot3) (a b : ℝ) : Knot3 := (k.mapEquiv (Knot.coordShift 2)).shear a b

/-- The height of the upright knot. -/
theorem height_upright (k : Knot3) (a b t : ℝ) :
    (upright k a b).height 0 t = k 0 t 0 + a * k 0 t 1 + b * k 0 t 2 := by
  show upright k a b 0 t 2 = _
  simp [upright, Knot.coordShift_apply]

/-- The upright knot is isotopic to the knot. -/
theorem isotopic_upright (k : Knot3) (a b : ℝ) : (upright k a b).IsotopicB k :=
  ((k.mapEquiv (Knot.coordShift 2)).isotopic_shear a b).symm.trans
    (k.isotopic_mapEquiv_of_det_pos (Knot.coordShift 2) (Knot.det_coordShift_pos 2))

/-- Knots with a common point have upright knots with a common point. -/
theorem upright_eq_of_eq {k k' : Knot3} (a b : ℝ) {t : ℝ} (h : k 0 t = k' 0 t) :
    upright k a b 0 t = upright k' a b 0 t := by
  simp [upright, h]

/-- For finitely many knots there are arbitrarily small slopes `a`, `b` such that the shear
`(x, y, z) ↦ (x, y, z + a x + b y)` makes all of them Morse knots. -/
theorem exists_small_shear_isMorse {m : ℕ} (Ls : Fin m → Knot3) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, |a| < ε ∧ |b| < ε ∧ ∀ j, ((Ls j).shear a b).IsMorse := by
  have hc : ∀ (j : Fin m) (i : Fin 3), ContDiff ℝ ∞ fun s => Ls j 0 s i := fun j i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp ((Ls j).contDiff 0)
  have hc2 : ∀ (j : Fin m) (i : Fin 3), ContDiff ℝ 2 fun s => Ls j 0 s i := fun j i =>
    (hc j i).of_le (by norm_cast)
  have hd : ∀ (j : Fin m) (i : Fin 3), Differentiable ℝ fun s => Ls j 0 s i := fun j i =>
    (hc j i).differentiable (by simp)
  have hdd : ∀ (j : Fin m) (i : Fin 3), Differentiable ℝ (deriv fun s => Ls j 0 s i) :=
    fun j i => ((contDiff_succ_iff_deriv (n := 1)).1 (hc2 j i)).2.2.differentiable (by norm_num)
  have hne : ∀ j t, deriv (fun s => Ls j 0 s 0) t ≠ 0 ∨ deriv (fun s => Ls j 0 s 1) t ≠ 0 ∨
      deriv (fun s => Ls j 0 s 2) t ≠ 0 := by
    intro j t
    by_contra hcon
    simp only [not_or, not_not] at hcon
    apply (Ls j).deriv_ne_zero 0 t
    have hdiff : DifferentiableAt ℝ (Ls j 0) t := ((Ls j).contDiff 0).differentiable (by simp) t
    ext i
    rw [deriv_euclidean_apply hdiff i]
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  set Bad : Fin m → Set (ℝ × ℝ) := fun j => {ab | ∃ t,
    ab.1 * deriv (fun s => Ls j 0 s 0) t + ab.2 * deriv (fun s => Ls j 0 s 1) t +
      deriv (fun s => Ls j 0 s 2) t = 0 ∧
    ab.1 * deriv (deriv fun s => Ls j 0 s 0) t + ab.2 * deriv (deriv fun s => Ls j 0 s 1) t +
      deriv (deriv fun s => Ls j 0 s 2) t = 0} with hBad
  have hnull : volume (⋃ j, Bad j) = 0 :=
    (measure_iUnion_null_iff).2 fun j =>
      Knot.GenericHeight.volume_bad (hc2 j 0) (hc2 j 1) (hc2 j 2) (hne j)
  set box : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (-ε) ε with hbox
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈ box := ⟨⟨by linarith, hε⟩, ⟨by linarith, hε⟩⟩
  have hpos : 0 < volume box := hopen.measure_pos volume ⟨_, hmem0⟩
  obtain ⟨⟨a, b⟩, hab, hnot⟩ : ∃ ab ∈ box, ab ∉ ⋃ j, Bad j := by
    by_contra hcon
    push Not at hcon
    exact hpos.ne' (measure_mono_null (fun ab h => hcon ab h) hnull)
  refine ⟨a, b, abs_lt.2 hab.1, abs_lt.2 hab.2, fun j i t => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hfun : ((Ls j).shear a b).height 0 =
      fun s => Ls j 0 s 2 + a * Ls j 0 s 0 + b * Ls j 0 s 1 := by
    funext s
    show (Ls j).shear a b 0 s 2 = _
    simp
  have hderiv : deriv (fun s => Ls j 0 s 2 + a * Ls j 0 s 0 + b * Ls j 0 s 1) =
      fun s => deriv (fun s => Ls j 0 s 2) s + a * deriv (fun s => Ls j 0 s 0) s
        + b * deriv (fun s => Ls j 0 s 1) s := by
    funext s
    exact ((((hd j 2) s).hasDerivAt.add (((hd j 0) s).hasDerivAt.const_mul a)).add
      (((hd j 1) s).hasDerivAt.const_mul b)).deriv
  have hderiv2 : deriv (fun s => deriv (fun s => Ls j 0 s 2) s +
        a * deriv (fun s => Ls j 0 s 0) s + b * deriv (fun s => Ls j 0 s 1) s) t =
      deriv (deriv fun s => Ls j 0 s 2) t + a * deriv (deriv fun s => Ls j 0 s 0) t
        + b * deriv (deriv fun s => Ls j 0 s 1) t :=
    ((((hdd j 2) t).hasDerivAt.add (((hdd j 0) t).hasDerivAt.const_mul a)).add
      (((hdd j 1) t).hasDerivAt.const_mul b)).deriv
  rw [hfun, hderiv, hderiv2]
  intro h1 h2
  exact hnot (Set.mem_iUnion.2 ⟨j, t, by show a * _ + b * _ + _ = 0; linarith,
    by show a * _ + b * _ + _ = 0; linarith⟩)

/-! ### Bounds for periodic functions -/

/-- A knot is bounded. -/
theorem exists_forall_norm_le (k : Knot3) : ∃ M : ℝ, ∀ t, ‖k 0 t‖ ≤ M := by
  obtain ⟨t, -, ht⟩ := NondegenerateCritical.exists_forall_le_of_periodic
    (h := fun s => ‖k 0 s‖) (k.contDiff 0).continuous.norm Real.two_pi_pos
    (fun s => by
      show ‖k 0 (s + 2 * Real.pi)‖ = ‖k 0 s‖
      rw [k.periodic 0 s]) 0
  exact ⟨_, ht⟩

/-- A continuous function of period `2π` that is positive wherever another one is not positive
has a positive lower bound there. -/
theorem exists_pos_forall_le_of_periodic {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfp : Function.Periodic f (2 * Real.pi)) (hgp : Function.Periodic g (2 * Real.pi))
    (hpos : ∀ t, g t ≤ 0 → 0 < f t) : ∃ δ > 0, ∀ t, g t ≤ 0 → δ ≤ f t := by
  obtain ⟨t₀, -, ht₀⟩ := NondegenerateCritical.exists_forall_le_of_periodic
    (h := fun s => -max (f s) (g s)) (hf.max hg).neg Real.two_pi_pos
    (fun s => by
      show -max (f (s + 2 * Real.pi)) (g (s + 2 * Real.pi)) = -max (f s) (g s)
      rw [hfp s, hgp s]) 0
  have hδ : 0 < max (f t₀) (g t₀) := by
    by_cases h : g t₀ ≤ 0
    · exact lt_max_of_lt_left (hpos t₀ h)
    · exact lt_max_of_lt_right (not_le.1 h)
  refine ⟨max (f t₀) (g t₀), hδ, fun t ht => ?_⟩
  have h1 : max (f t₀) (g t₀) ≤ max (f t) (g t) := neg_le_neg_iff.1 (ht₀ t)
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · linarith

/-! ### The sum position -/

/-- **The sum position, turned upright.**  For three knots in sum position there are slopes
`a`, `b` such that the three upright knots are Morse knots and are stacked along the level `0`:
the first summand is the lower knot, the second summand the upper knot. -/
theorem exists_isStacked_of_isSumPosition {k₁ k₂ k : Knot3}
    (hpos : Knot.IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    ∃ a b : ℝ, (upright k₁ a b).IsMorse ∧ (upright k₂ a b).IsMorse ∧ (upright k a b).IsMorse ∧
      IsStacked (upright k₁ a b) (upright k₂ a b) (upright k a b)
        (Real.arctan a - Real.pi / 2) (Real.arctan a + Real.pi / 2) (Real.arctan a)
        (Real.arctan a + Real.pi) 0 := by
  obtain ⟨⟨c₁, hc₁, hcirc₁, hleft⟩, ⟨c₂, hc₂, hcirc₂, hright⟩, hk₂, hk₁⟩ := hpos
  have hcoord : ∀ (K : Knot3) (i : Fin 3), Continuous fun t => K 0 t i := fun K i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (K.contDiff 0).continuous
  have hcoordp : ∀ (K : Knot3) (i : Fin 3), Function.Periodic (fun t => K 0 t i)
      (2 * Real.pi) := fun K i t => by
    show K 0 (t + 2 * Real.pi) i = K 0 t i
    rw [K.periodic 0 t]
  -- the bodies of the summands stay away from the plane, and the knots are bounded
  obtain ⟨M₁, hM₁⟩ := exists_forall_norm_le k₁
  obtain ⟨M₂, hM₂⟩ := exists_forall_norm_le k₂
  obtain ⟨δ₁, hδ₁, hbody₁⟩ := exists_pos_forall_le_of_periodic
    (f := fun t => -(k₁ 0 t 0)) (g := fun t => Real.cos t - c₁) (hcoord k₁ 0).neg
    (Real.continuous_cos.sub continuous_const)
    (fun t => by
      show -(k₁ 0 (t + 2 * Real.pi) 0) = -(k₁ 0 t 0)
      rw [k₁.periodic 0 t])
    (fun t => by
      show Real.cos (t + 2 * Real.pi) - c₁ = Real.cos t - c₁
      rw [Real.cos_add_two_pi])
    (fun t ht => by
      have h1 := hleft t (by linarith)
      linarith)
  obtain ⟨δ₂, hδ₂, hbody₂⟩ := exists_pos_forall_le_of_periodic
    (f := fun t => k₂ 0 t 0) (g := fun t => c₂ - Real.cos t) (hcoord k₂ 0)
    (continuous_const.sub Real.continuous_cos) (hcoordp k₂ 0)
    (fun t => by
      show c₂ - Real.cos (t + 2 * Real.pi) = c₂ - Real.cos t
      rw [Real.cos_add_two_pi])
    (fun t ht => hright t (by linarith))
  set M := max M₁ M₂ with hM
  have hM0 : 0 ≤ M := (norm_nonneg (k₁ 0 0)).trans ((hM₁ 0).trans (le_max_left _ _))
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  set ε := min (min (-c₁) c₂) (δ / (2 * (M + 1))) with hε
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) hc₂) (div_pos hδ0 (by positivity))
  have hε2 : ε * (2 * (M + 1)) ≤ δ := by
    have h1 : ε ≤ δ / (2 * (M + 1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨a, b, ha, hb, hMorse⟩ := exists_small_shear_isMorse
    ![k₁.mapEquiv (Knot.coordShift 2), k₂.mapEquiv (Knot.coordShift 2),
      k.mapEquiv (Knot.coordShift 2)] hε0
  refine ⟨a, b, hMorse 0, hMorse 1, hMorse 2, ?_⟩
  have hac₁ : |a| < -c₁ := lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_left _ _))
  have hac₂ : |a| < c₂ := lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_right _ _))
  have hsmall : ∀ y z : ℝ, |y| ≤ M → |z| ≤ M → |a * y + b * z| < δ := by
    intro y z hy hz
    have h1 : |a * y| ≤ ε * M := by
      rw [abs_mul]
      exact mul_le_mul ha.le hy (abs_nonneg y) hε0.le
    have h2 : |b * z| ≤ ε * M := by
      rw [abs_mul]
      exact mul_le_mul hb.le hz (abs_nonneg z) hε0.le
    have h3 := abs_add_le (a * y) (b * z)
    linarith
  have hbound₁ : ∀ (t : ℝ) (i : Fin 3), |k₁ 0 t i| ≤ M := fun t i => by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (k₁ 0 t) i).trans ((hM₁ t).trans (le_max_left _ _))
  have hbound₂ : ∀ (t : ℝ) (i : Fin 3), |k₂ 0 t i| ≤ M := fun t i => by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (k₂ 0 t) i).trans ((hM₂ t).trans (le_max_right _ _))
  -- the sum follows the second summand near its half of the circle, and the first one likewise
  have hku : ∀ t, c₁ < Real.cos t → k 0 t = k₂ 0 t := by
    intro t ht
    rcases le_or_gt 0 (Real.cos t) with h0 | h0
    · exact hk₂ t h0
    · rw [hk₁ t h0.le, hcirc₁ t ht, hcirc₂ t (by linarith)]
  have hkl : ∀ t, Real.cos t < c₂ → k 0 t = k₁ 0 t := by
    intro t ht
    rcases le_or_gt (Real.cos t) 0 with h0 | h0
    · exact hk₁ t h0
    · rw [hk₂ t h0.le, hcirc₂ t ht, hcirc₁ t (by linarith)]
  refine isStacked_of_round hac₁ hac₂ ?_ ?_ ?_ ?_
    (fun t ht => upright_eq_of_eq a b (hku t ht)) (fun t ht => upright_eq_of_eq a b (hkl t ht))
  · intro t ht
    rw [height_upright, hcirc₁ t ht]
    simp [roundHeight]
  · intro t ht
    rw [height_upright, hcirc₂ t ht]
    simp [roundHeight]
  · intro t ht
    rw [height_upright]
    have h1 := hbody₁ t (by linarith : Real.cos t - c₁ ≤ 0)
    have h2 := (abs_lt.1 (hsmall _ _ (hbound₁ t 1) (hbound₁ t 2))).2
    have h3 := min_le_left δ₁ δ₂
    linarith
  · intro t ht
    rw [height_upright]
    have h1 := hbody₂ t (by linarith : c₂ - Real.cos t ≤ 0)
    have h2 := (abs_lt.1 (hsmall _ _ (hbound₂ t 1) (hbound₂ t 2))).1
    have h3 := min_le_right δ₁ δ₂
    linarith

/-- **A connected sum is isotopic to a stack.**  If `K` is a connected sum of the knots `K₁` and
`K₂`, the three knots are isotopic to Morse knots that are stacked along the level `0`, the
representative of `K₁` being the lower knot and that of `K₂` the upper knot. -/
theorem exists_isStacked_of_isConnectedSum {K₁ K₂ K : Knot3}
    (hsum : Knot.IsConnectedSum K₁ K₂ K) :
    ∃ (Jl Ju J : Knot3) (α β γl γu : ℝ), Jl.IsotopicB K₁ ∧ Ju.IsotopicB K₂ ∧ J.IsotopicB K ∧
      Jl.IsMorse ∧ Ju.IsMorse ∧ J.IsMorse ∧ IsStacked Jl Ju J α β γl γu 0 := by
  obtain ⟨k₁, k₂, k, h₁, h₂, h₀, hpos⟩ := hsum
  obtain ⟨a, b, hM₁, hM₂, hM, hS⟩ := exists_isStacked_of_isSumPosition hpos
  exact ⟨_, _, _, _, _, _, _, (isotopic_upright k₁ a b).trans h₁,
    (isotopic_upright k₂ a b).trans h₂, (isotopic_upright k a b).trans h₀, hM₁, hM₂, hM, hS⟩

/-- **The pictures of a connected sum.**  If `K` is a connected sum of the knots `K₁` and `K₂`,
there are Morse knots `Jl`, `Ju`, `J` isotopic to `K₁`, `K₂`, `K` and pictures `L`, `U`, `M` of
Morse knots that present them, such that `M` is the sum of the upper picture `U` and the lower
picture `L` along a level. -/
theorem exists_isSum_of_isConnectedSum {K₁ K₂ K : Knot3} (hsum : Knot.IsConnectedSum K₁ K₂ K) :
    ∃ (Jl Ju J : Knot3) (M U L : Picture) (p q : ℕ) (h : ℝ),
      Jl.IsotopicB K₁ ∧ Ju.IsotopicB K₂ ∧ J.IsotopicB K ∧ Jl.IsMorse ∧ Ju.IsMorse ∧ J.IsMorse ∧
      M.Presents J ∧ U.Presents Ju ∧ L.Presents Jl ∧
      M.IsMorseLike ∧ U.IsMorseLike ∧ L.IsMorseLike ∧ M.IsSum U L p q h := by
  obtain ⟨Jl, Ju, J, α, β, γl, γu, h₁, h₂, h₀, hMl, hMu, hM, hS⟩ :=
    exists_isStacked_of_isConnectedSum hsum
  obtain ⟨M, U, L, p, q, hPM, hPU, hPL, hLM, hLU, hLL, hsumP⟩ := hS.exists_isSum hMl hMu hM
  exact ⟨Jl, Ju, J, M, U, L, p, q, 0, h₁, h₂, h₀, hMl, hMu, hM, hPM, hPU, hPL, hLM, hLU, hLL,
    hsumP⟩

end Invariance

end Kontsevich

end
