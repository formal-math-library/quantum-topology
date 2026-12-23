/-
A jog of a rectilinear curve.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Angle

/-!
# A jog

On a level stretch of a vertical interval the curve steps sideways below the plane and goes on
above it on a nearby line (`jogCurve`); on the neighbouring horizontal intervals the first
coordinate is moved along the lines to make up for the step.  The rail gets one more vertical and
one more horizontal interval (`jogRail`, `IsJogShift.isRailOf`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

/-- The rail `r` with a jog in the vertical interval `q`: new joints `s + L` and `s + 2 * L`, the
interval split between the lines `x₀` and `x₁` over the new line `y`. -/
def insertJog (r : Rail) (q : ℤ) (s L x₀ x₁ y : ℝ) : Rail where
  m := r.m + 1
  τ i :=
    (if (i - (2 * q + 1)) % (2 * (r.m + 1)) < 2 then
      s + (((i - (2 * q + 1)) % (2 * (r.m + 1)) : ℤ) + 1) * L
    else r.τ (2 * q + 1 + ((i - (2 * q + 1)) % (2 * (r.m + 1)) - 2))) +
      ((i - (2 * q + 1)) / (2 * (r.m + 1)) : ℤ) * (2 * π)
  X i :=
    if (i - q) % (r.m + 1) = 0 then x₀
    else if (i - q) % (r.m + 1) = 1 then x₁
    else r.X (q + (i - q) % (r.m + 1) - 1)
  Y i :=
    if (i - q) % (r.m + 1) = 0 then y
    else r.Y (q + (i - q) % (r.m + 1) - 1)

/-- A level stretch of a vertical interval. -/
structure IsJogSite (r : Rail) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℤ) (s L h : ℝ) :
    Prop where
  rail : r.IsRailOf c
  smooth : ContDiff ℝ ∞ c
  periodic : Periodic c (2 * π)
  left : r.τ (2 * q) < s
  right : s + 3 * L < r.τ (2 * q + 1)
  pos : 0 < L
  height_pos : 0 < h
  level : ∀ θ ∈ Icc s (s + 3 * L), c θ 2 = h

/-- The move `w * Φ` of the first coordinate: it steps by one on the stretch, is constant on the
vertical intervals and keeps the horizontal intervals monotone. -/
structure IsJogShift (r : Rail) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℤ) (s L w φ₀ : ℝ)
    (Φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  periodic : Periodic Φ (2 * π)
  stretch : ∀ θ ∈ r.vertI q, Φ θ = φ₀ + step 1 2 ((θ - s) / L)
  other : ∀ i, q < i → i < q + r.m → ∀ θ ∈ r.vertI i, Φ θ = 0
  horizontal : ∀ i, ∀ θ ∈ Ioo (r.τ (2 * i + 1)) (r.τ (2 * i + 2)),
    0 < (r.X (i + 1) + w * Φ (r.τ (2 * i + 2)) - (r.X i + w * Φ (r.τ (2 * i + 1)))) *
      (deriv c θ 0 + w * deriv Φ θ)

/-- The rail of the curve with a jog. -/
abbrev jogRail (r : Rail) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℤ) (s L w φ₀ : ℝ) : Rail :=
  insertJog r q s L (r.X q + w * φ₀) (r.X q + w * (φ₀ + 1)) (c (s + 3 / 2 * L) 1)

/-- The change of the last two coordinates inside the stretch. -/
def jogShift (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s L h θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  plateau (1 / 16) (1 / 4) (11 / 4) (47 / 16) ((θ - s) / L) •
    vec 0 (c (s + L * progress ((θ - s) / L)) 1 - c θ 1)
      (h * height ((θ - s) / L) - c θ 2)

/-- The curve moved sideways. -/
def shiftCurve (c : ℝ → EuclideanSpace ℝ (Fin 3)) (Φ : ℝ → ℝ) (w θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c θ + vec (w * Φ θ) 0 0

/-- The curve with a jog, repeated periodically. -/
def jogCurve (r : Rail) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℤ) (s L w h : ℝ) (Φ : ℝ → ℝ)
    (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  shiftCurve c Φ w θ + periodicPatch (r.τ (2 * q)) (jogShift c s L h) θ

variable {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℤ} {s L h w φ₀ : ℝ} {Φ : ℝ → ℝ}

theorem mem_u_Ioo (hL : 0 < L) {θ : ℝ} (hθ : θ ∈ Ioo s (s + 3 * L)) :
    (θ - s) / L ∈ Ioo (0 : ℝ) 3 :=
  ⟨div_pos (sub_pos.2 hθ.1) hL, (div_lt_iff₀ hL).2 (by linarith [hθ.2])⟩

theorem div_mem_Ioo_iff (hL : 0 < L) {a b θ : ℝ} :
    θ ∈ Ioo (s + a * L) (s + b * L) ↔ (θ - s) / L ∈ Ioo a b := by
  simp only [mem_Ioo, lt_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem div_mem_Icc_iff (hL : 0 < L) {a b θ : ℝ} :
    θ ∈ Icc (s + a * L) (s + b * L) ↔ (θ - s) / L ∈ Icc a b := by
  simp only [mem_Icc, le_div_iff₀ hL, div_le_iff₀ hL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem deriv_shiftCurve (hc : Differentiable ℝ c) (hΦ : Differentiable ℝ Φ) (w θ : ℝ) :
    deriv (shiftCurve c Φ w) θ = deriv c θ + vec (w * deriv Φ θ) 0 0 := by
  have e : shiftCurve c Φ w = fun x => c x + (w * Φ x) • vec 1 0 0 := funext fun x => by
    refine congrArg (c x + ·) (ext_coord ?_ ?_ ?_) <;> simp
  have hd : HasDerivAt (fun x => c x + (w * Φ x) • vec 1 0 0) _ θ :=
    (hc θ).hasDerivAt.add (((hΦ θ).hasDerivAt.const_mul w).smul_const (vec 1 0 0))
  rw [e, hd.deriv]
  refine congrArg (deriv c θ + ·) (ext_coord ?_ ?_ ?_) <;> simp

namespace IsJogSite

variable (hs : IsJogSite r c q s L h)
include hs

theorem mem_vertI {θ : ℝ} (hθ : θ ∈ Icc s (s + 3 * L)) : θ ∈ r.vertI q :=
  ⟨hs.left.le.trans hθ.1, hθ.2.trans hs.right.le⟩

theorem right_lt : r.τ (2 * q + 1) < r.τ (2 * q) + 2 * π := by
  rw [← hs.rail.period]
  exact hs.rail.strictMono (by have := hs.rail.pos; omega)

theorem contDiff_jogShift : ContDiff ℝ ∞ (jogShift c s L h) := by
  have hu : ContDiff ℝ ∞ fun θ : ℝ => (θ - s) / L := (contDiff_id.sub contDiff_const).div_const _
  exact ((contDiff_plateau _ _ _ _).comp hu).smul (contDiff_vec contDiff_const
    ((contDiff_coord (hs.smooth.comp (contDiff_const.add (contDiff_const.mul
      (contDiff_progress.comp hu)))) 1).sub (contDiff_coord hs.smooth 1))
    ((contDiff_const.mul (contDiff_height.comp hu)).sub (contDiff_coord hs.smooth 2)))

theorem jogShift_eq_zero {θ : ℝ} (hθ : θ ∉ Ioo (s + L / 16) (s + 3 * L - L / 16)) :
    jogShift c s L h θ = 0 := by
  rw [jogShift, plateau_eq_zero (by norm_num) (by norm_num), zero_smul]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
  rcases hθ with h' | h'
  · exact Or.inl ((div_le_iff₀ hs.pos).2 (by linarith))
  · exact Or.inr ((le_div_iff₀ hs.pos).2 (by linarith))

theorem contDiff_patch : ContDiff ℝ ∞ (periodicPatch (r.τ (2 * q)) (jogShift c s L h)) :=
  contDiff_periodicPatch_of (s' := s + L / 16) (e' := s + 3 * L - L / 16)
    (by linarith [hs.left, hs.pos]) (by linarith [hs.right, hs.right_lt, hs.pos])
    hs.contDiff_jogShift fun _ hx => hs.jogShift_eq_zero hx

theorem contDiff_jogCurve (hΦ : ContDiff ℝ ∞ Φ) (w : ℝ) :
    ContDiff ℝ ∞ (jogCurve r c q s L w h Φ) :=
  (hs.smooth.add (contDiff_vec (contDiff_const.mul hΦ) contDiff_const contDiff_const)).add
    hs.contDiff_patch

theorem periodic_jogCurve (hΦ : Periodic Φ (2 * π)) (w : ℝ) :
    Periodic (jogCurve r c q s L w h Φ) (2 * π) := fun θ => by
  simp only [jogCurve, shiftCurve, hs.periodic θ, hΦ θ, periodic_periodicPatch _ _ θ]

/-- Outside the stretch and its translates the curve is only moved sideways. -/
theorem jogCurve_out {θ : ℝ} (hθ : ∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s (s + 3 * L)) :
    jogCurve r c q s L w h Φ θ = shiftCurve c Φ w θ ∧
      deriv (jogCurve r c q s L w h Φ) θ = deriv (shiftCurve c Φ w) θ := by
  have e : jogCurve r c q s L w h Φ =ᶠ[𝓝 θ] shiftCurve c Φ w := by
    have hL := hs.pos
    filter_upwards [Ioo_mem_nhds (show θ - L / 16 < θ by linarith)
      (show θ < θ + L / 16 by linarith)] with y hy
    rw [jogCurve, periodicPatch, hs.jogShift_eq_zero fun hm => hθ (-toIcoDiv Real.two_pi_pos
      (r.τ (2 * q)) y) ?_, add_zero]
    rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos (r.τ (2 * q)) y, zsmul_eq_mul] at hm
    push_cast
    constructor
    · linarith [hm.1, hy.2]
    · linarith [hm.2, hy.1]
  exact ⟨e.eq_of_nhds, e.deriv_eq⟩

/-- The base point of the progress stays inside the stretch. -/
theorem progress_point {θ : ℝ} (hθ : θ ∈ Ioo s (s + 3 * L)) :
    s + L * progress ((θ - s) / L) ∈ Ioo s (s + 3 * L) := by
  have hp := progress_mem (mem_u_Ioo hs.pos hθ)
  constructor <;> nlinarith [mul_pos hs.pos hp.1, mul_pos hs.pos (sub_pos.2 hp.2)]

/-- Times of the vertical interval have no translate inside the stretch other than themselves. -/
theorem not_mem_of_vertI {θ : ℝ} (hθ : θ ∈ r.vertI q) (hm : θ ∉ Ioo s (s + 3 * L)) (n : ℤ) :
    θ + n * (2 * π) ∉ Ioo s (s + 3 * L) := by
  intro hn
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [hn.1, hθ.2, hs.right_lt, hs.left, Real.two_pi_pos]
  · simp only [Int.cast_zero, zero_mul, add_zero] at hn
    exact hm hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith [hn.2, hθ.1, hs.right_lt, hs.right, Real.two_pi_pos]

/-- Old times outside the vertical interval have no translate inside the stretch. -/
theorem not_mem_of_old {θ : ℝ} (h0 : r.τ (2 * q + 1) ≤ θ) (h1 : θ ≤ r.τ (2 * q) + 2 * π)
    (n : ℤ) : θ + n * (2 * π) ∉ Ioo s (s + 3 * L) := by
  rintro ⟨h2, h3⟩
  have hπ := Real.two_pi_pos
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · have : (0 : ℝ) ≤ n := Int.cast_nonneg hn
    nlinarith [hs.right, hs.pos]
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [hs.left]

theorem old_bounds {i : ℤ} (h0 : 2 * q + 1 ≤ i) (h1 : i ≤ 2 * q + 2 * r.m) :
    r.τ (2 * q + 1) ≤ r.τ i ∧ r.τ i ≤ r.τ (2 * q) + 2 * π :=
  ⟨hs.rail.strictMono.monotone h0, (hs.rail.strictMono.monotone h1).trans (hs.rail.period _).le⟩

/-- A rail with a horizontal interval between two lines has two vertical intervals. -/
theorem two_le_m : 2 ≤ r.m := by
  by_contra hn
  have h1 : r.m = 1 := by have := hs.rail.pos; omega
  have hlt := hs.rail.strictMono (show 2 * q + 1 < 2 * q + 2 by omega)
  have h2 := hs.rail.deriv_horizontal q ((r.τ (2 * q + 1) + r.τ (2 * q + 2)) / 2)
    ⟨by linarith, by linarith⟩
  rw [show r.X (q + 1) = r.X q by simpa [h1] using hs.rail.periodic_X q, sub_self, zero_mul] at h2
  exact lt_irrefl _ h2

end IsJogSite

namespace IsJogShift

variable (hs : IsJogSite r c q s L h) (hΦ : IsJogShift r c q s L w φ₀ Φ)
include hs hΦ

/-- The curve on the vertical interval. -/
theorem jogCurve_eq {θ : ℝ} (hθ : θ ∈ Icc s (s + 3 * L)) :
    jogCurve r c q s L w h Φ θ = vec (r.X q + w * (φ₀ + step 1 2 ((θ - s) / L)))
      (c (s + L * progress ((θ - s) / L)) 1) (h * height ((θ - s) / L)) := by
  have hL := hs.pos
  have hv := hs.mem_vertI hθ
  rw [jogCurve, shiftCurve, periodicPatch_eq ⟨hv.1, hv.2.trans_lt hs.right_lt⟩,
    hΦ.stretch θ hv]
  set u := (θ - s) / L with hu
  have hx := hs.rail.vertical q θ hv
  have hz := hs.level θ hθ
  have hsL : s + L * u = θ := by rw [hu]; field_simp; ring
  rw [jogShift, ← hu]
  rcases (le_or_gt u (1 / 4)) with h1 | h1
  · rw [progress_eq_self (Or.inl (by linarith)), height_eq_one (Or.inl h1), hsL]
    refine ext_coord ?_ ?_ ?_ <;> simp [hx, hz]
  rcases (le_or_gt (11 / 4) u) with h2 | h2
  · rw [progress_eq_self (Or.inr (by linarith)), height_eq_one (Or.inr h2), hsL]
    refine ext_coord ?_ ?_ ?_ <;> simp [hx, hz]
  rw [plateau_eq_one (by norm_num) (by norm_num) h1.le h2.le, one_smul]
  refine ext_coord ?_ ?_ ?_ <;> simp [hx, hz]

/-- The first coordinate on the vertical interval. -/
theorem jogCurve_fst {θ : ℝ} (hθ : θ ∈ r.vertI q) :
    jogCurve r c q s L w h Φ θ 0 = r.X q + w * (φ₀ + step 1 2 ((θ - s) / L)) := by
  by_cases hm : θ ∈ Ioo s (s + 3 * L)
  · rw [jogCurve_eq hs hΦ (Ioo_subset_Icc_self hm), vec_apply_zero]
  · rw [(hs.jogCurve_out (hs.not_mem_of_vertI hθ hm)).1]
    simp [shiftCurve, hs.rail.vertical q θ hθ, hΦ.stretch θ hθ]

/-- The velocity inside the stretch. -/
theorem deriv_jogCurve {θ : ℝ} (hθ : θ ∈ Ioo s (s + 3 * L)) :
    deriv (jogCurve r c q s L w h Φ) θ = vec (w * (deriv (step 1 2) ((θ - s) / L) / L))
      (deriv c (s + L * progress ((θ - s) / L)) 1 * deriv progress ((θ - s) / L))
      (h * (deriv height ((θ - s) / L) / L)) := by
  have hL := hs.pos
  set u := (θ - s) / L with hu
  have hu' : HasDerivAt (fun x => (x - s) / L) (1 / L) θ :=
    ((hasDerivAt_id θ).sub_const s).div_const L
  have e : jogCurve r c q s L w h Φ =ᶠ[𝓝 θ] fun x => vec
      (r.X q + w * (φ₀ + step 1 2 ((x - s) / L)))
      (c (s + L * progress ((x - s) / L)) 1) (h * height ((x - s) / L)) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx using
      jogCurve_eq hs hΦ (Ioo_subset_Icc_self hx)
  rw [e.deriv_eq]
  have hd' : DifferentiableAt ℝ (fun x => vec (r.X q + w * (φ₀ + step 1 2 ((x - s) / L)))
      (c (s + L * progress ((x - s) / L)) 1) (h * height ((x - s) / L))) θ :=
    ((hs.contDiff_jogCurve hΦ.smooth w).differentiable (by simp) θ).congr_of_eventuallyEq e.symm
  have hβ : HasDerivAt (step 1 2) (deriv (step 1 2) u) u :=
    ((contDiff_step 1 2).differentiable (by simp) u).hasDerivAt
  have hP : HasDerivAt progress (deriv progress u) u :=
    ((contDiff_progress.differentiable (by simp)) u).hasDerivAt
  have hZ : HasDerivAt height (deriv height u) u :=
    ((contDiff_height.differentiable (by simp)) u).hasDerivAt
  have h1 : HasDerivAt (fun x => r.X q + w * (φ₀ + step 1 2 ((x - s) / L)))
      (w * (deriv (step 1 2) u * (1 / L))) θ :=
    (((HasDerivAt.comp (h₂ := step 1 2) θ hβ hu').const_add φ₀).const_mul w).const_add (r.X q)
  have h2 : HasDerivAt (fun x => s + L * progress ((x - s) / L))
      (L * (deriv progress u * (1 / L))) θ :=
    ((HasDerivAt.comp (h₂ := progress) θ hP hu').const_mul L).const_add s
  have h2' : HasDerivAt (fun x => c (s + L * progress ((x - s) / L)) 1)
      (deriv c (s + L * progress u) 1 * (L * (deriv progress u * (1 / L)))) θ :=
    HasDerivAt.comp (h₂ := fun y => c y 1) θ
      (Rail.hasDerivAt_coord ((hs.smooth.differentiable (by simp)) _) 1) h2
  have h3 : HasDerivAt (fun x => h * height ((x - s) / L))
      (h * (deriv height u * (1 / L))) θ :=
    (HasDerivAt.comp (h₂ := height) θ hZ hu').const_mul h
  refine ext_coord ?_ ?_ ?_ <;> rw [← (Rail.hasDerivAt_coord hd' _).deriv] <;>
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two]
  · rw [h1.deriv]; ring
  · rw [h2'.deriv]; field_simp
  · rw [h3.deriv]; ring

end IsJogShift

section Rail

variable (r : Rail) (q : ℤ) (s L x₀ x₁ y : ℝ)

theorem insertJog_new {j : ℤ} (h0 : 0 ≤ j) (h2 : j < 2) :
    (insertJog r q s L x₀ x₁ y).τ (2 * q + 1 + j) = s + ((j : ℝ) + 1) * L := by
  have h3 : 2 ≤ 2 * ((r.m : ℤ) + 1) := by omega
  simp only [insertJog, show 2 * q + 1 + j - (2 * q + 1) = j by ring]
  rw [Int.emod_eq_of_lt h0 (h2.trans_le h3), Int.ediv_eq_zero_of_lt h0 (h2.trans_le h3),
    if_pos h2, Int.cast_zero, zero_mul, add_zero]

theorem insertJog_old {i : ℤ} (h0 : 2 * q + 1 ≤ i) (h1 : i < 2 * q + 1 + 2 * r.m) :
    (insertJog r q s L x₀ x₁ y).τ (i + 2) = r.τ i := by
  simp only [insertJog]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    if_neg (by omega), Int.cast_zero, zero_mul, add_zero]
  exact congrArg r.τ (by omega)

theorem insertJog_tau_period (i : ℤ) :
    (insertJog r q s L x₀ x₁ y).τ (i + 2 * ((r.m + 1 : ℕ) : ℤ)) =
      (insertJog r q s L x₀ x₁ y).τ i + 2 * π := by
  simp only [insertJog]
  push_cast
  rw [show i + 2 * ((r.m : ℤ) + 1) - (2 * q + 1) = i - (2 * q + 1) + 2 * ((r.m : ℤ) + 1) by ring,
    Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by omega)]
  push_cast
  ring

theorem insertJog_X_period (i : ℤ) :
    (insertJog r q s L x₀ x₁ y).X (i + ((r.m + 1 : ℕ) : ℤ)) =
      (insertJog r q s L x₀ x₁ y).X i := by
  simp only [insertJog]
  push_cast
  rw [show i + ((r.m : ℤ) + 1) - q = i - q + ((r.m : ℤ) + 1) by ring, Int.add_emod_right]

theorem insertJog_Y_period (i : ℤ) :
    (insertJog r q s L x₀ x₁ y).Y (i + ((r.m + 1 : ℕ) : ℤ)) =
      (insertJog r q s L x₀ x₁ y).Y i := by
  simp only [insertJog]
  push_cast
  rw [show i + ((r.m : ℤ) + 1) - q = i - q + ((r.m : ℤ) + 1) by ring, Int.add_emod_right]

theorem insertJog_X_fst : (insertJog r q s L x₀ x₁ y).X q = x₀ := by simp [insertJog]

theorem insertJog_X_snd (hm : 1 ≤ r.m) : (insertJog r q s L x₀ x₁ y).X (q + 1) = x₁ := by
  simp only [insertJog]
  rw [show q + 1 - q = 1 by ring, Int.emod_eq_of_lt zero_le_one (by omega)]
  simp

theorem insertJog_X_old {i : ℤ} (h0 : q + 1 ≤ i) (h1 : i < q + r.m) :
    (insertJog r q s L x₀ x₁ y).X (i + 1) = r.X i := by
  simp only [insertJog]
  rw [Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  exact congrArg r.X (by omega)

theorem insertJog_Y_new : (insertJog r q s L x₀ x₁ y).Y q = y := by simp [insertJog]

theorem insertJog_Y_old {i : ℤ} (h0 : q ≤ i) (h1 : i < q + r.m) :
    (insertJog r q s L x₀ x₁ y).Y (i + 1) = r.Y i := by
  simp only [insertJog]
  rw [Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega)]
  exact congrArg r.Y (by omega)

/-- An index is, up to the new period, the new or an old one. -/
theorem insertJog_index (i : ℤ) : ∃ n j : ℤ, i = j + n * ((r.m + 1 : ℕ) : ℤ) ∧
    (j = q ∨ ∃ j', j = j' + 1 ∧ q ≤ j' ∧ j' < q + r.m) := by
  refine ⟨(i - q) / ((r.m + 1 : ℕ) : ℤ), q + (i - q) % ((r.m + 1 : ℕ) : ℤ), ?_, ?_⟩
  · have := Int.ediv_mul_add_emod (i - q) ((r.m + 1 : ℕ) : ℤ)
    linarith
  · have h0 := Int.emod_nonneg (i - q) (b := ((r.m + 1 : ℕ) : ℤ)) (by omega)
    have h1 := Int.emod_lt_of_pos (i - q) (b := ((r.m + 1 : ℕ) : ℤ)) (by omega)
    push_cast at h0 h1 ⊢
    rcases (show (i - q) % ((r.m : ℤ) + 1) = 0 ∨ 1 ≤ (i - q) % ((r.m : ℤ) + 1) by omega)
      with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨q + (i - q) % ((r.m : ℤ) + 1) - 1, by omega, by omega, by omega⟩

end Rail

namespace IsJogSite

variable (hs : IsJogSite r c q s L h)
include hs

theorem jogRail_start (w φ₀ : ℝ) : (jogRail r c q s L w φ₀).τ (2 * q) = r.τ (2 * q) := by
  have h1 := insertJog_tau_period r q s L (r.X q + w * φ₀) (r.X q + w * (φ₀ + 1))
    (c (s + 3 / 2 * L) 1) (2 * q)
  push_cast at h1
  rw [show 2 * q + 2 * ((r.m : ℤ) + 1) = 2 * q + 2 * r.m + 2 by ring,
    insertJog_old r q s L _ _ _ (by have := hs.rail.pos; omega) (by omega), hs.rail.period] at h1
  exact (add_right_cancel h1).symm

theorem jogRail_joints (w φ₀ : ℝ) :
    (jogRail r c q s L w φ₀).τ (2 * q + 1) = s + 1 * L ∧
      (jogRail r c q s L w φ₀).τ (2 * q + 2) = s + 2 * L ∧
      (jogRail r c q s L w φ₀).τ (2 * (q + 1)) = s + 2 * L ∧
      (jogRail r c q s L w φ₀).τ (2 * (q + 1) + 1) = r.τ (2 * q + 1) := by
  have h1 := insertJog_new r q s L (r.X q + w * φ₀) (r.X q + w * (φ₀ + 1))
    (c (s + 3 / 2 * L) 1) (j := 0) le_rfl two_pos
  have h2 := insertJog_new r q s L (r.X q + w * φ₀) (r.X q + w * (φ₀ + 1))
    (c (s + 3 / 2 * L) 1) (j := 1) zero_le_one one_lt_two
  norm_num at h1 h2
  rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, show 2 * q + 2 = 2 * q + 1 + 1 by ring,
    show 2 * q + 1 + 1 + 1 = 2 * q + 1 + 2 by ring]
  refine ⟨?_, h2, h2, insertJog_old r q s L _ _ _ le_rfl (by have := hs.rail.pos; omega)⟩
  rw [one_mul]
  exact h1

omit hs in
theorem jogRail_vertI_old (w φ₀ : ℝ) {i : ℤ} (h0 : q + 1 ≤ i) (h1 : i < q + r.m) :
    (jogRail r c q s L w φ₀).τ (2 * (i + 1)) = r.τ (2 * i) ∧
      (jogRail r c q s L w φ₀).τ (2 * (i + 1) + 1) = r.τ (2 * i + 1) := by
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring]
  exact ⟨insertJog_old r q s L _ _ _ (by omega) (by omega),
    insertJog_old r q s L _ _ _ (by omega) (by omega)⟩

omit hs in
theorem jogRail_horI_old (w φ₀ : ℝ) {i : ℤ} (h0 : q ≤ i) (h1 : i < q + r.m) :
    (jogRail r c q s L w φ₀).τ (2 * (i + 1) + 1) = r.τ (2 * i + 1) ∧
      (jogRail r c q s L w φ₀).τ (2 * (i + 1) + 2) = r.τ (2 * i + 2) := by
  rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by ring]
  exact ⟨insertJog_old r q s L _ _ _ (by omega) (by omega),
    insertJog_old r q s L _ _ _ (by omega) (by omega)⟩

theorem strictMono_jogRail (w φ₀ : ℝ) : StrictMono (jogRail r c q s L w φ₀).τ := by
  refine strictMono_int_of_lt_succ fun i => ?_
  have hL := hs.pos
  obtain ⟨n, j, rfl, hj0, hj1⟩ : ∃ n j : ℤ, i = j + n * (2 * ((r.m + 1 : ℕ) : ℤ)) ∧
      2 * q ≤ j ∧ j < 2 * q + 2 * ((r.m + 1 : ℕ) : ℤ) := by
    refine ⟨(i - 2 * q) / (2 * ((r.m + 1 : ℕ) : ℤ)),
      2 * q + (i - 2 * q) % (2 * ((r.m + 1 : ℕ) : ℤ)), ?_, ?_, ?_⟩
    · have := Int.ediv_mul_add_emod (i - 2 * q) (2 * ((r.m + 1 : ℕ) : ℤ))
      linarith
    · linarith [Int.emod_nonneg (i - 2 * q) (b := 2 * ((r.m + 1 : ℕ) : ℤ)) (by omega)]
    · linarith [Int.emod_lt_of_pos (i - 2 * q) (b := 2 * ((r.m + 1 : ℕ) : ℤ)) (by omega)]
  have hshift : ∀ j, (jogRail r c q s L w φ₀).τ (j + n * (2 * ((r.m + 1 : ℕ) : ℤ))) =
      (jogRail r c q s L w φ₀).τ j + n * (2 * π) := by
    intro j
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show j + ((n : ℤ) + 1) * (2 * ((r.m + 1 : ℕ) : ℤ)) =
        j + n * (2 * ((r.m + 1 : ℕ) : ℤ)) + 2 * ((r.m + 1 : ℕ) : ℤ) by ring,
        insertJog_tau_period, ih]
      push_cast
      ring
    | pred n ih =>
      have h1 := insertJog_tau_period r q s L (r.X q + w * φ₀) (r.X q + w * (φ₀ + 1))
        (c (s + 3 / 2 * L) 1) (j + (-(n : ℤ) - 1) * (2 * ((r.m + 1 : ℕ) : ℤ)))
      rw [show j + (-(n : ℤ) - 1) * (2 * ((r.m + 1 : ℕ) : ℤ)) + 2 * ((r.m + 1 : ℕ) : ℤ) =
        j + -(n : ℤ) * (2 * ((r.m + 1 : ℕ) : ℤ)) by ring, ih] at h1
      push_cast at h1 ⊢
      linarith
  rw [show j + n * (2 * ((r.m + 1 : ℕ) : ℤ)) + 1 = j + 1 + n * (2 * ((r.m + 1 : ℕ) : ℤ)) by ring,
    hshift, hshift, add_lt_add_iff_right]
  obtain ⟨e1, e2, -, e3⟩ := hs.jogRail_joints w φ₀
  have hcase : j = 2 * q ∨ j = 2 * q + 1 ∨ j = 2 * q + 2 ∨ 2 * q + 3 ≤ j := by omega
  rcases hcase with h | h | h | h
  · rw [h, hs.jogRail_start, e1]
    linarith [hs.left]
  · rw [h, e1, show 2 * q + 1 + 1 = 2 * q + 2 by ring, e2]
    linarith
  · rw [h, e2, show 2 * q + 2 + 1 = 2 * (q + 1) + 1 by ring, e3]
    linarith [hs.right]
  · push_cast at hj1
    have hold := fun i (h0 : 2 * q + 1 ≤ i) (h1 : i < 2 * q + 1 + 2 * r.m) =>
      insertJog_old r q s L (r.X q + w * φ₀) (r.X q + w * (φ₀ + 1)) (c (s + 3 / 2 * L) 1) h0 h1
    rw [show j = j - 2 + 2 by ring, show j - 2 + 2 + 1 = j - 2 + 1 + 2 by ring,
      hold _ (by omega) (by omega), hold _ (by omega) (by omega)]
    exact hs.rail.strictMono (by omega)

end IsJogSite

/-- **The curve with a jog has the rail with a jog.** -/
theorem IsJogShift.isRailOf (hs : IsJogSite r c q s L h)
    (hΦ : IsJogShift r c q s L w φ₀ Φ) (hw : w ≠ 0) :
    (jogRail r c q s L w φ₀).IsRailOf (jogCurve r c q s L w h Φ) := by
  have hL := hs.pos
  have hh := hs.height_pos
  have hm2 := hs.two_le_m
  have hc : Differentiable ℝ c := hs.smooth.differentiable (by simp)
  have hΦd : Differentiable ℝ Φ := hΦ.smooth.differentiable (by simp)
  set c' := jogCurve r c q s L w h Φ with hc'
  set r' := jogRail r c q s L w φ₀ with hr'
  have hper' : ∀ i, r'.τ (i + 2 * (r'.m : ℤ)) = r'.τ i + 2 * π :=
    insertJog_tau_period r q s L _ _ _
  have hX' : ∀ i, r'.X (i + (r'.m : ℤ)) = r'.X i := insertJog_X_period r q s L _ _ _
  have hY' : ∀ i, r'.Y (i + (r'.m : ℤ)) = r'.Y i := insertJog_Y_period r q s L _ _ _
  have hm : (r'.m : ℤ) = (r.m : ℤ) + 1 := by show ((r.m + 1 : ℕ) : ℤ) = _; push_cast; ring
  -- everything is periodic in the index
  have hred : ∀ P : ℤ → Prop, (∀ i, P i ↔ P (i + (r'.m : ℤ))) →
      P q → (∀ i, q ≤ i → i < q + r.m → P (i + 1)) → ∀ i, P i := by
    intro P hP h0 h2 i
    obtain ⟨n, j, rfl, hj⟩ := insertJog_index r q i
    have hper : Periodic P (r'.m : ℤ) := fun i => propext (hP i).symm
    rw [show P (j + n * ((r.m + 1 : ℕ) : ℤ)) = P j from hper.int_mul n j]
    rcases hj with rfl | ⟨j', rfl, hj0, hj1⟩
    exacts [h0, h2 j' hj0 hj1]
  have hcp : Periodic c' (2 * π) := hs.periodic_jogCurve hΦ.periodic w
  have hcd := periodic_deriv hcp
  have hpair : ∀ i, r'.τ (2 * (i + (r'.m : ℤ))) = r'.τ (2 * i) + 2 * π ∧
      r'.τ (2 * (i + (r'.m : ℤ)) + 1) = r'.τ (2 * i + 1) + 2 * π ∧
      r'.τ (2 * (i + (r'.m : ℤ)) + 2) = r'.τ (2 * i + 2) + 2 * π := fun i => by
    rw [← hper', ← hper', ← hper']
    exact ⟨congrArg _ (by ring), congrArg _ (by ring), congrArg _ (by ring)⟩
  obtain ⟨j1, j2, j2', j3⟩ := hs.jogRail_joints w φ₀
  have j0 := hs.jogRail_start w φ₀
  -- the curve outside the stretch
  have hout : ∀ θ, (∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s (s + 3 * L)) →
      c' θ = c θ + vec (w * Φ θ) 0 0 ∧
        deriv c' θ = deriv c θ + vec (w * deriv Φ θ) 0 0 := fun θ hθ => by
    obtain ⟨e1, e2⟩ := hs.jogCurve_out (Φ := Φ) (w := w) hθ
    exact ⟨e1, e2.trans (deriv_shiftCurve hc hΦd w θ)⟩
  have hold : ∀ i, q ≤ i → i < q + r.m → ∀ θ ∈ r.horI i, ∀ n : ℤ,
      θ + n * (2 * π) ∉ Ioo s (s + 3 * L) := fun i h0 h1 θ hθ =>
    hs.not_mem_of_old ((hs.old_bounds (by omega) (by omega)).1.trans hθ.1)
      (hθ.2.trans (hs.old_bounds (by omega) (by omega)).2)
  have holdV : ∀ i, q < i → i < q + r.m → ∀ θ ∈ r.vertI i, ∀ n : ℤ,
      θ + n * (2 * π) ∉ Ioo s (s + 3 * L) := fun i h0 h1 θ hθ =>
    hs.not_mem_of_old ((hs.old_bounds (by omega) (by omega)).1.trans hθ.1)
      (hθ.2.trans (hs.old_bounds (by omega) (by omega)).2)
  -- the velocity along the line
  have hmono := hs.rail.strictMonoOn_vertI hc q
  have hmem : s + 3 / 2 * L ∈ r.vertI q := hs.mem_vertI ⟨by linarith, by linarith⟩
  have hle := hs.rail.strictMono.monotone (show 2 * q ≤ 2 * q + 1 by omega)
  have d1 : 0 < (r.Y q - r.Y (q - 1)) * (c (s + 3 / 2 * L) 1 - r.Y (q - 1)) := by
    rw [mul_sub, sub_pos]
    have h1 : r.τ (2 * q) < s + 3 / 2 * L := by linarith [hs.left]
    simpa [(hs.rail.start_vertI q).2] using hmono (left_mem_Icc.2 hle) hmem h1
  have d2 : 0 < (r.Y q - r.Y (q - 1)) * (r.Y q - c (s + 3 / 2 * L) 1) := by
    rw [mul_sub, sub_pos]
    have h1 : s + 3 / 2 * L < r.τ (2 * q + 1) := by linarith [hs.right]
    simpa [(hs.rail.end_vertI q).2] using hmono hmem (right_mem_Icc.2 hle) h1
  have hsgn : ∀ a b : ℝ, 0 < (r.Y q - r.Y (q - 1)) * a → 0 < (r.Y q - r.Y (q - 1)) * b →
      0 < a * b := fun a b ha hb => by
    rcases mul_pos_iff.1 ha with ⟨p, pa⟩ | ⟨p, pa⟩
    · exact mul_pos pa ((mul_pos_iff_of_pos_left p).1 hb)
    · exact mul_pos_of_neg_of_neg pa (by nlinarith)
  have hvy : ∀ θ ∈ Ioo (r.τ (2 * q)) (r.τ (2 * q + 1)), (θ - s) / L ∉ Icc (1 : ℝ) 2 →
      0 < (r.Y q - r.Y (q - 1)) * deriv c' θ 1 := by
    intro θ hθ hu
    by_cases hin : θ ∈ Ioo s (s + 3 * L)
    · rw [hc', deriv_jogCurve hs hΦ hin, vec_apply_one, ← mul_assoc]
      have hp := hs.progress_point hin
      exact mul_pos (hs.rail.deriv_vertical q _ ⟨by linarith [hp.1, hs.left],
        by linarith [hp.2, hs.right]⟩) (deriv_progress_pos hu)
    · rw [(hout θ (hs.not_mem_of_vertI (Ioo_subset_Icc_self hθ) hin)).2]
      simpa using hs.rail.deriv_vertical q θ hθ
  have hvz : ∀ θ ∈ r.vertI q, θ ∉ Ioo s (s + 3 * L) → deriv c' θ 2 = deriv c θ 2 :=
    fun θ hθ hm => by simp [(hout θ (hs.not_mem_of_vertI hθ hm)).2]
  have hΦq : Φ (r.τ (2 * q)) = φ₀ := by
    rw [hΦ.stretch _ (left_mem_Icc.2 hle), step_eq_zero (by norm_num)
      ((div_le_iff₀ hL).2 (by linarith [hs.left])), add_zero]
  have hΦq' : Φ (r.τ (2 * q + 1)) = φ₀ + 1 := by
    rw [hΦ.stretch _ (right_mem_Icc.2 hle), step_eq_one (by norm_num)
      ((le_div_iff₀ hL).2 (by linarith [hs.right]))]
  refine ⟨by show 0 < r.m + 1; omega, hs.strictMono_jogRail w φ₀, hper', hX', hY', ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine hred _ (fun i => ?_) ?_ ?_
    · obtain ⟨e1, e2, -⟩ := hpair i
      simp only [Rail.vertI, e1, e2, hX']
      refine ⟨fun h θ hθ => ?_, fun h θ hθ => ?_⟩
      · rw [← hcp.sub_eq θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      · rw [← hcp θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro θ hθ
      rw [Rail.vertI, j0, j1] at hθ
      rw [hr', jogRail, insertJog_X_fst, hc', jogCurve_fst hs hΦ
        ⟨hθ.1, by linarith [hθ.2, hs.right]⟩,
        step_eq_zero (by norm_num) ((div_le_iff₀ hL).2 (by linarith [hθ.2])), add_zero]
    · intro i h0 h1 θ hθ
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · rw [Rail.vertI, j2', j3] at hθ
        rw [hr', jogRail, insertJog_X_snd r q s L _ _ _ (by omega), hc', jogCurve_fst hs hΦ
          ⟨by linarith [hθ.1, hs.left], hθ.2⟩,
          step_eq_one (by norm_num) ((le_div_iff₀ hL).2 (by linarith [hθ.1]))]
      · obtain ⟨e1, e2⟩ := IsJogSite.jogRail_vertI_old (c := c) (s := s) (L := L) w φ₀ h0' h1
        rw [Rail.vertI, e1, e2] at hθ
        rw [hr', jogRail, insertJog_X_old r q s L _ _ _ h0' h1,
          (hout θ (holdV i h0' h1 θ hθ)).1]
        simp [hΦ.other i h0' h1 θ hθ, hs.rail.vertical i θ hθ]
  · refine hred _ (fun i => ?_) ?_ ?_
    · obtain ⟨-, e2, e3⟩ := hpair i
      simp only [Rail.horI, e2, e3, hY']
      refine ⟨fun h θ hθ => ?_, fun h θ hθ => ?_⟩
      · rw [← hcp.sub_eq θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      · rw [← hcp θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro θ hθ
      rw [Rail.horI, j1, j2] at hθ
      have hu := (div_mem_Icc_iff hL).1 hθ
      rw [hr', jogRail, insertJog_Y_new, hc',
        jogCurve_eq hs hΦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, vec_apply_one,
        progress_eq_halt hu.1 hu.2, mul_comm L]
    · intro i h0 h1 θ hθ
      obtain ⟨e1, e2⟩ := IsJogSite.jogRail_horI_old (c := c) (s := s) (L := L) w φ₀ h0 h1
      rw [Rail.horI, e1, e2] at hθ
      rw [hr', jogRail, insertJog_Y_old r q s L _ _ _ h0 h1, (hout θ (hold i h0 h1 θ hθ)).1]
      simp [hs.rail.horizontal i θ hθ]
  · refine hred _ (fun i => ?_) ?_ ?_
    · obtain ⟨e1, e2, -⟩ := hpair i
      simp only [e1, e2, hY', show i + (r'.m : ℤ) - 1 = i - 1 + (r'.m : ℤ) by ring]
      refine ⟨fun h θ hθ => ?_, fun h θ hθ => ?_⟩
      · rw [← hcd.sub_eq θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      · rw [← hcd θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro θ hθ
      rw [j0, j1] at hθ
      have e : r'.Y (q - 1) = r.Y (q - 1) := by
        have := hY' (q - 1)
        rw [← this, hm, show q - 1 + ((r.m : ℤ) + 1) = q + r.m - 1 + 1 by ring]
        rw [hr', jogRail, insertJog_Y_old r q s L _ _ _ (by omega) (by omega),
          show q + (r.m : ℤ) - 1 = q - 1 + r.m by ring, hs.rail.periodic_Y]
      rw [e, hr', jogRail, insertJog_Y_new]
      refine hsgn _ _ d1 (hvy θ ⟨hθ.1, by linarith [hθ.2, hs.right]⟩ fun h' => ?_)
      linarith [((div_mem_Icc_iff hL).2 h').1, hθ.2]
    · intro i h0 h1 θ hθ
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · rw [j2', j3] at hθ
        rw [hr', jogRail, insertJog_Y_old r q s L _ _ _ le_rfl (by omega),
          show q + 1 - 1 = q by ring, insertJog_Y_new]
        refine hsgn _ _ d2 (hvy θ ⟨by linarith [hθ.1, hs.left], hθ.2⟩ fun h' => ?_)
        linarith [((div_mem_Icc_iff hL).2 h').2, hθ.1]
      · obtain ⟨e1, e2⟩ := IsJogSite.jogRail_vertI_old (c := c) (s := s) (L := L) w φ₀ h0' h1
        rw [e1, e2] at hθ
        rw [hr', jogRail, insertJog_Y_old r q s L _ _ _ h0'.le h1,
          show i + 1 - 1 = i - 1 + 1 by ring,
          insertJog_Y_old r q s L _ _ _ (by omega) (by omega),
          (hout θ (holdV i h0' h1 θ (Ioo_subset_Icc_self hθ))).2]
        simpa using hs.rail.deriv_vertical i θ hθ
  · refine hred _ (fun i => ?_) ?_ ?_
    · obtain ⟨-, e2, e3⟩ := hpair i
      simp only [e2, e3, hX', show i + (r'.m : ℤ) + 1 = i + 1 + (r'.m : ℤ) by ring]
      refine ⟨fun h θ hθ => ?_, fun h θ hθ => ?_⟩
      · rw [← hcd.sub_eq θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      · rw [← hcd θ]
        exact h _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · intro θ hθ
      rw [j1, j2] at hθ
      rw [hr', jogRail, insertJog_X_snd r q s L _ _ _ (by omega), insertJog_X_fst, hc',
        deriv_jogCurve hs hΦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, vec_apply_zero,
        show (r.X q + w * (φ₀ + 1) - (r.X q + w * φ₀)) *
          (w * (deriv (step 1 2) ((θ - s) / L) / L)) =
          w * w * (deriv (step 1 2) ((θ - s) / L) / L) by ring]
      exact mul_pos (mul_self_pos.2 hw) (div_pos (deriv_step_pos ((div_mem_Ioo_iff hL).1 hθ)) hL)
    · intro i h0 h1 θ hθ
      obtain ⟨e1, e2⟩ := IsJogSite.jogRail_horI_old (c := c) (s := s) (L := L) w φ₀ h0 h1
      rw [e1, e2] at hθ
      rw [(hout θ (hold i h0 h1 θ (Ioo_subset_Icc_self hθ))).2]
      have hH := hΦ.horizontal i θ hθ
      have eR : r'.X (i + 1 + 1) = r.X (i + 1) + w * Φ (r.τ (2 * i + 2)) := by
        rcases lt_or_ge (i + 1) (q + r.m) with h2 | h2
        · rw [hr', jogRail, insertJog_X_old r q s L _ _ _ (by omega) h2,
            hΦ.other (i + 1) (by omega) h2 _ ⟨(congrArg r.τ (by ring)).le,
              hs.rail.strictMono.monotone (by omega)⟩, mul_zero, add_zero]
        · obtain rfl : i = q + r.m - 1 := by omega
          rw [show q + (r.m : ℤ) - 1 + 1 + 1 = q + (r'.m : ℤ) by rw [hm]; ring, hX', hr', jogRail,
            insertJog_X_fst, show 2 * (q + (r.m : ℤ) - 1) + 2 = 2 * q + 2 * r.m by ring,
            hs.rail.period, hΦ.periodic, hΦq,
            show q + (r.m : ℤ) - 1 + 1 = q + r.m by ring, hs.rail.periodic_X]
      have eL : r'.X (i + 1) = r.X i + w * Φ (r.τ (2 * i + 1)) := by
        rcases eq_or_lt_of_le h0 with rfl | h0'
        · rw [hr', jogRail, insertJog_X_snd r q s L _ _ _ (by omega), hΦq']
        · rw [hr', jogRail, insertJog_X_old r q s L _ _ _ h0' h1,
            hΦ.other i h0' h1 _ ⟨hs.rail.strictMono.monotone (by omega), le_rfl⟩, mul_zero,
            add_zero]
      rw [eR, eL]
      simpa using hH
  · refine hred _ (fun i => ?_) ?_ ?_
    · simp only [(hpair i).1, hcd _]
    · rw [j0, hvz _ (left_mem_Icc.2 hle) fun hm => by linarith [hm.1, hs.left]]
      exact hs.rail.up q
    · intro i h0 h1
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · rw [j2', hc', deriv_jogCurve hs hΦ ⟨by linarith, by linarith⟩, vec_apply_two,
          show (s + 2 * L - s) / L = 2 by field_simp; ring,
          deriv_height ⟨by norm_num, by norm_num⟩, mul_comm π 2, Real.cos_two_pi, mul_one]
        positivity
      · rw [(IsJogSite.jogRail_vertI_old (c := c) (s := s) (L := L) w φ₀ h0' h1).1,
          (hout _ (holdV i h0' h1 _
          ⟨le_rfl, hs.rail.strictMono.monotone (by omega)⟩)).2]
        simpa using hs.rail.up i
  · refine hred _ (fun i => ?_) ?_ ?_
    · simp only [(hpair i).2.1, hcd _]
    · rw [j1, hc', deriv_jogCurve hs hΦ ⟨by linarith, by linarith⟩, vec_apply_two,
        show (s + 1 * L - s) / L = 1 by field_simp; ring,
        deriv_height ⟨by norm_num, by norm_num⟩, mul_one, Real.cos_pi]
      exact mul_neg_of_pos_of_neg hh (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hL)
    · intro i h0 h1
      rw [(IsJogSite.jogRail_horI_old (c := c) (s := s) (L := L) w φ₀ h0 h1).1,
        (hout _ (hold i h0 h1 _
        ⟨le_rfl, hs.rail.strictMono.monotone (by omega)⟩)).2]
      simpa using hs.rail.down i

end Knot.SpineModel.Framing

end
