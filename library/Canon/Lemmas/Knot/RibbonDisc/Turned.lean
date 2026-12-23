/-
Ribbon discs of symmetric knots that are turned near the axis of symmetry.
-/
import Canon.Lemmas.Knot.RibbonDisc.Invariance
import Canon.Lemmas.Knot.RibbonDisc.SpunDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Turned spun discs

A symmetric knot is given by a profile `P`: one half of it is the arc with height `P₀(a) √(1-a²)`
over the plane of symmetry and with the coordinates `P₁(a)`, `P₂(a)` along it.  Let an angle
`φ(a)` be given along the arc such that, where `sin φ` does not vanish nearby, the arc lies in the
plane `P₂ = 0` and runs monotonically in `P₁`.  Turning each pair of symmetric points of such a
piece about the axis `P₂ = 0` of the plane of symmetry by the angle `φ` inserts twists in the
knot.  It carries the spun disc of the symmetric knot by local isometries of the spheres about the
centre, so the turned knot is ribbon as soon as the turned disc is embedded.

## Main results

* `Knot.exists_isRibbonKnot_turned`: the turned knot is a ribbon knot.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Real

namespace Knot

namespace RibbonSpun

variable {P : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {r : ℝ}

/-- The curve of the symmetric knot of the profile `P`, turned by the angle `φ`. -/
noncomputable def turnedCurve (P : ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (φ (cos s)) * (P (cos s) 0 * sin s), P (cos s) 1,
    P (cos s) 2 + sin (φ (cos s)) * (P (cos s) 0 * sin s)]

/-- The turn by the angle `θ` of the points of `ℝ⁴` whose coordinate `2` vanishes, continued to the
other points by keeping that coordinate. -/
noncomputable def turnPoint (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos θ * x 0, x 1, x 2 + sin θ * x 0, x 3]

/-- The rotation by the angle `θ` in the coordinates `0` and `2`. -/
noncomputable def planeTurn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos θ * x 0 - sin θ * x 2, x 1, sin θ * x 0 + cos θ * x 2, x 3]

/-- A turn keeps the length where the coordinate `2` is not moved, or vanishes. -/
theorem norm_turnPoint {θ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (h : sin θ * x 2 = 0) :
    ‖turnPoint θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_four, norm_sq_eq_sum_four]
  simp [turnPoint]
  linear_combination (x 0 ^ 2) * sin_sq_add_cos_sq θ + 2 * x 0 * h

/-- A rotation keeps the length. -/
theorem norm_planeTurn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖planeTurn θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_four, norm_sq_eq_sum_four]
  simp [planeTurn]
  linear_combination (x 0 ^ 2 + x 2 ^ 2) * sin_sq_add_cos_sq θ

/-- The rotation by the opposite angle undoes a rotation. -/
theorem planeTurn_neg_planeTurn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    planeTurn (-θ) (planeTurn θ x) = x := by
  ext i
  fin_cases i <;> simp [planeTurn]
  · linear_combination (x 0) * sin_sq_add_cos_sq θ
  · linear_combination (x 2) * sin_sq_add_cos_sq θ

/-- On a point whose coordinate `2` vanishes the rotation is the turn. -/
theorem planeTurn_eq_turnPoint {θ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (h : x 2 = 0) :
    planeTurn θ x = turnPoint θ x := by
  ext i
  fin_cases i <;> simp [planeTurn, turnPoint, h]

/-- The coordinate along the axis of the point of the half-space over a point of the ball is not
changed by a rotation about that axis. -/
theorem ballToHalfSpace_planeTurn_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ballToHalfSpace (planeTurn θ x) 1 = ballToHalfSpace x 1 := by
  simp only [ballToHalfSpace, PiLp.smul_apply, norm_planeTurn]
  simp [planeTurn]

/-- The conformal map to the ball commutes with a turn that keeps the length. -/
theorem halfSpaceToBall_turnPoint {θ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} (h : sin θ * p 2 = 0) :
    halfSpaceToBall (turnPoint θ p) = turnPoint θ (halfSpaceToBall p) := by
  rw [halfSpaceToBall, halfSpaceToBall, norm_turnPoint h]
  ext i
  fin_cases i <;> simp [turnPoint] <;> ring

/-- A smooth map of an open set into itself with a smooth left inverse has injective
differentials. -/
theorem injective_fderiv_of_leftInverse {f f' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {W : Set (EuclideanSpace ℝ (Fin 4))} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hf' : ContDiffOn ℝ ∞ f' W) (hm : MapsTo f W W) (hinv : ∀ x ∈ W, f' (f x) = x)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ W) : Function.Injective (fderiv ℝ f p) := by
  have hc := fderiv_comp p ((hf'.contDiffAt (hW.mem_nhds (hm hp))).differentiableAt (by simp))
    ((hf.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp))
  have he : f' ∘ f =ᶠ[𝓝 p] id := by
    filter_upwards [hW.mem_nhds hp] with x hx using hinv x hx
  rw [he.fderiv_eq, fderiv_id] at hc
  exact Function.LeftInverse.injective (g := fderiv ℝ f' (f p)) fun u =>
    (congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A u) hc).symm

/-- Each point of the arc either has a neighbourhood where the turn is by a multiple of `π`, or
lies in the middle of a piece of the plane `P₂ = 0` that runs monotonically in `P₁`. -/
def IsWindowed (P : ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc (-1 : ℝ) 1, (∀ᶠ b in 𝓝 a, sin (φ b) = 0) ∨
    (∀ᶠ b in 𝓝 a, P b 2 = 0) ∧ deriv (fun b => P b 1) a ≠ 0

/-- A turned point has the distance of the point from the plane of symmetry and of its turned
piece from the axis that tells it apart. -/
def IsSeparated (P : ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc (-1 : ℝ) 1, ∀ a' ∈ Icc (-1 : ℝ) 1, sin (φ a) ≠ 0 → P a 1 = P a' 1 →
    offPlane P a = offPlane P a' + P a' 2 ^ 2 → a = a'

/-- The arc of the profile does not meet itself. -/
def IsArcInjective (P : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ a ∈ Icc (-1 : ℝ) 1, ∀ a' ∈ Icc (-1 : ℝ) 1, P a 1 = P a' 1 → P a 2 = P a' 2 →
    offPlane P a = offPlane P a' → a = a'

/-- The turn moves the coordinate `2` only where it vanishes. -/
theorem IsWindowed.sin_mul_eq_zero (hw : IsWindowed P φ) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sin (φ a) * P a 2 = 0 := by
  rcases hw a ha with h | ⟨h, -⟩ <;> simp [h.self_of_nhds]

/-- The parametrization of the turned spun disc by the half sphere is injective. -/
theorem turnPoint_spunPoint_inj (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0) (hinj : IsArcInjective P)
    (hw : IsWindowed P φ) (hs : IsSeparated P φ) {a b d a' b' d' : ℝ}
    (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) (h' : a' ^ 2 + b' ^ 2 + d' ^ 2 = 1)
    (he : turnPoint (φ a) (spunPoint P a b d) = turnPoint (φ a') (spunPoint P a' b' d')) :
    a = a' ∧ b = b' ∧ d = d' := by
  have ha := mem_Icc_of_sq_add_sq_add_sq h
  have ha' := mem_Icc_of_sq_add_sq_add_sq h'
  have e (i : Fin 4) := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p i) he
  have e0 : cos (φ a) * (P a 0 * b) = cos (φ a') * (P a' 0 * b') := e 0
  have e1 : P a 1 = P a' 1 := e 1
  have e2 : P a 2 + sin (φ a) * (P a 0 * b) = P a' 2 + sin (φ a') * (P a' 0 * b') := e 2
  have e3 : P a 0 * d = P a' 0 * d' := e 3
  have z := hw.sin_mul_eq_zero ha
  have z' := hw.sin_mul_eq_zero ha'
  have t := sin_sq_add_cos_sq (φ a)
  have t' := sin_sq_add_cos_sq (φ a')
  have key : P a 2 ^ 2 + offPlane P a = P a' 2 ^ 2 + offPlane P a' := by
    rw [offPlane, offPlane, show 1 - a ^ 2 = b ^ 2 + d ^ 2 by linarith,
      show 1 - a' ^ 2 = b' ^ 2 + d' ^ 2 by linarith]
    linear_combination (cos (φ a) * (P a 0 * b) + cos (φ a') * (P a' 0 * b')) * e0 +
      (P a 2 + sin (φ a) * (P a 0 * b) + (P a' 2 + sin (φ a') * (P a' 0 * b'))) * e2 +
      (P a 0 * d + P a' 0 * d') * e3 - 2 * (P a 0 * b) * z + 2 * (P a' 0 * b') * z' -
      (P a 0 * b) ^ 2 * t + (P a' 0 * b') ^ 2 * t'
  obtain rfl : a = a' := by
    by_cases hc : sin (φ a) = 0
    · by_cases hc' : sin (φ a') = 0
      · have h2 : P a 2 = P a' 2 := by simpa [hc, hc'] using e2
        exact hinj a ha a' ha' e1 h2 (by rw [h2] at key; linarith)
      · refine (hs a' ha' a ha hc' e1.symm ?_).symm
        rw [(mul_eq_zero.1 z').resolve_left hc'] at key
        linarith
    · refine hs a ha a' ha' hc e1 ?_
      rw [(mul_eq_zero.1 z).resolve_left hc] at key
      linarith
  refine ⟨rfl, ?_, mul_left_cancel₀ (hpos a ha).ne' e3⟩
  refine mul_left_cancel₀ (hpos a ha).ne' ?_
  linear_combination cos (φ a) * e0 + sin (φ a) * e2 - (P a 0 * b - P a 0 * b') * t

/-- The value of a coordinate of the profile at a cosine is smooth. -/
theorem contDiff_profile_cos (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) (i : Fin 3) :
    ContDiff ℝ ∞ fun s => P (cos s) i :=
  (contDiffOn_profile_coord hP i).comp_contDiff contDiff_cos fun s =>
    ⟨by linarith [neg_one_le_cos s], by linarith [cos_le_one s]⟩

/-- The turned curve is smooth. -/
theorem contDiff_turnedCurve (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo (-r) r)) : ContDiff ℝ ∞ (turnedCurve P φ) := by
  have h := contDiff_profile_cos hr hP
  have hc : ContDiff ℝ ∞ fun s => φ (cos s) := hφ.comp_contDiff contDiff_cos fun s =>
    ⟨by linarith [neg_one_le_cos s], by linarith [cos_le_one s]⟩
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hc.cos.mul ((h 0).mul contDiff_sin)
  · exact h 1
  · exact (h 2).add (hc.sin.mul ((h 0).mul contDiff_sin))

/-- The velocity of the turned curve vanishes nowhere. -/
theorem deriv_turnedCurve_ne_zero (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo (-r) r)) (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hreg : ∀ a ∈ Ioo (-1 : ℝ) 1, deriv (fun b => P b 1) a ≠ 0 ∨ deriv (fun b => P b 2) a ≠ 0 ∨
      deriv (offPlane P) a ≠ 0)
    (hw : IsWindowed P φ) (s : ℝ) : deriv (turnedCurve P φ) s ≠ 0 := by
  intro h0
  set a := cos s with ha
  have hI : a ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos s, cos_le_one s⟩
  have hI' : a ∈ Ioo (-r) r := ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hat {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r)) :
      HasDerivAt (fun u => f (cos u)) (deriv f a * -sin s) s :=
    (((hf.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hI')).hasDerivAt.comp s (hasDerivAt_cos s))
  have hk : HasDerivAt (turnedCurve P φ) 0 s := by
    have h := ((contDiff_turnedCurve hr hP hφ).differentiable (by simp) s).hasDerivAt
    rwa [h0] at h
  have hk' (i : Fin 3) : HasDerivAt (fun u => turnedCurve P φ u i) 0 s := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hk
    rw [map_zero] at this
    exact this
  have h1 : deriv (fun b => P b 1) a * sin s = 0 := by
    have := (hk' 1).unique (show HasDerivAt (fun u => turnedCurve P φ u 1) _ s by
      simpa [turnedCurve] using hat (contDiffOn_profile_coord hP 1))
    linarith
  set h : ℝ → ℝ := fun u => P (cos u) 0 * sin u with hh
  have hd : HasDerivAt h (deriv (fun b => P b 0) a * -sin s * sin s + P a 0 * cos s) s :=
    (hat (contDiffOn_profile_coord hP 0)).fun_mul (hasDerivAt_sin s)
  by_cases hs : sin s = 0
  · -- on the plane of symmetry
    have hc : cos s ≠ 0 := fun hc => by
      have := sin_sq_add_cos_sq s
      simp [hs, hc] at this
    have e0 := (hk' 0).unique (show HasDerivAt (fun u => turnedCurve P φ u 0) _ s from
      (hat hφ).cos.fun_mul hd)
    have e2 := (hk' 2).unique (show HasDerivAt (fun u => turnedCurve P φ u 2) _ s from
      (hat (contDiffOn_profile_coord hP 2)).fun_add ((hat hφ).sin.fun_mul hd))
    simp [hs, ← ha, (hpos a hI).ne', (show a ≠ 0 from hc)] at e0 e2
    have := sin_sq_add_cos_sq (φ a)
    simp [e0, e2] at this
  have haI : a ∈ Ioo (-1 : ℝ) 1 := by
    have := sin_sq_add_cos_sq s
    have : 0 < sin s ^ 2 := by positivity
    constructor <;> nlinarith [hI.1, hI.2, ha]
  have h1' : deriv (fun b => P b 1) a = 0 := (mul_eq_zero.1 h1).resolve_right hs
  rcases hw a hI with hf | ⟨-, hf⟩
  swap
  · exact hf h1'
  -- the turn is by a multiple of `π` near the point
  have hev : ∀ᶠ u in 𝓝 s, sin (φ (cos u)) = 0 :=
    continuous_cos.continuousAt.eventually (ha ▸ hf)
  have e2 : deriv (fun b => P b 2) a = 0 := by
    have := (hk' 2).unique ((hat (contDiffOn_profile_coord hP 2)).congr_of_eventuallyEq (by
      filter_upwards [hev] with u hu
      simp [turnedCurve, hu]))
    simpa [hs] using this
  have e0 : 2 * h s * (deriv (fun b => P b 0) a * -sin s * sin s + P a 0 * cos s) = 0 := by
    have hsq : HasDerivAt (fun u => turnedCurve P φ u 0 ^ 2) 0 s := by
      simpa using (hk' 0).fun_pow 2
    have := hsq.unique ((hd.fun_pow 2).congr_of_eventuallyEq (by
      filter_upwards [hev] with u hu
      have := sin_sq_add_cos_sq (φ (cos u))
      simp only [hu, hh] at this ⊢
      simp [turnedCurve]
      linear_combination (P (cos u) 0 * sin u) ^ 2 * this))
    simpa using this.symm
  have hm : deriv (offPlane P) a * -sin s = 0 := by
    have h2 : HasDerivAt (fun u => offPlane P (cos u))
        (2 * h s * (deriv (fun b => P b 0) a * -sin s * sin s + P a 0 * cos s)) s := by
      have h3 := hd.fun_pow 2
      have : (fun u => offPlane P (cos u)) = fun u => h u ^ 2 := funext fun u => by
        simp only [offPlane, hh]
        linear_combination (-(P (cos u) 0 ^ 2)) * sin_sq_add_cos_sq u
      rw [this]
      simpa using h3
    exact ((hat (contDiffOn_offPlane hP)).unique h2).trans e0
  rcases hreg a haI with h | h | h
  · exact h h1'
  · exact h e2
  · exact h (by simpa [hs] using hm)

/-- The turned curve is embedded. -/
theorem exists_link_turnedCurve (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo (-r) r)) (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hreg : ∀ a ∈ Ioo (-1 : ℝ) 1, deriv (fun b => P b 1) a ≠ 0 ∨ deriv (fun b => P b 2) a ≠ 0 ∨
      deriv (offPlane P) a ≠ 0)
    (hinj : IsArcInjective P) (hw : IsWindowed P φ) (hs : IsSeparated P φ) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ s, K 0 s = turnedCurve P φ s := by
  refine ⟨Link.ofContDiff (fun _ => turnedCurve P φ) (fun _ => contDiff_turnedCurve hr hP hφ)
    (fun _ s => by simp [turnedCurve]) (fun _ => deriv_turnedCurve_ne_zero hr hP hφ hpos hreg hw)
    (fun i j s t h => ⟨Subsingleton.elim _ _, ?_⟩), fun s => rfl⟩
  have key := turnPoint_spunPoint_inj hpos hinj hw hs (a := cos s) (b := sin s) (d := 0)
    (a' := cos t) (b' := sin t) (d' := 0) (by simp [cos_sq_add_sin_sq])
    (by simp [cos_sq_add_sin_sq]) (by
      have e (i : Fin 3) := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p i) h
      have e0 := e 0
      have e1 := e 1
      have e2 := e 2
      simp [turnedCurve] at e0 e1 e2
      ext i
      fin_cases i <;> simp [turnPoint, spunPoint] <;> assumption)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj key.1 key.2.1)
  exact ⟨k, by rw [hk]; ring⟩

end RibbonSpun

open RibbonSpun

variable {P : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {r : ℝ}

/-- **Turned spun discs.**  Let the squared distance of a symmetric knot from its plane of
symmetry be Morse along the profile, and let an angle be given along the profile that turns only
pieces lying in the plane `P₂ = 0` and monotone in `P₁`, so that the turned pieces meet nothing
else.  Then the turned curve is a knot, and it is ribbon. -/
theorem exists_isRibbonKnot_turned (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo (-r) r)) (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hm : ∀ a ∈ Icc (-1 : ℝ) 1,
      deriv (offPlane P) a ≠ 0 ∨ deriv (deriv (offPlane P)) a ≠ 0)
    (hreg : ∀ a ∈ Ioo (-1 : ℝ) 1, deriv (fun b => P b 1) a ≠ 0 ∨ deriv (fun b => P b 2) a ≠ 0 ∨
      deriv (offPlane P) a ≠ 0)
    (hinj : IsArcInjective P) (hw : IsWindowed P φ) (hs : IsSeparated P φ) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ s, K 0 s = turnedCurve P φ s) ∧ IsRibbonKnot K.toSphere := by
  obtain ⟨K₀, hK₀⟩ := exists_link_turnedCurve hr hP (contDiffOn_const (c := 0)) hpos hreg hinj
    (fun a _ => .inl (Eventually.of_forall fun _ => sin_zero))
    (fun a _ a' _ h => absurd sin_zero h)
  have hK₀' : ∀ s, K₀ 0 s = !₂[P (cos s) 0 * sin s, P (cos s) 1, P (cos s) 2] := fun s => by
    simp [hK₀, turnedCurve]
  obtain ⟨K, hK⟩ := exists_link_turnedCurve hr hP hφ hpos hreg hinj hw hs
  refine ⟨K, hK, ?_⟩
  obtain ⟨ε, hε, hε0⟩ := (((eventually_simple_zeros hr hP hm).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  set c := √ε
  have hc : 0 < c := Real.sqrt_pos.2 hε0
  have hcinj : Function.Injective (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    fun x y h => smul_right_injective _ hc.ne' h
  set L₀ := K₀.mapAffine _ hcinj 0 with hL₀
  set L := K.mapAffine _ hcinj 0 with hL
  have hiso : K.IsotopicB L := by
    refine Link.isotopic_of_linearFamily K K _
      (fun u => (1 + u * (c - 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun _ => 0) (by simp; fun_prop) contDiff_const (fun u hu x y h => ?_) (fun i t => by simp)
      (fun i t => by simp [L])
    have hne : 1 + u * (c - 1) ≠ 0 := by
      rcases le_total 1 c with h1 | h1 <;> nlinarith [hu.1, hu.2, mul_nonneg hu.1 hc.le]
    exact smul_right_injective _ hne h
  suffices hL' : IsRibbonKnot L.toSphere from
    hL'.of_isotopicB (Link.isotopic_toSphere_iff.2 hiso.symm)
  set Q := fun a => c • P a with hQ
  have hS : IsRibbonDisc L₀.toSphere (halfSpaceToBall '' spunDisc Q) := by
    refine conditions_of_small hc hr hP hpos (fun s => ?_) (by rwa [Real.sq_sqrt hε0.le])
    ext i
    fin_cases i <;> simp [L₀, hK₀', mul_assoc]
  have hQP : ∀ a i, Q a i = c * P a i := fun a i => rfl
  have hspun : ∀ a b d, spunPoint Q a b d = c • spunPoint P a b d := fun a b d => by
    ext i
    fin_cases i <;> simp [spunPoint, hQP, mul_assoc]
  have hturn : ∀ θ a b d, turnPoint θ (spunPoint Q a b d) = c • turnPoint θ (spunPoint P a b d) :=
    fun θ a b d => by
      ext i
      fin_cases i <;> simp [turnPoint, spunPoint, hQP] <;> ring
  have hQpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < Q a 0 := fun a ha => mul_pos hc (hpos a ha)
  have hQP' : ContDiffOn ℝ ∞ Q (Ioo (-r) r) := hP.const_smul c
  have h3 : ∀ {a b d : ℝ}, a ^ 2 + b ^ 2 + d ^ 2 = 1 → 0 ≤ d → -1 < spunPoint Q a b d 3 :=
    fun h hd => neg_one_lt_spunPoint_apply_three hQpos h hd
  -- the parameter of a point of the disc
  set α : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => Classical.epsilon fun a => ∃ b d : ℝ,
    a ^ 2 + b ^ 2 + d ^ 2 = 1 ∧ 0 ≤ d ∧ x = halfSpaceToBall (spunPoint Q a b d) with hαdef
  have hα : ∀ {a b d : ℝ}, a ^ 2 + b ^ 2 + d ^ 2 = 1 → 0 ≤ d →
      α (halfSpaceToBall (spunPoint Q a b d)) = a := by
    intro a b d h hd
    obtain ⟨b', d', h', hd', he⟩ := Classical.epsilon_spec (p := fun a' => ∃ b' d' : ℝ,
      a' ^ 2 + b' ^ 2 + d' ^ 2 = 1 ∧ 0 ≤ d' ∧
        halfSpaceToBall (spunPoint Q a b d) = halfSpaceToBall (spunPoint Q a' b' d'))
      ⟨a, b, d, h, hd, rfl⟩
    have h1 : spunPoint Q a b d = spunPoint Q (α (halfSpaceToBall (spunPoint Q a b d))) b' d' :=
      (ballToHalfSpace_halfSpaceToBall (h3 h hd)).symm.trans
        ((congrArg ballToHalfSpace he).trans (ballToHalfSpace_halfSpaceToBall (h3 h' hd')))
    rw [hspun a b d, hspun _ b' d'] at h1
    have h2 : spunPoint P (α (halfSpaceToBall (spunPoint Q a b d))) b' d' = spunPoint P a b d :=
      smul_right_injective _ hc.ne' (by simpa only [hspun] using h1.symm)
    exact (turnPoint_spunPoint_inj hpos hinj (φ := fun _ => 0)
      (fun a _ => .inl (Eventually.of_forall fun _ => sin_zero))
      (fun a _ a' _ h => absurd sin_zero h) h' h (congrArg (turnPoint 0) h2)).1
  set g := fun x => turnPoint (φ (α x)) x with hg
  have hzero : ∀ {a b d : ℝ}, a ^ 2 + b ^ 2 + d ^ 2 = 1 →
      sin (φ a) * spunPoint Q a b d 2 = 0 := fun {a b d} h => by
    show sin (φ a) * (c * P a 2) = 0
    linear_combination c * hw.sin_mul_eq_zero (mem_Icc_of_sq_add_sq_add_sq h)
  have hgS : ∀ {a b d : ℝ}, a ^ 2 + b ^ 2 + d ^ 2 = 1 → 0 ≤ d →
      g (halfSpaceToBall (spunPoint Q a b d)) =
        halfSpaceToBall (turnPoint (φ a) (spunPoint Q a b d)) := fun {a b d} h hd => by
    rw [hg]
    simp only [hα h hd, halfSpaceToBall_turnPoint (hzero h)]
  refine ⟨g '' (halfSpaceToBall '' spunDisc Q), hS.image_of_eventually_norm_eq ?_ ?_ ?_⟩
  · rintro _ ⟨_, ⟨a, b, d, h, hd, rfl⟩, rfl⟩ _ ⟨_, ⟨a', b', d', h', hd', rfl⟩, rfl⟩ he
    rw [hgS h hd, hgS h' hd'] at he
    have h1 := congrArg ballToHalfSpace he
    have h3' : ∀ {θ a b d : ℝ}, a ^ 2 + b ^ 2 + d ^ 2 = 1 → 0 ≤ d →
        -1 < turnPoint θ (spunPoint Q a b d) 3 := fun h hd => h3 h hd
    rw [ballToHalfSpace_halfSpaceToBall (h3' h hd), ballToHalfSpace_halfSpaceToBall (h3' h' hd'),
      hturn, hturn] at h1
    obtain ⟨rfl, rfl, rfl⟩ := turnPoint_spunPoint_inj hpos hinj hw hs h h'
      (smul_right_injective _ hc.ne' h1)
    rfl
  · rintro _ ⟨_, ⟨a, b, d, h, hd, rfl⟩, rfl⟩
    have ha := mem_Icc_of_sq_add_sq_add_sq h
    have har : a ∈ Ioo (-r) r := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hKQ : ∀ s, L₀ 0 s = !₂[Q (cos s) 0 * sin s, Q (cos s) 1, Q (cos s) 2] := fun s => by
      ext i
      fin_cases i <;> simp [L₀, hK₀', hQP, mul_assoc]
    -- points of the disc near the given one have parameters near `a`
    have near : ∀ U ∈ 𝓝 a, ∃ W : Set (EuclideanSpace ℝ (Fin 4)), IsOpen W ∧
        halfSpaceToBall (spunPoint Q a b d) ∈ W ∧
        ∀ x ∈ halfSpaceToBall '' spunDisc Q ∩ W, ∃ a' b' d' : ℝ, a' ∈ U ∧
          a' ^ 2 + b' ^ 2 + d' ^ 2 = 1 ∧ 0 ≤ d' ∧
          x = halfSpaceToBall (spunPoint Q a' b' d') := by
      intro U hU
      obtain ⟨W, hW, hWS⟩ := exists_nhds_spunDisc hr hQP' hQpos hKQ h
        (U := Prod.fst ⁻¹' U) (continuous_fst.continuousAt.preimage_mem_nhds hU)
      have hlt := halfSpaceToBall_apply_three_lt (h3 h hd)
      have hcont : ContinuousAt ballToHalfSpace (halfSpaceToBall (spunPoint Q a b d)) :=
        (contDiffOn_ballToHalfSpace.contDiffAt
          (isOpen_setOf_apply_three_lt_one.mem_nhds hlt)).continuousAt
      refine ⟨interior (ballToHalfSpace ⁻¹' W), isOpen_interior, mem_interior_iff_mem_nhds.2
        (hcont.preimage_mem_nhds (by rwa [ballToHalfSpace_halfSpaceToBall (h3 h hd)])), ?_⟩
      rintro x ⟨⟨p, hp, rfl⟩, hxW⟩
      obtain ⟨a', b', d', h', hd', rfl⟩ := id hp
      have hxW' : ballToHalfSpace (halfSpaceToBall (spunPoint Q a' b' d')) ∈ W :=
        mem_preimage.1 (interior_subset (s := ballToHalfSpace ⁻¹' W) hxW)
      rw [ballToHalfSpace_halfSpaceToBall (h3 h' hd')] at hxW'
      obtain ⟨a₁, b₁, d₁, hU₁, h₁, hd₁, he⟩ := hWS _ ⟨hp, hxW'⟩
      exact ⟨a₁, b₁, d₁, hU₁, h₁, hd₁, by rw [he]⟩
    rcases hw a ha with hflat | ⟨hplane, hmono⟩
    · -- a reflection
      have hcos : ∀ᶠ b in 𝓝 a, cos (φ b) = cos (φ a) := by
        have hcc : ContinuousAt (fun b => cos (φ b)) a :=
          continuous_cos.continuousAt.comp
            (hφ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds har))
        filter_upwards [hflat, hcc.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos)] with b hb hb'
        rcases sin_eq_zero_iff_cos_eq.1 hb with e | e <;>
          rcases sin_eq_zero_iff_cos_eq.1 hflat.self_of_nhds with e' | e' <;>
            simp [e, e', Real.dist_eq] at hb' ⊢ <;> norm_num at hb'
      obtain ⟨W, hW, hpW, hWS⟩ := near _ (hflat.and hcos)
      have hsa : sin (φ a) = 0 := hflat.self_of_nhds
      have hsm : ContDiff ℝ ∞ (turnPoint (φ a)) := by
        refine contDiff_euclidean.2 fun i => ?_
        fin_cases i <;> simp [turnPoint] <;> fun_prop
      refine ⟨turnPoint (φ a), W, hW, hpW, hsm.contDiffOn, ?_,
        fun x _ => norm_turnPoint (by simp [hsa]), ?_⟩
      · refine injective_fderiv_of_leftInverse isOpen_univ hsm.contDiffOn hsm.contDiffOn
          (mapsTo_univ _ _) (fun x _ => ?_) (mem_univ _)
        have := sin_sq_add_cos_sq (φ a)
        rw [hsa] at this
        ext i
        fin_cases i <;> simp [turnPoint, hsa]
        linear_combination (x 0) * this
      · rintro x hx
        obtain ⟨a', b', d', ⟨hs', hc'⟩, h', hd', rfl⟩ := hWS x hx
        show turnPoint (φ (α _)) _ = _
        rw [hα h' hd']
        ext i
        fin_cases i <;> simp [turnPoint, hsa, hs', hc']
    · -- a rotation whose angle depends on the place along the axis
      set F := fun b => Q b 1 with hF
      have hFd : HasDerivAt F (c * deriv (fun b => P b 1) a) a :=
        ((((contDiffOn_profile_coord hP 1).differentiableOn (by simp)).differentiableAt
          (isOpen_Ioo.mem_nhds har)).hasDerivAt.const_mul c)
      obtain ⟨Γ, haΓ, hΓI, hΓF, -, hΓ'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
        isOpen_Ioo har (contDiffOn_profile_coord hQP' 1)
        (A := ContinuousLinearEquiv.unitsEquivAut ℝ
          (Units.mk0 _ (mul_ne_zero hc.ne' hmono)))
        (hFd.hasFDerivAt_equiv (mul_ne_zero hc.ne' hmono))
      set ψ := fun y => φ (Γ.symm y) with hψdef
      have hψ : ContDiffOn ℝ ∞ ψ Γ.target := hφ.comp hΓ' fun y hy => hΓI (Γ.map_target hy)
      set O := {x : EuclideanSpace ℝ (Fin 4) | x 3 < 1 ∧ ballToHalfSpace x 1 ∈ Γ.target} with hO
      have hOo : IsOpen O := ((contDiff_apply_four 1).continuous.comp_continuousOn
        contDiffOn_ballToHalfSpace.continuousOn).isOpen_inter_preimage
          isOpen_setOf_apply_three_lt_one Γ.open_target
      have hang : ∀ σ : ℝ, ContDiffOn ℝ ∞
          (fun x => planeTurn (σ * ψ (ballToHalfSpace x 1)) x) O := by
        intro σ
        have hb : ContDiffOn ℝ ∞ (fun x => σ * ψ (ballToHalfSpace x 1)) O :=
          contDiffOn_const.mul (hψ.comp (((contDiff_apply_four 1).comp_contDiffOn
            contDiffOn_ballToHalfSpace).mono fun x hx => hx.1) fun x hx => hx.2)
        have hx : ∀ i, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x i) O :=
          fun i => (contDiff_apply_four i).contDiffOn
        refine contDiffOn_euclidean.2 fun i => ?_
        fin_cases i
        · exact (hb.cos.mul (hx 0)).sub (hb.sin.mul (hx 2))
        · exact hx 1
        · exact (hb.sin.mul (hx 0)).add (hb.cos.mul (hx 2))
        · exact hx 3
      obtain ⟨W, hW, hpW, hWS⟩ := near _ (Filter.inter_mem (Γ.open_source.mem_nhds haΓ) hplane)
      have hmemO : ∀ {a' b' d' : ℝ}, a' ∈ Γ.source → a' ^ 2 + b' ^ 2 + d' ^ 2 = 1 → 0 ≤ d' →
          halfSpaceToBall (spunPoint Q a' b' d') ∈ O ∧
            ψ (ballToHalfSpace (halfSpaceToBall (spunPoint Q a' b' d')) 1) = φ a' := by
        intro a' b' d' ha' h' hd'
        have e : ballToHalfSpace (halfSpaceToBall (spunPoint Q a' b' d')) 1 = Γ a' := by
          rw [ballToHalfSpace_halfSpaceToBall (h3 h' hd'), hΓF]
          rfl
        refine ⟨⟨halfSpaceToBall_apply_three_lt (h3 h' hd'), e ▸ Γ.map_source ha'⟩, ?_⟩
        rw [e, hψdef]
        simp only [Γ.left_inv ha']
      refine ⟨fun x => planeTurn (1 * ψ (ballToHalfSpace x 1)) x, W ∩ O, hW.inter hOo,
        ⟨hpW, (hmemO haΓ h hd).1⟩, (hang 1).mono inter_subset_right, ?_,
        fun x _ => norm_planeTurn _ _, ?_⟩
      · refine injective_fderiv_of_leftInverse hOo (hang 1) (hang (-1))
          (fun x hx => ⟨?_, ?_⟩) (fun x _ => ?_) (hmemO haΓ h hd).1
        · simpa [planeTurn] using hx.1
        · rw [ballToHalfSpace_planeTurn_one]
          exact hx.2
        · simp only [ballToHalfSpace_planeTurn_one, one_mul, neg_one_mul, planeTurn_neg_planeTurn]
      · rintro x ⟨hxS, hxW, hxO⟩
        obtain ⟨a', b', d', ⟨ha', hp'⟩, h', hd', rfl⟩ := hWS x ⟨hxS, hxW⟩
        have h2 : halfSpaceToBall (spunPoint Q a' b' d') 2 = 0 := by
          have : P a' 2 = 0 := hp'
          simp [halfSpaceToBall, spunPoint, hQP, this]
        show turnPoint (φ (α _)) _ = planeTurn _ _
        rw [hα h' hd', (hmemO ha' h' hd').2, one_mul, planeTurn_eq_turnPoint h2]
  · have key : ∀ s, g (L₀.toSphere 0 s : EuclideanSpace ℝ (Fin 4)) =
        (L.toSphere 0 s : EuclideanSpace ℝ (Fin 4)) := by
      intro s
      have h : cos s ^ 2 + sin s ^ 2 + (0 : ℝ) ^ 2 = 1 := by simp [cos_sq_add_sin_sq]
      rw [Link.toSphere_apply, Link.toSphere_apply, ← halfSpaceToBall_eq_stereoInv,
        ← halfSpaceToBall_eq_stereoInv,
        show (!₂[L₀ 0 s 0, L₀ 0 s 1, L₀ 0 s 2, 0] : EuclideanSpace ℝ (Fin 4)) =
          spunPoint Q (cos s) (sin s) 0 by
            ext i
            fin_cases i <;> simp [L₀, hK₀', spunPoint, hQP, mul_assoc],
        hgS h le_rfl]
      congr 1
      ext i
      fin_cases i <;> simp [L, hK, turnedCurve, turnPoint, spunPoint, hQP] <;> ring
    ext x
    constructor
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hy
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨_, ⟨_, Link.apply_mem_carrier _ _ s, rfl⟩, key s⟩
    · rintro ⟨_, ⟨_, hy, rfl⟩, rfl⟩
      obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hy
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨_, Link.apply_mem_carrier _ _ s, (key s).symm⟩

end Knot
