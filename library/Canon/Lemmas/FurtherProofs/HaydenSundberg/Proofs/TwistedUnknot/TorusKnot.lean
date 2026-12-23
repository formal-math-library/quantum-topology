/-
The unknot of the cut knot, twisted along the first ring, is a torus knot.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleObstacle
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistedUnknot.RoundCoil

/-!
# The twisted unknot

The unknot of the cut knot passes the disc of the first ring twice.  Turned round the axis of the
ring, it becomes a coil with one turn about the axis, and `g` full turns in the cylinder over the
disc make a coil with `2 g + 1` turns.

## Main results

* `FurtherProofs.HaydenSundberg.isotopicB_torusKnot_twistedLink`
-/

noncomputable section

open Real Set Knot Knot.PolygonChain PolyLink Braid.ClosedBraid
open FarFloer.HaydenSundberg (IsRoundedWithin)
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-! ### Turns at one site -/

section Single

variable {M ι : Type*} {κ : ι → ℂ × ℝ → M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] (hκ : IsTwistSites I κ)
include hκ

/-- One of several sites. -/
theorem IsTwistSites.single (i : ι) : IsTwistSites I fun _ : Fin 1 => κ i where
  isLocalDiffeomorph _ := hκ.isLocalDiffeomorph i
  injective _ := hκ.injective i
  disjoint _ _ h := absurd (Subsingleton.elim _ _) h

/-- The twist with turns at one site. -/
theorem IsTwistSites.twist_single {n : ι → ℤ} {i : ι} (h : ∀ j ≠ i, n j = 0) (x : M) :
    twist (fun _ : Fin 1 => κ i) (fun _ => n i) x = twist κ n x := by
  rcases exists_mem_twistCylinder_or κ x with ⟨j, p, hp, rfl⟩ | hx
  · by_cases hj : j = i
    · subst hj
      rw [hκ.twist_apply n j hp]
      exact (hκ.single j).twist_apply _ 0 hp
    · rw [hκ.twist_apply n j hp, h j hj, discTwist_zero, twist_of_notMem]
      exact fun _ hi => disjoint_left.1 (hκ.disjoint hj) ⟨p, hp, rfl⟩ hi
  · rw [twist_of_notMem _ hx, twist_of_notMem _ fun _ => hx i]

end Single

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The twisted coil -/

/-- The angle of a full turn at the points of the round coil. -/
def coilTurn (t : ℝ) : ℝ := twistAngle (((36 + 16 * sin (2 * t)) / 32 : ℝ), 7 * cos (2 * t))

/-- The first site in cylindrical coordinates. -/
theorem cyl_eq_ringSite (r z θ : ℝ) :
    cyl (r, 3 + z) θ = ringSite 0 (Circle.exp θ * (r / 32 : ℝ), z) := by
  ext i
  fin_cases i <;> simp [cyl, ringSite, flatSite, ringCentre, ringRadius,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-- The points of the twisted coil. -/
theorem twist_roundCoil (g : ℤ) (t : ℝ) :
    twist (fun _ : Fin 1 => ringSite 0) (fun _ => g) (roundCoil 0 t) =
      cyl (36 + 16 * sin (2 * t), 3 + 7 * cos (2 * t)) (roundAzimuth t + g * coilTurn t) := by
  have h : ∀ θ : ℝ, twistAngle (Circle.exp θ * ((36 + 16 * sin (2 * t)) / 32 : ℝ),
      7 * cos (2 * t)) = coilTurn t := fun θ => by
    simp only [twistAngle, coilTurn, twistHeight, norm_mul, Circle.norm_coe, one_mul]
  rw [roundCoil_apply, cyl_eq_ringSite, (isTwistSites_ringSite.single 0).twist_apply_of_notMem _
    (i := 0) fun j hj => absurd (Subsingleton.elim _ _) hj, cyl_eq_ringSite, discTwist, h,
    add_comm (roundAzimuth t), Circle.exp_add, Circle.coe_mul, mul_assoc]

theorem coilTurn_add_pi (t : ℝ) : coilTurn (t + π) = coilTurn t := by
  rw [coilTurn, mul_add, sin_add_two_pi, cos_add_two_pi, coilTurn]

/-- The radius and the height of the round coil. -/
theorem roundCoil_coordinates (t : ℝ) :
    (36 + 16 * sin (2 * t)) ^ 2 = roundCoil 0 t 0 ^ 2 + roundCoil 0 t 1 ^ 2 ∧
      3 + 7 * cos (2 * t) = roundCoil 0 t 2 := by
  rw [roundCoil_apply]
  refine ⟨?_, rfl⟩
  show _ = (_ * cos _) ^ 2 + (_ * sin _) ^ 2
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

theorem norm_coilRadius (t : ℝ) :
    ‖(((36 + 16 * sin (2 * t)) / 32 : ℝ) : ℂ)‖ = (36 + 16 * sin (2 * t)) / 32 := by
  rw [Complex.norm_real, norm_of_nonneg (by linarith [neg_one_le_sin (2 * t)])]

/-- There is no turn below the disc and outside. -/
theorem coilTurn_eq_zero {t : ℝ} (h : cos (2 * t) ≤ 0 ∨ 32 ≤ 36 + 16 * sin (2 * t)) :
    coilTurn t = 0 :=
  h.elim (fun h => twistAngle_of_nonpos (by simp only; linarith)) fun h =>
    twistAngle_of_one_le_norm (by rw [norm_coilRadius]; linarith)

/-- The turn is full above the disc. -/
theorem coilTurn_eq_two_pi {t : ℝ} (h : 36 + 16 * sin (2 * t) < 32) (h' : 1 ≤ 7 * cos (2 * t)) :
    coilTurn t = 2 * π :=
  twistAngle_of_twistHeight_le (by rw [norm_coilRadius]; linarith)
    ((smoothTransition.le_one _).trans h')

/-- The angle is continuous over the disc. -/
theorem continuousAt_coilTurn {t : ℝ} (h : 36 + 16 * sin (2 * t) < 32) :
    ContinuousAt coilTurn t := by
  refine (contDiffAt_twistAngle (by rw [norm_coilRadius]; linarith)).continuousAt.comp
    (f := fun t => ((((36 + 16 * sin (2 * t)) / 32 : ℝ) : ℂ), 7 * cos (2 * t))) ?_
  fun_prop

/-- The azimuths at which the coil passes the disc, and the turns on the way. -/
theorem coilTurn_spec : (∀ t ∈ Icc (roundTime 0) (roundTime 1), 36 + 16 * sin (2 * t) < 32) ∧
    coilTurn (roundTime 0) = 0 ∧ coilTurn (roundTime 1) = 2 * π ∧
      ∀ t ∈ Icc (roundTime 1) (roundTime 4), coilTurn t = 0 ∨ coilTurn t = 2 * π := by
  have hle : ∀ k, roundTime k ≤ roundTime (k + 1) := fun k => by
    simp only [roundTime]
    push_cast
    linarith [pi_pos]
  have hr : ∀ t, 0 < 36 + 16 * sin (2 * t) := fun t => by linarith [neg_one_le_sin (2 * t)]
  have h0 : ∀ t ∈ Icc (roundTime 0) (roundTime 1), 36 + 16 * sin (2 * t) < 32 := fun t ht => by
    have h := roundCoil_mem_roundCell 0 ht
    have e := (roundCoil_coordinates t).1
    have h0 := h 0
    have h1 := h 1
    simp [octantPoint, lowCorners, highCorners, pointCoord] at h0 h1
    nlinarith [hr t]
  have h1 : ∀ t ∈ Icc (roundTime 1) (roundTime 2), 1 ≤ 7 * cos (2 * t) := fun t ht => by
    have e := (roundCoil_coordinates t).2
    have h2 := roundCoil_mem_roundCell 1 ht 2
    simp [octantPoint, lowCorners, highCorners, pointCoord] at h2
    linarith
  have h2 : ∀ t ∈ Icc (roundTime 2) (roundTime 3), 32 ≤ 36 + 16 * sin (2 * t) := fun t ht => by
    have e := (roundCoil_coordinates t).1
    have h1 := roundCoil_mem_roundCell 2 ht 1
    simp [octantPoint, lowCorners, highCorners, pointCoord] at h1
    nlinarith [hr t, sq_nonneg (roundCoil 0 t 0)]
  have h3 : ∀ k : ℤ, pointCoord (octantPoint highCorners k) 2 = 2 →
      ∀ t ∈ Icc (roundTime k) (roundTime (k + 1)), coilTurn t = 0 := fun k hk t ht => by
    have e := (roundCoil_coordinates t).2
    have h2 := (roundCoil_mem_roundCell k ht 2).2
    rw [hk] at h2
    push_cast at h2
    exact coilTurn_eq_zero (.inl (by linarith))
  refine ⟨h0, h3 (-1) rfl _ ⟨hle (-1), le_rfl⟩,
    coilTurn_eq_two_pi (h0 _ ⟨hle 0, le_rfl⟩) (h1 _ ⟨le_rfl, hle 1⟩), fun t ht => ?_⟩
  rcases le_total t (roundTime 2) with h | h
  · rcases lt_or_ge (36 + 16 * sin (2 * t)) 32 with h' | h'
    · exact .inr (coilTurn_eq_two_pi h' (h1 t ⟨ht.1, h⟩))
    · exact .inl (coilTurn_eq_zero (.inr h'))
  rcases le_total t (roundTime 3) with h' | h'
  · exact .inl (coilTurn_eq_zero (.inr (h2 t ⟨h, h'⟩)))
  · exact .inl (h3 3 rfl t ⟨h', ht.2⟩)

/-- A continuous function whose values on a connected set are multiples of a full turn is
constant. -/
theorem eq_of_forall_exists_int {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ}
    (hf : ContinuousOn f S) (h : ∀ t ∈ S, ∃ m : ℤ, f t = m * (2 * π)) {a b : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) : f a = f b := by
  have h' := hS.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ))
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range (hf.div_const (2 * π))
    (fun t ht => (h t ht).imp fun m hm => by simp only [hm]; field_simp) ha hb
  exact (div_left_inj' two_pi_pos.ne').1 h'

/-- Links off the first ring. -/
theorem disjoint_twistCircles_ringSite_zero {L : Link 𝓘(ℝ, E3) E3 1}
    (h : ∀ i t, L i t ∈ (ringSite 0 '' twistCircle)ᶜ) :
    Disjoint L.carrier (twistCircles fun _ : Fin 1 => ringSite 0) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩ hx
  exact h i t (mem_iUnion.1 hx).choose_spec

/-- The coil is off the first ring. -/
theorem disjoint_roundCoil :
    Disjoint roundCoil.carrier (twistCircles fun _ : Fin 1 => ringSite 0) := by
  refine disjoint_twistCircles_ringSite_zero fun i t => ?_
  rw [Subsingleton.elim i 0]
  have h : t ∈ Icc (roundTime ⌊(t - 5 * π / 8) / (π / 4)⌋)
      (roundTime (⌊(t - 5 * π / 8) / (π / 4)⌋ + 1)) := by
    have hπ : 0 < π / 4 := by positivity
    have h1 := Int.floor_le ((t - 5 * π / 8) / (π / 4))
    have h2 := (Int.lt_floor_add_one ((t - 5 * π / 8) / (π / 4))).le
    rw [le_div_iff₀ hπ] at h1
    rw [div_le_iff₀ hπ] at h2
    simp only [roundTime, mem_Icc]
    push_cast
    constructor <;> linarith
  exact roundCell_subset _ (roundCoil_mem_roundCell _ h)

/-- **The azimuth of the twisted coil.**  It grows by `2 g + 1` half turns in half a turn of the
parameter. -/
theorem exists_twistedAzimuth (g : ℤ) : ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧
    (∀ t, Θ (t + π) = Θ t + (2 * g + 1 : ℤ) * π) ∧
      ∀ t, twist (fun _ : Fin 1 => ringSite 0) (fun _ => g) (roundCoil 0 t) = coil 0 Θ t := by
  set W := twistedLink (isTwistSites_ringSite.single 0) disjoint_roundCoil fun _ => g
  have hW : ∀ t, W 0 t = cyl (36 + 16 * sin (2 * t), 3 + 7 * cos (2 * t))
      (roundAzimuth t + g * coilTurn t) := twist_roundCoil g
  have hr : ∀ t, 0 < 36 + 16 * sin (2 * t) := fun t => by linarith [neg_one_le_sin (2 * t)]
  have hsq : ∀ t, W 0 t 0 ^ 2 + W 0 t 1 ^ 2 = (36 + 16 * sin (2 * t)) ^ 2 := fun t => by
    rw [hW]
    show (_ * cos _) ^ 2 + (_ * sin _) ^ 2 = _
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have hs := contDiff_euclidean.1 (W.contDiff 0)
  obtain ⟨Θ, k, hΘ, -, hxy⟩ := Link.AngularForm.exists_polar_angle (hs 0) (hs 1)
    (fun t => congrArg (· 0) (W.periodic 0 t)) (fun t => congrArg (· 1) (W.periodic 0 t))
    fun t => (hsq t).symm ▸ pow_pos (hr t) 2
  have hm : ∀ t, ∃ m : ℤ, Θ t - (roundAzimuth t + g * coilTurn t) = m * (2 * π) := fun t => by
    have h := hxy t
    rw [hsq, sqrt_sq (hr t).le, hW] at h
    exact cos_sin_eq_iff.1 ⟨(mul_left_cancel₀ (hr t).ne' h.1).symm,
      (mul_left_cancel₀ (hr t).ne' h.2).symm⟩
  refine ⟨Θ, hΘ, fun t => ?_, fun t => ?_⟩
  · obtain ⟨h0, e0, e1, h1⟩ := coilTurn_spec
    have hα : Continuous roundAzimuth := contDiff_roundAzimuth.continuous
    have hπ := pi_pos
    -- through the disc
    have a1 := eq_of_forall_exists_int isPreconnected_Icc
      (f := fun t => Θ t - (roundAzimuth t + g * coilTurn t))
      (hΘ.continuous.continuousOn.sub (hα.continuousOn.add (continuousOn_const.mul fun t ht =>
        (continuousAt_coilTurn (h0 t ht)).continuousWithinAt))) (fun t _ => hm t)
      (left_mem_Icc.2 (by simp only [roundTime]; push_cast; linarith))
      (right_mem_Icc.2 (by simp only [roundTime]; push_cast; linarith))
    -- round the ring
    have a2 := eq_of_forall_exists_int isPreconnected_Icc (f := fun t => Θ t - roundAzimuth t)
      (hΘ.continuous.sub hα).continuousOn (fun t ht => by
        obtain ⟨m, hm⟩ := hm t
        rcases h1 t ht with h | h <;> rw [h] at hm
        · exact ⟨m, by linarith⟩
        · exact ⟨m + g, by push_cast; linarith⟩)
      (left_mem_Icc.2 (by simp only [roundTime]; push_cast; linarith))
      (right_mem_Icc.2 (by simp only [roundTime]; push_cast; linarith))
    -- all half turns are alike
    have a3 := eq_of_forall_exists_int isPreconnected_univ (f := fun t => Θ (t + π) - Θ t - π)
      (((hΘ.continuous.comp (continuous_add_const π)).sub hΘ.continuous).sub
        continuous_const).continuousOn (fun t _ => by
        obtain ⟨m, h⟩ := hm t
        obtain ⟨m', h'⟩ := hm (t + π)
        rw [coilTurn_add_pi, roundAzimuth_add_pi] at h'
        exact ⟨m' - m, by push_cast at h' ⊢; linarith⟩) (mem_univ t) (mem_univ (roundTime 0))
    have e4 : roundTime 0 + π = roundTime 4 := by simp only [roundTime]; push_cast; ring
    have e5 := roundAzimuth_add_pi (roundTime 0)
    simp only [e0, e1, e4] at a1 a2 a3 e5
    push_cast at e5 ⊢
    linarith
  · obtain ⟨m, h⟩ := hm t
    have e : Θ t = roundAzimuth t + g * coilTurn t + m * (2 * π) := by linarith
    rw [coil, e, cyl_add_int_mul_two_pi, twist_roundCoil]
    simp [coilRadius, coilHeight, mul_comm]

/-- **The twisted unknot is a torus knot.**  A knot near the unknot of the cut knot, with `g` full
turns in the cylinder over the disc of the first ring, is the torus knot of type `(2, 2 g + 1)`. -/
theorem isotopicB_torusKnot_twistedLink {V : Link 𝓘(ℝ, E3) E3 1}
    (hV : Disjoint V.carrier (twistCircles ringSite))
    (h : IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 1 1 [splitPolygons.getD 1 []]) V)
    (g : ℤ) (hg : Int.gcd 2 (2 * g + 1) = 1) :
    (twistedLink isTwistSites_ringSite hV ![g, 0, 0, 0]).toSphere.IsotopicB
      (torusKnot 2 (2 * g + 1) hg) := by
  obtain ⟨hE, hc, h1⟩ := isRoundedWithin_roundPolygon
    (h.mono (compl_subset_compl.2 (subset_iUnion (fun i => ringSite i '' twistCircle) 0)))
  obtain ⟨F, hF, rfl, hF1, hFU⟩ := h1.isotopicWithin isOpen_compl_ringSite_zero hE hc
    (isRoundedWithin_roundCoil hE)
  have hs := isTwistSites_ringSite.single 0
  have hd := fun u => disjoint_twistCircles_ringSite_zero (hFU u)
  obtain ⟨Θ, hΘ, hπ, hΘt⟩ := exists_twistedAzimuth g
  have h2 : twistedLink isTwistSites_ringSite hV ![g, 0, 0, 0] =
      twistedLink hs (hd 0) fun _ => g := Link.ext fun i t =>
    (isTwistSites_ringSite.twist_single (n := ![g, 0, 0, 0]) (i := 0) (by
      intro j hj
      fin_cases j <;> simp_all) (F 0 i t)).symm
  have h3 : twistedLink hs (hd 1) (fun _ => g) =
      coilKnot (left_mem_Icc.2 zero_le_one) (odd_two_mul_add_one g) hΘ hπ := Link.ext fun i t => by
    rw [twistedLink_apply, hF1, Subsingleton.elim i 0, hΘt, coilKnot_apply]
  rw [h2]
  have h4 := isotopicB_twistedLink hs hF hd fun _ => g
  rw [h3] at h4
  exact (Link.IsotopicB.toSphere h4).trans (isotopicB_torusKnot_of_coil _ hΘ hπ hg)

end FurtherProofs.HaydenSundberg

end
