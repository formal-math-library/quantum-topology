/-
A ball of the sphere off the disc of a left dot, covering all but the strip of its row.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Row
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.BallMoves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Turns
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Data
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# The cap complementary to a dot

In the coordinates of the column level the disc of a left dot is flat after a stereographic
projection from a point of its sphere on the right.  A flat ellipsoid about it lies over the strip
of the row, and the complementary ball misses the disc.

## Main results

* `HandleCalculus.Calculus.exists_cap`
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology
open Canon (SphereThree toSphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Space drawn flat about a horizontal plane: the third coordinate is `b + η` times the old. -/
def flatten (b η : ℝ) (u : E3) : E3 := !₂[u 0, u 1, b + η * u 2]

/-- The flattening is a diffeomorphism. -/
def flattenDiffeo (b η : ℝ) (hη : η ≠ 0) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 where
  toFun := flatten b η
  invFun u := !₂[u 0, u 1, (u 2 - b) / η]
  left_inv u := by
    ext i; fin_cases i <;> simp [flatten, mul_div_cancel_left₀ _ hη]
  right_inv u := by
    ext i; fin_cases i <;> simp [flatten, mul_div_cancel₀ _ hη]
  contMDiff_toFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [flatten] <;> fun_prop).contMDiff
  contMDiff_invFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop).contMDiff

/-- The linear part of the flattening. -/
def flattenLinear (η : ℝ) (hη : η ≠ 0) : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flatten 0 η
      map_add' := fun u v => by ext i; fin_cases i <;> simp [flatten, mul_add]
      map_smul' := fun a u => by ext i; fin_cases i <;> simp [flatten, mul_left_comm]
      invFun := fun u => !₂[u 0, u 1, u 2 / η]
      left_inv := fun u => by ext i; fin_cases i <;> simp [flatten, mul_div_cancel_left₀ _ hη]
      right_inv := fun u => by ext i; fin_cases i <;> simp [flatten, mul_div_cancel₀ _ hη] }

/-- A flattening by a positive factor keeps the orientation. -/
theorem preservesOrientationAt_flatten (p : Orientation ℝ E3 (Fin (finrank ℝ E3))) (b : ℝ) {η : ℝ}
    (hη : 0 < η) (u : E3) :
    Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p)
      (Canon.ManifoldOrientation.ofVectorSpace p) (flatten b η) u := by
  have hs : √η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
  set D := flattenLinear η hη.ne'
  set S := flattenLinear (√η) hs
  have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (flatten b η) u (D : E3 →L[ℝ] E3) := by
    have h : flatten b η = fun v => D v + !₂[0, 0, b] := funext fun v => by
      show flatten b η v = flatten 0 η v + _
      ext i; fin_cases i <;> simp [flatten, add_comm]
    rw [h]
    exact ((D : E3 →L[ℝ] E3).hasFDerivAt.add_const _).hasMFDerivAt
  have hcomp : (D : E3 →L[ℝ] E3).toLinearMap =
      (S.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ (S.toLinearEquiv : E3 →ₗ[ℝ] E3) :=
    LinearMap.ext fun v => by
      show flatten 0 η v = flatten 0 (√η) (flatten 0 (√η) v)
      ext i; fin_cases i <;> simp [flatten, ← mul_assoc, Real.mul_self_sqrt hη.le]
  unfold Canon.PreservesOrientationAt Canon.differential
  rw [hd.mfderiv]
  refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
  show 0 < LinearMap.det (D : E3 →L[ℝ] E3).toLinearMap
  rw [hcomp, LinearMap.det_comp]
  exact mul_self_pos.2 S.toLinearEquiv.isUnit_det'.ne_zero

/-- An open set holding a flattened closed ball holds a slightly thickened one. -/
theorem exists_flatten_mem {b a : ℝ} {O : Set E3} (hO : IsOpen O)
    (h : ∀ v ∈ closedBall (0 : E3) a, flatten b 0 v ∈ O) :
    ∃ η : ℝ, 0 < η ∧ ∀ v ∈ closedBall (0 : E3) a, flatten b η v ∈ O := by
  have hfc : Continuous fun z : ℝ × E3 => flatten b z.1 z.2 :=
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [flatten] <;> fun_prop :
      ContDiff ℝ ∞ fun z : ℝ × E3 => flatten b z.1 z.2).continuous
  obtain ⟨U₁, U₂, hU₁, -, hU₁0, hU₂v, hUO⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_closedBall (0 : E3) a) (hO.preimage hfc)
    (fun z ⟨hz1, hz2⟩ => by
      rw [mem_preimage, show z.1 = 0 from hz1]
      exact h z.2 hz2)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU₁ 0 (hU₁0 rfl)
  refine ⟨δ / 2, by linarith, fun v hv => ?_⟩
  have hm : δ / 2 ∈ U₁ := hδU (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith)
  exact @hUO (δ / 2, v) ⟨hm, hU₂v hv⟩

/-- Multiplication of the second coordinate by a unit number. -/
def secondTurn (u : ℂ) (hu : ‖u‖ = 1) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun p := Kirby.Straightening.join (firstCoord p) (u * secondCoord p)
  map_add' p q := by
    ext i; fin_cases i <;> simp [Kirby.Straightening.join, firstCoord, secondCoord] <;> ring
  map_smul' a p := by
    ext i; fin_cases i <;> simp [Kirby.Straightening.join, firstCoord, secondCoord] <;> ring
  invFun p := Kirby.Straightening.join (firstCoord p) (starRingEnd ℂ u * secondCoord p)
  left_inv p := by
    show Kirby.Straightening.join _ _ = p
    rw [Kirby.Straightening.firstCoord_join, Kirby.Straightening.secondCoord_join, ← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    simp [Kirby.Straightening.join_coords]
  right_inv p := by
    show Kirby.Straightening.join _ _ = p
    rw [Kirby.Straightening.firstCoord_join, Kirby.Straightening.secondCoord_join, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp [Kirby.Straightening.join_coords]
  norm_map' p := by
    show ‖Kirby.Straightening.join _ _‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Kirby.Straightening.norm_sq_join,
      Kirby.DottedCircle.norm_sq_eq, norm_mul, hu, one_mul, ← Complex.normSq_eq_norm_sq
        (firstCoord p), Complex.normSq_apply]
    simp [firstCoord, sq]

variable {k : ℕ}

/-- The second coordinate of a turned point of the projection. -/
theorem secondCoord_turn_toSphereThree {u : ℂ} (hu : ‖u‖ = 1) (p : E3) :
    (‖p‖ ^ 2 + 1) * (secondCoord (secondTurn u hu (toSphereThree p).1)).re =
        2 * u.re * p 2 - u.im * (‖p‖ ^ 2 - 1) ∧
      (‖p‖ ^ 2 + 1) * (secondCoord (secondTurn u hu (toSphereThree p).1)).im =
        u.re * (‖p‖ ^ 2 - 1) + 2 * u.im * p 2 := by
  have hs : Canon.sqLength p = ‖p‖ ^ 2 := by
    simp [Canon.sqLength, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hne : ‖p‖ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : (secondCoord (toSphereThree p).1).re = 2 * p 2 / (‖p‖ ^ 2 + 1) ∧
      (secondCoord (toSphereThree p).1).im = (‖p‖ ^ 2 - 1) / (‖p‖ ^ 2 + 1) := by
    constructor <;> simp [secondCoord, toSphereThree, SphereThree.mk', hs]
  rw [show secondCoord (secondTurn u hu (toSphereThree p).1) =
    u * secondCoord (toSphereThree p).1 from Kirby.Straightening.secondCoord_join _ _]
  simp only [Complex.mul_re, Complex.mul_im, h2.1, h2.2]
  constructor <;> field_simp

/-- A stereographic projection in which the disc of a left dot is flat: the turn, the height and
the two radii, the smaller holding the disc, the larger lying over the open strip of the row. -/
theorem exists_flatDisc (l : Fin k) :
    ∃ (u : ℂ) (hu : ‖u‖ = 1) (b a a₁ : ℝ), 0 < a₁ ∧ a₁ < a ∧
      (∀ p : E3, p 2 = b → ‖p‖ ^ 2 ≤ a ^ 2 + b ^ 2 →
        ((1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)).re < -(5 / 64) ∧
        ((1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)).im = rowHeight k l) ∧
      (∀ p : E3,
        ((1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)).im = rowHeight k l →
        ((1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)).re ≤ -(1 / 8) →
        p 2 = b ∧ p 0 ^ 2 + p 1 ^ 2 ≤ a₁ ^ 2) ∧
      0 < (secondCoord (secondTurn u hu SphereThree.northPole.1)).re := by
  obtain ⟨hh, hh2⟩ := rowHeight_bounds l
  set h := 2 * rowHeight k l with hh_def
  set c := √(1 - h ^ 2) with hc_def
  have hsq : h ^ 2 ≤ 1 / 16 := by rw [hh_def, mul_pow]; linarith
  have hc2 : c ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by linarith)
  have hc : 15 / 16 ≤ c ∧ c ≤ 1 := by
    have h0 : 0 ≤ c := Real.sqrt_nonneg _
    constructor <;> nlinarith [sq_nonneg h]
  have hu : ‖(⟨h, -c⟩ : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show h * h + -c * -c = 1
    nlinarith
  set b := -h / c
  have hcb : c * b = -h := mul_div_cancel₀ _ (by linarith : c ≠ 0)
  have hb2 : b ^ 2 ≤ 1 / 12 := by
    rw [div_pow, neg_sq, div_le_iff₀ (by nlinarith)]
    nlinarith
  -- the radii of the discs
  set K := c - 2 * h * b
  have hK : c ≤ K ∧ K ≤ c + 1 / 6 := by
    have h0 : 2 * h * b = -(2 * h ^ 2 / c) := by simp only [b]; ring
    have h1 : 0 ≤ 2 * h ^ 2 / c := div_nonneg (by positivity) (by linarith)
    have h2 : 2 * h ^ 2 / c ≤ 1 / 6 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    simp only [K, h0]
    constructor <;> linarith
  set f₁ := (K - 1 / 4) / (c + 1 / 4) with hf₁
  set f₂ := (K - 5 / 32) / (c + 5 / 32) with hf₂
  have hf : f₁ < f₂ ∧ 1 / 2 < f₂ := by
    refine ⟨?_, ?_⟩
    · rw [hf₁, hf₂, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [hf₂, lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨t, ht1, ht2⟩ := exists_between (show max (f₁ - b ^ 2) 0 < f₂ - b ^ 2 from
    max_lt (by linarith) (by linarith))
  obtain ⟨t', ht1', ht2'⟩ := exists_between ht2
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht1
  refine ⟨⟨h, -c⟩, hu, b, √t', √t, Real.sqrt_pos.2 ht0, Real.sqrt_lt_sqrt ht0.le ht1',
    fun p hp2 hpn => ?_, fun p him hre => ?_, ?_⟩
  · rw [Real.sq_sqrt (ht0.trans ht1').le] at hpn
    obtain ⟨hre, him⟩ := secondCoord_turn_toSphereThree hu p
    have hlt : ‖p‖ ^ 2 * (c + 5 / 32) < K - 5 / 32 :=
      (lt_div_iff₀ (by linarith)).1 (show ‖p‖ ^ 2 < f₂ by linarith)
    rw [hp2] at hre him
    simp only [K] at hlt
    have hpos : 0 < ‖p‖ ^ 2 + 1 := by positivity
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · by_contra hneg
      have := mul_le_mul_of_nonneg_left (not_lt.1 hneg) hpos.le
      nlinarith
    · refine mul_left_cancel₀ (mul_pos two_pos hpos).ne' ?_
      rw [show 2 * (‖p‖ ^ 2 + 1) * (1 / 2 * (secondCoord (secondTurn ⟨h, -c⟩ hu
        (toSphereThree p).1)).im) = (‖p‖ ^ 2 + 1) * (secondCoord (secondTurn ⟨h, -c⟩ hu
        (toSphereThree p).1)).im by ring, him]
      linear_combination (-2 : ℝ) * hcb + (‖p‖ ^ 2 + 1) * hh_def
  · obtain ⟨hre', him'⟩ := secondCoord_turn_toSphereThree hu p
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at him hre
    have hh1 : (secondCoord (secondTurn ⟨h, -c⟩ hu (toSphereThree p).1)).im = h := by linarith
    rw [hh1] at him'
    have hp2 : p 2 = b := mul_left_cancel₀ (show c ≠ 0 by linarith) (by linarith)
    refine ⟨hp2, ?_⟩
    have hs : ‖p‖ ^ 2 ≤ f₁ := by
      rw [hf₁, le_div_iff₀ (by linarith)]
      simp only [K]
      rw [hp2] at hre'
      have := mul_le_mul_of_nonneg_left hre (show 0 ≤ ‖p‖ ^ 2 + 1 by positivity)
      nlinarith
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hp2] at hs
    rw [Real.sq_sqrt ht0.le]
    linarith [le_max_left (f₁ - b ^ 2) 0]
  · rw [show secondCoord (secondTurn ⟨h, -c⟩ hu SphereThree.northPole.1) =
      (⟨h, -c⟩ : ℂ) * secondCoord SphereThree.northPole.1 from
        Kirby.Straightening.secondCoord_join _ _]
    simp [secondCoord, SphereThree.northPole, SphereThree.mk']
    linarith

/-- The flat disc thickens to a flat ellipsoid over the strip of the row. -/
theorem exists_ellipsoid (l : Fin k) :
    ∃ (u : ℂ) (hu : ‖u‖ = 1) (b a a₁ η : ℝ), 0 < a₁ ∧ a₁ < a ∧ 0 < η ∧
      (∀ v ∈ closedBall (0 : E3) a, (1 / 2 : ℝ) •
        secondCoord (secondTurn u hu (toSphereThree (flatten b η v)).1) ∈ rowBand l) ∧
      (∀ p : E3,
        ((1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)).im = rowHeight k l →
        ((1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)).re ≤ -(1 / 8) →
        p 2 = b ∧ p 0 ^ 2 + p 1 ^ 2 ≤ a₁ ^ 2) ∧
      0 < (secondCoord (secondTurn u hu SphereThree.northPole.1)).re := by
  obtain ⟨u, hu, b, a, a₁, ha₁, ha₁a, hflat, hdisc, hpole⟩ := exists_flatDisc l
  -- the flat ellipsoid over the strip
  set W : E3 → ℂ := fun p => (1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)
  have hWc : Continuous W := by
    have hsec : Continuous fun p => secondCoord (secondTurn u hu (toSphereThree p).1) :=
      Kirby.Straightening.continuous_secondCoord'.comp ((secondTurn u hu).continuous.comp
        (continuous_subtype_val.comp Canon.contMDiff_toSphereThree.continuous))
    show Continuous fun p => (1 / 2 : ℝ) • secondCoord (secondTurn u hu (toSphereThree p).1)
    exact hsec.const_smul (1 / 2 : ℝ)
  set O : Set E3 := {p | (W p).re < -(5 / 64) ∧ |(W p).im - rowHeight k l| < rowGap k / 4}
  have hO : IsOpen O := (isOpen_lt (Complex.continuous_re.comp hWc) continuous_const).inter
    (isOpen_lt ((Complex.continuous_im.comp hWc).sub continuous_const).abs continuous_const)
  obtain ⟨η, hη0, hellip⟩ := exists_flatten_mem (b := b) (a := a) hO fun v hv => by
    obtain ⟨h1, h2⟩ := hflat (flatten b 0 v) (by simp [flatten]) (by
      have hv2 := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hv) 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hv2 ⊢
      simp [flatten]
      linarith [sq_nonneg (v 2)])
    exact ⟨h1, by rw [h2, sub_self, abs_zero]; linarith [(rowGap_mem k).1]⟩
  exact ⟨u, hu, b, a, a₁, η, ha₁, ha₁a, hη0,
    fun v hv => ⟨(hellip v hv).1.le, (hellip v hv).2.le⟩, hdisc, hpole⟩

/-- **The cap.** A ball of the sphere which misses the disc of a left dot and, read in the
coordinates of the column level, leaves out only points over the strip of the row. -/
theorem exists_cap (l : Fin k) (A : E4 ≃ₗᵢ[ℝ] E4) :
    ∃ (e : E3 → SphereThree) (R : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧
      (∀ u, ¬(((1 / 2 : ℝ) • secondCoord (A.symm (e u).1)).im = rowHeight k l ∧
        ((1 / 2 : ℝ) • secondCoord (A.symm (e u).1)).re ≤ -(1 / 8))) ∧
      ∀ q : SphereThree, q ∉ e '' closedBall 0 R →
        (1 / 2 : ℝ) • secondCoord (A.symm q.1) ∈ rowBand l := by
  obtain ⟨u, hu, b, a, a₁, η, ha₁, ha₁a, hη0, hellip, hdisc, hpole⟩ := exists_ellipsoid l
  have ha : 0 < a := ha₁.trans ha₁a
  set T := (secondTurn u hu).trans A
  set J : E3 → SphereThree := fun p => Canon.sphereIsometryMap T (toSphereThree p)
  have hTd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Canon.sphereIsometryMap T) :=
    Diffeomorph.isLocalDiffeomorph (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
      ⟨(Canon.sphereIsometryMap T).toEquiv, Canon.contMDiff_sphereIsometryMap T,
        Canon.contMDiff_sphereIsometryMap T.symm⟩
  have hJ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ J := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (Canon.isLocalDiffeomorphAt_toSphereThree p) (hTd _)
  have hJi : Injective J :=
    (Canon.sphereIsometryMap T).injective.comp Canon.toSphereThree_injective
  have hJA : ∀ z : SphereThree,
      A.symm (Canon.sphereIsometryMap T z).1 = secondTurn u hu z.1 := fun z =>
    A.symm_apply_apply _
  -- the ball is carried to the ellipsoid
  set L := flattenDiffeo b η hη0.ne'
  have hUo : IsOpen (range J) := hJ.isLocalHomeomorph.isOpenMap.isOpen_range
  have hJL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (J ∘ L) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (L.isLocalDiffeomorph v) (hJ _)
  let p : Orientation ℝ E3 (Fin (finrank ℝ E3)) := (Module.finBasis ℝ _).orientation
  obtain ⟨o, -, ho, ho'⟩ := exists_orientation_of_iff (p := p) (Canon.ManifoldOrientation.sphere 3)
    (hJ 0) (hJL 0) (by
      have hL := preservesOrientationAt_flatten p b hη0 0
      have hLd := (L.isLocalDiffeomorph 0).mdifferentiableAt (n := ∞) (by simp)
      have hJd := (hJ (L 0)).mdifferentiableAt (n := ∞) (by simp)
      rw [preservesOrientationAt_iff_apply hJ 0 (L 0)]
      exact ⟨fun h => h.comp hL hJd hLd, fun h => hL.of_comp_right h hJd hLd⟩)
  obtain ⟨g, hg, hge⟩ := exists_isIsotopicToIdIn_ball hUo
    (isPreconnected_range hJ.contMDiff.continuous) hJ hJi subset_rfl hJL (hJi.comp L.injective)
    (range_comp_subset_range _ _) ho ho' a
  obtain ⟨G, rfl⟩ := hg.exists_diffeomorph
  -- the complementary ball
  set e₀ : E3 → SphereThree := fun v => Canon.sphereIsometryMap T (Canon.Tie.farPoint v)
  have he₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e₀ := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (Canon.Tie.isLocalDiffeomorph_farPoint v) (hTd _)
  have he₀J : ∀ v, v ≠ 0 → e₀ v = J (Canon.Tie.inversion v) := fun v hv => by
    simp [e₀, J, Canon.Tie.toSphereThree_inversion hv]
  have hsurj : ∀ q, q = e₀ 0 ∨ q ∈ range J := fun q => by
    obtain ⟨z, rfl⟩ := (Canon.sphereIsometryMap T).surjective q
    by_cases hzN : z = SphereThree.northPole
    · exact Or.inl (by simp [e₀, Canon.Tie.farPoint_zero, hzN])
    · exact Or.inr ⟨_, congrArg (Canon.sphereIsometryMap T)
        (Canon.toSphereThree_ofSphereThree hzN)⟩
  have hnorth : e₀ 0 ∉ range J := by
    rintro ⟨v, hv⟩
    have h1 : toSphereThree v = Canon.Tie.farPoint 0 := (Canon.sphereIsometryMap T).injective hv
    rw [Canon.Tie.farPoint_zero] at h1
    exact Canon.toSphereThree_ne_northPole v h1
  have he₀i : Injective e₀ := fun v w hvw => by
    rcases eq_or_ne v 0 with rfl | hv <;> rcases eq_or_ne w 0 with rfl | hw
    · rfl
    · exact absurd ⟨_, ((he₀J w hw).symm.trans hvw.symm)⟩ hnorth
    · exact absurd ⟨_, ((he₀J v hv).symm.trans hvw)⟩ hnorth
    · rw [he₀J v hv, he₀J w hw] at hvw
      rw [← Canon.Tie.inversion_inversion v, hJi hvw, Canon.Tie.inversion_inversion]
  obtain ⟨e', R₀, he', he'i, her, hecov, -⟩ := exists_shrunk_ball he₀ he₀i
    (R := (a⁻¹ + a₁⁻¹) / 2) (r := a⁻¹) (by positivity)
    (by linarith [inv_strictAnti₀ ha₁ ha₁a])
  refine ⟨G ∘ e', R₀, fun v => IsLocalDiffeomorphAt.comp _ _ (he' v) (G.isLocalDiffeomorph _),
    G.injective.comp he'i, fun v hv => ?_, fun q hq => ?_⟩
  · obtain ⟨t, ht, hte⟩ := her (mem_range_self v)
    simp only [comp_apply, ← hte] at hv
    have hpole' : G (e₀ 0) = e₀ 0 := hg.apply_of_notMem hnorth
    rcases hsurj (G (e₀ t)) with hq | ⟨p₀, hp₀⟩
    · rw [hq, show e₀ 0 = Canon.sphereIsometryMap T SphereThree.northPole by
        simp [e₀, Canon.Tie.farPoint_zero], hJA] at hv
      simp only [Complex.smul_re, smul_eq_mul] at hv
      linarith [hv.2]
    -- a point of the disc is a point of the smaller flat ellipsoid
    rw [← hp₀, hJA] at hv
    obtain ⟨hp2, hp01⟩ := hdisc p₀ hv.1 hv.2
    set u₁ : E3 := !₂[p₀ 0, p₀ 1, 0]
    have hu₁ : ‖u₁‖ ≤ a₁ := by
      refine le_of_sq_le_sq ?_ ha₁.le
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [u₁]
      linarith
    have hLu : flatten b η u₁ = p₀ := by
      ext i; fin_cases i <;> simp [flatten, u₁, hp2]
    have hGt : e₀ t = J u₁ := by
      refine G.injective ?_
      show G (e₀ t) = G (J u₁)
      rw [hge u₁ (mem_closedBall_zero_iff.2 (hu₁.trans ha₁a.le)), ← hp₀]
      exact congrArg J hLu.symm
    rcases eq_or_ne t 0 with rfl | ht0
    · exact hnorth ⟨_, hGt.symm⟩
    · rw [he₀J t ht0] at hGt
      have hn := congrArg norm (hJi hGt)
      rw [Canon.Tie.norm_inversion] at hn
      have ht' : ((a⁻¹ + a₁⁻¹) / 2)⁻¹ ≤ ‖t‖⁻¹ :=
        inv_anti₀ (norm_pos_iff.2 ht0) (mem_closedBall_zero_iff.1 ht)
      have hlt : a₁ < ((a⁻¹ + a₁⁻¹) / 2)⁻¹ := by
        rw [lt_inv_comm₀ ha₁ (by positivity)]
        linarith [inv_strictAnti₀ ha₁ ha₁a]
      linarith
  · obtain ⟨x, rfl⟩ := G.surjective q
    have hx : x ∉ e₀ '' closedBall 0 a⁻¹ := fun hm => by
      obtain ⟨w, hw, rfl⟩ := hecov hm
      exact hq ⟨w, hw, rfl⟩
    rcases hsurj x with rfl | ⟨v, rfl⟩
    · exact absurd ⟨0, mem_closedBall_self (by positivity), rfl⟩ hx
    have hva : ‖v‖ ≤ a := by
      by_contra hlt
      rw [not_le] at hlt
      have hv0 : v ≠ 0 := norm_pos_iff.1 (ha.trans hlt)
      refine hx ⟨Canon.Tie.inversion v, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Canon.Tie.norm_inversion]
        exact inv_anti₀ ha hlt.le
      · rw [he₀J _ (Canon.Tie.inversion_ne_zero hv0), Canon.Tie.inversion_inversion]
    have hv := mem_closedBall_zero_iff.2 hva
    show (1 / 2 : ℝ) • secondCoord (A.symm (G (J v)).1) ∈ rowBand l
    rw [hge v hv]
    show (1 / 2 : ℝ) • secondCoord (A.symm (J (flatten b η v)).1) ∈ rowBand l
    rw [hJA]
    exact hellip v hv

end HandleCalculus.Calculus

end
