/-
A vector of the sphere with a point of colour two and two of colour one which is not zero.
-/
import Canon.Lemmas.CGP.UnitBall.ModelHalves
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.WRT.OddLevelRoots
import Canon.Lemmas.FurtherTheory.PointStateSpace.LoopIsotopy
import Canon.Lemmas.FurtherTheory.PointStateSpace.SphereBandValue
import Canon.Lemmas.FurtherTheory.PointStateSpace.TwistFilling

/-!
# The vector of two strands from a point of colour two

Two balls with two strands from the point of colour two to the points of colour one glue to the
3-sphere with two split circles, and with a full twist below the point of colour two on one side to
the 3-sphere with a Hopf link.  A filling with a turnback does not see the twist, and the two
values differ, so the ball with the strands has a vector which is not zero.

## Main results

* `FurtherTheory.BallTangle.mk_filling_ne_zero`: the vector is not zero where the two values differ.
* `FurtherTheory.BallTangle.hopf_ne_unlink`: they differ at odd `p ≥ 5` and primitive roots.
-/

open scoped Manifold ContDiff
open BordismB Set WRT CGP.UnitBall AlgebraicTopology

noncomputable section

namespace FurtherTheory.BallTangle

open StrandBand BallPoints

variable {f : ℝ → ℝ} {θ : ℝ → ℝ} {φ : ℝ → ℝ}

/-- On the outer halves of the loops the twisted strands do not turn. -/
theorem twisting_trivial_outer {u : ℝ} (hu : u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos (twisting u) = 1 ∧ Real.sin (twisting u) = 0 := by
  have hp := Real.pi_pos
  suffices h : turning u = 0 by simp [twisting, h]
  rcases le_or_gt 0 u with h0 | h0
  · rw [turning_eq_add (n := 0) (by simp; linarith) (by simp; linarith [hu.2])]
    simp only [Int.cast_zero, zero_mul, sub_zero, zero_add, turningStep]
    split_ifs with h
    · rfl
    · have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hu.2])
      have hc : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc hu
      have hlt : Real.cos u < 1 :=
        cos_lt_one_of_mem ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩
      have h1 : 1 ≤ Real.sin u / (1 - Real.cos u) := by
        rw [le_div_iff₀ (by linarith), one_mul]
        nlinarith [Real.sin_sq_add_cos_sq u, mul_nonneg hs hc]
      exact RibbonTwist.turn_of_le (by linarith)
  · rw [turning_eq_add (n := -1) (by push_cast; linarith [hu.1]) (by push_cast; linarith),
      turningStep, if_neg (by push_cast; linarith [hu.1])]
    push_cast
    rw [show u - -1 * (2 * Real.pi) = u + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.cos_add_two_pi, RibbonTwist.turn_of_ge]
    · ring
    · have hs : Real.sin u ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le (by linarith [hu.1])
      linarith [div_nonpos_of_nonpos_of_nonneg hs (by linarith [Real.cos_le_one u] :
        (0 : ℝ) ≤ 1 - Real.cos u)]

/-- The radial change of the collar carries the untwisted strands to themselves. -/
theorem image_radialTwist (hf : IsAbsProfile f) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hd : ∀ t, 0 < deriv ψ t) (hR : ∀ t, 1 / 16 ≤ t → ψ t = t) (h0 : ψ 0 = 0) :
    radialTwist ψ '' (ballPoint f (fun _ => 0) '' halves) =
      ballPoint f (fun _ => 0) '' halves := by
  have hm : StrictMono ψ := strictMono_of_deriv_pos hd
  have h16 : ψ (1 / 16) = 1 / 16 := hR _ le_rfl
  have hbelow : ∀ h ∈ Icc (0 : ℝ) (1 / 16), ψ h ∈ Icc (0 : ℝ) (1 / 16) := fun h hh =>
    ⟨h0 ▸ hm.monotone hh.1, h16 ▸ hm.monotone hh.2⟩
  have hsqrt : ∀ {h : ℝ} (e : Fin 2) (T : ℝ), h ≤ 1 →
      Real.sqrt (sqNorm ((1 - h) * (SpherePoints.curve e (-T)) 0,
        (1 - h) * (SpherePoints.curve e (-T)) 1, (1 - h) * (SpherePoints.curve e (-T)) 2)) =
      1 - h := fun {h} e T hh => by
    rw [Real.sqrt_eq_iff_eq_sq (by rw [sqNorm]; positivity) (by linarith), sqNorm]
    have hc : SpherePoints.curve e (-T) 0 ^ 2 + SpherePoints.curve e (-T) 1 ^ 2 +
        SpherePoints.curve e (-T) 2 ^ 2 = 1 := sum_sq_coe (SpherePoints.arc e (-T))
    linear_combination (1 - h) ^ 2 * hc
  have hval : ∀ {h : ℝ} (e : Fin 2) (T : ℝ), h ∈ Icc (0 : ℝ) (1 / 16) →
      radialTwist ψ ((1 - h) * (SpherePoints.curve e (-T)) 0,
        (1 - h) * (SpherePoints.curve e (-T)) 1, (1 - h) * (SpherePoints.curve e (-T)) 2) =
      ((1 - ψ h) * (SpherePoints.curve e (-T)) 0, (1 - ψ h) * (SpherePoints.curve e (-T)) 1,
        (1 - ψ h) * (SpherePoints.curve e (-T)) 2) := fun {h} e T hh => by
    have hs := hsqrt (h := h) e T (by linarith [hh.2])
    rw [sqNorm] at hs
    unfold radialTwist
    simp only [hs]
    rw [if_neg (by linarith [hh.2]), sub_sub_cancel]
    have hne : (1 : ℝ) - h ≠ 0 := by linarith [hh.2]
    simp only [Prod.smul_mk, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hne]
  have hcases : ∀ {q : ℝ × ℝ}, q ∈ halves →
      Real.sqrt (sqNorm (ballPoint f (fun _ : ℝ => (0 : ℝ)) q)) ≤ 15 / 16 ∨
      ∃ h ∈ Icc (0 : ℝ) (1 / 16), ∃ e : Fin 2, ballPoint f (fun _ : ℝ => (0 : ℝ)) q =
        ((1 - h) * (SpherePoints.curve e (-q.2)) 0, (1 - h) * (SpherePoints.curve e (-q.2)) 1,
          (1 - h) * (SpherePoints.curve e (-q.2)) 2) := by
    rintro ⟨u, T⟩ hq
    rw [or_iff_not_imp_left, not_le]
    intro hlt
    obtain ⟨hhalf, hρ⟩ := near_sphere (r := Real.sqrt (sqNorm (ballPoint f
      (fun _ : ℝ => (0 : ℝ)) (u, T)))) hf hq hlt.le
      (Real.sq_sqrt (by rw [sqNorm]; positivity)).symm
    have hle := Real.sqrt_le_one.2 (sqNorm_ballPoint (θ := fun _ : ℝ => (0 : ℝ)) hf hq).2
    obtain ⟨e, hsgn⟩ : ∃ e : Fin 2, -(SpherePoints.poleSign e) * Real.sin u = |Real.sin u| := by
      rcases le_or_gt 0 (Real.sin u) with hs | hs
      · exact ⟨1, by rw [abs_of_nonneg hs]; simp [SpherePoints.poleSign]⟩
      · exact ⟨0, by rw [abs_of_neg hs]; simp [SpherePoints.poleSign]⟩
    refine ⟨1 - Real.sqrt (sqNorm (ballPoint f (fun _ : ℝ => (0 : ℝ)) (u, T))),
      ⟨by linarith, by linarith⟩, e, ?_⟩
    have hr := ballPoint_radial (θ := fun _ : ℝ => (0 : ℝ)) (u := u) (T := T) hf e
      (hsgn.symm ▸ hhalf) (by simp) (by simp)
    rw [hsgn, hρ] at hr
    rw [sub_sub_cancel]
    exact hr
  have hmem : ∀ {h : ℝ}, h ∈ Icc (0 : ℝ) (1 / 16) → ∀ (e : Fin 2) (T : ℝ),
      T ∈ {T : ℝ | 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4} →
      ((1 - h) * (SpherePoints.curve e (-T)) 0, (1 - h) * (SpherePoints.curve e (-T)) 1,
        (1 - h) * (SpherePoints.curve e (-T)) 2) ∈ ballPoint f (fun _ => 0) '' halves := by
    intro h hh e T hT
    obtain ⟨u, hu, he⟩ := exists_ballPoint_eq (θ := fun _ : ℝ => (0 : ℝ)) hf hh.1 hh.2
      (fun u _ _ => by simp) e T
    exact ⟨(u, T), ⟨hu, hT⟩, he⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rcases hcases hq with hle | ⟨h, hh, e, he⟩
    · exact ⟨q, hq, (radialTwist_of_le hR hle).symm⟩
    · rw [he, hval e q.2 hh]
      exact hmem (hbelow h hh) e q.2 hq.2
  · rintro _ ⟨q, hq, rfl⟩
    rcases hcases hq with hle | ⟨h, hh, e, he⟩
    · exact ⟨_, ⟨q, hq, rfl⟩, radialTwist_of_le hR hle⟩
    · obtain ⟨h', hh', hψe⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 16)
        hψ.continuous.continuousOn (show h ∈ Icc (ψ 0) (ψ (1 / 16)) by rwa [h0, h16])
      exact ⟨_, hmem hh' e q.2 hq.2, by rw [hval e q.2 hh', hψe, he]⟩

/-- The reflection in the equator carries a point of the untwisted strands to the point on the
outer half of the loop. -/
theorem poleReflection_point {u T : ℝ} (h1 : Real.cos (θ (Real.pi - u)) = 1)
    (h2 : Real.sin (θ (Real.pi - u)) = 0) :
    poleReflection (point f (fun _ => 0) (u, T)) = point f θ (Real.pi - u, T) := by
  ext i
  fin_cases i
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  iterate 3
    rw [poleReflection_apply_of_ne _ (by decide)]
    simp [point, vec, len, normSq, across, height, h1, h2, Real.sin_pi_sub, Real.cos_pi_sub]
  rw [poleReflection_apply_three]
  simp [point, vec, len, normSq, across, height, Real.sin_pi_sub, Real.cos_pi_sub]

/-- Every parameter is congruent to one in a given period. -/
theorem point_eq_toIcoMod (hf : IsTurn θ) (a u T : ℝ) :
    point f θ (u, T) = point f θ (toIcoMod Real.two_pi_pos a u, T) := by
  have hper : Function.Periodic (fun x => point f θ (x, T)) (2 * Real.pi) := fun x =>
    point_add_two_pi hf.cos_periodic hf.sin_periodic x T
  have h : toIcoMod Real.two_pi_pos a u + toIcoDiv Real.two_pi_pos a u * (2 * Real.pi) = u := by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a u
    rwa [zsmul_eq_mul] at this
  conv_lhs => rw [← h]
  exact (hper.int_mul _) _

/-- The two halves make the two bands. -/
theorem image_union_eq (B : CGP.UnitBall.Model) (hf : IsAbsProfile f) (hθ : IsTurn θ)
    (houter : ∀ u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      Real.cos (θ u) = 1 ∧ Real.sin (θ u) = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, 0 < deriv ψ t)
    (hR : ∀ t, 1 / 16 ≤ t → ψ t = t) (h0 : ψ 0 = 0) :
    ((fun p => ballFlip (ballLift (radialTwist ψ p))) ∘ B.ι) '' strands B f (fun _ => 0) ∪
        (ballLift ∘ B.ι) '' strands B f θ =
      s3Diffeo '' Skein.bandSet (band f θ hf) := by
  have hι : ∀ η, B.ι '' strands B f η = ballPoint f η '' halves := fun η => by
    rw [strands, image_image]
    exact image_congr fun q hq => ι_σ_ballPoint B hf hq
  have hj : ((fun p => ballFlip (ballLift (radialTwist ψ p))) ∘ B.ι) ''
      strands B f (fun _ => 0) =
      (fun q => ballFlip (ballLift (ballPoint f (fun _ => 0) q))) '' halves := by
    rw [image_comp, hι]
    calc (fun p => ballFlip (ballLift (radialTwist ψ p))) '' (ballPoint f (fun _ => 0) '' halves)
        = (fun p => ballFlip (ballLift p)) ''
            (radialTwist ψ '' (ballPoint f (fun _ => 0) '' halves)) := by
          rw [image_image, image_image, image_image]
      _ = _ := by rw [image_radialTwist hf hψ hd hR h0, image_image]
  rw [hj, image_comp, hι, image_image]
  have hlift : ∀ η (q : ℝ × ℝ), q ∈ halves →
      ballVal (ballLift (ballPoint f η q)) = point f η q := fun η q hq =>
    ballVal_ballLift_project (point_mem_sphere hf _)
      (point_three_ne_one hf (sin_ne_zero_of_window hq.2))
  have hp := Real.pi_pos
  ext x
  constructor
  · have hband : ∀ u T, 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4 → ballVal x = point f θ (u, T) →
        x ∈ s3Diffeo '' Skein.bandSet (band f θ hf) := by
      intro u T hT hx
      obtain ⟨i, t, ht, rfl⟩ : ∃ (i : Fin 2) (t : ℝ), |t| ≤ 1 ∧ centre i + t / 4 = T := by
        rcases le_or_gt 0 T with h | h
        · rw [abs_of_nonneg h] at hT
          exact ⟨0, 4 * (T - 1 / 2), abs_le.2 ⟨by linarith, by linarith⟩,
            by simp [centre]; try ring⟩
        · rw [abs_of_neg h] at hT
          exact ⟨1, 4 * (T + 1 / 2), abs_le.2 ⟨by linarith, by linarith⟩,
            by simp [centre]; try ring⟩
      refine ⟨band f θ hf i ((Real.pi / 2 - u) / (2 * Real.pi), t),
        ⟨i, _, t, ht, rfl⟩, ballVal_injective ?_⟩
      rw [hx]
      show point f θ _ = _
      rw [show Real.pi / 2 - 2 * Real.pi * ((Real.pi / 2 - u) / (2 * Real.pi)) = u by
        field_simp; ring]
    rintro (⟨⟨u, T⟩, hq, rfl⟩ | ⟨⟨u, T⟩, hq, rfl⟩)
    · obtain ⟨h1, h2⟩ := houter (Real.pi - u) ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
      refine hband (Real.pi - u) T hq.2 ?_
      rw [ballVal_ballFlip, hlift _ _ hq, poleReflection_point h1 h2]
    · exact hband u T hq.2 (hlift _ _ hq)
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    obtain ⟨-, -, w1, w2⟩ := window (i := i) ht
    set T := centre i + t / 4 with hT
    have hv : ballVal (s3Diffeo (band f θ hf i (s, t))) =
        point f θ (toIcoMod Real.two_pi_pos (-(Real.pi / 2)) (Real.pi / 2 - 2 * Real.pi * s), T) :=
      (show ballVal (s3Diffeo (band f θ hf i (s, t))) = _ from rfl).trans
        (point_eq_toIcoMod hθ _ _ _)
    obtain ⟨hu1, hu2⟩ := toIcoMod_mem_Ico Real.two_pi_pos (-(Real.pi / 2))
      (Real.pi / 2 - 2 * Real.pi * s)
    set u := toIcoMod Real.two_pi_pos (-(Real.pi / 2)) (Real.pi / 2 - 2 * Real.pi * s)
    rcases le_or_gt u (Real.pi / 2) with hu | hu
    · have hq : ((Real.pi - u, T) : ℝ × ℝ) ∈ halves :=
        ⟨⟨by linarith, by linarith⟩, w1, w2⟩
      refine Or.inl ⟨(Real.pi - u, T), hq, ballVal_injective ?_⟩
      obtain ⟨h1, h2⟩ := houter u ⟨hu1, hu⟩
      rw [hv, ballVal_ballFlip, hlift _ _ hq,
        poleReflection_point (θ := θ) (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel]),
        sub_sub_cancel]
    · have hq : ((u, T) : ℝ × ℝ) ∈ halves := ⟨⟨hu.le, by linarith⟩, w1, w2⟩
      exact Or.inr ⟨(u, T), hq, ballVal_injective (by rw [hv, hlift _ _ hq])⟩

/-- The radius of the cores. -/
def coreRadius (f : ℝ → ℝ) (t : ℝ) : ℝ := Real.sin (1 / 2) * f (Real.cos t)

/-- The radius of the cores is smooth. -/
theorem contDiff_coreRadius (hf : IsAbsProfile f) : ContDiff ℝ ∞ (coreRadius f) :=
  contDiff_const.mul (hf.contDiff.comp Real.contDiff_cos)

/-- The radius of the cores is positive. -/
theorem coreRadius_pos (hf : IsAbsProfile f) (t : ℝ) : 0 < coreRadius f t :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])) (hf.pos _)

/-- The radius of the cores is periodic. -/
theorem periodic_coreRadius (f : ℝ → ℝ) : Function.Periodic (coreRadius f) (2 * Real.pi) :=
  fun t => by simp [coreRadius]

/-- The width of the cores is positive. -/
theorem cos_half_pos : 0 < Real.cos (1 / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- The cores of the bands are loops. -/
theorem core_eq (hf : IsAbsProfile f) (i : Fin 2) (t : ℝ) :
    ((band f θ hf i (t / (2 * Real.pi), 0) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      loopPoint (fun t => sign i * coreRadius f t) (fun t => θ (Real.pi / 2 - t))
        (Real.cos (1 / 2)) t := by
  have he : loopVec (fun t => sign i * coreRadius f t) (fun t => θ (Real.pi / 2 - t))
      (Real.cos (1 / 2)) t = vec f θ (Real.pi / 2 - t, centre i) := by
    fin_cases i <;>
      simp [loopVec, vec, across, height, centre, sign, coreRadius, Real.sin_pi_div_two_sub,
        Real.cos_pi_div_two_sub]
  have hu : Real.pi / 2 - 2 * Real.pi * (t / (2 * Real.pi)) = Real.pi / 2 - t := by
    field_simp
  show point f θ _ = _
  rw [loopPoint, he, point, hu, zero_div, add_zero]
  congr 2
  rw [len, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  congr 1
  simp only [vec, normSq, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
  linear_combination
    -across f (Real.pi / 2 - t) (centre i) ^ 2 * Real.cos_sq_add_sin_sq (θ (Real.pi / 2 - t))

/-- The framed link of the bands in the 3-sphere has a value from a diagram of the cores. -/
theorem exists_isPairValue_band (p : ℕ) (A : ℂˣ) (hf : IsAbsProfile f) (hθ : IsTurn θ)
    (D : Diagram.PD) (o : D.Orientation) (e : D.Component → Fin (0 + 2))
    (he : ∀ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + 2),
      (∀ i t, L i t = band f θ hf i (t / (2 * Real.pi), 0)) →
      ∀ fr : Fin (0 + 2) → ℤ, IsFramedDiagramVia D o (fun a => fr (e a)) e ⟨L, fr⟩) :
    ∃ (a : D.Component → ℤ)
      (Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (Λ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Skein.bandSet (band f θ hf) ∧
      IsPairValue p A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) Λ (eta p A * LinkPoly.multiBracketAt A D fun c =>
          Polynomial.C (((twistFactor A 1 ^ a c : ℂˣ) : ℂ)) * Polynomial.X) := by
  have hb := isBandFamily_band hf hθ.contDiff hθ.cos_periodic hθ.sin_periodic
  let Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨Skein.bandSet (band f θ hf), ⟨2, _, hb, rfl⟩⟩
  obtain ⟨a, h⟩ := exists_isPairValue_of_core (m := 2) p A (b := band f θ hf) hb (Λ := Λ) rfl D o e
    he
  exact ⟨a, Λ, rfl, h⟩

/-- The bands which do not turn are an unlink, of value `η μ^a δ²`. -/
theorem exists_value_untwisted (p : ℕ) (A : ℂˣ) (hf : IsAbsProfile f) :
    ∃ (a : ℤ) (Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (Λ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Skein.bandSet (band f (fun _ => 0) hf) ∧
      IsPairValue p A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) Λ
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2)) := by
  let D : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 2⟩
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨-, K, P, comp, par, e, hK, hP, hm, hc, -⟩ :=
    Diagram.PD.isFramedDiagramOfSphere_unlink 2 0 o
  obtain ⟨a, L, hL, hv⟩ := exists_isPairValue_band p A hf isTurn_zero D o e fun L hL fr => by
    have hiso := isotopic_unlink (contDiff_coreRadius hf) (coreRadius_pos hf)
      (periodic_coreRadius f) cos_half_pos
    have hLe : L = loops (coreRadius f) (fun _ => 0) (Real.cos (1 / 2)) 0 (contDiff_coreRadius hf)
        contDiff_const (coreRadius_pos hf) (periodic_coreRadius f) (by simp) cos_half_pos :=
      Knot.Link.ext fun i t => Subtype.ext ((congrArg Subtype.val (hL i t)).trans (core_eq hf i t))
    exact ⟨e.bijective, K, P, comp, par, (hLe ▸ hiso).trans hK, hP, hm, hc, fun s => rfl⟩
  refine ⟨a (e.symm 0) + a (e.symm 1), L, hL, ?_⟩
  convert hv using 2
  rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D rfl, ← Equiv.prod_comp e.symm,
    Fin.prod_univ_two, zpow_add]
  simp
  ring

open LinkPoly.HomflyExample in
/-- The twisted bands are a Hopf link, of value `η μ^a ν δ`. -/
theorem exists_value_twisted (p : ℕ) (A : ℂˣ) (hf : IsAbsProfile f) :
    ∃ (a : ℤ) (Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (Λ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Skein.bandSet (band f twisting hf) ∧
      IsPairValue p A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) Λ
        (eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
          ((-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
            (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  have hϑ : ContDiff ℝ ∞ fun t => twisting (Real.pi / 2 - t) :=
    isTurn_twisting.contDiff.comp (contDiff_const.sub contDiff_id)
  have hn : ∀ t, twisting (Real.pi / 2 - (t + 2 * Real.pi)) =
      twisting (Real.pi / 2 - t) + (-1 : ℤ) * (2 * Real.pi) := fun t => by
    have h := twisting_add_two_pi (Real.pi / 2 - (t + 2 * Real.pi))
    rw [show Real.pi / 2 - (t + 2 * Real.pi) + 2 * Real.pi = Real.pi / 2 - t by ring] at h
    push_cast
    linarith
  obtain ⟨a, L, hL, hv⟩ := exists_isPairValue_band p A hf isTurn_twisting hopf
    Kirby.flatHopfOrientation Kirby.hopfLabel fun L hL fr => by
    have hiso := isotopic_complexHopf (contDiff_coreRadius hf) hϑ (coreRadius_pos hf)
      (periodic_coreRadius f) hn cos_half_pos
    have hLe : L = loops (coreRadius f) (fun t => twisting (Real.pi / 2 - t)) (Real.cos (1 / 2))
        (-1) (contDiff_coreRadius hf) hϑ (coreRadius_pos hf) (periodic_coreRadius f) hn
        cos_half_pos :=
      Knot.Link.ext fun i t => Subtype.ext ((congrArg Subtype.val (hL i t)).trans (core_eq hf i t))
    exact ⟨Kirby.hopfLabel_bijective, Kirby.flatHopf, Kirby.flatHopfDiagram, Kirby.flatHopfComp,
      Kirby.flatHopfPar, (hLe ▸ hiso).trans Kirby.isotopic_complexHopf_flatHopf,
      Kirby.flatHopfDiagram_isProjectionOf, Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf,
      fun s => rfl⟩
  refine ⟨a (hopf.componentOf (hopfCrossing 0, 0)) + a (hopf.componentOf (hopfCrossing 0, 1)),
    L, hL, ?_⟩
  convert hv using 2
  rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one A _
    (Polynomial.support_C_mul_X_subset _), zpow_add]
  simp
  ring

/-- **The vector of the strands.**  Where the 3-sphere of weight zero has the values of the pairs
of the 3-sphere, no powers of the twist factor make the unlink as much as
the Hopf link and `η` is not zero the ball with the strands has a vector which is not zero. -/
theorem mk_filling_ne_zero (p : ℕ) (A : ℂˣ) (hη : eta p A ≠ 0)
    (hext : ∀ {Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {v : ℂ},
      IsPairValue p A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) Λ v →
      ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier,
        (L : Set (BordismB.sphere 2).carrier) =
          s3Diffeo '' (Λ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
          ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L v)
    (hne : ∀ a b : ℤ, ((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ≠
      ((twistFactor A 1 ^ b : ℂˣ) : ℂ) * ((-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) :
    ∃ (φ : ℝ → ℝ) (hφ : IsHalfInterval φ) (F : PointFilling (points hφ)),
      PointStateSpace.mk p A F ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_isAbsProfile
  obtain ⟨φ, c1, c2, c3, c4⟩ := exists_halfInterval
  have hφ : IsHalfInterval φ := ⟨c1, c2, c3, c4⟩
  obtain ⟨B, ψ, j₁, j₂, hψ, hd, hR, h0, hglue, hj₁, hj₂, -⟩ := exists_model_halves
  obtain ⟨a, Λ, hΛ, hpv⟩ := exists_value_untwisted p A hf
  obtain ⟨b, Λ', hΛ', hpv'⟩ := exists_value_twisted p A hf
  obtain ⟨L, hL, hv⟩ := hext hpv
  obtain ⟨L', hL', hv'⟩ := hext hpv'
  rw [hΛ] at hL
  rw [hΛ'] at hL'
  set F₀ := filling B hf hφ
  set K₀ := strands B f fun _ => (0 : ℝ)
  set K₁ := strands B f twisting
  have hsub : Subsingleton
      (singularCohomologyB ℝ SpherePoints.sphereSurface.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have hG : F₀.2.1.IsGluing (coBall B) (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) j₁ j₂ := by
    obtain ⟨β, hβ, -⟩ := SpherePoints.sphereSurface.isLagrangian
    refine ⟨hglue, β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
      (fun a _ b _ => by rw [Subsingleton.elim a 0]; simp)
      (fun x _ _ _ _ => by rw [Subsingleton.elim x 0]; exact zero_mem _)]
    rfl
  have hu : ∀ {η : ℝ → ℝ} (_ : IsTurn η) (_ : ∀ u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      Real.cos (η u) = 1 ∧ Real.sin (η u) = 0)
      {L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier} {v : ℂ},
      (L : Set (BordismB.sphere 2).carrier) = s3Diffeo '' Skein.bandSet (band f η hf) →
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L v →
      F₀.IsGluedValue p A (coBall B) (strands B f η) v := by
    intro η hη' hout L v hL hv
    refine ⟨(⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty), L, j₁, j₂, hG, ?_, hv⟩
    subst hj₁ hj₂
    exact hL.trans (image_union_eq B hf hη' hout hψ hd hR h0).symm
  have h₀ := hu isTurn_zero (fun u _ => by simp) hL hv
  have h₁ := hu isTurn_twisting (fun u hu => twisting_trivial_outer hu) hL' hv'
  -- values with the two test manifolds which agree on turnbacks
  let g : PointFilling (points hφ) → ℂ := fun F =>
    if h : ∃ w, F.IsGluedValue p A (coBall B) K₀ w then h.choose else 0
  let g' : PointFilling (points hφ) → ℂ := fun F =>
    if h : ∃ w, F.IsGluedValue p A (coBall B) K₁ w then h.choose else 0
  let z : PointFilling (points hφ) → ℂ := fun F =>
    if F = F₀ then eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) else g F
  let z' : PointFilling (points hφ) → ℂ := fun F =>
    if F = F₀ then eta p A * (((twistFactor A 1 ^ b : ℂˣ) : ℂ) *
      ((-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))
    else if F.HasTurnback then g F else g' F
  have hg : ∀ F, F.IsGluedValue p A (coBall B) K₀ (g F) ∨
      ((¬ ∃ w, F.IsGluedValue p A (coBall B) K₀ w) ∧ g F = 0) := fun F => by
    by_cases h : ∃ w, F.IsGluedValue p A (coBall B) K₀ w
    · left; simpa [g, h] using h.choose_spec
    · right; exact ⟨h, by simp [g, h]⟩
  have hz : ∀ F, F.IsGluedValue p A (coBall B) K₀ (z F) ∨
      ((¬ ∃ w, F.IsGluedValue p A (coBall B) K₀ w) ∧ z F = 0) := fun F => by
    by_cases hF : F = F₀
    · subst hF
      left
      simpa [z] using h₀
    · simpa [z, hF] using hg F
  have hz' : ∀ F, F.IsGluedValue p A (coBall B) K₁ (z' F) ∨
      ((¬ ∃ w, F.IsGluedValue p A (coBall B) K₁ w) ∧ z' F = 0) := fun F => by
    by_cases hF : F = F₀
    · subst hF
      left
      simpa [z'] using h₁
    by_cases hT : F.HasTurnback
    · have he := isGluedValue_iff_of_hasTurnback B p A hf hφ hT
      rcases hg F with h | ⟨h, h0'⟩
      · left; simpa [z', hF, hT] using (he _).1 h
      · right; exact ⟨fun ⟨w, hw⟩ => h ⟨w, (he w).2 hw⟩, by simp [z', hF, hT, h0']⟩
    by_cases h : ∃ w, F.IsGluedValue p A (coBall B) K₁ w
    · left; simpa [z', g', hF, hT, h] using h.choose_spec
    · right; exact ⟨h, by simp [z', g', hF, hT, h]⟩
  refine ⟨φ, hφ, F₀, fun hmk => hne a b ?_⟩
  let Φ := Finsupp.linearCombination ℂ z - Finsupp.linearCombination ℂ z'
  have hker : pointKernel p A (points hφ) ⊔ turnbackSpan (points hφ) ≤ LinearMap.ker Φ := by
    refine sup_le (fun x hx => ?_) ?_
    · simp only [pointKernel, Submodule.mem_iInf] at hx
      have e₀ := hx ⟨ExtendedSurface.empty, inferInstance⟩ (coBall B)
        ⟨K₀, isTangle_strands B hf isTurn_zero hφ⟩ ⟨z, hz⟩
      have e₁ := hx ⟨ExtendedSurface.empty, inferInstance⟩ (coBall B)
        ⟨K₁, isTangle_strands B hf isTurn_twisting hφ⟩ ⟨z', hz'⟩
      simp only [LinearMap.mem_ker] at e₀ e₁
      simp [Φ, e₀, e₁]
    · rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨F, hF, rfl⟩
      have hne0 : F ≠ F₀ := fun h => not_hasTurnback_strands B hf hφ (h ▸ hF : F₀.HasTurnback)
      simp [Φ, z, z', hne0, show F.HasTurnback from hF]
  have h := hker ((Submodule.Quotient.mk_eq_zero _).1 hmk)
  simp only [LinearMap.mem_ker, Φ, LinearMap.sub_apply, Finsupp.linearCombination_single,
    one_smul, z, z', if_true, sub_eq_zero] at h
  exact mul_left_cancel₀ hη h

/-- **The unlink and the Hopf link differ** at every odd `p ≥ 5` and primitive `2p`-th root. -/
theorem hopf_ne_unlink {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (a b : ℤ) :
    ((twistFactor A 1 ^ a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ≠
      ((twistFactor A 1 ^ b : ℂˣ) : ℂ) * ((-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  intro h
  have h24 : (A : ℂ) ^ 24 ≠ 1 := fun h1 => by
    obtain ⟨k, hk⟩ := (hA.pow_eq_one_iff_dvd 24).1 h1
    have hdvd : p ∣ 12 := ⟨k, by linarith⟩
    have := Nat.le_of_dvd (by norm_num) hdvd
    obtain ⟨m, rfl⟩ := hp
    have hm : m ≤ 5 := by omega
    interval_cases m <;> omega
  have hnA : ‖(A : ℂ)‖ = 1 := hA.norm'_eq_one (by omega)
  set w : ℂ := (A : ℂ) ^ 2 with hw
  have hw0 : w ≠ 0 := pow_ne_zero 2 A.ne_zero
  have hnw : ‖w‖ = 1 := by rw [hw, norm_pow, hnA, one_pow]
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = w⁻¹ := by rw [hw, Units.val_inv_eq_inv_val, inv_pow]
  have hinv4 : ((A⁻¹ : ℂˣ) : ℂ) ^ 4 = w⁻¹ ^ 2 := by rw [← hinv]; ring
  have hμ : ∀ n : ℤ, ‖((twistFactor A 1 ^ n : ℂˣ) : ℂ)‖ = 1 := fun n => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]
    simp [twistFactor, hnA]
  set x : ℝ := 2 * w.re with hx
  have hxw : w + w⁻¹ = (x : ℂ) := by
    rw [Complex.inv_eq_conj hnw, Complex.add_conj]
  have h4 : -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4 = ((-(x ^ 2 - 2) : ℝ) : ℂ) := by
    rw [hinv4, show (A : ℂ) ^ 4 = w ^ 2 by rw [hw]; ring]
    push_cast
    rw [← hxw]
    field_simp
    ring
  have h2 : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = ((-x : ℝ) : ℂ) := by
    rw [hinv]
    push_cast
    rw [← hxw]
    ring
  rw [h2, h4] at h
  have hn := congrArg (fun c : ℂ => ‖c‖) h
  simp only [norm_mul, norm_pow, hμ, Complex.norm_real, Real.norm_eq_abs, one_mul, abs_neg] at hn
  -- each possible `x` makes `w` a twelfth root of one
  have key : ∀ c : ℂ, (x : ℂ) = c → w ^ 2 - c * w + 1 = 0 := fun c hc => by
    rw [← hc, ← hxw, pow_two, add_mul, inv_mul_cancel₀ hw0]
    ring
  have h12 : ∀ c : ℂ, w ^ 2 - c * w + 1 = 0 → c ^ 4 - 5 * c ^ 2 + 4 = 0 ∨ c = 0 →
      w ^ 12 = 1 := by
    intro c hc hc'
    rcases hc' with hc' | rfl
    · have h' : (c - 1) * (c + 1) * (c - 2) * (c + 2) = 0 := by linear_combination hc'
      simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h'
      rcases h' with ((rfl | rfl) | rfl) | rfl
      · linear_combination (w ^ 10 + w ^ 9 - w ^ 7 - w ^ 6 + w ^ 4 + w ^ 3 - w - 1) * hc
      · linear_combination (w ^ 10 - w ^ 9 + w ^ 7 - w ^ 6 + w ^ 4 - w ^ 3 + w - 1) * hc
      · rw [show w = 1 from sub_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination hc))]
        simp
      · rw [show w = -1 from eq_neg_of_add_eq_zero_left
          (sq_eq_zero_iff.1 (by linear_combination hc))]
        norm_num
    · linear_combination (w ^ 10 - w ^ 8 + w ^ 6 - w ^ 4 + w ^ 2 - 1) * hc
  suffices hc : (x : ℂ) ^ 4 - 5 * (x : ℂ) ^ 2 + 4 = 0 ∨ (x : ℂ) = 0 from
    h24 (by rw [show (A : ℂ) ^ 24 = w ^ 12 by rw [hw]; ring]; exact h12 _ (key _ rfl) hc)
  rcases eq_or_ne x 0 with hx0 | hx0
  · exact Or.inr (by rw [hx0, Complex.ofReal_zero])
  · left
    have he : |x| = |x ^ 2 - 2| := by
      rw [pow_two (|x|)] at hn
      exact mul_right_cancel₀ (abs_ne_zero.2 hx0) hn
    have hsq : x ^ 2 = (x ^ 2 - 2) ^ 2 := (sq_eq_sq_iff_abs_eq_abs _ _).2 he
    have h' : x ^ 4 - 5 * x ^ 2 + 4 = 0 := by linarith
    exact_mod_cast h'

end FurtherTheory.BallTangle
