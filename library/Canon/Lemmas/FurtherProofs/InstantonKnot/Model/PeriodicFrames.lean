/-
Parallel sections of a connection near a flat one which is periodic round a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Combination

/-!
# Periodic connections

A flat connection on a ball without a line may be periodic in two directions transverse to the line,
as are the pullbacks of connections near a torus which meets a singular curve in one point.  Then
the monodromy round the line is a commutator.  If it is `-1` then there is no parallel section
without zeros, neither for the flat connection nor for a connection which is close to it along the
lines in one of the two directions.

## Main result

* `FurtherProofs.InstantonKnot.Model.exists_eq_zero_of_periodic`
-/

open scoped Quaternion RealInnerProductSpace
open Metric Set SingularInstanton FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

/-- A parallel section of `β` changes little in a frame of `α` along a segment where the two
connections are close. -/
private theorem norm_conj_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α β : F → F →L[ℝ] ℍ[ℝ]} {U : Set F} {g ζ : F → ℍ[ℝ]} (hU : IsOpen U) (hc : IsPreconnected U)
    (hα : ∀ x ∈ U, ∀ w, (α x w).re = 0) (hβ : ∀ x ∈ U, ∀ w, (β x w).re = 0)
    (hg : IsFrameAlong (.id ℝ F) α U g) (hζ : IsIntertwiner β β U ζ) {p d : F} {κ : ℝ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p + t • d ∈ U ∧ ‖β (p + t • d) d - α (p + t • d) d‖ ≤ κ) :
    ‖star (g (p + d)) * ζ (p + d) * g (p + d) - star (g p) * ζ p * g p‖ ≤ 2 * κ * ‖ζ p‖ := by
  obtain ⟨c, hc⟩ := exists_inner_eq hζ hζ hU hc hβ hβ
  have hp0 : p ∈ U := by simpa using (hp 0 (by simp)).1
  have hn {x : F} (hx : x ∈ U) : ‖ζ x‖ = ‖ζ p‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hc x hx, hc p hp0]
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ => p + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add p
  have hd {u : F → ℍ[ℝ]} (hu : ContDiffOn ℝ (↑(⊤ : ℕ∞)) u U) {t : ℝ} (ht : p + t • d ∈ U) :
      HasDerivAt (fun t : ℝ => u (p + t • d)) (fderiv ℝ u (p + t • d) d) t :=
    ((hu.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hl t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := 2 * κ * ‖ζ p‖)
    (f := fun t : ℝ => star (g (p + t • d)) * ζ (p + t • d) * g (p + t • d))
    (f' := fun t => star (g (p + t • d)) * (ζ (p + t • d) * (β (p + t • d) d - α (p + t • d) d) -
      (β (p + t • d) d - α (p + t • d) d) * ζ (p + t • d)) * g (p + t • d))
    (fun t ht => ?_) fun t ht => ?_
  · simpa using h
  · obtain ⟨h1, -⟩ := hp t ht
    refine ((((hasDerivAt_star (hd hg.contDiffOn h1)).mul (hd hζ.contDiffOn h1)).mul
      (hd hg.contDiffOn h1)).congr_deriv ?_).hasDerivWithinAt
    have h2 := hg.fderiv_eq _ d h1
    rw [ContinuousLinearMap.id_apply] at h2
    rw [h2, hζ.fderiv_eq _ _ h1, star_neg, star_mul, Quaternion.star_eq_neg.2 (hα _ h1 d)]
    simp only [Pi.mul_apply]
    noncomm_ring
  · obtain ⟨h1, h2⟩ := hp t (Ico_subset_Icc_self ht)
    rw [norm_mul, norm_mul, norm_star, hg.norm_eq_one _ h1, one_mul, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hn h1]
    nlinarith [norm_nonneg (ζ p)]

variable {α β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]}
  {g₀ ζ : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {k : ℝ → ℍ[ℝ]}
  {r : ℝ}

/-- A point of the plane across the line. -/
private def across (a b : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, a, b]

private theorem across_mem_ball {a b R : ℝ} (hR : 0 < R) (hab : a ^ 2 + b ^ 2 < R ^ 2) :
    across a b ∈ ball 0 R := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' hR]
  simpa [across, Fin.sum_univ_three] using hab

/-- The slit ball is connected. -/
private theorem isPreconnected_slitBall (hr : 0 < r) : IsPreconnected (slitBall r) := by
  refine ((starConvex_slitBall hr).isPathConnected ⟨?_, ?_⟩).isConnected.isPreconnected
  · rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · simp [hr]

/-- The monodromy does not depend on the ball. -/
private theorem IsLineMonodromy.eq_neg_one {R : ℝ} {G₀ : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {K : ℝ → ℍ[ℝ]}
    (hα : IsConnectionOn α (ball 0 R \ corner False)) (H : IsLineMonodromy α False R G₀ G K)
    (h : IsLineMonodromy α False r g₀ g k) (hr : 0 < r)
    (hrR : ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ ball 0 R) (hk : k 1 = -1) : K 1 = -1 := by
  have h0 : slitBall r ⊆ slitBall R := inter_subset_inter_left _ hrR
  have h1 : sideBall False r 1 ⊆ sideBall False R 1 := inter_subset_inter_left _ hrR
  obtain ⟨a, ha, hga⟩ := exists_eq_mul_of_isPreconnected hα isOpen_slitBall
    (isPreconnected_slitBall hr) (h0.trans slitBall_subset) h.slit (H.slit.mono h0)
  obtain ⟨b, -, hgb⟩ := exists_eq_mul_of_isPreconnected hα isOpen_sideBall
    convex_sideBall.isPreconnected (h1.trans sideBall_subset) (h.side 1) ((H.side 1).mono h1)
  have hp : across (r / 2) (r / 2) ∈ sideBall False r 1 :=
    ⟨across_mem_ball hr (by nlinarith), by simp [across, hr]⟩
  have hm : across (r / 2) (-(r / 2)) ∈ sideBall False r 1 :=
    ⟨across_mem_ball hr (by nlinarith), by simp [across, hr]⟩
  have hp2 : 0 < across (r / 2) (r / 2) 2 := by simp [across, hr]
  have hm2 : across (r / 2) (-(r / 2)) 2 < 0 := by simp [across, hr]
  have e1 := H.above (h1 hp) hp2
  have e2 := H.below (h1 hm) hm2
  have hp0 : across (r / 2) (r / 2) ∈ slitBall r := ⟨hp.1, .inl hp2.ne'⟩
  have hm0 : across (r / 2) (-(r / 2)) ∈ slitBall r := ⟨hm.1, .inl hm2.ne⟩
  have hne {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ slitBall r) : g₀ v ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [h.slit.norm_eq_one _ hv])
  rw [hga _ hp0, hgb _ hp, h.above hp hp2] at e1
  rw [hga _ hm0, hgb _ hm, h.below hm hm2, hk, mul_left_cancel₀ (hne hp0) e1, mul_assoc,
    mul_assoc] at e2
  have e3 := mul_left_cancel₀ (hne hm0) e2
  rw [neg_one_mul, ← mul_neg_one] at e3
  exact (mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp [ha])) e3).symm

/-- **Parallel sections near a periodic connection.**  If the monodromy of a flat connection round
the line is `-1` then the parallel sections of the connections close to it have zeros. -/
theorem exists_eq_zero_of_periodic (hα : IsConnectionOn α (ball 0 2 \ corner False))
    (hflat : ∀ x ∈ ball 0 2 \ corner False, ∀ v w, formCurvature α x v w = 0)
    (hα₁ : ∀ v, α (v + EuclideanSpace.single 1 2) = α v)
    (hα₂ : ∀ v, α (v + EuclideanSpace.single 2 2) = α v) (hr : 0 < r)
    (hr2 : ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ ball 0 2)
    (h : IsLineMonodromy α False r g₀ g k) (hk : k 1 = -1)
    (hβ : ∀ v ∈ ball 0 2 \ corner False, ∀ w, (β v w).re = 0)
    (hβα : ∀ v ∈ ball 0 2 \ corner False,
      ‖β v (EuclideanSpace.single 2 2) - α v (EuclideanSpace.single 2 2)‖ ≤ 1 / 4)
    (hζ : IsIntertwiner β β (ball 0 2 \ corner False) ζ)
    (hζ₁ : ∀ v, ζ (v + EuclideanSpace.single 1 2) = ζ v)
    (hζ₂ : ∀ v, ζ (v + EuclideanSpace.single 2 2) = ζ v)
    (hre : ∀ v ∈ ball 0 2 \ corner False, (ζ v).re = 0) :
    ∃ v ∈ ball 0 2 \ corner False, ζ v = 0 := by
  obtain ⟨G₀, G, K, H⟩ := exists_isLineMonodromy two_pos hα hflat
  have hK := H.eq_neg_one hα h hr hr2 hk
  -- frames at opposite sides of the square
  have hshift {w : EuclideanSpace ℝ (Fin 3)} (hw : ∀ v, α (v + w) = α v)
      {f f' : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {U U' : Set (EuclideanSpace ℝ (Fin 3))}
      (hf : IsFrameAlong (.id ℝ _) α U f) (hf' : IsFrameAlong (.id ℝ _) α U' f') (hU : IsOpen U)
      (hU' : U' ⊆ ball 0 2 \ corner False)
      (h : ∀ v ∈ ball 0 2, v + w ∈ ball 0 2 → v ∈ U' ∧ v + w ∈ U) :
      ∃ m : ℍ[ℝ], ‖m‖ = 1 ∧ ∀ v ∈ ball 0 2, v + w ∈ ball 0 2 → f (v + w) = f' v * m := by
    have hO : IsOpen (ball 0 2 ∩ (· + w) ⁻¹' ball 0 2) :=
      isOpen_ball.inter (isOpen_ball.preimage (by fun_prop))
    have hc : Convex ℝ (ball 0 2 ∩ (· + w) ⁻¹' ball 0 2) :=
      (convex_ball _ _).inter ((convex_ball _ _).translate_preimage_left w)
    obtain ⟨m, hm1, hm⟩ := exists_eq_mul_of_isPreconnected hα hO hc.isPreconnected
      (fun v hv => hU' (h v hv.1 hv.2).1) (hf'.mono fun v hv => (h v hv.1 hv.2).1)
      (hf.comp hU hO (φ := (· + w)) (by fun_prop)
        (fun v hv => (h v hv.1 hv.2).2) fun v _ => by
          rw [hw, fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.comp_id])
    exact ⟨m, hm1, fun v hv hv' => hm v ⟨hv, hv'⟩⟩
  have hlt {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ ball 0 2) (i : Fin 3) : |v i| < 2 :=
    (PiLp.norm_apply_le v i).trans_lt (mem_ball_zero_iff.1 hv)
  obtain ⟨m, hm1, hm⟩ := hshift hα₁ (H.side 1) H.slit isOpen_sideBall slitBall_subset
    fun v hv hv' => by
      have h1 := abs_lt.1 (hlt hv 1)
      have h2 := abs_lt.1 (hlt hv' 1)
      simp only [PiLp.add_apply, PiLp.single_apply, if_true] at h2
      exact ⟨⟨hv, .inr (by linarith)⟩, hv', by simp; linarith, fun h => h.elim⟩
  obtain ⟨l, hl1, hl⟩ := hshift hα₂ H.slit H.slit isOpen_slitBall slitBall_subset
    fun v hv hv' => by
      have h1 := abs_lt.1 (hlt hv 2)
      have h2 := abs_lt.1 (hlt hv' 2)
      simp only [PiLp.add_apply, PiLp.single_apply, if_true] at h2
      exact ⟨⟨hv, .inl (by linarith)⟩, hv', .inl (by simp; linarith)⟩
  -- the corners of the square
  have hq2 {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) : across a b ∈ ball 0 2 :=
    across_mem_ball two_pos (by
      rw [← sq_abs a, ← sq_abs b, ha, hb]
      norm_num)
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have e1 (b : ℝ) : across (-1) b + EuclideanSpace.single 1 2 = across 1 b := by
    ext i
    fin_cases i <;> simp [across]
    norm_num
  have e2 (a : ℝ) : across a (-1) + EuclideanSpace.single 2 2 = across a 1 := by
    ext i
    fin_cases i <;> simp [across]
    norm_num
  have m1 := hm (across (-1) 1) (hq2 h1' h1) (e1 1 ▸ hq2 h1 h1)
  have m2 := hm (across (-1) (-1)) (hq2 h1' h1') (e1 (-1) ▸ hq2 h1 h1')
  have l1 := hl (across 1 (-1)) (hq2 h1 h1') (e2 1 ▸ hq2 h1 h1)
  have l2 := hl (across (-1) (-1)) (hq2 h1' h1') (e2 (-1) ▸ hq2 h1' h1)
  rw [e1] at m1 m2
  rw [e2] at l1 l2
  have k1 : G 1 (across 1 1) = G₀ (across 1 1) :=
    H.above ⟨hq2 h1 h1, by simp [across], fun h => h.elim⟩ (by simp [across])
  have k2 : G 1 (across 1 (-1)) = -G₀ (across 1 (-1)) := by
    rw [H.below ⟨hq2 h1 h1', by simp [across], fun h => h.elim⟩ (by simp [across]), hK, mul_neg_one]
  have hs : across (-1) (-1) ∈ slitBall 2 := ⟨hq2 h1' h1', by simp [across]⟩
  have hG0 : G₀ (across (-1) (-1)) ≠ 0 := norm_ne_zero_iff.1 (by simp [H.slit.norm_eq_one _ hs])
  have hlm : l * m = -(m * l) := by
    refine mul_left_cancel₀ hG0 ?_
    rw [← mul_assoc, ← l2, ← m1, k1, l1, mul_neg, ← mul_assoc, ← m2, k2, neg_mul, neg_neg]
  -- the section at the lower side of the square, in the frame
  have hl0 : l.re = 0 := by
    have h1 : l = -(m * l * star m) := by
      rw [← neg_mul, ← hlm, mul_assoc, mul_star_of_norm_eq_one hm1, mul_one]
    have h2 := congrArg (fun q : ℍ[ℝ] => q.re) h1
    simp only [Quaternion.re_neg] at h2
    rw [PropertyP.re_mul_comm, ← mul_assoc, star_mul_of_norm_eq_one hm1, one_mul] at h2
    linarith
  have hls : star l = -l := Quaternion.star_eq_neg.2 hl0
  have hab {a b : ℝ} (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1) : across a b ∈ ball 0 2 :=
    across_mem_ball two_pos (by nlinarith [ha.1, ha.2, hb.1, hb.2])
  have hm11 : (-1 : ℝ) ∈ Icc (-1) 1 := by simp
  have hs' {a : ℝ} (ha : a ∈ Icc (-1) 1) : across a (-1) ∈ slitBall 2 :=
    ⟨hab ha hm11, .inl (by simp [across])⟩
  let y (a : ℝ) : ℍ[ℝ] :=
    star (G₀ (across a (-1))) * ζ (across a (-1)) * G₀ (across a (-1))
  have hyc : ContinuousOn y (Icc (-1) 1) := by
    have h1 : Continuous fun a : ℝ => across a (-1) := by
      unfold across
      fun_prop
    have h2 := H.slit.contDiffOn.continuousOn.comp h1.continuousOn fun a => hs'
    exact (h2.star.mul ((hζ.contDiffOn.continuousOn.mono slitBall_subset).comp h1.continuousOn
      fun a => hs')).mul h2
  have hyn {a : ℝ} (ha : a ∈ Icc (-1) 1) : ‖y a‖ = ‖ζ (across a (-1))‖ := by
    simp only [y, norm_mul, norm_star, H.slit.norm_eq_one _ (hs' ha), one_mul, mul_one]
  have key {a : ℝ} (ha : a ∈ Icc (-1) 1) (ha0 : a ≠ 0) : ‖star l * y a * l - y a‖ ≤ ‖y a‖ / 2 := by
    have h1 (t : ℝ) : across a (-1) + t • EuclideanSpace.single 2 2 = across a (2 * t - 1) := by
      ext i
      fin_cases i <;> simp [across]
      ring
    have h2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : across a (2 * t - 1) ∈ ball 0 2 :=
      hab ha ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 := hl (across a (-1)) (hab ha hm11) (e2 a ▸ hab ha (by simp))
    have h4 : star l * y a * l = star (G₀ (across a 1)) * ζ (across a 1) * G₀ (across a 1) := by
      rw [← e2 a, h3, hζ₂]
      simp only [y, star_mul, mul_assoc]
    rw [h4, hyn ha]
    rcases ha0.lt_or_gt with ha0 | ha0
    · have h5 := norm_conj_sub_le isOpen_slitBall (isPreconnected_slitBall two_pos)
        (fun x hx w => hα.re x w (slitBall_subset hx)) (fun x hx => hβ x (slitBall_subset hx))
        H.slit (hζ.mono slitBall_subset) (p := across a (-1)) (d := EuclideanSpace.single 2 2)
        (κ := 1 / 4) fun t ht => by
          rw [h1]
          have h6 : across a (2 * t - 1) ∈ slitBall 2 := ⟨h2 ht, .inr (by simpa [across])⟩
          exact ⟨h6, hβα _ (slitBall_subset h6)⟩
      rw [e2] at h5
      exact h5.trans_eq (by ring)
    · have h5 := norm_conj_sub_le isOpen_sideBall convex_sideBall.isPreconnected
        (fun x hx w => hα.re x w (sideBall_subset hx)) (fun x hx => hβ x (sideBall_subset hx))
        (H.side 1) (hζ.mono sideBall_subset) (p := across a (-1)) (d := EuclideanSpace.single 2 2)
        (κ := 1 / 4) fun t ht => by
          rw [h1]
          have h6 : across a (2 * t - 1) ∈ sideBall False 2 1 :=
            ⟨h2 ht, by simpa [across], fun h => h.elim⟩
          exact ⟨h6, hβα _ (sideBall_subset h6)⟩
      rw [e2, H.above ⟨hab ha (by simp), by simpa [across], fun h => h.elim⟩ (by simp [across]),
        H.below ⟨hab ha hm11, by simpa [across], fun h => h.elim⟩ (by simp [across]), hK] at h5
      simp only [mul_neg, mul_one, star_neg, neg_mul, neg_neg] at h5
      exact h5.trans_eq (by ring)
  have key0 {a : ℝ} (ha : a ∈ Icc (-1) 1) : ‖star l * y a * l - y a‖ ≤ ‖y a‖ / 2 := by
    rcases ne_or_eq a 0 with ha0 | rfl
    · exact key ha ha0
    have h1 : ContinuousWithinAt y (Ioc 0 1) 0 := (hyc 0 ha).mono fun t ht =>
      ⟨by linarith [ht.1], ht.2⟩
    refine ContinuousWithinAt.closure_le (s := Ioc (0 : ℝ) 1) (by simp [closure_Ioc]) ?_ ?_
      fun t ht => key ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
    · exact (((continuousWithinAt_const.mul h1).mul continuousWithinAt_const).sub h1).norm
    · exact h1.norm.div_const 2
  -- its component in the direction of `l` changes the sign
  have hy1 : ⟪y 1, l⟫ = -⟪y (-1), l⟫ := by
    have h1 : G₀ (across 1 (-1)) = -(G₀ (across (-1) (-1)) * m) := by rw [← m2, k2, neg_neg]
    have h2 : y 1 = star m * (y (-1) * m) := by
      have h3 : ζ (across 1 (-1)) = ζ (across (-1) (-1)) := by rw [← e1, hζ₁]
      simp only [y, h1, h3, star_neg, star_mul, neg_mul, mul_neg, neg_neg, mul_assoc]
    have h3 : star m * (y (-1) * m) * star l = star m * (y (-1) * l * m) := by
      simp only [hls, mul_assoc, mul_neg, ← neg_eq_iff_eq_neg.2 hlm, neg_neg]
    rw [h2, Quaternion.inner_def, Quaternion.inner_def, h3, PropertyP.re_mul_comm, mul_assoc,
      mul_star_of_norm_eq_one hm1, mul_one, hls, mul_neg, Quaternion.re_neg, neg_neg]
  obtain ⟨a, ha, h0⟩ : ∃ a ∈ Icc (-1 : ℝ) 1, ⟪y a, l⟫ = 0 := by
    have h1 : ContinuousOn (fun a => ⟪y a, l⟫) (Icc (-1) 1) := hyc.inner continuousOn_const
    have h11 : (1 : ℝ) ∈ Icc (-1) 1 := by simp
    rcases le_total ⟪y 1, l⟫ 0 with h2 | h2
    · exact isPreconnected_Icc.intermediate_value₂ h11 hm11 h1 continuousOn_const h2 (by linarith)
    · exact isPreconnected_Icc.intermediate_value₂ hm11 h11 h1 continuousOn_const (by linarith) h2
  have hyr : (y a).re = 0 := by
    simp only [y]
    rw [PropertyP.re_mul_comm, ← mul_assoc,
      mul_star_of_norm_eq_one (H.slit.norm_eq_one _ (hs' ha)), one_mul,
      hre _ (slitBall_subset (hs' ha))]
  have h1 : star l * y a * l = -y a := by
    have h2 : star (y a * star l) = -(y a * star l) := Quaternion.star_eq_neg.2 h0
    rw [star_mul, star_star, Quaternion.star_eq_neg.2 hyr, mul_neg, neg_inj] at h2
    rw [mul_assoc, ← neg_neg (y a * l), ← mul_neg, ← hls, ← h2, ← neg_mul_eq_mul_neg, ← mul_assoc,
      star_mul_of_norm_eq_one hl1, one_mul]
  have h2 := key0 ha
  rw [h1, ← neg_add', ← two_smul ℝ, norm_neg, norm_smul, Real.norm_ofNat] at h2
  refine ⟨_, slitBall_subset (hs' ha), norm_eq_zero.1 ?_⟩
  rw [← hyn ha]
  linarith [norm_nonneg (y a)]

end FurtherProofs.InstantonKnot.Model
