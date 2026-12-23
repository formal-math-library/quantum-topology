/-
Diffeomorphisms of a surface that keep the two circles of a torus with a hole.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FloerAnalysis.OneHandle.TorusModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.CrossingTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.SquareBlowUp

/-!
# A torus with a hole in a surface

An orientation-preserving diffeomorphism of a surface that keeps the two circles of an embedded
torus with a hole is isotopic, off the complement of the torus, to one that is the identity or the
half turn of the torus outside a neighbourhood of the hole.

## Main definitions

* `FurtherProofs.FloerNaturality.IsTorusPiece`: embedded tori with a round hole.

## Main results

* `FurtherProofs.FloerNaturality.IsTorusPiece.exists_turn_near_circles`: the diffeomorphism made
  standard near the two circles.
* `FurtherProofs.FloerNaturality.IsTorusPiece.exists_turn`: the theorem.

Route: make the diffeomorphism standard near the crossing of the circles, then near their arcs;
the complement of the circles in the torus is a square with a hole, and a flow from its centre
carries the standard part over all of it but a neighbourhood of the hole.
-/

noncomputable section

open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.PairBlend
open FloerAnalysis.Stab (torusLower torusUpper)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.FloerNaturality

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The map `J` embeds the torus of two angles without the closed disc of radius `r` about its
centre in a surface, and preserves orientation. -/
structure IsTorusPiece (J : AngleTorus → M) (r : ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ J (centredProj '' closedBall 0 r)ᶜ
  injOn : InjOn J (centredProj '' closedBall 0 r)ᶜ
  det_pos : ∀ y ∉ centredProj '' closedBall 0 r,
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J y : ℂ →L[ℝ] ℂ).det

/-- Two points of the plane with one projection and less than a period apart are equal. -/
theorem eq_of_proj_eq {z w : ℂ} (h : AngleTorus.proj z = AngleTorus.proj w)
    (hre : |z.re - w.re| < 2 * π) (him : |z.im - w.im| < 2 * π) : z = w := by
  have h1 : Circle.exp z.re = Circle.exp w.re := congrArg Prod.fst h
  have h2 : Circle.exp z.im = Circle.exp w.im := congrArg Prod.snd h
  exact Complex.ext
    (sub_eq_zero.1 (OneHandle.eq_zero_of_exp_eq_one (by rw [Circle.exp_sub, h1, div_self']) hre))
    (sub_eq_zero.1 (OneHandle.eq_zero_of_exp_eq_one (by rw [Circle.exp_sub, h2, div_self']) him))

/-- The points near the two circles are not in the hole. -/
theorem proj_notMem_hole {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : |z.re| < 1 ∨ |z.im| < 1) :
    AngleTorus.proj z ∉ centredProj '' closedBall 0 r := by
  have key : ∀ x y : ℝ, |x| < 1 → |y| ≤ 1 → Circle.exp (y + π) ≠ Circle.exp x := by
    intro x y hx hy h
    have h0 := OneHandle.eq_zero_of_exp_eq_one (y := y + π - x)
      (by rw [Circle.exp_sub, h, div_self'])
    have := abs_lt.1 hx
    have := abs_le.1 hy
    have := Real.pi_gt_three
    have := h0 (abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith
  rintro ⟨w, hw, h⟩
  have hw' := (mem_closedBall_zero_iff.1 hw).trans hr
  have h1 : Circle.exp (w + (π + π * Complex.I)).re = Circle.exp z.re := congrArg Prod.fst h
  have h2 : Circle.exp (w + (π + π * Complex.I)).im = Circle.exp z.im := congrArg Prod.snd h
  rcases hz with hz | hz
  · exact key _ _ hz ((Complex.abs_re_le_norm w).trans hw') (by simpa using h1)
  · exact key _ _ hz ((Complex.abs_im_le_norm w).trans hw') (by simpa using h2)

/-- The half turn in the plane. -/
theorem centredProj_neg (v : ℂ) : centredProj (-v) = OneHandle.halfTurn (centredProj v) := by
  have h : ∀ x : ℝ, Circle.exp (-x + π) = (Circle.exp (x + π))⁻¹ := fun x => by
    rw [← Circle.exp_neg, show -x + π = -(x + π) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
      mul_one]
  rw [OneHandle.halfTurn_apply]
  exact Prod.ext (by simpa [centredProj, AngleTorus.proj, AngleTorus.mk] using h v.re)
    (by simpa [centredProj, AngleTorus.proj, AngleTorus.mk] using h v.im)

variable {J : AngleTorus → M} {r : ℝ}

/-- Parts of the plane less than a period wide are discs of the piece. -/
theorem IsTorusPiece.isDisc (hJ : IsTorusPiece J r) {u v : ℂ} (hu : u ≠ 0) {U : Set ℂ}
    (hU : IsOpen U) (hsmall : ∀ z ∈ U, ∀ w ∈ U, |(u * z).re - (u * w).re| < 2 * π ∧
      |(u * z).im - (u * w).im| < 2 * π)
    (hout : ∀ z ∈ U, AngleTorus.proj (u * z + v) ∉ centredProj '' closedBall 0 r) :
    BP.IsDisc (fun z => J (AngleTorus.proj (u * z + v))) U := by
  set p : ℂ → AngleTorus := fun z => AngleTorus.proj (u * z + v)
  have hp : p = centredProj ∘ fun z => u * z + (v - (π + π * Complex.I)) := by
    funext z
    simp [p, centredProj, ← add_sub_assoc]
  have hd : ∀ z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p z (ContinuousLinearMap.mul ℝ ℂ u) := fun z => by
    rw [hp]
    exact (hasMFDerivAt_centredProj _).comp z
      (((ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt.add_const _).hasMFDerivAt)
  have hps : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p := by
    rw [hp]
    exact contMDiff_centredProj.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hop : IsOpen (centredProj '' closedBall 0 r)ᶜ :=
    ((isCompact_closedBall (0 : ℂ) r).image contMDiff_centredProj.continuous).isClosed.isOpen_compl
  refine ⟨hU, hJ.contMDiffOn.comp hps.contMDiffOn hout, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · have h1 := eq_of_proj_eq (hJ.injOn (hout z hz) (hout w hw) h)
      (by simpa using (hsmall z hz w hw).1)
      (by simpa using (hsmall z hz w hw).2)
    exact mul_left_cancel₀ hu (add_right_cancel h1)
  · refine BP.det_mfderiv_comp_pos (f := p) (g := J) (hd z).mdifferentiableAt
      ((hJ.contMDiffOn.contMDiffAt (hop.mem_nhds (hout z hz))).mdifferentiableAt (by simp)) ?_
      (hJ.det_pos _ (hout z hz))
    refine lt_of_lt_of_eq (b := (ContinuousLinearMap.mul ℝ ℂ u).det) ?_
      (congrArg ContinuousLinearMap.det (hd z).mfderiv).symm
    rw [det_eq_im_conj_mul]
    have : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
    simp [Complex.normSq_apply] at this ⊢
    linarith

/-- The numbers of fourth power one. -/
private theorem eq_of_pow_four {v : ℂ} (h : v ^ 4 = 1) :
    v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I := by
  have h1 : (v ^ 2 - 1) * (v ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rcases sq_eq_one_iff.1 (sub_eq_zero.1 h2) with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · have h3 : (v - Complex.I) * (v + Complex.I) = 0 := by
      linear_combination h2 - Complex.I_sq
    rcases mul_eq_zero.1 h3 with h | h
    exacts [Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h))),
      Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))]

/-- Quarter turns of the plane are turns of the torus. -/
theorem proj_mul_eq {v : ℂ} (hv : v ^ 4 = 1) {z w : ℂ}
    (h : AngleTorus.proj z = AngleTorus.proj w) :
    AngleTorus.proj (v * z) = AngleTorus.proj (v * w) := by
  have h1 : Circle.exp z.re = Circle.exp w.re := congrArg Prod.fst h
  have h2 : Circle.exp z.im = Circle.exp w.im := congrArg Prod.snd h
  rcases eq_of_pow_four hv with rfl | rfl | rfl | rfl <;>
    simp [AngleTorus.proj, Circle.exp_neg, h1, h2]

/-- A quarter turn takes a band about the real axis to one about an axis. -/
private theorem abs_turn_lt {v : ℂ} (hv : v ^ 4 = 1) {z : ℂ} {ρ : ℝ} (hz : |z.im| < ρ) :
    |(v * z).re| < ρ ∨ |(v * z).im| < ρ := by
  rcases eq_of_pow_four hv with rfl | rfl | rfl | rfl <;> simp [hz]

/-- The plane is periodic along the turned real axis. -/
private theorem proj_mul_add {v : ℂ} (hv : v ^ 4 = 1) (z : ℂ) (m : ℤ) :
    AngleTorus.proj (v * (z + (m * (2 * π) : ℝ))) = AngleTorus.proj (v * z) := by
  refine proj_mul_eq hv ?_
  have h : Circle.exp (m * (2 * π)) = 1 := Circle.exp_eq_one.2 ⟨m, rfl⟩
  simp only [AngleTorus.proj, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    add_zero, Circle.exp_add, h, mul_one]

/-- The band along one of the circles, without the crossing. -/
theorem IsTorusPiece.isDisc_band (hJ : IsTorusPiece J r) (hr : r ≤ 1) {v : ℂ} (hv : v ^ 4 = 1) :
    BP.IsDisc (fun z => J (AngleTorus.proj (v * z)))
      {z | z.re ∈ Ioo 0 (2 * π) ∧ |z.im| < 1} := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have h := hJ.isDisc (v := 0) hv0 (U := {z | z.re ∈ Ioo 0 (2 * π) ∧ |z.im| < 1})
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    (fun z hz w hw => by
      have h1 : |z.re - w.re| < 2 * π :=
        abs_lt.2 ⟨by linarith [hz.1.1, hw.1.2], by linarith [hz.1.2, hw.1.1]⟩
      have h2 : |z.im - w.im| < 2 * π := by
        have := abs_lt.1 hz.2
        have := abs_lt.1 hw.2
        have := Real.pi_gt_three
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have h3 : |-z.re + w.re| < 2 * π := by rwa [neg_add_eq_sub, abs_sub_comm]
      have h4 : |-z.im + w.im| < 2 * π := by rwa [neg_add_eq_sub, abs_sub_comm]
      rcases eq_of_pow_four hv with rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4])
    fun z hz => by
      rw [add_zero]
      exact proj_notMem_hole hr (abs_turn_lt hv hz.2)
  simpa using h

/-- **Along one circle.**  A diffeomorphism that is a turn near the crossing and keeps one of the
circles is isotopic, with support off the crossing, to one that is the turn near the circle. -/
theorem IsTorusPiece.exists_turn_near_circle [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M]
    (hJ : IsTorusPiece J r) (hr : r ≤ 1) {u σ : ℂ} (hu : u ^ 4 = 1) (hσ : σ = 1 ∨ σ = -1)
    (f : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M)
    (hf : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ z : ℂ, ‖z‖ < ε → f (J (AngleTorus.proj z)) = J (AngleTorus.proj (σ * z)))
    (hkeep : ∀ x : ℝ, ∃ t : ℝ, f (J (AngleTorus.proj (u * x))) = J (AngleTorus.proj (u * t))) :
    ∃ η ∈ Ioo 0 π, ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
      ((fun z => J (AngleTorus.proj (σ * u * z))) ''
        {z | z.re ∈ Icc η (2 * π - η) ∧ |z.im| < 1})ᶜ, ∃ ρ > 0, ∀ z : ℂ, |z.im| < ρ →
          A.map 1 (f (J (AngleTorus.proj (u * z)))) = J (AngleTorus.proj (σ * u * z)) := by
  have hσ4 : σ ^ 4 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσu : (σ * u) ^ 4 = 1 := by rw [mul_pow, hσ4, hu, one_mul]
  have hun : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu (by norm_num)
  have hnear : ∀ z : ℂ, ‖z‖ < ε →
      f (J (AngleTorus.proj (u * z))) = J (AngleTorus.proj (σ * u * z)) := fun z hz => by
    rw [h0 _ (by rwa [norm_mul, hun, one_mul]), mul_assoc]
  -- two points of a band with one image
  have hinj : ∀ v : ℂ, v ^ 4 = 1 → ∀ z w : ℂ, |z.im| < 1 → |w.im| < 1 →
      J (AngleTorus.proj (v * z)) = J (AngleTorus.proj (v * w)) →
        AngleTorus.proj z = AngleTorus.proj w := fun v hv z w hz hw h => by
    have h1 := proj_mul_eq (v := v ^ 3) (by rw [← pow_mul, mul_comm, pow_mul, hv, one_pow])
      (hJ.injOn (proj_notMem_hole hr (abs_turn_lt hv hz))
        (proj_notMem_hole hr (abs_turn_lt hv hw)) h)
    have h2 : v ^ 3 * v = 1 := by rw [← pow_succ, hv]
    rwa [← mul_assoc, ← mul_assoc, h2, one_mul, one_mul] at h1
  have hreal : ∀ x ∈ Ioo 0 (2 * π), ∃ y ∈ Ioo 0 (2 * π),
      f (J (AngleTorus.proj (u * x))) = J (AngleTorus.proj (σ * u * y)) := by
    intro x hx
    obtain ⟨t, ht⟩ := hkeep x
    obtain ⟨s, hs⟩ : ∃ s : ℝ, σ * s = t := by
      rcases hσ with rfl | rfl
      exacts [⟨t, one_mul _⟩, ⟨-t, by push_cast; ring⟩]
    have hy := toIcoMod_mem_Ico' Real.two_pi_pos s
    have hys := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
    set y := toIcoMod Real.two_pi_pos 0 s
    have hval : f (J (AngleTorus.proj (u * x))) = J (AngleTorus.proj (σ * u * y)) := by
      rw [ht, ← proj_mul_add hσu y (toIcoDiv Real.two_pi_pos 0 s), ← Complex.ofReal_add,
        ← zsmul_eq_mul, hys, ← hs]
      ring_nf
    refine ⟨y, ⟨hy.1.lt_of_ne fun h => ?_, hy.2⟩, hval⟩
    rw [← h, Complex.ofReal_zero, mul_zero] at hval
    have h1 : f (J (AngleTorus.proj (u * x))) = f (J (AngleTorus.proj (u * 0))) := by
      rw [hval, hnear 0 (by simpa using hε), mul_zero]
    have h2 := eq_of_proj_eq (hinj u hu x 0 (by simp) (by simp) (f.injective h1))
      (by simpa [abs_of_pos hx.1] using hx.2) (by simp [Real.pi_pos])
    exact hx.1.ne' (by exact_mod_cast h2)
  have hper : ∀ v : ℂ, v ^ 4 = 1 → ∀ z : ℂ,
      AngleTorus.proj (v * (z - (2 * π : ℝ))) = AngleTorus.proj (v * z) := fun v hv z => by
    rw [← proj_mul_add hv z (-1)]
    push_cast
    ring_nf
  obtain ⟨K, hK, hKS, A, hA⟩ := exists_turn_near_edge (hJ.isDisc_band hr hu)
    (hJ.isDisc_band hr hσu) Real.two_pi_pos (fun x hx => by simpa using hx) f hf hreal hε
    (fun z _ hz => by
      rcases hz with hz | hz
      · exact hnear z (by simpa using hz)
      · have h1 := hnear (z - (2 * π : ℝ)) (by rwa [dist_eq_norm] at hz)
        rwa [hper u hu, hper _ hσu] at h1)
  -- the support keeps a distance from the crossing
  obtain ⟨η, hη, hKη⟩ : ∃ η ∈ Ioo 0 π, K ⊆ {z | z.re ∈ Icc η (2 * π - η) ∧ |z.im| < 1} := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, ⟨one_pos, by linarith [Real.pi_gt_three]⟩, empty_subset _⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne (f := fun z : ℂ => min z.re (2 * π - z.re))
      (by fun_prop)
    have h1 : 0 < min z₀.re (2 * π - z₀.re) :=
      lt_min (hKS hz₀).2.1 (sub_pos.2 (hKS hz₀).2.2)
    refine ⟨min (min z₀.re (2 * π - z₀.re)) 1, ⟨lt_min h1 one_pos,
      (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])⟩, fun z hz => ⟨?_, (hKS hz).1.2⟩⟩
    have h2 := (min_le_left _ 1).trans (isMinOn_iff.1 hmin z hz)
    exact ⟨h2.trans (min_le_left _ _), by linarith [h2.trans (min_le_right _ _)]⟩
  refine ⟨η, hη, A.restrict (compl_subset_compl.2 (image_mono hKη)), ?_⟩
  show ∃ ρ > 0, ∀ z : ℂ, |z.im| < ρ →
    A.map 1 (f (J (AngleTorus.proj (u * z)))) = J (AngleTorus.proj (σ * u * z))
  have hcross : ∀ z : ℂ, ‖z‖ < min ε (min η 1) →
      A.map 1 (f (J (AngleTorus.proj (u * z)))) = J (AngleTorus.proj (σ * u * z)) := fun z hz => by
    rw [hnear z (hz.trans_le (min_le_left _ _))]
    refine A.map_eq_self 1 _ ?_
    rintro ⟨k, hk, h⟩
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hKη hk
    have hzη := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : Circle.exp k.re = Circle.exp z.re := congrArg Prod.fst (hinj _ hσu k z hk3
      ((Complex.abs_im_le_norm z).trans_lt (hz.trans_le ((min_le_right _ _).trans
        (min_le_right _ _)))) h)
    have h2 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hzη)
    have h3 := OneHandle.eq_zero_of_exp_eq_one (y := k.re - z.re)
      (by rw [Circle.exp_sub, h1, div_self']) (abs_lt.2 ⟨by linarith [hη.1, Real.pi_pos],
        by linarith⟩)
    linarith
  have hG : {z : ℂ | A.map 1 (f (J (AngleTorus.proj (u * z)))) = J (AngleTorus.proj (σ * u * z))} ∈
      𝓝ˢ ((fun x : ℝ => (x : ℂ)) '' Icc 0 (2 * π)) := by
    rw [mem_nhdsSet_iff_forall]
    rintro _ ⟨x, hx, rfl⟩
    have hδ : 0 < min ε (min η 1) := lt_min hε (lt_min hη.1 one_pos)
    rcases hx.1.eq_or_lt with rfl | h1
    · filter_upwards [Metric.ball_mem_nhds ((0 : ℝ) : ℂ) hδ] with z hz
      exact hcross z (by simpa using hz)
    rcases hx.2.eq_or_lt with rfl | h2
    · filter_upwards [Metric.ball_mem_nhds ((2 * π : ℝ) : ℂ) hδ] with z hz
      have h3 := hcross (z - (2 * π : ℝ)) (by rwa [mem_ball, dist_eq_norm] at hz)
      rwa [hper u hu, hper _ hσu] at h3
    · exact hA x ⟨h1, h2⟩
  obtain ⟨ρ, hρ, hρG⟩ := (hasBasis_nhdsSet_thickening
    (isCompact_Icc.image Complex.continuous_ofReal)).mem_iff.1 hG
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  have hy := toIcoMod_mem_Ico' Real.two_pi_pos z.re
  have hys := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 z.re
  set y := toIcoMod Real.two_pi_pos 0 z.re
  set k := toIcoDiv Real.two_pi_pos 0 z.re
  have hz' : z = (y + z.im * Complex.I) + (k * (2 * π) : ℝ) := by
    rw [zsmul_eq_mul] at hys
    apply Complex.ext
    · simpa using hys.symm
    · simp
  have h1 := hρG (mem_thickening_iff.2 ⟨y, mem_image_of_mem _ ⟨hy.1, hy.2.le⟩,
    show dist (y + z.im * Complex.I) y < ρ by simpa [dist_eq_norm] using hz⟩)
  rw [hz', proj_mul_add hu, proj_mul_add hσu]
  exact h1

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
/-- The two circles are the images of the axes. -/
private theorem image_circles : J '' range torusLower = range (fun x : ℝ => J (AngleTorus.proj x)) ∧
    J '' range torusUpper = range fun x : ℝ => J (AngleTorus.proj (Complex.I * x)) := by
  have h1 : ∀ x : ℝ, torusLower (Circle.exp x) = AngleTorus.proj x := fun x => by
    simp [torusLower, AngleTorus.proj]
  have h2 : ∀ x : ℝ, torusUpper (Circle.exp x) = AngleTorus.proj (Complex.I * x) := fun x => by
    simp [torusUpper, AngleTorus.proj]
  constructor
  · rw [← range_comp, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun x => congrArg J (h1 x))
  · rw [← range_comp, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun x => congrArg J (h2 x))

/-- **Along both circles.**  A diffeomorphism that keeps both circles is isotopic to one that is
the identity or the half turn near them. -/
theorem IsTorusPiece.exists_turn_near_circles [RiemannSurface M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    (hJ : IsTorusPiece J r) (hr : r ≤ 1) (f : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M)
    (hf : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det)
    (hfl : ∀ x, f x ∈ J '' range torusLower ↔ x ∈ J '' range torusLower)
    (hfu : ∀ x, f x ∈ J '' range torusUpper ↔ x ∈ J '' range torusUpper) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
      (J '' (centredProj '' closedBall 0 r)ᶜ)ᶜ, ∃ ρ > 0, ∀ z : ℂ, |z.re| < ρ ∨ |z.im| < ρ →
        A.map 1 (f (J (AngleTorus.proj z))) = J (AngleTorus.proj (σ * z)) := by
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  set H : Set AngleTorus := (centredProj '' closedBall 0 r)ᶜ
  set C := J '' range torusLower
  set E := J '' range torusUpper
  have hCr : C = range fun x : ℝ => J (AngleTorus.proj x) := image_circles.1
  have hEr : E = range fun x : ℝ => J (AngleTorus.proj (Complex.I * x)) := image_circles.2
  have hH : ∀ z : ℂ, |z.re| < 1 ∨ |z.im| < 1 → AngleTorus.proj z ∈ H := fun z hz =>
    proj_notMem_hole hr hz
  have hmemC : ∀ z : ℂ, |z.re| < 1 ∨ |z.im| < 1 → J (AngleTorus.proj z) ∈ C →
      Circle.exp z.im = 1 := fun z hz h => by
    rw [hCr] at h
    obtain ⟨x, hx⟩ := h
    have h1 : Circle.exp (x : ℂ).im = Circle.exp z.im :=
      congrArg Prod.snd (hJ.injOn (hH x (by simp)) (hH z hz) hx)
    simpa using h1.symm
  have hmemE : ∀ z : ℂ, |z.re| < 1 ∨ |z.im| < 1 → J (AngleTorus.proj z) ∈ E →
      Circle.exp z.re = 1 := fun z hz h => by
    rw [hEr] at h
    obtain ⟨x, hx⟩ := h
    have h1 : Circle.exp (Complex.I * x).re = Circle.exp z.re :=
      congrArg Prod.fst (hJ.injOn (hH (Complex.I * x) (by simp)) (hH z hz) hx)
    simpa using h1.symm
  -- the crossing
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, |z.re| < 1 ∧ |z.im| < 1 := fun z hz =>
    ⟨(Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz),
      (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)⟩
  have hsmall : ∀ x : ℝ, |x| < 1 → Circle.exp x = 1 → x = 0 := fun x hx h =>
    OneHandle.eq_zero_of_exp_eq_one h (hx.trans (by linarith [Real.pi_gt_three]))
  have hψ : BP.IsDisc (fun z => J (AngleTorus.proj z)) (ball 0 1) := by
    have hb : ∀ x y : ℝ, |x| < 1 → |y| < 1 → |x - y| < 2 * π := fun x y hx hy =>
      (abs_sub x y).trans_lt (by linarith [Real.pi_gt_three])
    have h := hJ.isDisc (u := 1) (v := 0) one_ne_zero isOpen_ball (fun z hz w hw => by
      rw [one_mul, one_mul]
      exact ⟨hb _ _ (hlt z hz).1 (hlt w hw).1, hb _ _ (hlt z hz).2 (hlt w hw).2⟩)
      (fun z hz => by
        rw [one_mul, add_zero]
        exact hH z (Or.inl (hlt z hz).1))
    simpa using h
  obtain ⟨σ, hσ, A₀, hA₀C, hA₀E, hev⟩ := exists_turn_near_crossing hψ (mem_ball_self one_pos)
    (C := C) (E := E)
    (fun z hz => ⟨fun h => hsmall _ (hlt z hz).2 (hmemC z (Or.inr (hlt z hz).2) h), fun h => by
      rw [hCr]
      exact ⟨z.re, congrArg (fun w => J (AngleTorus.proj w)) (Complex.ext rfl h.symm)⟩⟩)
    (fun z hz => ⟨fun h => hsmall _ (hlt z hz).1 (hmemE z (Or.inl (hlt z hz).1) h), fun h => by
      rw [hEr]
      exact ⟨z.im, congrArg (fun w => J (AngleTorus.proj w))
        (Complex.ext (by simpa using h.symm) (by simp))⟩⟩)
    (fun x hx => by
      obtain ⟨t, rfl⟩ : x ∈ range fun x : ℝ => J (AngleTorus.proj x) := hCr ▸ hx.1
      have h1 := hmemE t (by simp) hx.2
      refine mem_singleton_iff.2 (congrArg J (Prod.ext ?_ rfl))
      simpa [AngleTorus.proj, AngleTorus.mk] using h1) f hf hfl hfu
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hdet : ∀ {P : Set M} (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P)
      (g : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M),
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det) → ∀ x,
        0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.trans (A.map 1)) x : ℂ →L[ℝ] ℂ).det := fun A g hg x =>
    BP.det_mfderiv_comp_pos (f := g) (g := A.map 1) (g.mdifferentiable (by simp) x)
      ((A.map 1).mdifferentiable (by simp) _) (hg x)
      (FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy A.map A.contMDiff_map A.map_zero 1 _
        (mem_univ _))
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ4 : σ ^ 4 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hrange : ∀ {η : ℝ}, η ∈ Ioo 0 π → ∀ {x y : ℝ}, x ∈ Icc η (2 * π - η) → |y| < η →
      Circle.exp x ≠ Circle.exp y := fun {η} hη {x y} hx hy h => by
    have h1 := abs_lt.1 hy
    have h2 := OneHandle.eq_zero_of_exp_eq_one (y := x - y) (by rw [Circle.exp_sub, h, div_self'])
      (abs_lt.2 ⟨by linarith [hx.1, hη.1, Real.pi_pos], by linarith [hx.2]⟩)
    linarith [hx.1]
  -- the first circle
  set f₀ := f.trans (A₀.map 1)
  obtain ⟨η₁, hη₁, A₁, ρ₁, hρ₁, h₁⟩ := hJ.exists_turn_near_circle hr (one_pow 4) hσ f₀
    (hdet A₀ f hf) hε (fun z hz => hεball z (mem_ball_zero_iff.2 hz)) (fun x => by
      have h : f₀ (J (AngleTorus.proj x)) ∈ C := (hA₀C _).2 ((hfl _).2 (hCr ▸ ⟨x, rfl⟩))
      rw [hCr] at h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by simpa using ht.symm⟩)
  set f₁ := f₀.trans (A₁.map 1)
  have hf₁ : ∀ z : ℂ, |z.im| < ρ₁ → f₁ (J (AngleTorus.proj z)) = J (AngleTorus.proj (σ * z)) :=
    fun z hz => by
      have h : f₁ (J (AngleTorus.proj (1 * z))) = J (AngleTorus.proj (σ * 1 * z)) := h₁ z hz
      rwa [one_mul, mul_one] at h
  have hA₁E : ∀ x ∈ E, A₁.map 1 x = x := fun x hx => A₁.map_eq_self 1 x (by
    rintro ⟨k, hk, rfl⟩
    have h1 := hmemE (σ * 1 * k) (abs_turn_lt (by rwa [mul_one]) hk.2) hx
    refine hrange hη₁ hk.1 (y := 0) (by simpa using hη₁.1) ?_
    rcases hσ with rfl | rfl
    · simpa using h1
    · simpa using h1)
  -- the second circle
  obtain ⟨η₂, hη₂, A₂, ρ₂, hρ₂, h₂⟩ := hJ.exists_turn_near_circle hr hI4 hσ f₁
    (hdet A₁ f₀ (hdet A₀ f hf)) hρ₁
    (fun z hz => hf₁ z ((Complex.abs_im_le_norm z).trans_lt hz)) (fun x => by
      have h : f₀ (J (AngleTorus.proj (Complex.I * x))) ∈ E :=
        (hA₀E _).2 ((hfu _).2 (hEr ▸ ⟨x, rfl⟩))
      have h' := h
      rw [← hA₁E _ h, hEr] at h'
      obtain ⟨t, ht⟩ := h'
      exact ⟨t, ht.symm⟩)
  have hA₂ : ∀ z : ℂ, |z.im| < min η₂ 1 →
      A₂.map 1 (J (AngleTorus.proj (σ * z))) = J (AngleTorus.proj (σ * z)) := fun z hz =>
    A₂.map_eq_self 1 _ (by
      rintro ⟨k, hk, h⟩
      have h1 := proj_mul_eq hσ4 (hJ.injOn
        (hH _ (abs_turn_lt (by rw [mul_pow, hσ4, hI4, one_mul]) hk.2))
        (hH _ (abs_turn_lt hσ4 (hz.trans_le (min_le_right _ _)))) h)
      rw [mul_assoc σ Complex.I, ← mul_assoc σ σ, ← mul_assoc σ σ, hσσ, one_mul, one_mul] at h1
      have h2 : Circle.exp (Complex.I * k).im = Circle.exp z.im := congrArg Prod.snd h1
      exact hrange hη₂ hk.1 (hz.trans_le (min_le_left _ _)) (by simpa using h2))
  have hsub₀ : (J '' H)ᶜ ⊆ ((fun z => J (AngleTorus.proj z)) '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hH z (Or.inl (hlt z hz).1), rfl⟩)
  have hsub : ∀ v : ℂ, v ^ 4 = 1 → ∀ η : ℝ, (J '' H)ᶜ ⊆ ((fun z => J (AngleTorus.proj (v * z))) ''
      {z | z.re ∈ Icc η (2 * π - η) ∧ |z.im| < 1})ᶜ := fun v hv η => compl_subset_compl.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hH _ (abs_turn_lt hv hz.2), rfl⟩)
  obtain ⟨B, hB⟩ := (A₀.restrict hsub₀).exists_trans (hsub (σ * 1) (by rwa [mul_one]) η₁) A₁
  obtain ⟨B', hB'⟩ := B.exists_trans
    (hsub (σ * Complex.I) (by rw [mul_pow, hσ4, hI4, one_mul]) η₂) A₂
  have hmap : ∀ x, B'.map 1 (f x) = A₂.map 1 (f₁ x) := fun x => by
    rw [(hB' _).1, (hB _).1]
    rfl
  refine ⟨σ, hσ, B', min (min ρ₁ ρ₂) (min η₂ 1), lt_min (lt_min hρ₁ hρ₂) (lt_min hη₂.1 one_pos),
    fun z hz => ?_⟩
  rw [hmap]
  rcases hz with hz | hz
  · have h := h₂ (-Complex.I * z) (by
      simpa using hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have e : Complex.I * (-Complex.I * z) = z := by
      linear_combination (-z) * Complex.I_sq
    rwa [mul_assoc σ, e] at h
  · rw [hf₁ z (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      hA₂ z (hz.trans_le (min_le_right _ _))]

/-- An isotopy carried by a diffeomorphism that fixes the same points. -/
private theorem exists_conj {P : Set M} (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P)
    (f : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M) (hf : ∀ x ∈ P, f x = x) :
    ∃ B : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P, ∀ t x, B.map t (f x) = f (A.map t x) :=
  ⟨{ map := fun t => (f.symm.trans (A.map t)).trans f
     contMDiff_map := f.contMDiff.comp (A.contMDiff_map.comp
       (contMDiff_fst.prodMk (f.symm.contMDiff.comp contMDiff_snd)))
     contMDiff_symm := f.contMDiff.comp (A.contMDiff_symm.comp
       (contMDiff_fst.prodMk (f.symm.contMDiff.comp contMDiff_snd)))
     map_zero := fun x => by
       show f (A.map 0 (f.symm x)) = x
       rw [A.map_zero, f.apply_symm_apply]
     map_eq_self := fun t x hx => by
       show f (A.map t (f.symm x)) = x
       have h : f.symm x = x := f.toEquiv.symm_apply_eq.2 (hf x hx).symm
       rw [h, A.map_eq_self t x hx, hf x hx] },
    fun t x => by
      show f (A.map t (f.symm (f x))) = _
      rw [f.symm_apply_apply]⟩

/-- **On the whole piece.**  A diffeomorphism that keeps both circles is isotopic to one that is
the identity or the half turn of the torus off any larger disc about the centre. -/
theorem IsTorusPiece.exists_turn [RiemannSurface M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    (hJ : IsTorusPiece J r) (h0 : 0 < r) (hr : r ≤ 1) {R : ℝ} (hR : r < R) {P : Set M}
    (hP : Disjoint P (J '' (centredProj '' closedBall 0 r)ᶜ)) (f : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M)
    (hf : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) (hfP : ∀ x ∈ P, f x = x)
    (hfl : ∀ x, f x ∈ J '' range torusLower ↔ x ∈ J '' range torusLower)
    (hfu : ∀ x, f x ∈ J '' range torusUpper ↔ x ∈ J '' range torusUpper) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P,
      ∀ w : ℂ, R ≤ ‖w‖ → |w.re| ≤ π → |w.im| ≤ π →
        A.map 1 (f (J (centredProj w))) = J (centredProj (σ * w)) := by
  obtain ⟨σ, hσ, A, ρ, hρ, hA⟩ := hJ.exists_turn_near_circles hr f hf hfl hfu
  obtain ⟨Θ, hΘ, hodd, hΘR⟩ := exists_blowUp (a := π - ρ) (b := π) (by linarith) h0 hR
  set U : Set ℂ := {z | r < ‖z‖ ∧ |z.re| < π ∧ |z.im| < π}
  -- near the circles
  have hnear : ∀ y : ℂ, |y.re| ≤ π → |y.im| ≤ π → π - ρ < |y.re| ∨ π - ρ < |y.im| →
      A.map 1 (f (J (centredProj y))) = J (centredProj (σ * y)) := by
    intro y h1 h2 h
    obtain ⟨z, hz, hzρ⟩ : ∃ z, AngleTorus.proj z = centredProj y ∧ (|z.re| < ρ ∨ |z.im| < ρ) := by
      have h1' := abs_le.1 h1
      have h2' := abs_le.1 h2
      have e : Circle.exp (2 * π) = 1 := Circle.exp_two_pi
      rcases h with h | h
      · rcases lt_abs.1 h with h | h
        · exact ⟨y + (π + π * Complex.I) - (2 * π : ℝ), by
            simp [AngleTorus.proj, centredProj, Circle.exp_sub, e], Or.inl (by
              simp [abs_lt]; constructor <;> linarith)⟩
        · exact ⟨y + (π + π * Complex.I), rfl, Or.inl (by
            simp [abs_lt]; constructor <;> linarith)⟩
      · rcases lt_abs.1 h with h | h
        · exact ⟨y + (π + π * Complex.I) - (2 * π : ℝ) * Complex.I, by
            simp [AngleTorus.proj, centredProj, Circle.exp_sub, e], Or.inr (by
              simp [abs_lt]; constructor <;> linarith)⟩
        · exact ⟨y + (π + π * Complex.I), rfl, Or.inr (by
            simp [abs_lt]; constructor <;> linarith)⟩
    have hσ4 : σ ^ 4 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have e : centredProj (σ * y) = AngleTorus.proj (σ * z) := by
      rw [proj_mul_eq hσ4 hz]
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul, centredProj]
      · rw [neg_one_mul, centredProj_neg, OneHandle.halfTurn_apply]
        refine Prod.ext ?_ ?_ <;>
          simp [centredProj, AngleTorus.proj, AngleTorus.mk, Circle.exp_neg]
    rw [← hz, hA z hzρ, e]
  -- the projection of the square
  have hinj : ∀ w z : ℂ, |w.re| ≤ π → |w.im| ≤ π → |z.re| < π → |z.im| < π →
      centredProj w = centredProj z → w = z := fun w z h1 h2 h3 h4 h => by
    have e := eq_of_proj_eq (z := w + (π + π * Complex.I)) (w := z + (π + π * Complex.I)) h
      (by simpa using (abs_sub w.re z.re).trans_lt (by linarith))
      (by simpa using (abs_sub w.im z.im).trans_lt (by linarith))
    exact add_right_cancel e
  have hout : ∀ w : ℂ, r < ‖w‖ → |w.re| ≤ π → |w.im| ≤ π →
      centredProj w ∉ centredProj '' closedBall 0 r := by
    rintro w hw h1 h2 ⟨z, hz, h⟩
    have hz' := (mem_closedBall_zero_iff.1 hz)
    have hπ := Real.pi_gt_three
    rw [hinj w z h1 h2 ((Complex.abs_re_le_norm z).trans_lt (by linarith))
      ((Complex.abs_im_le_norm z).trans_lt (by linarith)) h.symm] at hw
    exact absurd hw (not_lt.2 hz')
  have hQ : BP.IsDisc (fun z => J (centredProj z)) U := by
    have h := hJ.isDisc (u := 1) (v := π + π * Complex.I) one_ne_zero (U := U)
      ((isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)))
      (fun z hz w hw => by
        rw [one_mul, one_mul]
        exact ⟨(abs_sub _ _).trans_lt (by linarith [hz.2.1, hw.2.1]),
          (abs_sub _ _).trans_lt (by linarith [hz.2.2, hw.2.2])⟩)
      (fun z hz => by
        rw [one_mul]
        exact hout z hz.1 hz.2.1.le hz.2.2.le)
    simp only [one_mul] at h
    exact h
  obtain ⟨B, hB⟩ := hQ.exists_ambientIsotopy le_rfl hΘ
  have hBQ : ∀ w : ℂ, R ≤ ‖w‖ → |w.re| ≤ π → |w.im| ≤ π →
      B.map 1 (J (centredProj w)) = J (centredProj (Θ 1 w)) ∧ |(Θ 1 w).re| ≤ π ∧
        |(Θ 1 w).im| ≤ π := by
    intro w hw h1 h2
    by_cases hwU : w ∈ U
    · have h := hΘ.mapsTo 1 hwU
      exact ⟨hB 1 w hwU, h.2.1.le, h.2.2.le⟩
    · rw [hΘ.eq_of_notMem 1 hwU]
      refine ⟨B.map_eq_self 1 _ ?_, h1, h2⟩
      rintro ⟨z, hz, h⟩
      refine hwU ?_
      rw [hinj w z h1 h2 hz.2.1 hz.2.2 (hJ.injOn (hout w (hR.trans_le hw) h1 h2)
        (hout z hz.1 hz.2.1.le hz.2.2.le) h.symm)]
      exact hz
  have hPU : P ⊆ ((fun z => J (centredProj z)) '' U)ᶜ := by
    rintro x hx ⟨z, hz, rfl⟩
    exact disjoint_left.1 hP hx ⟨_, hout z hz.1 hz.2.1.le hz.2.2.le, rfl⟩
  obtain ⟨D, hD⟩ := exists_conj (B.restrict hPU) f hfP
  obtain ⟨D', hD'⟩ := D.exists_trans (fun x hx h => disjoint_left.1 hP hx h) A
  obtain ⟨F, hF⟩ := D'.exists_trans hPU B.inv
  refine ⟨σ, hσ, F, fun w hw h1 h2 => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hBQ w hw h1 h2
  have e4 : σ * Θ 1 w = Θ 1 (σ * w) := by
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, hodd]
  have e5 := (hBQ (σ * w) (by rcases hσ with rfl | rfl <;> simpa using hw)
    (by rcases hσ with rfl | rfl <;> simpa using h1)
    (by rcases hσ with rfl | rfl <;> simpa using h2)).1
  rw [(hF _).1, (hD' _).1, hD]
  show B.inv.map 1 (A.map 1 (f (B.map 1 (J (centredProj w))))) = _
  rw [e1, hnear _ e2 e3 (hΘR w hw), e4, ← e5, B.inv_map]

end FurtherProofs.FloerNaturality

end
