/-
Charts around the discs of the lower circles of a Heegaard diagram.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanCharts
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Chart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StartSetPath

/-!
# Twist charts exist

The discs along which a fan cuts the lower handlebody are round in charts. An isotopy along the rays
from the singular point of the combing moves such a disc off the unit ball of the chart at this
point. Then a thin slab around the disc is also off the other circles and off the base points of the
upper circles, and all of space can be squeezed into this slab.

## Main results

* `exists_squeeze`: space is squeezed into a slab.
* `exists_isTwistChart_of_isMeridianChart`: twist charts from charts in which a disc is round.
* `IsLooselyPresented.exists_isTwistChart`: the chart around the disc of a lower circle.
-/

open Set Metric Filter Function Topology Canon.Chartwise Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Real

namespace FurtherProofs.KuperbergFramed

/-- **Space is squeezed into a slab** around the unit disc. The cylinder of radius one around the
third axis and its inside stay what they are. -/
theorem exists_squeeze {τ : ℝ} (hτ : 0 < τ) :
    ∃ S : VecThree → ℂ × ℝ, IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ S ∧ Injective S ∧
      (∀ x, S x ∈ slab τ) ∧
      (∀ x, SignType.sign (‖(S x).1‖ - 1) = SignType.sign (‖planeCoord x‖ - 1)) ∧
      ∀ x, ‖planeCoord x‖ = 1 → x 2 = 0 → S x = (planeCoord x, 0) := by
  have hR : (0 : ℝ) < 1 + τ := by linarith
  have hR1 : 0 < (1 + τ) ^ 2 - 1 := by nlinarith
  set a : ℝ := (√((1 + τ) ^ 2 - 1))⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 * ((1 + τ) ^ 2 - 1) = 1 := by
    rw [ha, inv_pow, Real.sq_sqrt hR1.le, inv_mul_cancel₀ hR1.ne']
  let f : VecThree →L[ℝ] ℂ × ℝ := (a • planeCoord).prod (EuclideanSpace.proj 2)
  have hf : Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    have h3 : planeCoord x = 0 := (smul_eq_zero.1 (h1 : a • planeCoord x = 0)).resolve_left ha0.ne'
    rw [planeCoord_apply, Complex.ext_iff] at h3
    ext i
    fin_cases i
    exacts [h3.1, h3.2, h2]
  let A : VecThree ≃L[ℝ] ℂ × ℝ := (LinearMap.linearEquivOfInjective f.toLinearMap hf
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  let u := OpenPartialHomeomorph.univBall (0 : ℂ) (1 + τ)
  let v := OpenPartialHomeomorph.univBall (0 : ℝ) τ
  have hu (w : ℂ) : u w = ((1 + τ) * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
    simp [u, OpenPartialHomeomorph.univBall, dif_pos hR, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall, mul_assoc]
  have hut : u.target = ball 0 (1 + τ) := OpenPartialHomeomorph.univBall_target 0 hR
  have hvt : v.target = ball 0 τ := OpenPartialHomeomorph.univBall_target 0 hτ
  have hus (w : ℂ) : w ∈ u.source := by simp [u]
  have hvs (t : ℝ) : t ∈ v.source := by simp [v]
  have hnorm (x : VecThree) : ‖u (a • planeCoord x)‖ ^ 2 - 1 =
      (1 + a ^ 2 * ‖planeCoord x‖ ^ 2)⁻¹ * (‖planeCoord x‖ ^ 2 - 1) := by
    have h1 : 0 < 1 + a ^ 2 * ‖planeCoord x‖ ^ 2 := by positivity
    rw [hu, norm_smul, norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg ha0.le, mul_pow, mul_pow,
      inv_pow, mul_pow, Real.sq_sqrt h1.le]
    field_simp
    linear_combination ‖planeCoord x‖ ^ 2 * ha2
  refine ⟨fun x => (u.prod v) (A x), fun x => ?_, fun x y hxy => ?_, fun x => ?_, fun x => ?_,
    fun x hx hx2 => ?_⟩
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℝ) _ (A.toDiffeomorph.isLocalDiffeomorph x)
      (isLocalDiffeomorphAt_of_symm_contMDiffOn (u.prod v) ?_ ?_ ⟨hus _, hvs _⟩)
    · exact (OpenPartialHomeomorph.contDiff_univBall.prodMap
        OpenPartialHomeomorph.contDiff_univBall).contMDiff.contMDiffOn
    · refine ContDiffOn.contMDiffOn ?_
      rw [OpenPartialHomeomorph.prod_target, hut, hvt]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.prodMap
        OpenPartialHomeomorph.contDiffOn_univBall_symm
  · exact A.injective ((u.prod v).injOn ⟨hus _, hvs _⟩ ⟨hus _, hvs _⟩ hxy)
  · have h1 := (u.prod v).map_source (x := A x) ⟨hus _, hvs _⟩
    rw [OpenPartialHomeomorph.prod_target, hut, hvt] at h1
    exact ⟨ball_subset_closedBall h1.1, by
      simpa [abs_le] using (mem_ball_zero_iff.1 h1.2).le⟩
  · have h1 (y : ℝ) (hy : 0 ≤ y) :
        SignType.sign (y - 1) = SignType.sign (y ^ 2 - 1) := by
      rw [show y ^ 2 - 1 = (y - 1) * (y + 1) by ring, sign_mul,
        sign_pos (show 0 < y + 1 by linarith), mul_one]
    refine (h1 _ (norm_nonneg _)).trans ?_
    rw [h1 _ (norm_nonneg _)]
    refine (congrArg SignType.sign (hnorm x)).trans ?_
    rw [sign_mul, sign_pos (by positivity), one_mul]
  · have h2 : (1 + τ) * (√(1 + ‖a • planeCoord x‖ ^ 2))⁻¹ * a = 1 := by
      rw [norm_smul, hx, mul_one, Real.norm_of_nonneg ha0.le]
      have h3 : 1 + a ^ 2 = ((1 + τ) * a) ^ 2 := by linear_combination -ha2
      rw [h3, Real.sqrt_sq (by positivity)]
      field_simp
    change (u (a • planeCoord x), v (x 2)) = _
    rw [hu, smul_smul, h2, one_smul, hx2, OpenPartialHomeomorph.univBall_apply_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {h : M → ℝ} {c : Circle → M}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M} {τ : ℝ}

/-- A change of the angle, seen backwards. -/
theorem IsAngleChange.reflect {φ : ℝ → ℝ} (hφ : IsAngleChange φ) :
    IsAngleChange fun s => 2 * π - φ (2 * π - s) where
  strictMonoOn s hs t ht hst := by
    have := hφ.strictMonoOn (a := 2 * π - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (b := 2 * π - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
    linarith
  image_eq := by
    have h1 : (fun s : ℝ => 2 * π - s) '' Ioo 0 (2 * π) = Ioo 0 (2 * π) := by
      rw [image_const_sub_Ioo, sub_self, sub_zero]
    rw [← image_image (fun s => 2 * π - φ s) (fun s => 2 * π - s), h1,
      ← image_image (fun s => 2 * π - s) φ, hφ.image_eq, h1]

/-- **A disc in a meridian chart has a twist chart** in a thin slab. -/
theorem exists_isTwistChart_of_isMeridianChart (o : Manifold.Orientation (𝓡 3) M)
    (he : IsMeridianChart (fun p => -1 * h p) e) (hτ : 0 < τ) (hs : slab τ ⊆ e.source)
    (hc : IsEmbedding c) (hrim : e '' (sphere 0 1 ×ˢ {0}) = range c) :
    ∃ E, IsTwistChart o h c E ∧ range E ⊆ e '' slab τ := by
  obtain ⟨S, hS, hSi, hSs, hSn, hSr⟩ := exists_squeeze hτ
  have hcirc (z : Circle) : ((z : ℂ), (0 : ℝ)) ∈ e.source :=
    he.disc_subset ⟨mem_closedBall_zero_iff.2 z.norm_coe.le, rfl⟩
  -- the linear isometry of the plane which makes the base points and the directions agree
  obtain ⟨L, hL1, φ, hφ, hL⟩ : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, e (L 1, 0) = c 1 ∧ ∃ φ, IsAngleChange φ ∧
      ∀ s ∈ Ioo 0 (2 * π), e (L (Circle.exp s), 0) = c (Circle.exp (φ s)) := by
    obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hu1⟩ := hrim.ge (mem_range_self 1)
    obtain rfl : t = 0 := ht
    obtain ⟨U, rfl⟩ : ∃ U : Circle, (U : ℂ) = u := ⟨⟨u, hu⟩, rfl⟩
    have hcont : Continuous fun z : Circle => e (((U * z : Circle) : ℂ), 0) :=
      e.continuousOn.comp_continuous (by fun_prop) fun z => hcirc _
    have hinj : Injective fun z : Circle => e (((U * z : Circle) : ℂ), 0) := fun z w hzw =>
      mul_left_cancel (Circle.ext (congrArg Prod.fst (e.injOn (hcirc _) (hcirc _) hzw)))
    have hrange : range (fun z : Circle => e (((U * z : Circle) : ℂ), 0)) = range c := by
      rw [← hrim]
      refine subset_antisymm (range_subset_iff.2 fun z =>
        ⟨_, ⟨mem_sphere_zero_iff_norm.2 (U * z).norm_coe, mem_singleton _⟩, rfl⟩) ?_
      rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      exact ⟨U⁻¹ * ⟨w, hw⟩, congrArg (fun z : Circle => e ((z : ℂ), 0)) (mul_inv_cancel_left U _)⟩
    obtain ⟨φ, hφ, h1 | h1⟩ := exists_isAngleChange hc
      (hcont.isClosedEmbedding hinj).isEmbedding hrange (by simpa using hu1)
    · refine ⟨rotation U, by simpa using hu1, φ, hφ, fun s hs => ?_⟩
      rw [← h1 s hs, rotation_apply, Circle.coe_mul]
    · refine ⟨Complex.conjLIE.trans (rotation U), by simpa using hu1, _, hφ.reflect,
        fun s hs => ?_⟩
      rw [Manifold3.circle_exp_two_pi_sub, ← h1 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        Manifold3.circle_exp_two_pi_sub, Circle.coe_mul, Circle.coe_inv_eq_conj]
      rfl
  -- the chart up to its orientation, with the disc at the height zero
  have hSL (x : VecThree) : (L (S x).1, (S x).2) ∈ slab τ :=
    ⟨by simpa using (hSs x).1, (hSs x).2⟩
  set E : VecThree → M := fun x => e (L (S x).1, (S x).2)
  have hE : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ E := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℝ) _ (hS x)
      ((L.toContinuousLinearEquiv.prodCongr (.refl ℝ ℝ)).toDiffeomorph.isLocalDiffeomorph (S x)))
      (isLocalDiffeomorphAt_of_symm_contMDiffOn e he.contMDiffOn he.contMDiffOn_symm (hs (hSL x)))
  have hEi : Injective E := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (e.injOn (hs (hSL x)) (hs (hSL y)) hxy)
    exact hSi (Prod.ext (L.injective h1) h2)
  have hEh (x : VecThree) : SignType.sign (h (E x)) = SignType.sign (‖planeCoord x‖ - 1) := by
    rw [← hSn, ← L.norm_map]
    have h1 := he.pos_iff _ (hs (hSL x))
    have h2 := he.eq_zero_iff _ (hs (hSL x))
    rw [neg_one_mul] at h1 h2
    rcases lt_trichotomy (h (E x)) 0 with h3 | h3 | h3
    · rw [sign_neg h3, sign_neg (sub_neg.2 (h1.1 (neg_pos.2 h3)))]
    · rw [h3, sign_zero, sub_eq_zero.2 (h2.1 (neg_eq_zero.2 h3)), sign_zero]
    · have h4 : 1 < ‖L (S x).1‖ := lt_of_le_of_ne
        (not_lt.1 fun h4 => (neg_pos.1 (h1.2 h4)).not_gt h3)
        fun h4 => h3.ne' (neg_eq_zero.1 (h2.2 h4.symm))
      rw [sign_pos h3, sign_pos (sub_pos.2 h4)]
  have hEr (x : VecThree) (hx : ‖planeCoord x‖ = 1) (hx2 : x 2 = 0) :
      E x = e (L (planeCoord x), 0) := by
    simp only [E, hSr x hx hx2]
  have hpres : ∀ o' : Manifold.Orientation (𝓡 3) M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' E 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' E := fun o' h1 v =>
    h1.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
      (fun v _ => hE v) (mem_univ 0) (mem_univ v)
  obtain ⟨E₁, hE₁, hE₁i, hE₁o, hE₁x⟩ : ∃ E₁ : VecThree → M, ContMDiff (𝓡 3) (𝓡 3) ∞ E₁ ∧
      Injective E₁ ∧ (Manifold.Orientation.euclidean 3).Preserves o E₁ ∧ ∀ x, E₁ x ∈ e '' slab τ ∧
        SignType.sign (h (E₁ x)) = SignType.sign (‖planeCoord x‖ - 1) ∧
        (‖planeCoord x‖ = 1 → x 2 = 0 → E₁ x = e (L (planeCoord x), 0)) := by
    rcases Manifold.Orientation.preservesAt_or_neg (.euclidean 3) o
      ((hE 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
    · exact ⟨E, hE.contMDiff, hEi, hpres o h1, fun x => ⟨⟨_, hSL x, rfl⟩, hEh x, hEr x⟩⟩
    · let R := (Submodule.span ℝ {(EuclideanSpace.single 2 1 : VecThree)})ᗮ.reflection
      have hR (v : VecThree) : planeCoord (R v) = planeCoord v ∧ R v 2 = -v 2 := by
        simp [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
          planeCoord_apply, EuclideanSpace.inner_single_left]
        ring
      refine ⟨E ∘ R, hE.contMDiff.comp R.toContinuousLinearEquiv.contDiff.contMDiff,
        hEi.comp R.injective, fun v => ?_, fun x => ⟨⟨_, hSL (R x), rfl⟩, ?_, fun hx hx2 => ?_⟩⟩
      · exact (Manifold.Orientation.preservesAt_neg_left_iff.2 (hpres (-o) h1 (R v))).comp
          (Manifold.Orientation.euclidean_reverses_reflection (EuclideanSpace.single 2 1) (by simp)
            v) (hE.contMDiff.mdifferentiableAt (by simp))
          (R.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)
      · rw [← (hR x).1]
        exact hEh _
      · rw [← (hR x).1]
        exact hEr _ (by rwa [(hR x).1]) (by rw [(hR x).2, hx2, neg_zero])
  have hv (x : VecThree) : planeCoord (!₂[0, 0, 2] + x) = planeCoord x := by
    simp [planeCoord_apply]
  have hpt (s : ℝ) : E₁ (!₂[0, 0, 2] + !₂[Real.cos s, Real.sin s, -2]) =
      e (L (Circle.exp s), 0) := by
    have h1 : planeCoord (!₂[0, 0, 2] + !₂[Real.cos s, Real.sin s, -2]) = Circle.exp s := by
      rw [hv, planeCoord_apply, Circle.coe_exp, Complex.exp_mul_I]
      apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [(hE₁x _).2.2 (by rw [h1, Circle.norm_coe]) (by simp), h1]
  have hadd : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : VecThree => !₂[0, 0, 2] + x :=
    (contDiff_const.add contDiff_id).contMDiff
  refine ⟨fun x => E₁ (!₂[0, 0, 2] + x), ⟨hE₁.comp hadd, hE₁i.comp (add_right_injective _),
    fun x => (hE₁o _).comp (Manifold.Orientation.euclidean_preserves_add_left _ x)
      (hE₁.mdifferentiableAt (by simp)) (hadd.mdifferentiableAt (by simp)),
    fun x => hv x ▸ (hE₁x _).2.1, ?_, φ, hφ, fun s hs => ?_⟩,
    range_subset_iff.2 fun x => (hE₁x _).1⟩
  · have h1 := hpt 0
    rwa [Real.cos_zero, Real.sin_zero, Circle.exp_zero, Circle.coe_one, hL1] at h1
  · exact (hpt s).trans (hL s hs)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A meridian chart followed by a diffeomorphism which keeps the surface and its sides. -/
theorem isMeridianChart_transHomeomorph {k : M → ℝ} (he : IsMeridianChart k e)
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hφ : ∀ p, SignType.sign (k (φ p)) = SignType.sign (k p)) :
    IsMeridianChart k (e.transHomeomorph φ.toHomeomorph) where
  contMDiffOn := φ.contMDiff.comp_contMDiffOn he.contMDiffOn
  contMDiffOn_symm := he.contMDiffOn_symm.comp φ.symm.contMDiff.contMDiffOn fun p hp => hp
  disc_subset := he.disc_subset
  pos_iff p hp := by
    rw [← he.pos_iff p hp, ← sign_eq_one_iff, ← sign_eq_one_iff, ← hφ (e p)]
    rfl
  eq_zero_iff p hp := by
    rw [← he.eq_zero_iff p hp, ← sign_eq_zero_iff, ← sign_eq_zero_iff (a := k (e p)), ← hφ (e p)]
    rfl

variable [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {α β : Fin g → Circle → M}
  {χ : VecThree → M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The disc of a lower circle has a twist chart** which is off the other lower circles, the base
points of the upper circles and the ball around the singular point of the combing. -/
theorem IsLooselyPresented.exists_isTwistChart (hF : IsLooselyPresented o F h α β χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hD : Manifold3.IsHeegaardDiagram g {p | h p ≤ 0} {p | 0 ≤ h p} α β) (i₀ : Fin g)
    (hβα : ∀ j z, α i₀ z ≠ β j 1) :
    ∃ E, IsTwistChart o h (α i₀) E ∧ (∀ i ≠ i₀, ∀ z, α i z ∉ range E) ∧
      (∀ j, β j 1 ∉ range E) ∧ ∀ v, ‖v‖ ≤ 1 → χ v ∉ range E := by
  have hα0 (i : Fin g) (z : Circle) : h (α i z) = 0 :=
    le_antisymm (hD.lower_subset i ⟨z, rfl⟩).1 (hD.lower_subset i ⟨z, rfl⟩).2
  have hβ0 (i : Fin g) (z : Circle) : h (β i z) = 0 :=
    le_antisymm (hD.upper_subset i ⟨z, rfl⟩).1 (hD.upper_subset i ⟨z, rfl⟩).2
  obtain ⟨hχs, hχi, hχo, hχh⟩ := hF.chart
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := hχo.isLocalDiffeomorph hχs
  obtain ⟨G, Θ, ⟨_, _, K, _, _, rfl, hK⟩, hΘ⟩ := hF.lower
  obtain ⟨e, he, heα, -, heχ, -⟩ := exists_fanCharts (.inr rfl) (hK 1).1 hh hreg hF.chart
    (fun v hv i z => (hF.off v hv i z).1) hΘ
  have hdisc : IsClosed (meridianDisc (e i₀)) := (((isCompact_closedBall _ _).prod
    isCompact_singleton).image_of_continuousOn ((e i₀).continuousOn.mono
      (he i₀).disc_subset)).isClosed
  -- a small ball of the chart off the disc, and a large one off the circle
  obtain ⟨c, hc, hc1, hcD⟩ : ∃ c > 0, c ≤ 1 ∧ ∀ v, ‖v‖ ≤ c → χ v ∉ meridianDisc (e i₀) := by
    have h0 : χ 0 ∉ meridianDisc (e i₀) := disjoint_left.1 (heχ i₀)
      ⟨0, zero_mem_startBall (.inr rfl), rfl⟩
    obtain ⟨c, hc, hcD⟩ := nhds_basis_closedBall.mem_iff.1
      (hχs.continuous.continuousAt.preimage_mem_nhds (hdisc.isOpen_compl.mem_nhds h0))
    exact ⟨min c 1, lt_min hc one_pos, min_le_right _ _, fun v hv =>
      hcD (mem_closedBall_zero_iff.2 (hv.trans (min_le_left _ _)))⟩
  obtain ⟨R, hR, hRα⟩ : ∃ R > 1, ∀ v, ‖v‖ ≤ R → χ v ∉ range (α i₀) := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : VecThree) 1).exists_cthickening_subset_open
      ((isCompact_range (hD.lower_isEmbedding i₀).continuous).isClosed.isOpen_compl.preimage
        hχs.continuous) fun v hv ⟨z, hz⟩ => (hF.off v (mem_closedBall_zero_iff.1 hv) i₀ z).1 hz.symm
    rw [cthickening_closedBall hδ.le zero_le_one] at hsub
    exact ⟨δ + 1, by linarith, fun v hv => hsub (mem_closedBall_zero_iff.2 hv)⟩
  obtain ⟨Ψ, -, -, hfix, hray, hin⟩ := exists_chartShrink hloc hχi hc hc1 one_pos hR
  have hside (p : M) : SignType.sign (-1 * h ((Ψ 1).symm p)) = SignType.sign (-1 * h p) := by
    obtain ⟨q, rfl⟩ : ∃ q, Ψ 1 q = p := (Ψ 1).surjective p
    rw [Diffeomorph.symm_apply_apply, sign_mul, sign_mul]
    by_cases hq : q ∈ χ '' closedBall 0 R
    · obtain ⟨v, -, rfl⟩ := hq
      obtain ⟨a, ha, h1⟩ := hray 1 v
      rw [h1, hχh, hχh, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos ha, one_mul]
    · rw [hfix 1 q hq]
  have hrim (z : Circle) : (Ψ 1).symm (α i₀ z) = α i₀ z := by
    refine (Ψ 1).injective (((Ψ 1).apply_symm_apply _).trans (hfix 1 _ ?_).symm)
    rintro ⟨v, hv, h1⟩
    exact hRα v (mem_closedBall_zero_iff.1 hv) ⟨z, h1.symm⟩
  -- the chart of the moved disc
  set e' := (e i₀).transHomeomorph (Ψ 1).symm.toHomeomorph
  have he' : IsMeridianChart (fun p => -1 * h p) e' :=
    isMeridianChart_transHomeomorph (he i₀) (Ψ 1).symm hside
  have he'α : e' '' (sphere 0 1 ×ˢ {0}) = range (α i₀) := by
    have h1 : e' '' (sphere 0 1 ×ˢ {0}) = (Ψ 1).symm '' range (α i₀) := by
      rw [← heα, image_image]
      rfl
    rw [h1, ← range_comp]
    exact congrArg range (funext hrim)
  have hzero : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), h (e' p) = 0 → e' p ∈ range (α i₀) :=
    fun p hp h0 => he'α ▸ ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((he'.eq_zero_iff p
      (he'.disc_subset hp)).1 (by rw [h0, mul_zero])), hp.2⟩, rfl⟩
  have hK : IsClosed ((⋃ i ∈ {i | i ≠ i₀}, range (α i)) ∪ range (fun j => β j 1) ∪
      χ '' closedBall 0 1) :=
    (((Set.toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_range (hD.lower_isEmbedding i).continuous).isClosed).union
        (Set.finite_range _).isClosed).union
          ((isCompact_closedBall _ _).image hχs.continuous).isClosed
  obtain ⟨τ, hτ, hτU⟩ := exists_slab_subset (e'.isOpen_inter_preimage hK.isOpen_compl)
    fun p hp => ⟨he'.disc_subset hp, by
      rintro ((h1 | h1) | h1)
      · obtain ⟨i, hi, z, hz⟩ := mem_iUnion₂.1 h1
        exact disjoint_left.1 (hD.lower_disjoint hi) ⟨z, hz⟩ (hzero p hp (hz ▸ hα0 i z))
      · obtain ⟨j, hj⟩ := h1
        obtain ⟨z, hz⟩ := hzero p hp (hj ▸ hβ0 j 1)
        exact hβα j z (hz.trans hj.symm)
      · obtain ⟨v, hv, h2⟩ := h1
        have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
        refine hcD (c • v) ?_ ⟨p, hp, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg hc.le]
          exact mul_le_of_le_one_right hc.le hv1
        · rw [← hin v hv1, h2]
          exact ((Ψ 1).apply_symm_apply _).symm⟩
  obtain ⟨E, hE, hEτ⟩ := exists_isTwistChart_of_isMeridianChart o he' hτ
    ((hτU τ le_rfl).trans inter_subset_left) (hD.lower_isEmbedding i₀) he'α
  have hEK : ∀ x ∈ range E, x ∉ (⋃ i ∈ {i | i ≠ i₀}, range (α i)) ∪ range (fun j => β j 1) ∪
      χ '' closedBall 0 1 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hEτ hx
    exact (hτU τ le_rfl hp).2
  exact ⟨E, hE, fun i hi z hz => hEK _ hz (.inl (.inl (mem_biUnion hi ⟨z, rfl⟩))),
    fun j hj => hEK _ hj (.inl (.inr ⟨j, rfl⟩)),
    fun v hv hz => hEK _ hz (.inr ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)⟩

end FurtherProofs.KuperbergFramed
