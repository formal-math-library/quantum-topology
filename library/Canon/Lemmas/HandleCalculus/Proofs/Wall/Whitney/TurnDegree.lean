/-
Turning changes the winding about a sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Meridian.CircleMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnedTubes
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleMapExtension

/-!
# The winding of a turned loop

A map to the circle off two spheres winds a unit number `a` of times about the first in the box
about the middle of an arc in it.  A loop turned `i` times over the middle winds `i * a` times
the degree of the multiplier more.

## Main results

* `HandleCalculus.Wall.exists_degree_sheetTurn`: the change of the winding.
-/

open Set Function Filter Topology Metric Manifold
open Jordan (dir)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {η : ℝ} {g : ℂ × ℂ → Circle}

/-- A loop in the box off the sheet winds as its normal part does. -/
private theorem degree_comp_eq (h0 : 0 < η) (hg : ContinuousOn g (turnBox (2 * η) \ sheet))
    (G : C(Circle, Circle)) (hG : ∀ w, G w = g (withNormal 0 ((η : ℂ) * w)))
    (c : C(Circle, ℂ × ℂ)) (hc : ∀ t, c t ∈ turnBox (2 * η) \ sheet) (b : C(Circle, Circle))
    (hb : ∀ t, b t = g (c t)) :
    ∀ hd : Continuous fun t => dir (normalPart (c t)),
      Circle.degree b = Circle.degree G * Circle.degree ⟨_, hd⟩ := fun hd => by
  rw [← Circle.degree_comp]
  have hne : ∀ t, normalPart (c t) ≠ 0 := fun t h => (hc t).2 (mem_sheet_iff.2 h)
  let H : unitInterval × Circle → ℂ × ℂ := fun p => withNormalL ((1 - (p.1 : ℝ)) • c p.2,
    (((1 - p.1) * ‖normalPart (c p.2)‖ + p.1 * η : ℝ) : ℂ) * dir (normalPart (c p.2)))
  have hH : Continuous H := withNormalL.continuous.comp <| Continuous.prodMk (by fun_prop)
    ((Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun p : unitInterval × Circle =>
      (1 - (p.1 : ℝ)) * ‖normalPart (c p.2)‖ + p.1 * η))).mul
      (continuous_subtype_val.comp (hd.comp continuous_snd)))
  have hmem : ∀ p, H p ∈ turnBox (2 * η) \ sheet := fun p => by
    obtain ⟨hre, hgauge⟩ := (hc p.2).1
    have hn := norm_pos_iff.2 (hne p.2)
    have hn2 : ‖normalPart (c p.2)‖ < 2 * η := (le_max_left _ _).trans_lt hgauge
    have hs : |(c p.2).2.re| < 2 * η := (le_max_right _ _).trans_lt hgauge
    have ht0 := p.1.2.1
    have ht1 := p.1.2.2
    have hpos : 0 < (1 - (p.1 : ℝ)) * ‖normalPart (c p.2)‖ + p.1 * η := by
      rcases ht1.lt_or_eq with h | h
      · nlinarith [mul_pos (sub_pos.2 h) hn, mul_nonneg ht0 h0.le]
      · rw [h]; linarith
    have hN : ‖normalPart (H p)‖ = (1 - (p.1 : ℝ)) * ‖normalPart (c p.2)‖ + p.1 * η := by
      simp only [H, withNormalL_apply]
      rw [normalPart_withNormal, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
    refine ⟨⟨?_, max_lt ?_ ?_⟩, fun h => ?_⟩
    · show |((1 - (p.1 : ℝ)) • (c p.2).1).re| ≤ 1 / 4
      rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hre
    · rw [hN]
      rcases ht1.lt_or_eq with h | h
      · nlinarith [mul_lt_mul_of_pos_left hn2 (sub_pos.2 h)]
      · rw [h]; linarith
    · show |((1 - (p.1 : ℝ)) • (c p.2).2).re| < 2 * η
      rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt hs
    · rw [mem_sheet_iff.1 h, norm_zero] at hN
      exact hpos.ne hN
  refine Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p => g (H p)
    continuous_toFun := hg.comp_continuous hH hmem
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_ }⟩
  · rw [hb]
    congr 1
    simp [H, withNormalL_apply, Jordan.norm_mul_dir (hne t), withNormal_normalPart]
  · simp [H, withNormalL_apply, hG]

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- A small meridian of the first sphere read in coordinates. -/
private theorem exists_meridianLoop (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ) {ε : ℤ}
    (hw : ∀ (x : S2) (r : ℝ), 0 < r →
      (∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ r → F (x, w) ∉ sphereCore F') →
        Circle.winding (fun z => f (F (x, planeVector z))) 0 r = ε)
    {Θ : ℂ × ℂ → M.carrier} (hΘ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ 0)
    {O : Set (ℂ × ℂ)} (hO : O ∈ 𝓝 0) (h0 : Θ 0 ∈ sphereCore F) (h0' : Θ 0 ∉ sphereCore F') :
    ∃ μ : C(Circle, ℂ × ℂ), (∀ t, μ t ∈ O ∧ Θ (μ t) ∉ sphereCore F) ∧
      ∀ b : C(Circle, Circle), (∀ t, b t = f (Θ (μ t))) → Circle.degree b = ε := by
  obtain ⟨Φ, h0Φ, heq⟩ := hΘ
  obtain ⟨q, hq, hqe⟩ := id h0
  obtain ⟨x, w₀⟩ := q
  obtain rfl : w₀ = 0 := hq
  have hcl : IsClosed (sphereCore F') := by
    rw [show sphereCore F' = range fun y : S2 => F' (y, 0) by
      ext z
      exact ⟨fun ⟨⟨y, w⟩, (hw : w = 0), hy⟩ => ⟨y, by rw [← hy, hw]⟩,
        fun ⟨y, hy⟩ => ⟨(y, 0), rfl, hy⟩⟩]
    exact (isCompact_range (hF'.isLocalDiffeomorph.contMDiff.continuous.comp
      (Continuous.prodMk_left 0))).isClosed
  have hcF : Continuous fun w : ℂ => F (x, planeVector w) :=
    hF.isLocalDiffeomorph.contMDiff.continuous.comp
      ((Continuous.prodMk_right x).comp planeVector.continuous)
  have hx : F (x, planeVector 0) = Θ 0 := by rw [map_zero]; exact hqe
  have hΘ0 : Θ 0 = Φ 0 := heq h0Φ
  have hnhd : ∀ᶠ w in 𝓝 (0 : ℂ), F (x, planeVector w) ∈ Φ.target ∧
      F (x, planeVector w) ∉ sphereCore F' ∧ Φ.symm (F (x, planeVector w)) ∈ O := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), F (x, planeVector w) ∈ Φ.target :=
      (hcF.tendsto 0).eventually (Φ.open_target.mem_nhds (by
        rw [hx, hΘ0]; exact Φ.map_source h0Φ))
    refine h1.and (((hcF.tendsto 0).eventually (hcl.isOpen_compl.mem_nhds (by
      rwa [hx]))).and ?_)
    have hc : ContinuousAt Φ.symm (F (x, planeVector 0)) :=
      (Φ.contMDiffOn_invFun.continuousOn).continuousAt (Φ.open_target.mem_nhds (by
        rw [hx, hΘ0]; exact Φ.map_source h0Φ))
    have h00 : Φ.symm (F (x, planeVector 0)) = 0 := by
      rw [hx, hΘ0]; exact Φ.left_inv h0Φ
    exact (ContinuousAt.comp (g := Φ.symm) (f := fun w : ℂ => F (x, planeVector w)) hc
      hcF.continuousAt).eventually (by rwa [comp_apply, h00])
  obtain ⟨r, hr, hrmem⟩ := nhds_basis_closedBall.eventually_iff.1 hnhd
  have hmem : ∀ t : Circle, _ := fun t => hrmem (x := (r : ℂ) * t) (mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]))
  let μ : C(Circle, ℂ × ℂ) := ⟨fun t => Φ.symm (F (x, planeVector ((r : ℂ) * t))),
    Φ.contMDiffOn_invFun.continuousOn.comp_continuous (hcF.comp (by fun_prop))
      fun t => (hmem t).1⟩
  have hμ : ∀ t : Circle, Θ (μ t) = F (x, planeVector ((r : ℂ) * t)) := fun t => by
    exact (heq (Φ.map_target (hmem t).1)).trans (Φ.right_inv (hmem t).1)
  have hoff : ∀ t : Circle, F (x, planeVector ((r : ℂ) * t)) ∉ sphereCore F := fun t => by
    rintro ⟨q, (hq : q.2 = 0), he⟩
    have h3 : planeVector ((r : ℂ) * t) = 0 := (congrArg Prod.snd (hF.injective he)).symm.trans hq
    rw [map_eq_zero_iff _ planeVector.injective] at h3
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero t) h3
  refine ⟨μ, fun t => ⟨(hmem t).2.2, hμ t ▸ hoff t⟩, fun b hb => ?_⟩
  have hdisc : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ r → F (x, w) ∉ sphereCore F' := fun w hw => by
    obtain ⟨w', rfl⟩ := planeVector.surjective w
    rw [planeVector.norm_map] at hw
    exact (hrmem (mem_closedBall_zero_iff.2 hw)).2.1
  rw [← hw x r hr hdisc, Circle.winding_eq_degree hr.le
    (show ContinuousOn (fun z => f (F (x, planeVector z))) (sphere 0 r) from
      hf.comp hcF.continuousOn ?_)]
  · congr 1
    ext t
    simp [hb, hμ]
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine fun h => h.elim ?_ (hdisc _ (by rw [planeVector.norm_map, hz]))
    rintro ⟨q, (hq : q.2 = 0), he⟩
    have h2 := congrArg Prod.snd (hF.injective he)
    have h3 : planeVector z = 0 := h2.symm.trans hq
    rw [← planeVector.norm_map, h3, norm_zero] at hz
    exact hr.ne hz

/-- **A loop turned `i` times winds `i * a` times the degree of the multiplier more.** -/
theorem exists_degree_sheetTurn (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ) {ε : ℤˣ}
    (hw : ∀ (x : S2) (r : ℝ), 0 < r →
      (∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ r → F (x, w) ∉ sphereCore F') →
        Circle.winding (fun z => f (F (x, planeVector z))) 0 r = ε)
    {p q : S2} {Θ : ℂ × ℂ → M.carrier} {N : Set (ℂ × ℂ)} (hm : IsWhitneyModel F F' p q Θ N)
    (h0 : 0 < η) (h8 : η ≤ 1 / 8) (hbox : turnBox (2 * η) ⊆ N) :
    ∃ a : ℤˣ, ∀ (i : ℤ) (c : C(Circle, ℂ × ℂ)), (∀ t, c t ∉ sheet) →
      ∀ m b b' : C(Circle, Circle), (∀ t, m t = turnMultiplier η (c t)) →
        (∀ t, b t = f (Θ (c t))) → (∀ t, b' t = f (Θ (sheetTurn η i (c t)))) →
          Circle.degree b' = Circle.degree b + i * a * Circle.degree m := by
  have hoff : ∀ z ∈ turnBox (2 * η) \ sheet, Θ z ∈ (sphereCore F ∪ sphereCore F')ᶜ := by
    rintro z ⟨hz, hs⟩ (h | h)
    · exact hs ((hm.mem_core_iff z (hbox hz)).1 h)
    · exact notMem_sheet'_of_mem_turnBox (by linarith) hz ((hm.mem_core_iff' z (hbox hz)).1 h)
  have hg : ContinuousOn (fun z => f (Θ z)) (turnBox (2 * η) \ sheet) :=
    hf.comp (fun z hz => (hm.isLocalDiffeomorphAt z (hbox hz.1)).contMDiffAt.continuousAt
      |>.continuousWithinAt) hoff
  let G : C(Circle, Circle) := ⟨fun w => f (Θ (withNormalL (0, (η : ℂ) * w))),
    hg.comp_continuous (withNormalL.continuous.comp (by fun_prop)) fun w => by
      have hn : ‖normalPart (withNormalL (0, (η : ℂ) * w))‖ = η := by
        rw [withNormalL_apply, normalPart_withNormal, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_of_nonneg h0.le]
      refine ⟨⟨by simp [withNormalL_apply, withNormal], max_lt (hn.trans_lt (by linarith))
        (by simp [withNormalL_apply, withNormal]; linarith)⟩, fun h => ?_⟩
      rw [mem_sheet_iff.1 h, norm_zero] at hn
      exact h0.ne hn⟩
  have key := degree_comp_eq h0 hg G fun w => rfl
  have hdir : ∀ c : C(Circle, ℂ × ℂ), (∀ t, c t ∈ turnBox (2 * η) \ sheet) →
      Continuous fun t => dir (normalPart (c t)) := fun c hc =>
    Jordan.continuousOn_dir.comp_continuous (normalPart.continuous.comp c.continuous)
      fun t h => (hc t).2 (mem_sheet_iff.2 h)
  -- the winding about the sphere is a unit
  have hz0 : (0 : ℂ × ℂ) ∈ turnBox (2 * η) :=
    ⟨by simp, (turnGauge_eq_zero (by simp [sheet]) (by simp)).trans_lt (by linarith)⟩
  obtain ⟨μ, hμ, hμd⟩ := exists_meridianLoop hF hF' hf hw (hm.isLocalDiffeomorphAt 0 (hbox hz0))
    (O := {z | |z.1.re| < 1 / 4} ∩ {z | turnGauge z < 2 * η})
    (((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_turnGauge continuous_const)).mem_nhds ⟨by simp, hz0.2⟩)
    ((hm.mem_core_iff 0 (hbox hz0)).2 (by simp [sheet]))
    fun h => notMem_sheet'_of_mem_turnBox (by linarith) hz0 ((hm.mem_core_iff' 0 (hbox hz0)).1 h)
  have hμ' : ∀ t, μ t ∈ turnBox (2 * η) \ sheet := fun t =>
    have hb : μ t ∈ turnBox (2 * η) :=
      ⟨(show |(μ t).1.re| < 1 / 4 from (hμ t).1.1).le, (hμ t).1.2⟩
    ⟨hb, fun h => (hμ t).2 ((hm.mem_core_iff _ (hbox hb)).2 h)⟩
  let bμ : C(Circle, Circle) := ⟨fun t => f (Θ (μ t)), hg.comp_continuous μ.continuous hμ'⟩
  have hunit : IsUnit (Circle.degree G) := by
    refine isUnit_of_mul_isUnit_left (y := Circle.degree ⟨_, hdir μ hμ'⟩) ?_
    rw [← key μ hμ' bμ (fun _ => rfl), hμd bμ fun _ => rfl]
    exact ε.isUnit
  refine ⟨hunit.unit, fun i c hc m b b' hm' hb hb' => ?_⟩
  rw [IsUnit.unit_spec]
  have hne : ∀ t, normalPart (c t) ≠ 0 := fun t h => hc t (mem_sheet_iff.2 h)
  -- the loop pressed into the box, and turned there
  let s : Circle → ℝ := fun t => η / max η ‖normalPart (c t)‖
  let base : Circle → ℂ × ℂ := fun t =>
    (((max (-(1 / 4)) (min (1 / 4) (c t).1.re) : ℝ) : ℂ),
      ((max (-η) (min η (c t).2.re) : ℝ) : ℂ))
  have hs : ∀ t, 0 < s t := fun t => div_pos h0 (h0.trans_le (le_max_left _ _))
  have hcs : Continuous s := continuous_const.div (by fun_prop)
    fun t => (h0.trans_le (le_max_left _ _)).ne'
  let v : C(Circle, ℂ) := ⟨fun t => (s t : ℂ) * normalPart (c t),
    (Complex.continuous_ofReal.comp hcs).mul (normalPart.continuous.comp c.continuous)⟩
  let κ : C(Circle, Circle) → C(Circle, ℂ × ℂ) := fun u =>
    ⟨fun t => withNormalL (base t, (u t : ℂ) * v t),
      withNormalL.continuous.comp ((by fun_prop : Continuous base).prodMk
        ((continuous_subtype_val.comp u.continuous).mul v.continuous))⟩
  have hκ : ∀ u t, κ u t ∈ turnBox (2 * η) \ sheet := fun u t => by
    have hN : ‖normalPart (κ u t)‖ = s t * ‖normalPart (c t)‖ := by
      simp only [κ, ContinuousMap.coe_mk, withNormalL_apply]
      rw [normalPart_withNormal, norm_mul, Circle.norm_coe, one_mul]
      simp [v, abs_of_pos (hs t)]
    refine ⟨⟨?_, max_lt ?_ ?_⟩, fun h => ?_⟩
    · show |max (-(1 / 4)) (min (1 / 4) (c t).1.re)| ≤ 1 / 4
      exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · rw [hN]
      have hM := h0.trans_le (le_max_left η ‖normalPart (c t)‖)
      have : s t * ‖normalPart (c t)‖ ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) h0.le
      linarith
    · show |max (-η) (min η (c t).2.re)| < 2 * η
      exact (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans_lt
        (by linarith)
    · rw [mem_sheet_iff.1 h, norm_zero] at hN
      exact (mul_pos (hs t) (norm_pos_iff.2 (hne t))).ne hN
  let d : C(Circle, Circle) := ⟨fun t => dir (v t), Jordan.continuousOn_dir.comp_continuous
    v.continuous fun t => mul_ne_zero (Complex.ofReal_ne_zero.2 (hs t).ne') (hne t)⟩
  have hd : ∀ u : C(Circle, Circle), ∀ e : C(Circle, Circle), (∀ t, e t = f (Θ (κ u t))) →
      Circle.degree e = Circle.degree G * (Circle.degree u + Circle.degree d) := fun u e he => by
    rw [key (κ u) (hκ u) e he (hdir _ (hκ u)), ← one_mul (Circle.degree u),
      ← one_mul (Circle.degree d), ← Circle.degree_zpow_mul_zpow]
    congr 2
    refine ContinuousMap.ext fun t => ?_
    simp only [ContinuousMap.coe_mk, κ, withNormalL_apply, d]
    rw [normalPart_withNormal, zpow_one, zpow_one]
    have hv : v t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (hs t).ne') (hne t)
    conv_lhs => rw [← Jordan.norm_mul_dir hv, ← mul_assoc, mul_comm (u t : ℂ), mul_assoc,
      ← Circle.coe_mul]
    exact Jordan.dir_ofReal_mul (norm_pos_iff.2 hv) _
  let q₁ : C(Circle, Circle) := ⟨fun t => m t ^ i, (continuous_zpow i).comp m.continuous⟩
  let q₀ : C(Circle, Circle) := ContinuousMap.const Circle 1
  let e : C(Circle, Circle) → C(Circle, Circle) := fun u =>
    ⟨fun t => f (Θ (κ u t)), hg.comp_continuous (κ u).continuous (hκ u)⟩
  -- both changes agree at every point
  have hpt : ∀ t, b' t * e q₀ t = b t * e q₁ t := fun t => by
    rcases turnMultiplier_eq_one_or η (c t) with h | h
    · have hfix : sheetTurn η i (c t) = c t := by
        rw [sheetTurn, h, one_zpow, normalLinear_one_zero]
        rfl
      rw [hb', hb, hfix]
      simp [e, κ, q₀, q₁, hm', h]
    · obtain ⟨hre, hga⟩ := h
      have hn' : ‖normalPart (c t)‖ ≤ η := ((le_max_left _ _).trans_lt hga).le
      have hs2 : |(c t).2.re| ≤ η := ((le_max_right _ _).trans_lt hga).le
      have hs1 : s t = 1 := by simp [s, max_eq_left hn', h0.ne']
      have hbase : ∀ w, withNormal (base t) w = withNormal (c t) w := fun w => by
        simp only [withNormal, base, Complex.ofReal_re]
        rw [min_eq_right (abs_le.1 hre).2, max_eq_right (abs_le.1 hre).1,
          min_eq_right (abs_le.1 hs2).2, max_eq_right (abs_le.1 hs2).1]
      rw [hb', hb, sheetTurn_apply]
      simp only [e, κ, v, q₀, q₁, ContinuousMap.coe_mk, ContinuousMap.const_apply,
        withNormalL_apply, hbase, hs1, hm', Complex.ofReal_one, one_mul, Circle.coe_one,
        withNormal_normalPart]
      exact mul_comm _ _
  have hsum := Circle.degree_zpow_mul_zpow b' (e q₀) 1 1
  have hsum' := Circle.degree_zpow_mul_zpow b (e q₁) 1 1
  have hcong : (⟨fun t => b' t ^ (1 : ℤ) * e q₀ t ^ (1 : ℤ), ((continuous_zpow 1).comp
      b'.continuous).mul ((continuous_zpow 1).comp (e q₀).continuous)⟩ : C(Circle, Circle)) =
      ⟨fun t => b t ^ (1 : ℤ) * e q₁ t ^ (1 : ℤ), ((continuous_zpow 1).comp
        b.continuous).mul ((continuous_zpow 1).comp (e q₁).continuous)⟩ :=
    ContinuousMap.ext fun t => by simpa using hpt t
  rw [hcong] at hsum
  have h₁ := hd q₁ (e q₁) fun _ => rfl
  have h₀ := hd q₀ (e q₀) fun _ => rfl
  have hq₁ : Circle.degree q₁ = i * Circle.degree m := by
    rw [← Circle.degree_zpow i, ← Circle.degree_comp]
    rfl
  rw [h₀, Circle.degree_const] at hsum
  rw [h₁, hq₁] at hsum'
  linarith [hsum.symm.trans hsum']

end HandleCalculus.Wall
