/-
The four holomorphic bigons of two great circles on the Riemann sphere, and their uniqueness.
-/
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.SphereTurns

/-!
# The holomorphic disks of Maslov index one between two great circles

The real line with `∞` and the unit circle cut the Riemann sphere into four bigons.  The bigon map
of the disk onto the upper half of the unit disc, composed with `z ↦ z`, `-z`, `-1/z`, `1/z`,
gives four holomorphic Whitney disks, two from `-1` to `1` and two from `1` to `-1`, with
multiplicity one in their own bigon and zero in the others.  A holomorphic disk of Maslov index
one is a translate of one of them: the turns at the four reference points are not negative and
add up to one, so the disk lies in one closed bigon, where the classification in the plane
applies.

## Main results

* `HeegaardFloer.SphereMaslov.hasMultiplicity_bigon`: the multiplicities of the four bigons.
* `HeegaardFloer.SphereMaslov.exists_isTranslate_bigon`: the classification.
* `HeegaardFloer.SphereMaslov.unparametrizedModuli_bigon`,
  `HeegaardFloer.SphereMaslov.unparametrizedModuli_eq_empty`: the moduli spaces of the classes of
  Maslov index one.
-/

open Set Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

open Filter (mem_of_superset)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HeegaardFloer

namespace SphereMaslov

open ModelDisk PlaneModel SphereLift

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  powerCharted power_isManifold

/-- The first power of the sphere is a smooth real manifold. -/
theorem power_isManifold_real :
    IsManifold 𝓘(ℝ, Fin 1 → ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (Fin 1 → OnePoint ℂ) :=
  FirstPower.isManifold_real

attribute [local instance] power_isManifold_real

/-- The symmetries `z ↦ z`, `-z`, `-1/z`, `1/z` of the sphere, which carry the four bigons to the
upper half of the unit disc. -/
def toBigon : Fin 4 → OnePoint ℂ → OnePoint ℂ :=
  ![id, OnePoint.map Neg.neg, fun x => OnePoint.map Neg.neg (sphereInv x), sphereInv]

/-- The four symmetries on the non-zero complex numbers. -/
def moved : Fin 4 → ℂ → ℂ := ![id, fun v => -v, fun v => -v⁻¹, fun v => v⁻¹]

/-- The corner at which the disk of a bigon starts. -/
def corner : Fin 4 → ℂ := ![-1, 1, 1, -1]

/-- The negation of the sphere is continuous. -/
theorem continuous_map_neg : Continuous (OnePoint.map (Neg.neg : ℂ → ℂ)) :=
  (Homeomorph.neg ℂ).onePointCongr.continuous

/-- The symmetries are continuous. -/
theorem continuous_toBigon (i : Fin 4) : Continuous (toBigon i) := by
  fin_cases i
  exacts [continuous_id, continuous_map_neg, continuous_map_neg.comp continuous_sphereInv,
    continuous_sphereInv]

/-- The negation and the inversion commute. -/
theorem sphereInv_map_neg (x : OnePoint ℂ) :
    sphereInv (OnePoint.map Neg.neg x) = OnePoint.map Neg.neg (sphereInv x) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [sphereInv_coe_of_ne hz, sphereInv_coe_of_ne (neg_ne_zero.2 hz), inv_neg]

/-- The negation of the sphere is an involution. -/
theorem map_neg_map_neg (x : OnePoint ℂ) :
    OnePoint.map Neg.neg (OnePoint.map Neg.neg x) = x := by
  induction x using OnePoint.rec <;> simp

/-- The four symmetries are involutions. -/
theorem toBigon_toBigon (i : Fin 4) (x : OnePoint ℂ) : toBigon i (toBigon i x) = x := by
  fin_cases i <;>
    simp [toBigon, map_neg_map_neg, sphereInv_map_neg, sphereInv_sphereInv]

/-- Inverting after a symmetry gives the opposite symmetry. -/
theorem sphereInv_toBigon (i : Fin 4) (x : OnePoint ℂ) :
    sphereInv (toBigon i x) = toBigon i.rev x := by
  fin_cases i <;> simp [toBigon, sphereInv_map_neg, sphereInv_sphereInv, Fin.rev]

/-- On a non-zero number a symmetry is given by its formula. -/
theorem toBigon_coe (i : Fin 4) {v : ℂ} (hv : v ≠ 0) :
    toBigon i (v : OnePoint ℂ) = (moved i v : OnePoint ℂ) := by
  fin_cases i <;> simp [toBigon, moved, sphereInv_coe_of_ne hv]

/-- The symmetries keep non-zero numbers away from zero. -/
theorem moved_ne_zero (i : Fin 4) {v : ℂ} (hv : v ≠ 0) : moved i v ≠ 0 := by
  fin_cases i <;> simpa [moved] using hv

/-- The formulas are involutions. -/
theorem moved_moved (i : Fin 4) (v : ℂ) : moved i (moved i v) = v := by
  fin_cases i <;> simp [moved]

/-- The imaginary part of a moved point. -/
theorem moved_offCircles (i : Fin 4) {v : ℂ} (hr : v.im ≠ 0) (hn : ‖v‖ ≠ 1) :
    (moved i v).im ≠ 0 ∧ ‖moved i v‖ ≠ 1 := by
  have hv : v ≠ 0 := fun h => hr (by simp [h])
  fin_cases i <;> simp [moved, Complex.inv_im, hr, hn, hv]

/-- A point lies in a bigon exactly when its image lies in the upper half of the unit disc. -/
theorem sameRegion_iff_moved (i : Fin 4) {v : ℂ} (hr : v.im ≠ 0) (hn : ‖v‖ ≠ 1) :
    SameRegion (regionPoint i) v ↔ 0 < (moved i v).im ∧ ‖moved i v‖ < 1 := by
  have hv : v ≠ 0 := fun h => hr (by simp [h])
  have hN : 0 < normSq v := normSq_pos.2 hv
  have h1 : ‖v‖⁻¹ < 1 ↔ 1 ≤ ‖v‖ := by
    rw [inv_lt_one₀ (norm_pos_iff.2 hv)]
    exact ⟨le_of_lt, fun h => h.lt_of_ne' hn⟩
  have h2 : v.im < 0 ↔ v.im ≤ 0 := ⟨le_of_lt, fun h => h.lt_of_ne hr⟩
  have h3 : 0 < v.im ↔ 0 ≤ v.im := ⟨le_of_lt, fun h => h.lt_of_ne' hr⟩
  have h4 : 0 < -v.im / normSq v ↔ v.im ≤ 0 := by
    rw [lt_div_iff₀ hN, zero_mul, neg_pos, h2]
  have h5 : -v.im / normSq v < 0 ↔ 0 ≤ v.im := by
    rw [div_lt_iff₀ hN, zero_mul, neg_lt_zero, h3]
  fin_cases i <;> norm_num [SameRegion, regionPoint, moved, Complex.inv_im, h1, h2, h3, h4, h5]

/-- The symmetries keep the real circle. -/
theorem toBigon_mem_realCircle (i : Fin 4) {x : OnePoint ℂ} {k : Fin 1}
    (h : x ∈ realCircle k) : toBigon i x ∈ realCircle k := by
  have hneg : ∀ {y : OnePoint ℂ}, y ∈ realCircle k → OnePoint.map Neg.neg y ∈ realCircle k := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => simpa using hy
    | coe z => simpa [coe_mem_realCircle] using coe_mem_realCircle.1 hy
  fin_cases i
  exacts [h, hneg h, hneg (sphereInv_mem_realCircle h), sphereInv_mem_realCircle h]

/-- The symmetries keep the unit circle. -/
theorem toBigon_mem_unitCircle (i : Fin 4) {x : OnePoint ℂ} {k : Fin 1}
    (h : x ∈ unitCircle k) : toBigon i x ∈ unitCircle k := by
  obtain ⟨v, hv, rfl⟩ := h
  have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hv0 : v ≠ 0 := fun h => by simp [h] at hn
  rw [toBigon_coe i hv0, coe_mem_unitCircle]
  fin_cases i <;> simp [moved, hn]

/-- A symmetry is complex differentiable in the charts of the sphere where it is in their
domain. -/
theorem differentiableAt_toBigon (i : Fin 4) (c : OnePoint ℂ) {v : ℂ}
    (h : toBigon i (v : OnePoint ℂ) ∈ (chartAt ℂ c).source) :
    DifferentiableAt ℂ (fun e : ℂ => chartAt ℂ c (toBigon i (e : OnePoint ℂ))) v := by
  have aux : ∀ j : Fin 4, toBigon j (v : OnePoint ℂ) ∈ range ((↑) : ℂ → OnePoint ℂ) →
      DifferentiableAt ℂ (fun e : ℂ => chartZero (toBigon j (e : OnePoint ℂ))) v := by
    intro j hj
    have h01 : ∀ f : ℂ → ℂ, DifferentiableAt ℂ f v →
        (∀ᶠ e in 𝓝 v, toBigon j ((e : ℂ) : OnePoint ℂ) = ((f e : ℂ) : OnePoint ℂ)) →
        DifferentiableAt ℂ (fun e : ℂ => chartZero (toBigon j (e : OnePoint ℂ))) v :=
      fun f hf hev => hf.congr_of_eventuallyEq (hev.mono fun e he => by simp [he])
    fin_cases j
    · exact h01 id differentiableAt_id (Filter.Eventually.of_forall fun e => rfl)
    · exact h01 _ differentiableAt_id.neg (Filter.Eventually.of_forall fun e => rfl)
    all_goals
      have hv : v ≠ 0 := by
        rintro rfl
        simp [toBigon] at hj
    · refine h01 (fun e => -e⁻¹) (differentiableAt_inv hv).neg ?_
      filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hv] with e he
      exact toBigon_coe _ he
    · refine h01 (fun e => e⁻¹) (differentiableAt_inv hv) ?_
      filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hv] with e he
      exact toBigon_coe _ he
  induction c using OnePoint.rec with
  | infty =>
    simp only [chartAt_infty, chartInfty_apply, sphereInv_toBigon]
    rw [chartAt_infty, chartInfty_source, mem_preimage, sphereInv_toBigon] at h
    exact aux _ h
  | coe w =>
    rw [chartAt_coe, chartZero_source] at h
    exact aux i h

/-- The four holomorphic bigons. -/
def bigon (i : Fin 4) : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ) :=
  ⟨fun z _ => toBigon i (bigonDisk z), continuous_pi fun _ =>
    (continuous_toBigon i).comp (OnePoint.continuous_coe.comp bigonDisk.continuous)⟩

/-- A point of the first power of the sphere with entry in the plane. -/
abbrev pt (v : ℂ) : Fin 1 → OnePoint ℂ := fun _ => (v : OnePoint ℂ)

/-- The symmetries carry the corners `-1`, `1` of the upper half disc to the corners of the
bigon. -/
theorem toBigon_neg_one_one (i : Fin 4) :
    toBigon i ((-1 : ℂ) : OnePoint ℂ) = (corner i : OnePoint ℂ) ∧
      toBigon i ((1 : ℂ) : OnePoint ℂ) = ((-corner i : ℂ) : OnePoint ℂ) := by
  rw [toBigon_coe i (by simp), toBigon_coe i one_ne_zero]
  fin_cases i <;> simp [moved, corner]

/-- Each bigon is a Whitney disk. -/
theorem isWhitneyDisk_bigon (i : Fin 4) :
    IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) (pt (corner i))
      (pt (-corner i)) (bigon i) := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigonDisk_punctured
  refine ⟨fun z hz => funext fun _ => ?_, fun z hz => funext fun _ => ?_,
    fun z hn hre => FirstPower.mem_torus_model_iff.2 ?_,
    fun z hn hre => FirstPower.mem_torus_model_iff.2 ?_⟩
  · exact (congrArg (fun v : ℂ => toBigon i (v : OnePoint ℂ)) (h1 z hz)).trans
      (toBigon_neg_one_one i).1
  · exact (congrArg (fun v : ℂ => toBigon i (v : OnePoint ℂ)) (h2 z hz)).trans
      (toBigon_neg_one_one i).2
  · exact toBigon_mem_realCircle i (coe_mem_realCircle.2 (h3 z hn hre))
  · exact toBigon_mem_unitCircle i (coe_mem_unitCircle.2 (h4 z hn hre).1)

/-- The extension of a bigon is the symmetry applied to the extension of the bigon map. -/
theorem diskExtension_bigon (i : Fin 4) (z : ℂ) :
    diskExtension (bigon i) z = fun _ => toBigon i ((diskExtension bigonDisk z : ℂ) : OnePoint ℂ) := by
  unfold diskExtension
  split_ifs <;> rfl

/-- Each bigon is holomorphic. -/
theorem isHolomorphicDisk_bigon (i : Fin 4) :
    IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ (bigon i) := by
  refine StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz => ?_
  set c := toBigon i ((diskExtension bigonDisk z : ℂ) : OnePoint ℂ) with hc
  have hev : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) 1 ∧
      toBigon i ((diskExtension bigonDisk w : ℂ) : OnePoint ℂ) ∈ (chartAt ℂ c).source := by
    refine Filter.Eventually.and (isOpen_ball.mem_nhds hz)
      (((continuous_toBigon i).comp OnePoint.continuous_coe).continuousAt.comp
        ((PlaneModel.continuousOn_diskExtension bigonDisk).continuousAt
          (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall))
        |>.eventually ((chartAt ℂ c).open_source.mem_nhds (mem_chart_source ℂ c)))
  filter_upwards [hev] with w hw
  simp only [diskExtension_bigon]
  exact differentiableAt_pi.2 fun _ => (differentiableAt_toBigon i c hw.2).comp w
    (differentiableOn_diskExtension_bigonDisk.differentiableAt (isOpen_ball.mem_nhds hw.1))

/-- The extension of a bigon at a point of the closed disk. -/
theorem diskExtension_bigon_of_mem (i : Fin 4) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (bigon i) z 0 = toBigon i ((bigonMap z : ℂ) : OnePoint ℂ) := by
  simp [diskExtension, hz, bigon, bigonDisk_apply]

/-- The multiplicity of a bigon is one at the points of its own region and zero at the other
points off the circles. -/
theorem hasMultiplicity_bigon (i : Fin 4) {p : ℂ} (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1) :
    (SameRegion (regionPoint i) p → HasMultiplicity qS (p : OnePoint ℂ) (bigon i) 1) ∧
      (¬ SameRegion (regionPoint i) p → HasMultiplicity qS (p : OnePoint ℂ) (bigon i) 0) := by
  obtain ⟨hmr, hmn⟩ := moved_offCircles i hr hn
  have hp0 : p ≠ 0 := fun h => hr (by simp [h])
  have hiff : ∀ v : ℂ, toBigon i (v : OnePoint ℂ) = (p : OnePoint ℂ) ↔ v = moved i p := fun v => by
    refine ⟨fun h => OnePoint.coe_eq_coe.1 ?_, fun h => ?_⟩
    · rw [← toBigon_coe i hp0, ← h, toBigon_toBigon]
    · rw [h, ← toBigon_coe i hp0, toBigon_toBigon]
  have hmeet : ∀ z ∈ closedBall (0 : ℂ) 1,
      (∃ P, qS P = diskExtension (bigon i) z ∧ ∃ k, P k = (p : OnePoint ℂ)) ↔
        bigonMap z = moved i p := by
    intro z hz
    rw [← hiff, ← diskExtension_bigon_of_mem i hz]
    exact ⟨fun ⟨P, hP, k, hk⟩ => by rw [← hP, Subsingleton.elim (0 : Fin 1) k]; exact hk,
      fun h => ⟨_, rfl, 0, h⟩⟩
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨him, hlt⟩ := (sameRegion_iff_moved i hr hn).1 hs
    obtain ⟨z₀, hz₀, hz₀p⟩ := exists_bigonMap_eq hlt him
    have hb : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz₀
    have hv : bigonMap z₀ ≠ 0 := hz₀p ▸ moved_ne_zero i hp0
    obtain ⟨d, hd0, hd⟩ : ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (moved i) d (bigonMap z₀) := by
      fin_cases i
      · exact ⟨1, one_ne_zero, hasDerivAt_id _⟩
      · exact ⟨-1, by simp, hasDerivAt_neg _⟩
      · exact ⟨_, by simpa using hv, (hasDerivAt_inv hv).neg⟩
      · exact ⟨_, by simpa using hv, hasDerivAt_inv hv⟩
    have hb' : HasDerivAt bigonMap (deriv bigonMap z₀) z₀ :=
      (differentiableOn_bigonMap.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
    refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
    · rw [hmeet z hz, Finset.mem_singleton, ← hz₀p]
      exact ⟨fun h => injective_bigonMap h, fun h => by rw [h]⟩
    · rw [Finset.mem_singleton.1 hz]
      refine ⟨hz₀, fun P hP => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩,
        fun z => diskExtension (bigon i) z 0,
        (ContinuousLinearMap.toSpanSingleton ℂ (d * deriv bigonMap z₀)).restrictScalars ℝ,
        ?_, ?_, ?_, ?_, Or.inl rfl, ?_⟩
      · change P = diskExtension (bigon i) z₀ at hP
        rw [hP, diskExtension_bigon_of_mem i (ball_subset_closedBall hb), hiff, hz₀p]
      · dsimp only
        rw [diskExtension_bigon_of_mem i (ball_subset_closedBall hb), hiff, hz₀p]
      · exact continuousOn_entry.continuousAt
          (mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)
      · exact Filter.Eventually.of_forall fun z => ⟨_, rfl, 0, rfl⟩
      · refine ((hd.comp z₀ hb').congr_of_eventuallyEq ?_).hasFDerivAt.restrictScalars ℝ
        filter_upwards [isOpen_ball.mem_nhds hb,
          hb'.continuousAt.eventually_ne hv] with z hz hz0
        rw [diskExtension_bigon_of_mem i (ball_subset_closedBall hz), toBigon_coe i hz0,
          chartAt_coe, chartZero_coe, Function.comp_apply]
      · rw [Int.cast_one, one_mul, det_restrictScalars_toSpanSingleton]
        exact normSq_pos.2 (mul_ne_zero hd0 (deriv_bigonMap_ne_zero hz₀))
  · refine ⟨∅, fun _ => 1, fun z hz => ?_, by simp, by simp⟩
    rw [hmeet z hz]
    simp only [Finset.notMem_empty, iff_false]
    rw [sameRegion_iff_moved i hr hn, not_and_or, not_lt, not_lt] at hs
    refine bigonDisk_ne (p := moved i p) ?_ ⟨z, hz⟩
    rcases hmn.lt_or_gt with h | h
    · exact Or.inl ⟨h, (hs.resolve_right h.not_ge).lt_of_ne hmr⟩
    · exact Or.inr ⟨h, hmr⟩

/-- The turns of the bigons at the reference points. -/
theorem turns_bigon (i j : Fin 4) : Turns (regionPoint j) (bigon i) (if j = i then 1 else 0) := by
  have h := hasMultiplicity_bigon i (im_regionPoint_ne_zero j) (norm_regionPoint_ne_one j)
  rw [sameRegion_regionPoint_iff] at h
  split_ifs with hji
  · exact turns_of_hasMultiplicity (h.1 hji.symm)
  · exact turns_of_hasMultiplicity (h.2 fun e => hji e.symm)

/-- Each bigon has Maslov index one. -/
theorem hasMaslovIndex_bigon (i : Fin 4) :
    HasMaslovIndex qS realCircle unitCircle (pt (corner i)) (pt (-corner i)) (bigon i) 1 :=
  (hasMaslovIndex_iff (isWhitneyDisk_bigon i) (turns_bigon i) 1).2 (by simp)

/-- A point of the sphere that is not in the closed upper half of the unit disc is near points
off the circles that are not in the open one. -/
theorem exists_outside_mem {d : OnePoint ℂ}
    (hd : ¬ ∃ v : ℂ, (0 ≤ v.im ∧ ‖v‖ ≤ 1) ∧ (v : OnePoint ℂ) = d) {N : Set (OnePoint ℂ)}
    (hN : N ∈ 𝓝 d) :
    ∃ v : ℂ, v.im ≠ 0 ∧ ‖v‖ ≠ 1 ∧ ¬ (0 < v.im ∧ ‖v‖ < 1) ∧ (v : OnePoint ℂ) ∈ N := by
  suffices h : ∃ γ : ℝ → OnePoint ℂ, Filter.Tendsto γ (𝓝[>] 0) (𝓝 d) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ v : ℂ, γ t = v ∧ v.im ≠ 0 ∧ ‖v‖ ≠ 1 ∧ ¬ (0 < v.im ∧ ‖v‖ < 1) by
    obtain ⟨γ, hγ, hev⟩ := h
    obtain ⟨t, ⟨v, hv, h1, h2, h3⟩, ht⟩ := (hev.and (hγ hN)).exists
    exact ⟨v, h1, h2, h3, hv ▸ ht⟩
  induction d using OnePoint.rec with
  | infty =>
    refine ⟨fun t => sphereInv (((t : ℂ) * I : ℂ) : OnePoint ℂ), ?_, ?_⟩
    · have h : Continuous fun t : ℝ => sphereInv (((t : ℂ) * I : ℂ) : OnePoint ℂ) :=
        continuous_sphereInv.comp (OnePoint.continuous_coe.comp (by fun_prop))
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h.tendsto 0)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht0 : (t : ℂ) * I ≠ 0 := by simp [ht.1.ne']
      have him : (((t : ℂ) * I)⁻¹).im < 0 := by
        simp [Complex.inv_im, ht.1]
      refine ⟨_, sphereInv_coe_of_ne ht0, him.ne, ?_, fun h => him.not_gt h.1⟩
      rw [norm_inv, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (one_lt_inv_iff₀.2 ht).ne'
  | coe v =>
    have hv : v.im < 0 ∨ 0 ≤ v.im ∧ 1 < ‖v‖ := by
      rcases lt_or_ge v.im 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, not_le.1 fun h' => hd ⟨v, ⟨h, h'⟩, rfl⟩⟩
    rcases hv with him | ⟨him, hn⟩
    · refine ⟨fun t => ((v * (1 + t) : ℂ) : OnePoint ℂ), ?_, ?_⟩
      · exact tendsto_nhdsWithin_of_tendsto_nhds ((OnePoint.continuous_coe.comp
          (by fun_prop : Continuous fun t : ℝ => v * (1 + t))).tendsto' 0 _ (by simp))
      · have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖v‖ * (1 + t) ≠ 1 := by
          rcases eq_or_ne ‖v‖ 1 with h1 | h1
          · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            rw [h1]
            linarith
          · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (((by fun_prop : Continuous fun t : ℝ => ‖v‖ * (1 + t)).continuousAt).eventually_ne
                (by simpa using h1))
        filter_upwards [hne, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
        have e : v * (1 + t) = ((1 + t : ℝ) : ℂ) * v := by push_cast; ring
        have him' : (v * (1 + t)).im < 0 := by
          rw [e, im_ofReal_mul]
          exact mul_neg_of_pos_of_neg (by linarith) him
        refine ⟨_, rfl, him'.ne, ?_, fun h => him'.not_gt h.1⟩
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_comm]
        exact ht
    · refine ⟨fun t => ((v + t * I : ℂ) : OnePoint ℂ), ?_, ?_⟩
      · exact tendsto_nhdsWithin_of_tendsto_nhds ((OnePoint.continuous_coe.comp
          (by fun_prop : Continuous fun t : ℝ => v + t * I)).tendsto' 0 _ (by simp))
      · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < ‖v + (t : ℂ) * I‖ := by
          have hc : Continuous fun t : ℝ => ‖v + (t : ℂ) * I‖ := by fun_prop
          exact (hc.continuousAt.tendsto.eventually
            (eventually_gt_nhds (show (1 : ℝ) < ‖v + ((0 : ℝ) : ℂ) * I‖ by simpa using hn))
              ).filter_mono nhdsWithin_le_nhds
        filter_upwards [hev, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
        refine ⟨_, rfl, ?_, ht.ne', fun h => h.2.not_gt ht⟩
        simp only [add_im, mul_I_im, ofReal_re]
        linarith

/-- A holomorphic disk that misses the points outside one bigon lies in that closed bigon. -/
theorem exists_toBigon_eq {x y : Fin 1 → OnePoint ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u) {i : Fin 4}
    (hmiss : ∀ p : ℂ, p.im ≠ 0 → ‖p‖ ≠ 1 → ¬ SameRegion (regionPoint i) p →
      ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z 0 ≠ (p : OnePoint ℂ)) :
    ∀ z ∈ closedBall (0 : ℂ) 1,
      ∃ v : ℂ, (0 ≤ v.im ∧ ‖v‖ ≤ 1) ∧ (v : OnePoint ℂ) = toBigon i (diskExtension u z 0) := by
  set K : Set (OnePoint ℂ) :=
    ((↑) : ℂ → OnePoint ℂ) '' ({v | 0 ≤ v.im} ∩ closedBall 0 1)
  have hK : IsClosed K := ((((isCompact_closedBall (0 : ℂ) 1)).inter_left
    (isClosed_le continuous_const continuous_im)).image OnePoint.continuous_coe).isClosed
  have hball : MapsTo (fun z => toBigon i (diskExtension u z 0)) (ball 0 1) K := by
    intro z hz
    rcases eq_or_ne (diskExtension u z 0) (x 0) with hzx | hzx
    · change toBigon i (diskExtension u z 0) ∈ K
      have hmem : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
      have h1 : x 0 ∈ realCircle 0 ∧ x 0 ∈ unitCircle 0 := by
        rw [← hu.1 ⟨-I, hmem⟩ rfl]
        exact ⟨FirstPower.mem_torus_model_iff.1 (hu.2.2.1 _ (by simp) (by simp)),
          FirstPower.mem_torus_model_iff.1 (hu.2.2.2 _ (by simp) (by simp))⟩
      rw [hzx]
      rcases mem_both_iff.1 ⟨toBigon_mem_realCircle i h1.1, toBigon_mem_unitCircle i h1.2⟩ with
        h | h <;> rw [h]
      · exact ⟨1, ⟨by simp, by simp⟩, rfl⟩
      · exact ⟨-1, ⟨by simp, by simp⟩, rfl⟩
    · by_contra hK'
      have hN : toBigon i ⁻¹' ((fun w => diskExtension u w 0) '' ball 0 1) ∈
          𝓝 (toBigon i (diskExtension u z 0)) := by
        refine (continuous_toBigon i).continuousAt.preimage_mem_nhds ?_
        rw [toBigon_toBigon]
        exact image_ball_mem_nhds hu hh hz hzx
      obtain ⟨v, hvr, hvn, hvout, w, hw, hwv⟩ := exists_outside_mem
        (fun ⟨v, hv, hvd⟩ => hK' ⟨v, ⟨hv.1, mem_closedBall_zero_iff.2 hv.2⟩, hvd⟩) hN
      have hv0 : v ≠ 0 := fun h => hvr (by simp [h])
      obtain ⟨hpr, hpn⟩ := moved_offCircles i hvr hvn
      refine hmiss (moved i v) hpr hpn ?_ w (ball_subset_closedBall hw)
        (hwv.trans (toBigon_coe i hv0))
      rwa [sameRegion_iff_moved i hpr hpn, moved_moved]
  intro z hz
  have h := hball.closure_of_continuousOn
    (((continuous_toBigon i).comp_continuousOn continuousOn_entry).mono
      (closure_ball (0 : ℂ) one_ne_zero).le)
  rw [hK.closure_eq, closure_ball (0 : ℂ) one_ne_zero] at h
  obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := h hz
  exact ⟨v, ⟨hv1, mem_closedBall_zero_iff.1 hv2⟩, hv⟩

/-- **Classification.**  A holomorphic Whitney disk of Maslov index one between the two circles
is a translate of one of the four bigons. -/
theorem exists_isTranslate_bigon {x y : Fin 1 → OnePoint ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u)
    (hμ : HasMaslovIndex qS realCircle unitCircle x y u 1) :
    ∃ i, x = pt (corner i) ∧ y = pt (-corner i) ∧ IsTranslate (bigon i) u := by
  choose n hn using fun i => exists_turns (im_regionPoint_ne_zero i) (norm_regionPoint_ne_one i) hu
  have hsum := (hasMaslovIndex_iff hu hn 1).1 hμ
  have hpos : ∀ i, 0 ≤ n i := fun i => (turns_nonneg hu hh (im_regionPoint_ne_zero i) (hn i)).1
  obtain ⟨i, hi, hoth⟩ : ∃ i, n i = 1 ∧ ∀ j, j ≠ i → n j = 0 := by
    rw [Fin.sum_univ_four] at hsum
    have := hpos 0; have := hpos 1; have := hpos 2; have := hpos 3
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h1, h2, h3⟩ : n 0 ≠ 1 ∧ n 1 ≠ 1 ∧ n 2 ≠ 1 ∧ n 3 ≠ 1 := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · obtain ⟨j, hj, hj0⟩ := hcon _ h
        fin_cases j <;> simp at hj hj0 <;> omega
    omega
  have hmiss : ∀ p : ℂ, p.im ≠ 0 → ‖p‖ ≠ 1 → ¬ SameRegion (regionPoint i) p →
      ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z 0 ≠ (p : OnePoint ℂ) := by
    intro p hpr hpn hne z hz
    obtain ⟨j, hj⟩ := exists_sameRegion hpr hpn
    have hji : j ≠ i := fun h => hne (h ▸ hj)
    refine ne_of_turns_zero hu hh hpr ?_ hz
    rw [← hoth j hji]
    exact turns_of_sameRegion (im_regionPoint_ne_zero j) (norm_regionPoint_ne_one j) hpr hpn hj hu
      (hn j)
  have himg := exists_toBigon_eq hu hh hmiss
  -- the disk, moved to the plane
  have hUc : ContinuousOn (fun z => chartZero (toBigon i (diskExtension u z 0)))
      (closedBall (0 : ℂ) 1) :=
    chartZero.continuousOn.comp ((continuous_toBigon i).comp_continuousOn continuousOn_entry)
      fun z hz => by
        obtain ⟨v, -, hv⟩ := himg z hz
        rw [chartZero_source]
        exact ⟨v, hv⟩
  set U : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z => chartZero (toBigon i (diskExtension u z 0)), hUc.domRestrict⟩ with hU
  have hUcoe : ∀ z : closedBall (0 : ℂ) 1, (U z : OnePoint ℂ) = toBigon i (u z 0) ∧
      0 ≤ (U z).im := by
    intro z
    obtain ⟨v, hv1, hv⟩ := himg z z.2
    have hUz : U z = v := by
      change chartZero (toBigon i (diskExtension u z 0)) = v
      rw [← hv, chartZero_coe]
    rw [hUz]
    exact ⟨hv.trans (by simp [diskExtension, z.2]), hv1.1⟩
  have hα : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → (U z).im = 0 :=
    fun z h1 h2 => coe_mem_realCircle.1 ((hUcoe z).1 ▸
      toBigon_mem_realCircle i (FirstPower.mem_torus_model_iff.1 (hu.2.2.1 z h1 h2)))
  have hβ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      ‖U z‖ = 1 ∧ U z ≠ -I := fun z h1 h2 =>
    ⟨coe_mem_unitCircle.1 ((hUcoe z).1 ▸
      toBigon_mem_unitCircle i (FirstPower.mem_torus_model_iff.1 (hu.2.2.2 z h1 h2))),
      fun h => by have := (hUcoe z).2; rw [h] at this; simp at this; linarith⟩
  set zm : closedBall (0 : ℂ) 1 := ⟨-I, by simp⟩ with hzm
  set zp : closedBall (0 : ℂ) 1 := ⟨I, by simp⟩ with hzp
  have hends : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      U z = 1 ∨ U z = -1 := fun z h1 h2 =>
    eq_one_or_eq_neg_one_of_im_eq_zero (hα z h1 h2.ge) (hβ z h1 h2.le).1
  have hwd : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (U zm) (U zp) U :=
    ⟨fun z hz => congrArg U (Subtype.ext hz), fun z hz => congrArg U (Subtype.ext hz), hα, hβ⟩
  have hdiff : DifferentiableOn ℂ (diskExtension U) (ball 0 1) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    set c := diskExtension u z 0 with hc
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hd := differentiableAt_entry hh hz (c := c) (mem_chart_source ℂ c)
    have hsymm : (chartAt ℂ c).symm (chartAt ℂ c c) = c :=
      (chartAt ℂ c).left_inv (mem_chart_source ℂ c)
    obtain ⟨v, -, hv⟩ := himg z hzc
    have hcv : (v : OnePoint ℂ) = toBigon i c := hv
    have key : ∀ a : OnePoint ℂ, (v : OnePoint ℂ) = toBigon i a → DifferentiableAt ℂ
        (fun e => chartZero (toBigon i ((chartAt ℂ a).symm e))) (chartAt ℂ a a) := by
      intro a hva
      induction a using OnePoint.rec with
      | infty =>
        simp only [chartAt_infty, chartInfty_symm_apply]
        have hrev : ∀ a : OnePoint ℂ, toBigon i (sphereInv a) = toBigon i.rev a := by
          intro a
          rw [← sphereInv_toBigon]
          fin_cases i <;> simp [toBigon, sphereInv_map_neg, sphereInv_sphereInv]
        simp only [hrev]
        refine differentiableAt_toBigon i.rev ((0 : ℂ) : OnePoint ℂ) ?_
        rw [chartAt_coe, chartZero_source, ← hrev]
        simpa [chartInfty_apply] using ⟨v, hva⟩
      | coe w =>
        simp only [chartAt_coe, chartZero_symm_apply, chartZero_coe]
        refine differentiableAt_toBigon i ((0 : ℂ) : OnePoint ℂ) ?_
        rw [chartAt_coe, chartZero_source]
        exact ⟨v, hva⟩
    have hg := key c hcv
    refine (DifferentiableAt.comp z hg hd).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz, (continuousOn_entry.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)).eventually
        ((chartAt ℂ c).open_source.mem_nhds (mem_chart_source ℂ c))] with w hw hws
    rw [PlaneModel.diskExtension_of_mem U (ball_subset_closedBall hw)]
    simp only [Function.comp_apply, (chartAt ℂ c).left_inv hws]
    rfl
  obtain ⟨ba, bb, bm, bp⟩ := boundary_of_isWhitneyDisk hwd
  have hUe : ContinuousOn (diskExtension U) (closedBall 0 1) :=
    PlaneModel.continuousOn_diskExtension U
  -- the half turns of the disk around `i / 2`
  obtain ⟨N, hN⟩ : ∃ N : ℤ, U zp - U zm = 2 * N := by
    rcases hends zp (by simp [hzp]) (by simp [hzp]) with h1 | h1 <;>
      rcases hends zm (by simp [hzm]) (by simp [hzm]) with h2 | h2 <;> rw [h1, h2]
    exacts [⟨0, by simp⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by simp⟩]
  have hwind : HasWinding (fun z => diskExtension U z - I / 2) N :=
    hasWinding_sub_of_im_pos (hUe.mono sphere_subset_closedBall) ba bb
      (by norm_num) (by simp) (by rw [bp, bm]; exact hN)
  have hN0 := hwind.nonneg (hUe.sub continuousOn_const) (hdiff.sub_const _)
  have hN1 : N ≠ 0 := by
    rintro rfl
    have hne := hwind.forall_ne_zero_of_zero (hUe.sub continuousOn_const) (hdiff.sub_const _)
    have h1 := hn i
    rw [hi] at h1
    obtain ⟨L, hL⟩ := exists_isLift u
    have h0 := hasWinding_zero_of_forall_ne_zero
      ((continuous_pointValue (regionPoint i)).comp_continuousOn hL.1) fun z hz hzero => by
        rw [Function.comp_apply, pointValue_eq_zero_iff (hL.2 z hz).1, (hL.2 z hz).2] at hzero
        refine hne z hz (sub_eq_zero.2 ?_)
        rw [PlaneModel.diskExtension_of_mem U hz]
        refine OnePoint.coe_eq_coe.1 ((hUcoe ⟨z, hz⟩).1.trans ?_)
        have hu0 : u ⟨z, hz⟩ 0 = (regionPoint i : OnePoint ℂ) := by
          rw [← hzero, diskExtension, dif_pos hz]
        rw [hu0, toBigon_coe i fun h => im_regionPoint_ne_zero i (by simp [h])]
        fin_cases i <;> simp [moved, regionPoint] <;> ring
    exact absurd ((h1.hasWinding hL).unique h0) one_ne_zero
  have hcorners : U zm = -1 ∧ U zp = 1 := by
    rcases hends zp (by simp [hzp]) (by simp [hzp]) with h1 | h1 <;>
      rcases hends zm (by simp [hzm]) (by simp [hzm]) with h2 | h2 <;> rw [h1, h2] at hN
    · exact absurd (by exact_mod_cast (by linear_combination -hN / 2 : (N : ℂ) = 0)) hN1
    · exact ⟨h2, h1⟩
    · have : (N : ℂ) = -1 := by linear_combination -hN / 2
      have : N = -1 := by exact_mod_cast this
      omega
    · exact absurd (by exact_mod_cast (by linear_combination -hN / 2 : (N : ℂ) = 0)) hN1
  rw [hcorners.1, hcorners.2] at hwd
  obtain ⟨c, hc, hUeq⟩ :=
    (isTranslate_bigonDisk_of_differentiableOn hwd hdiff).exists_eq_comp_diskTranslation
  have hback : ∀ z : closedBall (0 : ℂ) 1, u z 0 = toBigon i (U z : OnePoint ℂ) := fun z => by
    rw [(hUcoe z).1, toBigon_toBigon]
  refine ⟨i, ?_, ?_, ?_⟩
  · funext k
    rw [Subsingleton.elim k 0, ← hu.1 zm rfl, hback, hcorners.1]
    exact (toBigon_neg_one_one i).1
  · funext k
    rw [Subsingleton.elim k 0, ← hu.2.1 zp rfl, hback, hcorners.2]
    exact (toBigon_neg_one_one i).2
  · have : u = (bigon i).comp (diskTranslation c hc) := by
      ext z k
      rw [Subsingleton.elim k 0, hback, hUeq]
      rfl
    rw [this]
    exact isTranslate_comp_diskTranslation _ hc

/-- The turns at the reference points tell the classes of the bigons apart. -/
theorem eq_of_class_bigon_eq {x y : Fin 1 → OnePoint ℂ} {i j : Fin 4}
    (hi : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon i))
    (hj : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon j))
    (h : (Quot.mk _ ⟨bigon i, hi⟩ : WhitneyClass (torus.model qS realCircle)
      (torus.model qS unitCircle) x y) = Quot.mk _ ⟨bigon j, hj⟩) : i = j := by
  by_contra hij
  have h1 := (turns_iff_of_class_eq (im_regionPoint_ne_zero i) (norm_regionPoint_ne_one i) hi hj
    h _).1 (turns_bigon i i)
  have h2 := h1.unique (turns_bigon j i)
  rw [if_pos rfl, if_neg hij] at h2
  exact one_ne_zero h2

/-- The Maslov index of a Whitney disk depends on its class only. -/
theorem hasMaslovIndex_of_class_eq {x y : Fin 1 → OnePoint ℂ}
    {u v : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hv : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y v)
    (h : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle)
      x y) = Quot.mk _ ⟨v, hv⟩) {μ : ℤ}
    (hμ : HasMaslovIndex qS realCircle unitCircle x y u μ) :
    HasMaslovIndex qS realCircle unitCircle x y v μ := by
  choose n hn using fun i => exists_turns (im_regionPoint_ne_zero i) (norm_regionPoint_ne_one i) hu
  rw [hasMaslovIndex_iff hv fun i => (turns_iff_of_class_eq (im_regionPoint_ne_zero i)
    (norm_regionPoint_ne_one i) hu hv h _).1 (hn i)]
  exact (hasMaslovIndex_iff hu hn μ).1 hμ

/-- The moduli space of the class of a bigon is one point: the translates of the bigon. -/
theorem unparametrizedModuli_bigon
    {x y : Fin 1 → OnePoint ℂ} {i : Fin 4}
    (hi : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon i)) :
    unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
        (torus.model qS unitCircle) x y (Quot.mk _ ⟨bigon i, hi⟩) =
      {{v | IsTranslate (bigon i) v}} := by
  have hx : x = pt (corner i) :=
    (hi.1 ⟨-I, by simp⟩ rfl).symm.trans ((isWhitneyDisk_bigon i).1 ⟨-I, by simp⟩ rfl)
  have hy : y = pt (-corner i) :=
    (hi.2.1 ⟨I, by simp⟩ rfl).symm.trans ((isWhitneyDisk_bigon i).2.1 ⟨I, by simp⟩ rfl)
  subst hx hy
  ext O
  simp only [unparametrizedModuli, moduliSpace, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨u, ⟨-, hu, hcl, hh⟩, rfl⟩
    obtain ⟨j, -, -, hj⟩ := exists_isTranslate_bigon hu hh
      (hasMaslovIndex_of_class_eq hi hu hcl.symm (hasMaslovIndex_bigon i))
    have hj' : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle)
        (pt (corner i)) (pt (-corner i)) (bigon j) := by
      obtain ⟨c, hc, hb⟩ := hj.symm.exists_eq_comp_diskTranslation
      rw [hb]
      exact hu.comp_diskTranslation hc
    rw [eq_of_class_bigon_eq hi hj' (hcl.symm.trans (hj.whitneyClass_eq hj' hu).symm)]
    exact hj.setOf_eq
  · rintro rfl
    exact ⟨bigon i, ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hi, rfl,
      isHolomorphicDisk_bigon i⟩, rfl⟩

/-- A class of Maslov index one that is not the class of one of the bigons has no holomorphic
disk. -/
theorem unparametrizedModuli_eq_empty
    {x y : Fin 1 → OnePoint ℂ} {v : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hv : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y v)
    (hμ : HasMaslovIndex qS realCircle unitCircle x y v 1)
    (hne : ∀ i hi, (Quot.mk _ ⟨bigon i, hi⟩ : WhitneyClass (torus.model qS realCircle)
      (torus.model qS unitCircle) x y) ≠ Quot.mk _ ⟨v, hv⟩) :
    unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
      (torus.model qS unitCircle) x y (Quot.mk _ ⟨v, hv⟩) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro O ⟨u, ⟨-, hu, hcl, hh⟩, -⟩
  obtain ⟨j, hx, hy, hj⟩ := exists_isTranslate_bigon hu hh
    (hasMaslovIndex_of_class_eq hv hu hcl.symm hμ)
  have hj' : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y
      (bigon j) := hx ▸ hy ▸ isWhitneyDisk_bigon j
  exact hne j hj' ((hj.whitneyClass_eq hj' hu).trans hcl)

end SphereMaslov

end HeegaardFloer
