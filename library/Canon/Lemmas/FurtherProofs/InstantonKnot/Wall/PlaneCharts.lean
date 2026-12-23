/-
Positive families of anti-self-dual connections near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveSpeed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.FamilyNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneDistance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereRegular

/-!
# Positive families near the wall

Near the wall the anti-self-dual connections are a bundle of spheres over a torus.  Over one period
of the torus, and with affine coordinates on the spheres, they form a positive family, for one of
the two orientations.

## Main definition

* `FurtherProofs.InstantonKnot.IsPlaneFamily.solution`: the solutions of the family.

## Main result

* `FurtherProofs.InstantonKnot.IsPlaneFamily.exists_isPositiveFamily`
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory Metric Real Filter Topology
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A family which meets all orbits near it with a bound for the parameters is an open embedding in
the space of orbits, and its speed has a lower bound. -/
private theorem isOpenEmbedding_and_le {U G S : Type*} [PseudoEMetricSpace U] [Group G]
    [MulAction G S] [PseudoEMetricSpace S] [IsIsometricSMul G S] {V : Set U} {γ : U → S}
    (hV : IsOpen V) (hγ : ContinuousOn γ V)
    (hinj : ∀ s ∈ V, ∀ t ∈ V, (∃ g : G, g • γ s = γ t) → s = t)
    (h : ∀ s ∈ V, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 (γ s), ∃ u, (∃ g : G, g • γ u = y) ∧
      edist u s ≤ C * edist y (γ s)) :
    IsOpenEmbedding (V.domRestrict fun s => (OrbitSpace.mk (γ s) : OrbitSpace G S)) ∧
      ∀ s ∈ V, ∃ C : ℝ≥0, ∀ᶠ u in 𝓝 s, ∀ g : G, edist u s ≤ C * edist (g • γ u) (γ s) := by
  have h1 (s) (hs : s ∈ V) : ∃ C : ℝ≥0, ∀ N ∈ 𝓝 s, ∀ᶠ y in 𝓝 (γ s), ∃ u ∈ N,
      (∃ g : G, g • γ u = y) ∧ edist u s ≤ C * edist y (γ s) := by
    obtain ⟨C, hC⟩ := h s hs
    refine ⟨C, fun N hN => ?_⟩
    obtain ⟨ρ, hρ, hN⟩ := EMetric.mem_nhds_iff.1 hN
    have h2 : Tendsto (fun y => C * edist y (γ s)) (𝓝 (γ s)) (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := C)
        (tendsto_iff_edist_tendsto_0.1 (tendsto_id (x := 𝓝 (γ s)))) (.inr ENNReal.coe_ne_top)
      rwa [mul_zero] at h3
    filter_upwards [hC, h2.eventually_lt_const hρ] with y ⟨u, hu, hu'⟩ hy
    exact ⟨u, hN (hu'.trans_lt hy), hu, hu'⟩
  refine ⟨isOpenEmbedding_mk hV hγ hinj fun s hs N hN => ?_, fun s hs => ?_⟩
  · obtain ⟨C, hC⟩ := h1 s hs
    exact (hC N hN).mono fun y ⟨u, hu, hg, _⟩ => ⟨u, hu, hg⟩
  · obtain ⟨C, hC⟩ := h1 s hs
    obtain ⟨δ, hδ, h2⟩ := EMetric.mem_nhds_iff.1 (hC V (hV.mem_nhds hs))
    refine ⟨C + (min δ 1)⁻¹.toNNReal, ?_⟩
    filter_upwards [hV.mem_nhds hs, Metric.eball_mem_nhds s one_pos] with u hu hu' g
    rw [ENNReal.coe_add, add_mul]
    by_cases h3 : edist (g • γ u) (γ s) < min δ 1
    · obtain ⟨t, ht, ⟨g', hg'⟩, h4⟩ := h2 (h3.trans_le (min_le_left _ _))
      obtain rfl := hinj t ht u hu ⟨g⁻¹ * g', by rw [mul_smul, hg', inv_smul_smul]⟩
      exact h4.trans le_self_add
    · have h4 : min δ 1 ≠ 0 := (lt_min hδ one_pos).ne'
      have h5 : min δ 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
      rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h4)]
      exact le_add_left ((show edist u s ≤ 1 from hu'.le).trans
        ((ENNReal.inv_mul_cancel h4 h5).ge.trans (mul_le_mul_right (not_lt.1 h3) _)))

/-- The parameters over one period are an open convex set. -/
private theorem isOpen_and_isPreconnected (s t : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 4) | p 0 ∈ Ioo s (s + 2) ∧ p 1 ∈ Ioo t (t + 2)} ∧
    IsPreconnected {p : EuclideanSpace ℝ (Fin 4) | p 0 ∈ Ioo s (s + 2) ∧ p 1 ∈ Ioo t (t + 2)} :=
  ⟨(isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous),
    (((convex_Ioo s (s + 2)).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap).inter
        ((convex_Ioo t (t + 2)).linear_preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).toLinearMap)).isPreconnected⟩

/-- The norm of a parameter. -/
private theorem norm_le (p : EuclideanSpace ℝ (Fin 4)) : ‖p‖ ≤ |p 0| + |p 1| + ‖planePart p‖ := by
  have h1 : ‖planePart p‖ ^ 2 = p 2 ^ 2 + p 3 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [planePart, pow_two]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), norm_nonneg (planePart p), sq_abs (p 0),
    sq_abs (p 1), mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1)),
    mul_nonneg (abs_nonneg (p 0)) (norm_nonneg (planePart p)),
    mul_nonneg (abs_nonneg (p 1)) (norm_nonneg (planePart p))]

/-- The affine coordinates of lines near to each other. -/
private theorem norm_sub_div_le {z w : ℂ} {v : ℂ × ℂ} {d : ℝ} (h : ‖(1, z) - w • v‖ ≤ d)
    (hd : d ≤ 1 / 2) : v.1 ≠ 0 ∧ ‖v.2 / v.1 - z‖ ≤ 2 * (1 + ‖z‖) * d := by
  have h1 : ‖1 - w * v.1‖ ≤ d := (norm_fst_le _).trans h
  have h2 : ‖z - w * v.2‖ ≤ d := (norm_snd_le _).trans h
  have h3 : 1 / 2 ≤ ‖w * v.1‖ := by
    have h4 := norm_sub_norm_le (1 : ℂ) (w * v.1)
    rw [norm_one] at h4
    linarith
  have h4 : w * v.1 ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨right_ne_zero_of_mul h4, ?_⟩
  have h5 : v.2 / v.1 - z = ((1 - w * v.1) * z - (z - w * v.2)) / (w * v.1) := by
    have := left_ne_zero_of_mul h4
    have := right_ne_zero_of_mul h4
    field_simp
    ring
  rw [h5, norm_div, div_le_iff₀ (by linarith)]
  have h6 : ‖(1 - w * v.1) * z - (z - w * v.2)‖ ≤ (1 + ‖z‖) * d :=
    (norm_sub_le _ _).trans (by
      rw [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg z)])
  have h7 : 0 ≤ (1 + ‖z‖) * d := (norm_nonneg _).trans h6
  nlinarith

namespace IsPlaneFamily

variable {r ε : ℝ}
  {a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
  (h : IsPlaneFamily r ε a)

/-- The solutions of the family. -/
def solution (p : EuclideanSpace ℝ (Fin 4)) :
    (0 : Perturbation (wallLine r).toQuaternionBundle).problem.SolutionSpace univ :=
  ⟨((), planeTranslate r a p),
    Perturbation.isSolution_problem_iff.2 (h.isSolution_planeTranslate p), trivial⟩

/-- The solutions depend continuously on the parameters. -/
private theorem continuous_solution : Continuous h.solution :=
  continuousOn_univ.1 (Problem.SolutionSpace.locallyLipschitzOn
    (P := (0 : Perturbation (wallLine r).toQuaternionBundle).problem) (γ := h.solution)
    isOpen_univ h.isSmoothFamily_planeTranslate contDiffOn_const).continuousOn

variable {K : ℝ≥0} (hK : IsWallBound r K) (hr0 : 0 < r) (hr : r ≤ 1) (hε0 : 0 < ε)
  (hε : 100000 * (K + 2) ^ 2 * (3 * ε) ≤ 1)
include h hK hr0 hr hε0 hε

/-- Over one period the solutions are not gauge equivalent. -/
private theorem solution_injOn {s t : ℝ} {p q : EuclideanSpace ℝ (Fin 4)}
    (hp : p 0 ∈ Ioo s (s + 2) ∧ p 1 ∈ Ioo t (t + 2))
    (hq : q 0 ∈ Ioo s (s + 2) ∧ q 1 ∈ Ioo t (t + 2))
    (hpq : (wallLine r).toQuaternionBundle.IsGaugeEquivalent (planeTranslate r a p)
      (planeTranslate r a q)) : p = q := by
  obtain ⟨C, δ, hδ, h1⟩ := h.exists_norm_sub_smul_le hK hr0.le hr hε0 hε (v := (1, planePart q))
    (by simp) !₂[q 0, q 1]
  obtain ⟨m, w, h2, h3⟩ := h1 (1, planePart p) (by simp) !₂[p 0, p 1] 0
    (wallLine r).toQuaternionBundle.isConnection_zero (by simpa [planeTranslate] using hpq) 0 hδ.le
      (by simp) (by simp)
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero, Prod.smul_mk, smul_eq_mul, mul_one] at h3
  obtain rfl : 1 = w := congrArg Prod.fst h3
  have h4 : planePart q = planePart p := (congrArg Prod.snd h3).trans (one_mul _)
  have h5 {x y u : ℝ} {m : ℤ} (hx : x ∈ Ioo u (u + 2)) (hy : y ∈ Ioo u (u + 2))
      (hm : |y - (x + m * 2)| ≤ C * 0) : x = y := by
    rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hm
    have h6 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have h7 : m = 0 := Int.abs_lt_one_iff.1 (mod_cast h6)
    rw [hm, h7, Int.cast_zero, zero_mul, add_zero]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact h5 hp.1 hq.1 (h2 0)
  · exact h5 hp.2 hq.2 (h2 1)
  · exact (congrArg Complex.re h4).symm
  · exact (congrArg Complex.im h4).symm

/-- Solutions near a member of the family belong to it. -/
private theorem eventually_exists (p : EuclideanSpace ℝ (Fin 4)) :
    ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 (h.solution p), ∃ q,
      (∃ g : (wallLine r).toQuaternionBundle.boundedGaugeGroup, g • h.solution q = y) ∧
        edist q p ≤ C * edist y (h.solution p) := by
  obtain ⟨C, δ, hδ, h1⟩ := h.exists_norm_sub_smul_le hK hr0.le hr hε0 hε (v := (1, planePart p))
    (by simp) !₂[p 0, p 1]
  let D : ℝ := 2 * |C| + 2 * (1 + ‖planePart p‖) * |C|
  refine ⟨D.toNNReal, ?_⟩
  have hδ' : 0 < min δ (2 * (|C| + 1))⁻¹ := lt_min hδ (by positivity)
  filter_upwards [Metric.eball_mem_nhds (h.solution p) (ENNReal.ofReal_pos.2 hδ')] with y hy
  have hA := Perturbation.isSolution_of_problem y.isSolution
  have hf := hA.isConnection.sub (h.isSolution_planeTranslate p).isConnection
  obtain ⟨τ, v, hv, h2⟩ := h.exists_isGaugeEquivalent hA
  set d := (edist y (h.solution p)).toReal
  have hd : edist y (h.solution p) = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal (hy.trans ENNReal.ofReal_lt_top).ne).symm
  have hdδ : d ≤ min δ (2 * (|C| + 1))⁻¹ := ENNReal.toReal_le_of_le_ofReal hδ'.le hy.le
  have h3 : (wallMetric r).sectionDist y.field (planeTranslate r a p) ≤ ENNReal.ofReal d :=
    (le_max_right _ _).trans hd.le
  rw [MetricFrame.sectionDist_eq (hf.1.memLp 2 (.of_compactSpace _)).1] at h3
  obtain ⟨m, w, h4, h5⟩ := h1 v hv τ _ hf (by simpa [planeTranslate] using h2.symm) d
    (hdδ.trans (min_le_left _ _))
    (ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg ((le_max_left _ _).trans h3))
    (ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg ((le_max_right _ _).trans h3))
  have h6 : C * d ≤ |C| * d := mul_le_mul_of_nonneg_right (le_abs_self C) ENNReal.toReal_nonneg
  have h7 : |C| * d ≤ 1 / 2 := by
    have h8 : d * (2 * (|C| + 1)) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]
      exact hdδ.trans (min_le_right _ _)
    nlinarith [show 0 ≤ d from ENNReal.toReal_nonneg]
  obtain ⟨hv1, h8⟩ := norm_sub_div_le (h5.trans h6) h7
  refine ⟨_, Problem.SolutionSpace.exists_smul_eq_iff.2
    ⟨rfl, (h2.trans (h.isGaugeEquivalent_planeTranslate τ m hv1)).symm⟩, ?_⟩
  rw [hd, edist_eq_enorm_sub, ← ofReal_norm, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((norm_le _).trans ?_)
  have h9 := (abs_sub_comm _ _).trans_le ((h4 0).trans h6)
  have h10 := (abs_sub_comm _ _).trans_le ((h4 1).trans h6)
  show |τ 0 + m 0 • 2 - p 0| + |τ 1 + m 1 • 2 - p 1| + ‖v.2 / v.1 - planePart p‖ ≤ D * d
  rw [zsmul_eq_mul, zsmul_eq_mul]
  refine (add_le_add (add_le_add h9 h10) h8).trans_eq ?_
  simp only [D]
  ring

/-- The solutions over one period are an open part of all solutions, and they move with positive
speed. -/
private theorem isOpenEmbedding_solution {V : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsOpen V)
    {s t : ℝ} (hV' : V ⊆ {p | p 0 ∈ Ioo s (s + 2) ∧ p 1 ∈ Ioo t (t + 2)}) :
    IsOpenEmbedding (V.domRestrict fun p => (OrbitSpace.mk (h.solution p) :
      OrbitSpace (wallLine r).toQuaternionBundle.boundedGaugeGroup _)) ∧
    ∀ p ∈ V, ∃ C : ℝ≥0, ∀ᶠ q in 𝓝 p, ∀ g : (wallLine r).toQuaternionBundle.boundedGaugeGroup,
      edist q p ≤ C * edist (g • h.solution q) (h.solution p) :=
  isOpenEmbedding_and_le hV h.continuous_solution.continuousOn
    (fun _ hp _ hq hpq => h.solution_injOn hK hr0 hr hε0 hε (hV' hp) (hV' hq)
      (Problem.SolutionSpace.exists_smul_eq_iff.1 hpq).2)
    fun p _ => h.eventually_exists hK hr0 hr hε0 hε p

/-- **Positive families near the wall** over one period of the torus. -/
theorem exists_isPositiveFamily
    (o : ((0 : Perturbation (wallLine r).toQuaternionBundle).family Unit).Signs univ) (s t : ℝ) :
    ∃ σ : ℤˣ, (σ • o).IsPositiveFamily (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      {p | p 0 ∈ Ioo s (s + 2) ∧ p 1 ∈ Ioo t (t + 2)} h.solution := by
  obtain ⟨hV, hV'⟩ := isOpen_and_isPreconnected s t
  obtain ⟨h1, h2⟩ := h.isOpenEmbedding_solution hK hr0 hr hε0 hε hV Subset.rfl
  exact Family.Signs.exists_isPositiveFamily_of_le (fun _ => trivial)
    (fun z => (exists_hasGap_and_isRegularPoint hr0
      (Perturbation.isSolution_of_problem z.isSolution)).1)
    (QuaternionBundle.exists_isPositiveFamily_of_isRegularPoint
      (fun _ => exists_hasGap_and_isRegularPoint hr0) o) hV hV' h1
    (h.isSmoothFamily_planeTranslate.mono (subset_univ _)) contDiffOn_const h2

end IsPlaneFamily

end FurtherProofs.InstantonKnot
