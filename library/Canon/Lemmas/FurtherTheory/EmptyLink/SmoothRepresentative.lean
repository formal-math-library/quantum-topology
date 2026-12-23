/-
Smooth representatives of flat connections of class `C¹`.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.LocalParallel
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Smooth representatives of flat connections

On a closed framed three-manifold a flat connection with continuously differentiable components is
carried to a smooth one by a gauge transformation of class `C¹`: the local gauges in which it is
trivial differ by constants, so their mean over a partition of unity is a smooth multiple of each
of them.

* `FurtherTheory.EmptyLink.exists_smooth_of_flat`: the smooth connection.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {b : Form M}

/-- The quotient of two parallel functions is locally constant. -/
theorem eventually_eq_mul_of_parallel {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) {u v : M → ℍ[ℝ]}
    (hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 u U) (hv : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 v V)
    (hre : ∀ a x, (b a x).re = 0) (hu1 : ∀ x ∈ U, ‖u x‖ = 1)
    (hud : ∀ x ∈ U, ∀ a, e.deriv a u x = -(b a x * u x))
    (hvd : ∀ x ∈ V, ∀ a, e.deriv a v x = -(b a x * v x)) {x : M} (hx : x ∈ U ∩ V) :
    ∀ᶠ y in 𝓝 x, v y = u y * (star (u x) * v x) := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hO := hU.inter hV
  have hum : ∀ z ∈ U ∩ V, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) u z := fun z hz =>
    (hu.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt one_ne_zero
  have hvm : ∀ z ∈ U ∩ V, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) v z := fun z hz =>
    (hv.contMDiffAt (hV.mem_nhds hz.2)).mdifferentiableAt one_ne_zero
  have hsm : ∀ z ∈ U ∩ V, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (u y)) z :=
    fun z hz => by
      simp only [← hL]
      exact L.differentiableAt.mdifferentiableAt.comp z (hum z hz)
  have hfm : ∀ z ∈ U ∩ V, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (u y) * v y) z :=
    fun z hz => (hsm z hz).mul (hvm z hz)
  have hzero : ∀ z ∈ U ∩ V, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (u y) * v y) z = 0 := by
    intro z hz
    have hd : ∀ a, e.deriv a (fun y => star (u y) * v y) z = 0 := fun a => by
      rw [e.deriv_fun_mul a (hsm z hz) (hvm z hz), e.deriv_star a (hum z hz), hud z hz.1,
        hvd z hz.2, star_neg, star_mul, Quaternion.star_eq_neg.2 (hre a z)]
      simp [mul_assoc]
    refine ContinuousLinearMap.ext fun w => ?_
    rw [e.isFrame.coeff_sum_eq (fun _ => w) (mem_univ z), map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [map_smul]
      exact (congrArg (fun q : ℍ[ℝ] => e.isFrame.coeff l z w • q) (hd l)).trans (smul_zero _)
  filter_upwards [Manifold.eventually_eq_of_mfderiv_eq_zero hO hfm hzero hx, hU.mem_nhds hx.1]
    with y hy hyU
  rw [← hy, ← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu1 y hyU]
  simp

/-- The curvature at a point depends on the form near the point. -/
theorem starCurvature_congr {A A' : Form M} {x : M} (h : ∀ a, A a =ᶠ[𝓝 x] A' a) (a : Fin 3) :
    starCurvature e A a x = starCurvature e A' a x := by
  have hd : ∀ c d, e.deriv c (A d) x = e.deriv c (A' d) x := fun c d =>
    congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℍ[ℝ] => T (e.toFun c x)) (h d).mfderiv_eq
  simp only [starCurvature, hd, (h _).eq_of_nhds]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function without zeros divided by its norm is a gauge transformation. -/
theorem inv_norm_smul_mem_gaugeGroup {s : M → ℍ[ℝ]} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (h0 : ∀ x, s x ≠ 0) : (fun x => ‖s x‖⁻¹ • s x) ∈ gaugeGroup M := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => ‖s y‖⁻¹) x :=
      ((contDiffAt_norm ℝ (h0 x)).inv (norm_ne_zero_iff.2 (h0 x))).comp_contMDiffAt (hs x)
    exact hn.smul (hs x)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]

/-- On a closed manifold there is a map to the unit quaternions which near every point is the
product of a parallel function and a smooth gauge transformation. -/
theorem exists_eventually_eq_parallel_mul [T2Space M] [CompactSpace M]
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a)) (hre : ∀ a x, (b a x).re = 0)
    (hflat : starCurvature e b = 0) :
    ∃ g : M → ℍ[ℝ], ∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ u : M → ℍ[ℝ],
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 u U ∧ (∀ y ∈ U, ‖u y‖ = 1) ∧
        (∀ y ∈ U, ∀ a, e.deriv a u y = -(b a y * u y)) ∧
          ∃ h ∈ gaugeGroup M, ∀ᶠ y in 𝓝 x, g y = u y * h y := by
  classical
  choose U hUo hUp u hu hux using fun p : M =>
    exists_parallel_nhds hb hre hflat p (ε := 1 / 4) (by norm_num)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    fun x _ => mem_iUnion.2 ⟨x, hUp x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ
    (fun i : t => U i) (fun i => hUo i) (ht.trans_eq (biUnion_eq_iUnion _ _))
  set Q : M → ℍ[ℝ] := fun y => ∑ i, f i y • u i y
  refine ⟨fun y => ‖Q y‖⁻¹ • Q y, fun x => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine ⟨U i, hUo i, hxi, u i, hu i, fun y hy => (hux i y hy).1, fun y hy => (hux i y hy).2.2, ?_⟩
  -- the constants by which the other parallel functions differ from this one
  set c : t → ℍ[ℝ] := fun j => if x ∈ U j then star (u i x) * u j x else 1
  have hc : ∀ j, ‖c j - 1‖ ≤ 1 / 2 := fun j => by
    by_cases hxj : x ∈ U j
    · have h1 : star (u i x) * u i x = 1 := by
        simp [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, (hux i x hxi).1]
      rw [show c j = star (u i x) * u j x from if_pos hxj, ← h1, ← mul_sub, norm_mul, norm_star,
        (hux i x hxi).1, one_mul, ← sub_sub_sub_cancel_right _ _ (1 : ℍ[ℝ])]
      exact (norm_sub_le _ _).trans (by linarith [(hux i x hxi).2.1, (hux j x hxj).2.1])
    · rw [show c j = 1 from if_neg hxj, sub_self, norm_zero]
      norm_num
  set s : M → ℍ[ℝ] := fun y => ∑ j, f j y • c j
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s :=
    ContMDiff.sum fun j _ => (f j).contMDiff.smul contMDiff_const
  have hs0 : ∀ y, s y ≠ 0 := fun y hy => by
    have h1 : ∑ j, f j y = 1 :=
      (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (mem_univ y))
    have h2 : s y - 1 = ∑ j, f j y • (c j - 1) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul, s]
    have h3 : ‖s y - 1‖ ≤ ∑ j, f j y * (1 / 2) := by
      rw [h2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (f.nonneg j y)]
      exact mul_le_mul_of_nonneg_left (hc j) (f.nonneg j y)
    rw [← Finset.sum_mul, h1, hy, zero_sub, norm_neg, norm_one] at h3
    norm_num at h3
  refine ⟨_, inv_norm_smul_mem_gaugeGroup hs hs0, ?_⟩
  have hQ : ∀ᶠ y in 𝓝 x, Q y = u i y * s y := by
    have h : ∀ j, ∀ᶠ y in 𝓝 x, f j y • u j y = u i y * (f j y • c j) := fun j => by
      by_cases hxj : x ∈ U j
      · filter_upwards [eventually_eq_mul_of_parallel (hUo i) (hUo j) (hu i) (hu j) hre
          (fun y hy => (hux i y hy).1) (fun y hy => (hux i y hy).2.2)
          (fun y hy => (hux j y hy).2.2) ⟨hxi, hxj⟩] with y hy
        rw [hy, mul_smul_comm, show c j = star (u i x) * u j x from if_pos hxj]
      · filter_upwards [(isClosed_tsupport (f j)).isOpen_compl.mem_nhds fun h => hxj (hf j h)]
          with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul, mul_zero]
    filter_upwards [eventually_all.2 h] with y hy
    simp only [Q, s, hy, Finset.mul_sum]
  filter_upwards [hQ, (hUo i).mem_nhds hxi] with y hy hyU
  simp only [hy]
  rw [norm_mul, (hux i y hyU).1, one_mul, mul_smul_comm]

/-- **Smooth representatives.**  On a closed framed three-manifold a flat connection of class `C¹`
is carried to a smooth flat connection by a gauge transformation of class `C¹`. -/
theorem exists_smooth_of_flat [T2Space M] [CompactSpace M]
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a)) (hre : ∀ a x, (b a x).re = 0)
    (hflat : starCurvature e b = 0) :
    ∃ g : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 g ∧ (∀ x, ‖g x‖ = 1) ∧
      IsConnection (gaugeTransform e g b) ∧ starCurvature e (gaugeTransform e g b) = 0 := by
  obtain ⟨g, hg⟩ := exists_eventually_eq_parallel_mul hb hre hflat
  choose U hUo hUx u hu hu1 hud h hh hgh using hg
  -- near every point the transform of the connection is a pure gauge
  have hA : ∀ x a, gaugeTransform e g b a =ᶠ[𝓝 x] gaugeTransform e (h x) 0 a := fun x a => by
    filter_upwards [(hgh x).eventually_nhds, (hUo x).mem_nhds (hUx x)] with y hy hyU
    have huy : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (u x) y :=
      ((hu x).contMDiffAt ((hUo x).mem_nhds hyU)).mdifferentiableAt one_ne_zero
    have hd : e.deriv a g y = u x y * e.deriv a (h x) y + -(b a y * u x y) * h x y := by
      rw [← hud x y hyU, ← e.deriv_fun_mul a huy (mdifferentiableAt_of_mem_gaugeGroup (hh x) y)]
      exact congrArg (fun T : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => T (e.toFun a y))
        (EventuallyEq.mfderiv_eq hy)
    have hu0 : u x y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1 x y hyU])
    rw [gaugeTransform, gaugeTransform, hd, hy.self_of_nhds, mul_assoc, ← mul_add,
      ← mul_assoc (b a y), neg_mul, add_neg_cancel_comm_assoc, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀ hu0]
    simp
  refine ⟨g, fun x => ?_, fun x => ?_, fun a => ⟨fun x => ?_, fun x => ?_⟩,
    funext fun a => funext fun x => ?_⟩
  · exact (contDiff_mul.contDiffAt.comp_contMDiffAt
      (((hu x).contMDiffAt ((hUo x).mem_nhds (hUx x))).prodMk_space
        ((hh x).1.of_le (by simp) x))).congr_of_eventuallyEq (hgh x)
  · rw [(hgh x).self_of_nhds, norm_mul, hu1 x x (hUx x), (hh x).2 x, one_mul]
  · exact ((isConnection_gaugeTransform e (hh x) isConnection_trivial a).1 x).congr_of_eventuallyEq
      (hA x a)
  · rw [(hA x a).eq_of_nhds]
    exact (isConnection_gaugeTransform e (hh x) isConnection_trivial a).2 x
  · rw [starCurvature_congr (hA x), starCurvature_gaugeTransform_zero e (hh x)]

end FurtherTheory.EmptyLink
