/-
Charts of space at the simple points of the projection of a link.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.SaddleCobordism.LinkProduct
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Sides
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.StrandChart

/-!
# Charts of space at the strands of a link

## Main result

* `FurtherProofs.SingularCube.exists_isStrandChart`: at a simple point of the vertical projection
  of a link there is a chart in which the link is an axis.
-/

open Set Filter Topology Diagram Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The chart of space spanned by the curve `F`, a horizontal vector and the vertical direction. -/
private def curveChart (F : ℝ → EuclideanSpace ℝ (Fin 3)) (N : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  F (q 1) + (ε * Real.arctan (q 2)) • !₂[N 0, N 1, 0] + q 0 • EuclideanSpace.single 2 1

section

variable {F : ℝ → EuclideanSpace ℝ (Fin 3)} {N : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}

/-- The vertical projection of the chart. -/
private theorem vertProj_curveChart (q : EuclideanSpace ℝ (Fin 3)) :
    vertProj (curveChart F N ε q) = vertProj (F (q 1)) + (ε * Real.arctan (q 2)) • N := by
  ext k
  fin_cases k <;> simp [curveChart, vertProj]

/-- The signed area with the horizontal vector does not see this vector. -/
private theorem planeDet_add_smul (u : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    planeDet (u + a • N) N = planeDet u N := by
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The chart is one. -/
private theorem isColumnChart_curveChart (hF : ContDiff ℝ ∞ F) (hε : 0 < ε)
    (h : ∀ u, 0 < planeDet (vertProj (deriv F u)) N) : IsColumnChart (curveChart F N ε) := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    fun i => contDiff_euclidean.1 contDiff_id i
  have hc : ContDiff ℝ ∞ (curveChart F N ε) := ((hF.comp (hk 1)).add ((contDiff_const.mul
    (Real.contDiff_arctan.comp (hk 2))).smul contDiff_const)).add ((hk 0).smul contDiff_const)
  have hN : N ≠ 0 := fun h0 => by simpa [planeDet, h0] using h 0
  have hmono : StrictMono fun u => planeDet (vertProj (F u)) N := by
    refine strictMono_of_deriv_pos fun u => ?_
    have h1 : ∀ i : Fin 3, HasDerivAt (fun u => F u i) (deriv F u i) u := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
        (hF.differentiable (by simp) u).hasDerivAt
    have h2 := (((h1 0).mul_const (N 1)).sub ((h1 1).mul_const (N 0))).deriv
    exact (h u).trans_eq h2.symm
  have hinj : Function.Injective (curveChart F N ε) := by
    intro p q hpq
    have h1 := congrArg vertProj hpq
    rw [vertProj_curveChart, vertProj_curveChart] at h1
    have h2 := congrArg (fun u => planeDet u N) h1
    simp only [planeDet_add_smul] at h2
    have h3 : p 1 = q 1 := hmono.injective h2
    rw [h3, add_right_inj] at h1
    have h4 : p 2 = q 2 :=
      Real.arctan_injective (mul_left_cancel₀ hε.ne' (smul_left_injective ℝ hN h1))
    have h5 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hpq
    simp only [curveChart, h3, h4, PiLp.add_apply, add_right_inj] at h5
    ext k
    fin_cases k
    · simpa using h5
    · exact h3
    · exact h4
  refine ⟨⟨hc.contMDiff, fun q => ?_, hinj.injOn⟩, hinj, 1, one_pos, fun q r => ?_⟩
  · have hd : ∀ v, fderiv ℝ (curveChart F N ε) q v = v 1 • deriv F (q 1) +
        (ε * (1 / (1 + q 2 ^ 2) * v 2)) • !₂[N 0, N 1, 0] + v 0 • EuclideanSpace.single 2 1 := by
      intro v
      have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      have h0 : HasDerivAt (fun r : ℝ => curveChart F N ε (q + r • v))
          (fderiv ℝ (curveChart F N ε) q v) 0 := HasFDerivAt.comp_hasDerivAt_of_eq 0
        (hc.differentiable (by simp) q).hasFDerivAt hl (by simp)
      have hl' : ∀ i : Fin 3, HasDerivAt (fun r : ℝ => (q + r • v) i) (v i) 0 := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
      have d1 : HasDerivAt (fun r : ℝ => F ((q + r • v) 1)) (v 1 • deriv F (q 1)) 0 :=
        HasDerivAt.scomp_of_eq 0 (hF.differentiable (by simp) (q 1)).hasDerivAt (hl' 1) (by simp)
      have d2 : HasDerivAt (fun r : ℝ => Real.arctan ((q + r • v) 2)) (1 / (1 + q 2 ^ 2) * v 2) 0 :=
        HasDerivAt.comp_of_eq (h₂ := Real.arctan) 0 (Real.hasDerivAt_arctan (q 2)) (hl' 2) (by simp)
      exact h0.unique ((d1.add ((d2.const_mul ε).smul_const _)).add ((hl' 0).smul_const _))
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, hd]
    have h1 : 0 < ε * (1 / (1 + q 2 ^ 2)) := by positivity
    refine (mul_pos h1 (h (q 1))).trans_eq ?_
    simp [planeDet, vertProj]
    ring
  · ext k
    fin_cases k <;> simp [curveChart]
    ring

end

/-- **Charts at the strands.**  At a simple point of the vertical projection of a link there is a
chart of space in which the link is the second axis, over any neighbourhood of the point. -/
theorem exists_isStrandChart {n : ℕ} {D : PlaneDiagram n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : D.IsProjectionOf K) {i : Fin n} {t : ℝ}
    (ht : D i t ∉ D.crossings) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ψ, IsStrandChart K ψ ∧ ψ 0 = K i t ∧ ∀ q, dist (vertProj (ψ q)) (D i t) < ρ := by
  set N := leftTurn (deriv (D i) t)
  have hc : Continuous fun u => planeDet (deriv (D i) u) N := by
    have h0 := (D.contDiff i).continuous_deriv (by simp)
    simp only [planeDet]
    fun_prop
  -- near the parameter the curve runs across the horizontal vector
  obtain ⟨δ, hδ, hdet⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto t).eventually_const_lt
    (planeDet_leftTurn (D.deriv_ne_zero i t)))
  have hmono : StrictMonoOn (fun u => planeDet (D i u) N) (Ioo (t - δ) (t + δ)) := by
    have hd : ∀ u, HasDerivAt (fun u => planeDet (D i u) N) (planeDet (deriv (D i) u) N) u :=
      fun u => by
        have h1 : ∀ k : Fin 2, HasDerivAt (fun u => D i u k) (deriv (D i) u k) u := fun k =>
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u
            ((D.contDiff i).differentiable (by simp) u).hasDerivAt
        exact ((h1 0).mul_const (N 1)).sub ((h1 1).mul_const (N 0))
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioo] at hu
    rw [(hd u).deriv]
    exact hdet (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  -- a disk of the plane over which there is only this strand
  obtain ⟨U, hU, htU, hUsub⟩ := K.exists_isOpen_inter_carrier_subset i t hδ
  obtain ⟨r, hr, hsep⟩ : ∃ r > (0 : ℝ), ∀ y ∈ K.carrier, dist (vertProj y) (D i t) < r → y ∈ U := by
    have h1 : IsClosed (vertProj '' (K.carrier \ U)) :=
      ((K.isCompact_carrier.diff hU).image vertProjL.continuous).isClosed
    have h2 : D i t ∉ vertProj '' (K.carrier \ U) := by
      rintro ⟨y, ⟨hy, hyU⟩, e⟩
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
      refine ht ⟨i, j, t, s, rfl, (hK.1 j s).trans e, ?_⟩
      rintro ⟨rfl, k, hk⟩
      refine hyU ?_
      rwa [← (K.periodic i).int_mul k s, ← hk, add_sub_cancel]
    obtain ⟨r, hr, h3⟩ := Metric.isOpen_iff.1 h1.isOpen_compl _ h2
    exact ⟨r, hr, fun y hy hyr => by_contra fun hyU => h3 hyr ⟨y, ⟨hy, hyU⟩, rfl⟩⟩
  have hcA : Continuous fun z : ℝ × ℝ => D i (t + z.1) + z.2 • N := by
    have := (D.contDiff i).continuous
    fun_prop
  obtain ⟨ε₀, hε₀, hA⟩ := Metric.eventually_nhds_iff.1
    ((hcA.tendsto' (0, 0) (D i t) (by simp)).eventually (Metric.ball_mem_nhds _ (lt_min hr hρ)))
  obtain ⟨ε, hε, hεδ, hε0⟩ : ∃ ε > (0 : ℝ), 2 * ε ≤ δ ∧ 2 * ε ≤ ε₀ :=
    ⟨min δ ε₀ / 2, by positivity, by linarith [min_le_left δ ε₀], by linarith [min_le_right δ ε₀]⟩
  have hat : ∀ u, |ε * Real.arctan u| < 2 * ε := fun u => by
    rw [abs_mul, abs_of_pos hε, mul_comm]
    refine mul_lt_mul_of_pos_right (abs_lt.2 ⟨?_, ?_⟩) hε
    · linarith [Real.neg_pi_div_two_lt_arctan u, Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two u, Real.pi_le_four]
  let F : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => K i (t + ε * Real.arctan u)
  have hF : ContDiff ℝ ∞ F :=
    (K.contDiff i).comp (contDiff_const.add (contDiff_const.mul Real.contDiff_arctan))
  have hFp : ∀ u, vertProj (F u) = D i (t + ε * Real.arctan u) := fun u => (hK.1 _ _).symm
  have hdist : ∀ q, dist (vertProj (curveChart F N ε q)) (D i t) < min r ρ := fun q => by
    rw [vertProj_curveChart, hFp]
    refine hA (y := (ε * Real.arctan (q 1), ε * Real.arctan (q 2))) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt ((hat _).trans_le hε0) ((hat _).trans_le hε0)
  refine ⟨curveChart F N ε, ⟨isColumnChart_curveChart hF hε fun u => ?_,
    fun q => ⟨fun hq => ?_, ?_⟩⟩, by simp [curveChart, F],
    fun q => (hdist q).trans_le (min_le_right _ _)⟩
  · have h1 : vertProj (deriv F u) =
        (ε * (1 / (1 + u ^ 2))) • deriv (D i) (t + ε * Real.arctan u) := by
      rw [← deriv_vertProj_comp (hF.differentiable (by simp) u), funext hFp]
      exact (((D.contDiff i).differentiable (by simp) _).hasDerivAt.scomp u
        (((Real.hasDerivAt_arctan u).const_mul ε).const_add t)).deriv
    have h2 := hdet (y := t + ε * Real.arctan u) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (hat u).trans_le hεδ)
    have h3 : 0 < ε * (1 / (1 + u ^ 2)) := by positivity
    rw [h1]
    refine (mul_pos h3 h2).trans_eq ?_
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨u, hu, e⟩ := hUsub ⟨hq, hsep _ hq ((hdist q).trans_le (min_le_left _ _))⟩
    have h1 := congrArg vertProj e
    rw [vertProj_curveChart, hFp, ← hK.1] at h1
    have h2 := congrArg (fun u => planeDet u N) h1
    simp only [planeDet_add_smul] at h2
    have h3 := abs_lt.1 ((hat (q 1)).trans_le hεδ)
    have h4 : u = t + ε * Real.arctan (q 1) :=
      hmono.injOn hu ⟨by linarith [h3.1], by linarith [h3.2]⟩ h2
    have hN : N ≠ 0 := fun h0 => by
      simpa [planeDet, h0] using hdet (dist_self t ▸ hδ)
    have h5 : q 2 = 0 := by
      rw [h4, left_eq_add, smul_eq_zero] at h1
      exact Real.arctan_eq_zero_iff.1 ((mul_eq_zero.1 (h1.resolve_right hN)).resolve_left hε.ne')
    refine ⟨?_, h5⟩
    have h6 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    simpa [curveChart, h4, h5, F] using h6
  · rintro ⟨h0, h2⟩
    have e : curveChart F N ε q = K i (t + ε * Real.arctan (q 1)) := by simp [curveChart, h0, h2, F]
    exact e ▸ mem_iUnion.2 ⟨i, mem_range_self _⟩

end FurtherProofs.SingularCube
