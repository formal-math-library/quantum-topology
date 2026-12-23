/-
Existence of the double cover of the ball branched along a pushed-in surface.
-/
import Canon.Lemmas.GordonLitherland.Branched.ExistenceAtlas
import Canon.Lemmas.GordonLitherland.Branched.ExistenceSpace
import Canon.Lemmas.BranchedCover.EvenlyCovered

/-!
# Existence of the branched double cover of the ball

For a surface pushed into the ball the space `Knot.GordonLitherland.CoverData.coverSet` is
parametrised near its points over the pushed surface by `(y₀, y₁, z) ↦ (y₀, y₁, z ^ 2)` read in a
ball chart, and elsewhere by the sheets.  So it is a compact oriented manifold with boundary, and
its projection is the double cover of the ball branched along the pushed surface.

## Main results

* `Knot.GordonLitherland.CoverData.exists_isBranchedDoubleCoverOfBall`.
* `Knot.Link.IsPushedIn.exists_isBranchedDoubleCoverOfBall`: every push-in of a spanning surface
  has a double cover branched along it.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Metric Manifold

noncomputable section

namespace Knot.GordonLitherland

open Manifold.IsBranchedDoubleCoverOfBall (normalSquare)

/-- The square in the normal plane is smooth. -/
theorem contDiff_normalSquare : ContDiff ℝ ∞ normalSquare := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun y : E4 => y j := fun j =>
    (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact ((hc 2).pow 2).sub ((hc 3).pow 2)
  · exact (contDiff_const.mul (hc 2)).mul (hc 3)

/-- The Jacobian of the square in the normal plane. -/
theorem det_fderiv_normalSquare (z : E4) :
    (fderiv ℝ normalSquare z).det = 4 * (z 2 ^ 2 + z 3 ^ 2) := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hd := (contDiff_normalSquare.differentiable (by simp) z).hasFDerivAt
  have hp : ∀ (i : Fin 4) (v : E4),
      fderiv ℝ normalSquare z v i = fderiv ℝ (fun y => normalSquare y i) z v :=
    fun i v => by
      rw [((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp z hd).fderiv
        (𝕜 := ℝ) (f := fun y => normalSquare y i)]
      rfl
  have h : ∀ j : Fin 4, HasFDerivAt (fun y : E4 => y j) (EuclideanSpace.proj j : E4 →L[ℝ] ℝ) z :=
    fun j => (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).hasFDerivAt
  have e0 : fderiv ℝ (fun y => normalSquare y 0) z = _ := (h 0).fderiv
  have e1 : fderiv ℝ (fun y => normalSquare y 1) z = _ := (h 1).fderiv
  have e2 : fderiv ℝ (fun y => normalSquare y 2) z = _ :=
    (((h 2).mul (h 2)).sub ((h 3).mul (h 3))).fderiv |> (congrArg (fun g => fderiv ℝ g z) (by
      ext y; simp [normalSquare, pow_two])).trans
  have e3 : fderiv ℝ (fun y => normalSquare y 3) z = _ := ((h 2).const_mul 2 |>.mul (h 3)).fderiv
      |> (congrArg (fun g => fderiv ℝ g z) (by ext y; simp [normalSquare])).trans
  have hM : LinearMap.toMatrix b b (fderiv ℝ normalSquare z : E4 →ₗ[ℝ] E4) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2 * z 2, -(2 * z 3); 0, 0, 2 * z 3, 2 * z 2] := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, hp]
    fin_cases i <;> fin_cases j <;> simp [e0, e1, e2, e3] <;> ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  ring

/-- A ball chart restricted to an open set is a ball chart. -/
theorem IsBallChart.restrOpen {φ : OpenPartialHomeomorph E4 E4} (h : IsBallChart φ) {O : Set E4}
    (hO : IsOpen O) : IsBallChart (φ.restrOpen O hO) :=
  ⟨h.contDiffOn.mono inter_subset_left, h.contDiffOn_symm.mono inter_subset_left,
    fun y hy => h.nonneg_iff y hy.1, fun y hy => h.eq_zero_iff y hy.1,
    fun y hy => h.det_pos y hy.1⟩

/-- The inverse of a ball chart has positive Jacobian. -/
theorem IsBallChart.det_symm_pos {φ : OpenPartialHomeomorph E4 E4} (h : IsBallChart φ) {z : E4}
    (hz : z ∈ φ.target) : 0 < (fderiv ℝ φ.symm z).det := by
  have hy := φ.map_target hz
  have hd := ((h.contDiffOn_symm.differentiableOn (by simp)).differentiableAt
    (φ.open_target.mem_nhds hz)).hasFDerivAt
  have hd' := ((h.contDiffOn.differentiableOn (by simp)).differentiableAt
    (φ.open_source.mem_nhds hy)).hasFDerivAt
  have he := ((hd'.comp z hd).congr_of_eventuallyEq (eventually_of_mem
    (φ.open_target.mem_nhds hz) fun w hw => (φ.right_inv hw).symm)).unique (hasFDerivAt_id z)
  have := congrArg ContinuousLinearMap.det he
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    at this
  simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at this
  exact pos_of_mul_pos_right (this ▸ one_pos) (h.det_pos _ hy).le

/-- A point of a ball chart's range at nonnegative height is a point of the ball. -/
theorem IsBallChart.symm_mem_closedBall {φ : OpenPartialHomeomorph E4 E4} (h : IsBallChart φ)
    {z : E4} (hz : z ∈ φ.target) (h0 : 0 ≤ z 0) : φ.symm z ∈ closedBall (0 : E4) 1 := by
  rw [mem_closedBall_zero_iff, ← h.nonneg_iff _ (φ.map_target hz), φ.right_inv hz]
  exact h0

/-- A ball chart is a chart of four-space. -/
theorem IsBallChart.mem_maximalAtlas {φ : OpenPartialHomeomorph E4 E4} (h : IsBallChart φ) :
    φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ E4 := by
  exact φ.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 h.contDiffOn)
    (contMDiffOn_iff_contDiffOn.2 h.contDiffOn_symm)

namespace CoverData

variable {F C : Set E3} {f : E3 → ℝ} (D : CoverData F f) (hd : IsDepth F C f)
include hd

/-- The parametrisation of the cover at the pushed surface, with the ball chart in which it is
the square in the normal plane. -/
theorem exists_branchParam {y₀ : E4} (hy₀ : y₀ ∈ branchSet F f) :
    ∃ (φ : OpenPartialHomeomorph E4 E4) (c : DomainChart (𝓡∂ 4) D.coverSet),
      IsBallChart φ ∧ y₀ ∈ φ.source ∧
      φ '' (φ.source ∩ branchSet F f) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} ∧
      Atlas.IsPositive (branchSet F f) c ∧ c.source = {m | m.1 ∈ φ.source} ∧
      c.domain = normalSquare ⁻¹' φ.target ∧
      ∀ m ∈ D.coverSet ∩ c.source, φ m.1 = normalSquare (c.coord m) := by
  obtain ⟨x₀, hx₀, rfl⟩ := hy₀
  obtain ⟨ψ, ν, hxψ, hsub, hl⟩ := D.exists_localForm x₀ hx₀
  obtain ⟨φ₁, hφ₁, hy₁, hrad, hdir, hlast⟩ :=
    exists_isBallChart_branch hl.mem_atlas D.contDiff_depth hl.depth hxψ (hd.mem_Ico hx₀).2
  set φ := φ₁.restrOpen D.core D.isOpen_core
  have hφ : IsBallChart φ := hφ₁.restrOpen D.isOpen_core
  have hcore : ∀ y ∈ φ.source, y ∈ D.core := fun y hy => hy.2
  have hψ0 : ∀ x ∈ ψ.source, (ψ x 0 = 0 ↔ D.field x = 0) := fun x hx => by
    have hn : ν x ≠ 0 := fun e => by simpa [e] using hl.norm_eq x hx
    rw [hl.apply_eq x hx, smul_eq_zero]
    simp [hn]
  have hbranch : ∀ y ∈ φ.source,
      y ∈ branchSet F f ↔ 0 ≤ φ y 0 ∧ φ y 2 = 0 ∧ φ y 3 = 0 := fun y hy => by
    have hr : y ∈ radialDom := hrad hy.1
    have hρ : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_radialDom hr)
    have hx := hdir y hy.1
    rw [hφ.nonneg_iff y hy, show φ y 2 = _ from (hlast y hy.1).1,
      show φ y 3 = _ from (hlast y hy.1).2, hψ0 _ hx]
    conv_lhs => rw [← smul_stereoInv_radialPoint hr, hd.smul_mem_branchSet_iff hρ]
    rw [D.mem_iff _ (hsub hx)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by linarith, by linarith, h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h3, by linarith⟩, by linarith⟩
  have hνsm : ContDiffOn ℝ ∞ (fun y => ν (radialPoint y)) φ.source :=
    hl.contDiffOn.comp (contDiffOn_radialPoint.mono fun y hy => hrad hy.1) fun y hy => hdir y hy.1
  have hφ' : ∀ z ∈ normalSquare ⁻¹' φ.target, φ.symm (normalSquare z) ∈ φ.source := fun z hz =>
    φ.map_target hz
  set co : E4 × (ℝ × E3) → E4 := fun m =>
    !₂[φ m.1 0, φ m.1 1, m.2.1, ⟪ν (radialPoint m.1), m.2.2⟫_ℝ] with hco
  set pa : E4 → E4 × (ℝ × E3) := fun z =>
    (φ.symm (normalSquare z), (z 2, z 3 • ν (radialPoint (φ.symm (normalSquare z))))) with hpa
  have hsqco : ∀ m ∈ D.coverSet, m.1 ∈ φ.source → normalSquare (co m) = φ m.1 ∧
      m.2.2 = ⟪ν (radialPoint m.1), m.2.2⟫_ℝ • ν (radialPoint m.1) := fun m hm hms => by
    obtain ⟨h1, h2, h3⟩ :=
      (D.mk_mem_iff hd hl hsub hm.1 (hcore _ hms) (hdir _ hms.1) m.2.1 m.2.2).1 hm
    refine ⟨?_, h1⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.trans (hlast _ hms.1).1.symm
    · exact h3.trans (hlast _ hms.1).2.symm
  have hsm : ContDiffOn ℝ ∞ pa (normalSquare ⁻¹' φ.target) := by
    have h1 : ContDiffOn ℝ ∞ (fun z => φ.symm (normalSquare z)) (normalSquare ⁻¹' φ.target) :=
      hφ.contDiffOn_symm.comp contDiff_normalSquare.contDiffOn fun z hz => hz
    exact h1.prodMk (((EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contDiffOn).prodMk
      ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contDiffOn.smul
        (hνsm.comp h1 hφ')))
  let c : DomainChart (𝓡∂ 4) D.coverSet :=
    { source := {m | m.1 ∈ φ.source}
      domain := normalSquare ⁻¹' φ.target
      coord := co
      param := pa
      isOpen_source := φ.open_source.preimage continuous_fst
      isOpen_domain := φ.open_target.preimage contDiff_normalSquare.continuous
      contDiffOn_coord := by
        have h1 : ContDiffOn ℝ ∞ (fun m : E4 × (ℝ × E3) => φ m.1) {m | m.1 ∈ φ.source} :=
          hφ.contDiffOn.comp contDiff_fst.contDiffOn fun m hm => hm
        intro m hm
        refine contDiffWithinAt_euclidean.2 fun i => ?_
        fin_cases i
        · exact (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.comp_contDiffWithinAt
            (h1 m hm)
        · exact (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.comp_contDiffWithinAt
            (h1 m hm)
        · exact (contDiff_fst.comp contDiff_snd).contDiffWithinAt
        · exact ((hνsm.comp contDiff_fst.contDiffOn fun m hm => hm) m hm).inner ℝ
            (contDiff_snd.comp contDiff_snd).contDiffWithinAt
      contDiffOn_param := hsm
      coord_mem := fun m hm => by
        refine ⟨?_, Atlas.mem_range_iff.2 ((hφ.nonneg_iff _ hm.2).2
          (mem_closedBall_zero_iff.1 hm.1.1))⟩
        show normalSquare (co m) ∈ φ.target
        rw [(hsqco m hm.1 hm.2).1]
        exact φ.map_source hm.2
      param_mem := fun z hz => by
        have hy := hφ' z hz.1
        have h0 : 0 ≤ z 0 := Atlas.mem_range_iff.1 hz.2
        refine ⟨?_, hy⟩
        have hball := hφ.symm_mem_closedBall hz.1 (show 0 ≤ normalSquare z 0 from h0)
        have hv := φ.right_inv hz.1
        refine (D.mk_mem_iff hd hl hsub hball (hcore _ hy) (hdir _ hy.1) _ _).2 ?_
        have hn : ⟪ν (radialPoint (φ.symm (normalSquare z))),
            z 3 • ν (radialPoint (φ.symm (normalSquare z)))⟫_ℝ =
            z 3 := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hl.norm_eq _ (hdir _ hy.1),
            one_pow, mul_one]
        rw [hn]
        refine ⟨rfl, ?_, ?_⟩
        · exact (congrArg (fun v : E4 => v 2) hv).symm.trans (hlast _ hy.1).1
        · exact (congrArg (fun v : E4 => v 3) hv).symm.trans (hlast _ hy.1).2
      param_coord := fun m hm => by
        obtain ⟨h1, h2⟩ := hsqco m hm.1 hm.2
        show (φ.symm (normalSquare (co m)), _, _) = m
        rw [h1, φ.left_inv hm.2]
        exact Prod.ext rfl (Prod.ext rfl h2.symm)
      coord_param := fun z hz => by
        have hy := hφ' z hz.1
        show co (pa z) = z
        ext i
        fin_cases i
        · show φ (φ.symm (normalSquare z)) 0 = z 0
          rw [φ.right_inv hz.1]
          rfl
        · show φ (φ.symm (normalSquare z)) 1 = z 1
          rw [φ.right_inv hz.1]
          rfl
        · rfl
        · show ⟪ν _, z 3 • ν _⟫_ℝ = z 3
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hl.norm_eq _ (hdir _ hy.1),
            one_pow, mul_one] }
  have hJ : ∀ z ∈ c.domain, Atlas.projDet c z =
      (fderiv ℝ φ.symm (normalSquare z)).det * (4 * (z 2 ^ 2 + z 3 ^ 2)) := fun z hz => by
    have h1 := ((hφ.contDiffOn_symm.differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds hz)).hasFDerivAt
    have h2 := (contDiff_normalSquare.differentiable (by simp) z).hasFDerivAt
    show (fderiv ℝ (fun z => φ.symm (normalSquare z)) z).det = _
    rw [(h1.comp z h2).fderiv (𝕜 := ℝ) (f := fun z => φ.symm (normalSquare z)),
      ← det_fderiv_normalSquare z]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine ⟨φ, c, hφ, ⟨hy₁, D.cutSet_subset_core (branchSet_subset_cutSet
    (fun x hx => (hd.mem_Ico hx).1) ⟨x₀, hx₀, rfl⟩)⟩, ?_, ⟨fun z hz _ => ?_, fun z hz h0 hB => ?_,
    fun z hz h0 => ?_, fun z hz h0 => ?_⟩, rfl, rfl, fun m hm => (hsqco m hm.1 hm.2).1.symm⟩
  · refine Subset.antisymm ?_ fun z ⟨hz, hz'⟩ => ⟨φ.symm z, ⟨φ.map_target hz, ?_⟩, φ.right_inv hz⟩
    · rintro _ ⟨y, ⟨hy, hb⟩, rfl⟩
      exact ⟨φ.map_source hy, (hbranch y hy).1 hb⟩
    · rw [hbranch _ (φ.map_target hz), φ.right_inv hz]
      exact hz'
  · rw [hJ z hz]
    exact mul_nonneg (hφ.det_symm_pos hz).le (by positivity)
  · rw [hJ z hz]
    refine mul_pos (hφ.det_symm_pos hz) ?_
    by_contra hn
    have e2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    have e3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    refine hB ((hbranch _ (hφ' z hz)).2 ?_)
    rw [φ.right_inv hz]
    exact ⟨h0, by simp [normalSquare, e2, e3], by simp [normalSquare, e2, e3]⟩
  · have hlim : Tendsto (fun t : ℝ => z + t • (EuclideanSpace.single 0 1 +
        EuclideanSpace.single 2 1)) (𝓝[>] 0) (𝓝 z) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (c.isOpen_domain.mem_nhds hz), self_mem_nhdsWithin,
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ -z 2 from by
        rcases eq_or_ne (-z 2) 0 with e | e
        · exact eventually_mem_nhdsWithin.mono fun t ht => e ▸ ne_of_gt ht
        · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm e)))] with t ht ht0 ht2
    refine ⟨ht, by simp; linarith [show (0 : ℝ) < t from ht0], ?_⟩
    rw [hJ _ ht]
    refine mul_pos (hφ.det_symm_pos ht) (mul_pos (by norm_num) ?_)
    have hne : (z + t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1) : E4) 2 ≠ 0 := by
      simpa [eq_neg_iff_add_eq_zero, add_comm] using ht2
    positivity
  · rw [← hφ.eq_zero_iff _ (hφ' z hz), φ.right_inv hz]
    rfl

/-- The parametrisations of the cover by the sheets off the pushed surface. -/
theorem exists_sheetParam (hFc : IsCompact F) {y₀ : E4} {w₀ : ℝ × E3}
    (hm : (y₀, w₀) ∈ D.coverSet) (hb : y₀ ∉ branchSet F f) :
    ∃ c : DomainChart (𝓡∂ 4) D.coverSet,
      Atlas.IsPositive (branchSet F f) c ∧ (y₀, w₀) ∈ c.source := by
  obtain ⟨O, s₀, hO, hyO, hs₀, hne₀, hfib₀⟩ := D.exists_section hd hFc hm.1 hb
  obtain ⟨φ₁, hφ₁, hy₁⟩ := exists_isBallChart (mem_closedBall_zero_iff.1 hm.1)
  obtain ⟨s, hs, hw₀, hfib, hne⟩ : ∃ s : E4 → ℝ × E3, ContDiffOn ℝ ∞ s O ∧ w₀ = s y₀ ∧
      (∀ y ∈ O ∩ closedBall 0 1, ∀ w, (y, w) ∈ D.coverSet ↔ w = s y ∨ w = -s y) ∧
      ∀ y ∈ O ∩ closedBall 0 1, s y ≠ 0 := by
    rcases (hfib₀ y₀ ⟨hyO, hm.1⟩ w₀).1 hm with e | e
    · exact ⟨s₀, hs₀, e, hfib₀, hne₀⟩
    · exact ⟨-s₀, hs₀.neg, e, fun y hy w => by
        rw [hfib₀ y hy w, Pi.neg_apply, neg_neg, or_comm],
        fun y hy => neg_ne_zero.2 (hne₀ y hy)⟩
  set φ := φ₁.restrOpen O hO
  have hφ : IsBallChart φ := hφ₁.restrOpen hO
  set S : Set (E4 × (ℝ × E3)) :=
    {m | m.1 ∈ φ.source} ∩ {m | ‖m.2 - s m.1‖ < ‖m.2 + s m.1‖}
  have hSo : IsOpen S := by
    have hc : ContinuousOn (fun m : E4 × (ℝ × E3) => ‖m.2 + s m.1‖ - ‖m.2 - s m.1‖)
        {m | m.1 ∈ φ.source} := by
      have h := hs.continuousOn.comp continuous_fst.continuousOn
        (fun m (hm : m ∈ {m : E4 × (ℝ × E3) | m.1 ∈ φ.source}) => hm.2)
      exact ((continuous_snd.continuousOn.add h).norm).sub (continuous_snd.continuousOn.sub h).norm
    convert hc.isOpen_inter_preimage (φ.open_source.preimage continuous_fst)
      (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext m
    simp [S, sub_pos]
  have hS : ∀ y ∈ φ.source ∩ closedBall 0 1, (y, s y) ∈ S := fun y hy => by
    refine ⟨hy.1, ?_⟩
    show ‖s y - s y‖ < ‖s y + s y‖
    rw [sub_self, norm_zero, norm_pos_iff, ← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (hne y ⟨hy.1.2, hy.2⟩)
  have hsel : ∀ m ∈ D.coverSet, m ∈ S → m.2 = s m.1 := fun m hm' hmS => by
    refine ((hfib m.1 ⟨hmS.1.2, hm'.1⟩ m.2).1 hm').resolve_right fun e => ?_
    have := hmS.2
    simp only [mem_ofPred_eq, e, neg_add_cancel, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  let c : DomainChart (𝓡∂ 4) D.coverSet :=
    { source := S
      domain := φ.target
      coord := fun m => φ m.1
      param := fun z => (φ.symm z, s (φ.symm z))
      isOpen_source := hSo
      isOpen_domain := φ.open_target
      contDiffOn_coord := hφ.contDiffOn.comp contDiff_fst.contDiffOn fun m hm => hm.1
      contDiffOn_param := hφ.contDiffOn_symm.prodMk
        (hs.comp hφ.contDiffOn_symm fun z hz => (φ.map_target hz).2)
      coord_mem := fun m hm => ⟨φ.map_source hm.2.1,
        Atlas.mem_range_iff.2 ((hφ.nonneg_iff _ hm.2.1).2 (mem_closedBall_zero_iff.1 hm.1.1))⟩
      param_mem := fun z hz => by
        have hy := φ.map_target hz.1
        have hball := hφ.symm_mem_closedBall hz.1 (Atlas.mem_range_iff.1 hz.2)
        exact ⟨(hfib _ ⟨hy.2, hball⟩ _).2 (Or.inl rfl), hS _ ⟨hy, hball⟩⟩
      param_coord := fun m hm => by
        show (φ.symm (φ m.1), s (φ.symm (φ m.1))) = m
        rw [φ.left_inv hm.2.1, ← hsel m hm.1 hm.2]
      coord_param := fun z hz => φ.right_inv hz.1 }
  have hJ : ∀ z ∈ c.domain, 0 < Atlas.projDet c z := fun z hz => hφ.det_symm_pos hz
  refine ⟨c, ⟨fun z hz _ => (hJ z hz).le, fun z hz _ _ => hJ z hz, fun z hz h0 => ?_,
    fun z hz _ => ?_⟩, ?_⟩
  · have hlim : Tendsto (fun t : ℝ => z + t • EuclideanSpace.single 0 (1 : ℝ)) (𝓝[>] 0) (𝓝 z) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (φ.open_target.mem_nhds hz), self_mem_nhdsWithin] with t ht ht0
    exact ⟨ht, by simp; linarith [show (0 : ℝ) < t from ht0], hJ _ ht⟩
  · rw [← hφ.eq_zero_iff _ (φ.map_target hz), φ.right_inv hz]
  · rw [hw₀]
    exact hS y₀ ⟨⟨hy₁, hyO⟩, hm.1⟩

include D in
/-- **Existence of the branched double cover.** -/
theorem exists_isBranchedDoubleCoverOfBall (hFc : IsCompact F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 4) M)
      (_ : IsManifold (𝓡∂ 4) ∞ M) (o : Manifold.Orientation (𝓡∂ 4) M) (π : M → E4),
        IsBranchedDoubleCoverOfBall o π (branchSet F f) := by
  have hch : ∀ m : D.coverSet, ∃ c : DomainChart (𝓡∂ 4) D.coverSet,
      Atlas.IsPositive (branchSet F f) c ∧ (m : E4 × (ℝ × E3)) ∈ c.source := fun m => by
    obtain ⟨⟨y, w⟩, hm⟩ := m
    by_cases hb : y ∈ branchSet F f
    · obtain ⟨φ, c, -, hy, -, hc, hsrc, -⟩ := D.exists_branchParam hd hb
      exact ⟨c, hc, by rw [hsrc]; exact hy⟩
    · exact D.exists_sheetParam hd hFc hm hb
  let _ := Atlas.chartedSpace hch
  have hman : IsManifold (𝓡∂ 4) ∞ D.coverSet := Atlas.isManifold hch
  have hcompact : CompactSpace D.coverSet :=
    isCompact_iff_compactSpace.1 (D.isCompact_coverSet hd hFc)
  refine ⟨D.coverSet, inferInstance, inferInstance, hman, Atlas.orientation hch,
    fun m => (m : E4 × (ℝ × E3)).1, inferInstance, hcompact, Atlas.contMDiff_proj hch, ?_, ?_,
    fun x hx => ?_, fun q hq => Atlas.preservesAt_proj hch hq, fun x hx => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun m => m.2.1) fun y hy => ?_
    obtain ⟨w, hw⟩ := D.exists_mem hd hy
    exact ⟨⟨(y, w), hw⟩, rfl⟩
  · ext m
    rw [mem_preimage, mem_sphere_zero_iff_norm]
    exact (Atlas.isBoundaryPoint_iff hch m).symm
  · -- the covering off the pushed surface
    set p := (closedBall (0 : E4) 1).restrictPreimage fun m : D.coverSet => (m : E4 × (ℝ × E3)).1
    have hcp : Continuous p :=
      ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    have huniv : ((fun m : D.coverSet => (m : E4 × (ℝ × E3)).1) ⁻¹' closedBall (0 : E4) 1) = univ :=
      eq_univ_of_forall fun m => m.2.1
    have : CompactSpace ((fun m : D.coverSet => (m : E4 × (ℝ × E3)).1) ⁻¹'
        closedBall (0 : E4) 1) := isCompact_iff_compactSpace.1 (huniv ▸ isCompact_univ)
    have hsur : Function.Surjective p := fun y => by
      obtain ⟨w, hw⟩ := D.exists_mem hd y.2
      exact ⟨⟨⟨(y, w), hw⟩, y.2⟩, rfl⟩
    let τ : (fun m : D.coverSet => (m : E4 × (ℝ × E3)).1) ⁻¹' closedBall (0 : E4) 1 →
        (fun m : D.coverSet => (m : E4 × (ℝ × E3)).1) ⁻¹' closedBall (0 : E4) 1 := fun m =>
      ⟨⟨(m.1.1.1, -m.1.1.2), D.neg_mem m.1.2⟩, m.2⟩
    have hτ : Continuous τ := by
      have hv := continuous_subtype_val.comp continuous_subtype_val
        (f := (Subtype.val : ((fun m : D.coverSet => (m : E4 × (ℝ × E3)).1) ⁻¹'
          closedBall (0 : E4) 1) → D.coverSet))
      exact Continuous.subtype_mk (Continuous.subtype_mk
        ((continuous_fst.comp hv).prodMk (continuous_snd.comp hv).neg) _) _
    obtain ⟨e, he⟩ := hsur x
    rw [← he]
    refine isEvenlyCovered_fin_two_of_involution (hcp.isClosedMap.isQuotientMap hcp hsur) hτ
      (fun m => Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))) (fun m m' => ?_) ?_
    · constructor
      · intro h
        have h1 : m.1.1.1 = m'.1.1.1 := congrArg Subtype.val h
        rcases D.eq_or_eq_neg hd (y := m.1.1.1) (w := m.1.1.2) (w' := m'.1.1.2) m.1.2
          (h1 ▸ m'.1.2) with e | e
        · exact Or.inl (Subtype.ext (Subtype.ext (Prod.ext h1.symm e)))
        · exact Or.inr (Subtype.ext (Subtype.ext (Prod.ext h1.symm e)))
      · rintro (rfl | rfl) <;> exact Subtype.ext rfl
    · intro h
      have h2 : -e.1.1.2 = e.1.1.2 := congrArg (fun m => m.1.1.2) h
      refine hx ?_
      rw [← he]
      refine (D.eq_zero_iff hd e.1.2).1
        ((smul_eq_zero.1 (?_ : (2 : ℝ) • e.1.1.2 = 0)).resolve_left two_ne_zero)
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
  · -- the square in the normal plane
    obtain ⟨φ, c, hφ, hxs, himg, -, hsrc, hdom, hsq⟩ := D.exists_branchParam hd hx
    have hxb : x ∈ closedBall (0 : E4) 1 := hd.cutSet_subset_closedBall
      (branchSet_subset_cutSet (fun x hx => (hd.mem_Ico hx).1) hx)
    obtain ⟨w, hw⟩ := D.exists_mem hd hxb
    refine ⟨φ, hφ.mem_maximalAtlas, hxs, ?_, himg, c.chart ⟨(x, w), hw⟩,
      IsManifold.subset_maximalAtlas ⟨c, ⟨(x, w), hw⟩, rfl⟩, ?_, ?_, fun q hq => ?_⟩
    · refine Subset.antisymm ?_ fun z ⟨hz, hz0⟩ =>
        ⟨φ.symm z, ⟨φ.map_target hz, hφ.symm_mem_closedBall hz hz0⟩, φ.right_inv hz⟩
      rintro _ ⟨y, ⟨hy, hyb⟩, rfl⟩
      exact ⟨φ.map_source hy, (hφ.nonneg_iff y hy).2 (mem_closedBall_zero_iff.1 hyb)⟩
    · show Subtype.val ⁻¹' c.source = _
      rw [hsrc]
      rfl
    · rw [OpenPartialHomeomorph.extend_target, ← hdom]
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        have : (𝓡∂ 4) ((𝓡∂ 4).symm z) ∈ c.domain := h1
        rw [(𝓡∂ 4).right_inv h2] at this
        exact ⟨this, Atlas.mem_range_iff.1 h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, Atlas.mem_range_iff.2 h2⟩
        show (𝓡∂ 4) ((𝓡∂ 4).symm z) ∈ c.domain
        rwa [(𝓡∂ 4).right_inv (Atlas.mem_range_iff.2 h2)]
    · have hqs : (q : E4 × (ℝ × E3)) ∈ c.source := hq
      rw [show (c.chart ⟨(x, w), hw⟩).extend (𝓡∂ 4) q = _ from c.chart_apply ⟨(x, w), hw⟩ hqs]
      exact hsq _ ⟨q.2, hqs⟩

end CoverData

end Knot.GordonLitherland

namespace Knot.Link.IsPushedIn

open Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {F' : Set (EuclideanSpace ℝ (Fin 4))}

/-- **Every push-in of a spanning surface has a double cover of the ball branched along it.** -/
theorem exists_isBranchedDoubleCoverOfBall (h : L.IsPushedIn F F') (hF : L.IsSpanningSurface F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 4) M)
      (_ : IsManifold (𝓡∂ 4) ∞ M) (o : Manifold.Orientation (𝓡∂ 4) M)
      (π : M → EuclideanSpace ℝ (Fin 4)), IsBranchedDoubleCoverOfBall o π F' := by
  obtain ⟨f, hf, hf0, hf1, hfd, rfl⟩ := h
  have hd : IsDepth F L.carrier f := ⟨fun p hp => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact hF.apply_mem i t, hf.continuous, hf0, hf1⟩
  obtain ⟨D⟩ :=
      exists_coverData hd L.isClosed_carrier hF.1 hF.2.2.1 hF.2.2.2 hf fun c p hp hps => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    have hflat : ∀ q ∈ c.chart.source ∩ L.carrier, c.chart q 1 = c.chart (L i t) 1 := fun q hq => by
      rw [(c.mem_edge_iff hq.1 (hd.subset hq.2)).1 hq.2,
        (c.mem_edge_iff hps (hd.subset hp)).1 hp]
    refine hfd i t _ ((mem_posTangentConeAt_iff_of_edgeChart c.mem_atlas c.image_surface hps
      (hd.subset hp) ((c.mem_edge_iff hps (hd.subset hp)).1 hp)).2 ?_) fun a ha => ?_
    · rw [fderiv_chart_comp_symm c.mem_atlas hps]
      simp
    · have h1 := congrArg (fun v => fderiv ℝ c.chart (L i t) v 1) ha
      simp only [map_smul, PiLp.smul_apply, fderiv_chart_comp_symm c.mem_atlas hps] at h1
      rw [fderiv_chart_apply_eq_zero_of_mem_tangentConeAt c.mem_atlas hps hflat
        (BallCurve.hasDerivAt_mem_tangentConeAt
          ((L.contDiff i).differentiable (by simp) t).hasDerivAt
          fun u => mem_iUnion.2 ⟨i, u, rfl⟩)] at h1
      simp at h1
  exact D.exists_isBranchedDoubleCoverOfBall hd hF.1

end Knot.Link.IsPushedIn
