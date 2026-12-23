/-
Metrics of bifolds which are given near a closed set or near a point.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Charts
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GluedBundle

/-!
# Metrics of bifolds which are given near a closed set or near a point

The flat metric of a chart of a bifold does not depend on the lifts to this chart.  So a partition
of unity gives a metric on the bifold.  Over a closed set it is a metric which is given near this
set.  Near a point a metric may be replaced by that of another bifold.

## Main definition

* `FoamBifolds.IsMetricIn`: matrices which are a metric in some of the charts.

## Main results

* `FoamBifolds.IsMetricIn.exists_metric`: it extends from closed sets.
* `FoamBifolds.exists_metric_isIsometryAt`: metrics with a given germ.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {S : Set M} {S' : Set M'}
  {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I' M' S'} {K : Type*} {j : K → A.Index}
  {G : K → Coord n → Matrix (Fin n) (Fin n) ℝ} {η : M' → M} {O : Set M'}

/-- In the charts `j k` the Gram matrices `G k` are a metric. -/
structure IsMetricIn (A : BifoldAtlas n I M S) (j : K → A.Index)
    (G : K → Coord n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  contDiffOn (k : K) (μ ν : Fin n) : ContDiffOn ℝ ∞ (fun x => G k x μ ν) (A.domain (j k))
  posDef {k : K} {x : Coord n} : x ∈ A.domain (j k) → (G k x).PosDef
  gram_lift {k l : K} {U : Set (Coord n)} {ψ : Coord n → Coord n} {x : Coord n} :
    A.IsLift (j k) (j l) U ψ → x ∈ U → (jacobian ψ x)ᵀ * G l (ψ x) * jacobian ψ x = G k x

/-- Over the set `O` the Gram matrices `G` are a metric. -/
private structure IsMetricOver (A : BifoldAtlas n I M S) (O : Set M)
    (G : A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  contDiffAt {i : A.Index} {x : Coord n} (μ ν : Fin n) : x ∈ A.domain i → A.chart i x ∈ O →
    ContDiffAt ℝ ∞ (fun y => G i y μ ν) x
  posDef {i : A.Index} {x : Coord n} : x ∈ A.domain i → A.chart i x ∈ O → (G i x).PosDef
  gram_lift {i k : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n} {x : Coord n} :
    A.IsLift i k U ψ → x ∈ U → A.chart i x ∈ O →
      (jacobian ψ x)ᵀ * G k (ψ x) * jacobian ψ x = G i x

/-- Gram matrices after a change of coordinates. -/
private theorem pull_comp {φ ψ : Coord n → Coord n} {x : Coord n} (hφ : ContDiffAt ℝ ∞ φ (ψ x))
    (hψ : ContDiffAt ℝ ∞ ψ x) (X : Matrix (Fin n) (Fin n) ℝ) :
    (jacobian (φ ∘ ψ) x)ᵀ * X * jacobian (φ ∘ ψ) x =
      (jacobian ψ x)ᵀ * ((jacobian φ (ψ x))ᵀ * X * jacobian φ (ψ x)) * jacobian ψ x := by
  rw [jacobian_comp (hφ.differentiableAt (by simp)) (hψ.differentiableAt (by simp)),
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem isLift_of_isChangeAt {i k : A.Index} {ψ : Coord n → Coord n} {x : Coord n}
    (h : IsChangeAt (A.domain k) (A.chart i) (A.chart k) ψ x) (hx : x ∈ A.domain i) :
    ∃ U, A.IsLift i k U ψ ∧ x ∈ U :=
  let ⟨U, h1, h2, h3, h4, h5, h6⟩ := h.exists_isOpen (A.isOpen_domain i) (A.isOpen_domain k) hx
  ⟨U, ⟨h1, h3, h4, h5, h6⟩, h2⟩

/-- A metric in some of the charts gives matrices for all maps. -/
private theorem IsMetricIn.exists_gram (h : IsMetricIn A j G) :
    ∃ F : (Coord n → M) → Coord n → Matrix (Fin n) (Fin n) ℝ, ∀ c k x ψ,
      IsChangeAt (A.domain (j k)) c (A.chart (j k)) ψ x →
        F c x = (jacobian ψ x)ᵀ * G k (ψ x) * jacobian ψ x := by
  have h1 (c : Coord n → M) (x : Coord n) : ∃ m, ∀ k ψ,
      IsChangeAt (A.domain (j k)) c (A.chart (j k)) ψ x →
        m = (jacobian ψ x)ᵀ * G k (ψ x) * jacobian ψ x := by
    by_cases h1 : ∃ k ψ, IsChangeAt (A.domain (j k)) c (A.chart (j k)) ψ x
    · obtain ⟨l, φ, hφ⟩ := h1
      refine ⟨(jacobian φ x)ᵀ * G l (φ x) * jacobian φ x, fun k ψ hψ => ?_⟩
      obtain ⟨θ, hθ, e⟩ := hψ.exists_symm (mem_univ x)
      have e1 : θ (ψ x) = x := e.self_of_nhds
      have h2 : IsChangeAt (A.domain (j l)) (A.chart (j k)) (A.chart (j l)) (φ ∘ θ) (ψ x) :=
        hθ.trans (e1.symm ▸ hφ)
      obtain ⟨U, hU, hxU⟩ := isLift_of_isChangeAt h2 hψ.mem
      have e2 : jacobian ((φ ∘ θ) ∘ ψ) x = jacobian φ x := by
        have e3 : (φ ∘ θ) ∘ ψ =ᶠ[𝓝 x] φ := e.mono fun y hy => congrArg φ hy
        simp only [jacobian, e3.fderiv_eq]
      have e3 : (φ ∘ θ) (ψ x) = φ x := congrArg φ e1
      rw [← h.gram_lift hU hxU, ← pull_comp h2.contDiffAt hψ.contDiffAt, e2, e3]
    · exact ⟨0, fun k ψ hψ => (h1 ⟨k, ψ, hψ⟩).elim⟩
  choose F hF using h1
  exact ⟨F, fun c k x ψ => hF c x k ψ⟩

/-- Isomorphisms pull metrics back. -/
private theorem IsMetricIn.exists_isMetricOver (h : IsMetricIn A j G)
    (hη : ∀ p ∈ O, A'.IsIsoAt A η p ∧ η p ∈ ⋃ k, A.chart (j k) '' A.domain (j k)) :
    ∃ F, IsMetricOver A' O F ∧ ∀ i k x ψ,
      IsChangeAt (A.domain (j k)) (η ∘ A'.chart i) (A.chart (j k)) ψ x →
        F i x = (jacobian ψ x)ᵀ * G k (ψ x) * jacobian ψ x := by
  obtain ⟨F, hF⟩ := h.exists_gram
  have h1 {i x} (hx : x ∈ A'.domain i) (hi : A'.chart i x ∈ O) :
      ∃ k ψ, IsChangeAt (A.domain (j k)) (η ∘ A'.chart i) (A.chart (j k)) ψ x := by
    obtain ⟨h2, h3⟩ := hη _ hi
    obtain ⟨k, y, hy, e⟩ := mem_iUnion.1 h3
    obtain ⟨ψ, rfl, hψ, hc⟩ := h2.exists_lift hx rfl hy e
    exact ⟨k, ψ, hy, hψ, hc⟩
  refine ⟨fun i => F (η ∘ A'.chart i), ⟨fun {i x} μ ν hx hi => ?_, fun {i x} hx hi => ?_,
    fun {i k U ψ x} hψ hx hi => ?_⟩, fun i => hF _⟩
  · obtain ⟨k, ψ, hψ⟩ := h1 hx hi
    have h3 (a b : Fin n) : ContDiffAt ℝ ∞ (fun y => jacobian ψ y a b) x :=
      contDiffAt_euclidean.1
        ((hψ.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) a
    have h4 (a b : Fin n) : ContDiffAt ℝ ∞ (fun y => G k (ψ y) a b) x :=
      ((h.contDiffOn k a b).contDiffAt ((A.isOpen_domain _).mem_nhds hψ.mem)).comp x hψ.contDiffAt
    have h5 : ContDiffAt ℝ ∞
        (fun y => ((jacobian ψ y)ᵀ * G k (ψ y) * jacobian ψ y) μ ν) x := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ => (h3 b μ).mul (h4 b a)).mul (h3 a ν)
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hψ.eventually (A.isOpen_domain _)] with y h6
    rw [hF _ k y ψ h6]
  · obtain ⟨k, ψ, hψ⟩ := h1 hx hi
    rw [hF _ k x ψ hψ, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    refine (h.posDef hψ.mem).conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 ?_))
    rw [det_jacobian_eq_det_fderiv, ← mfderiv_eq_fderiv,
      ← hψ.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hψ.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv.isUnit_det'
  · have h2 := isChangeAt_of_isLift hψ hx
    obtain ⟨l, θ, hθ⟩ := h1 (hψ.2.2.1 hx) ((hψ.2.2.2.2 x hx).symm ▸ hi)
    have h3 : IsChangeAt (A'.domain k) (η ∘ A'.chart i) (η ∘ A'.chart k) ψ x :=
      ⟨h2.mem, h2.isLocalDiffeomorphAt, h2.chart_eq.mono fun _ h => congrArg η h⟩
    rw [hF _ l x _ (h3.trans hθ), pull_comp hθ.contDiffAt h2.contDiffAt, hF _ l _ θ hθ]
    rfl

/-- The flat metric of a chart. -/
private theorem isMetricIn_one (i : A.Index) : IsMetricIn A (fun _ : Unit => i) fun _ _ => 1 where
  contDiffOn _ μ ν := contDiffOn_const
  posDef _ := .one
  gram_lift h hx := by rw [mul_one, BifoldAtlas.transpose_jacobian_mul_self h hx]

variable [LindelofSpace M] [T2Space M]

/-- Metrics over the sets of an open cover are glued. -/
private theorem exists_glued {κ : Type*} {O : κ → Set M} (hO : ∀ a, IsOpen (O a))
    (hc : ∀ p, ∃ a, p ∈ O a) {F : κ → A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ a, IsMetricOver A (O a) (F a)) : ∃ g : BifoldMetric A, ∀ i, ∀ x ∈ A.domain i, ∀ m,
      (∀ a, A.chart i x ∈ O a → F a i x = m) → g.gram i x = m := by
  obtain ⟨ρ, hρ, hs⟩ : ∃ ρ : PartitionOfUnity κ M univ,
      (∀ i a, ContDiffOn ℝ ∞ (fun x => ρ a (A.chart i x)) (A.domain i)) ∧ ρ.IsSubordinate O := by
    obtain ⟨ρ, hρ, hs⟩ := FurtherProofs.Orbifold.exists_smoothPartition (I := 𝓘(ℝ, Coord n))
      (X := FurtherProofs.Orbifold.Official.Bifold A) isClosed_univ O hO
        fun p _ => mem_iUnion.2 (hc p)
    exact ⟨ρ, fun i a => FurtherProofs.Orbifold.Official.contDiffOn_comp_chart (hρ a) i, hs⟩
  have h1 {a p} (h : a ∈ ρ.finsupport p) : p ∈ O a :=
    hs a (subset_tsupport _ ((ρ.mem_finsupport p).1 h))
  refine ⟨⟨fun i x => ∑ a ∈ ρ.finsupport (A.chart i x), ρ a (A.chart i x) • F a i x,
    fun i μ ν x hx => ?_, fun i x hx => ?_, fun i k U ψ hψ x hx => ?_⟩, fun i x hx m hm => ?_⟩
  · have h2 : ContDiffAt ℝ ∞ (fun y => ∑ a ∈ ρ.fintsupport (A.chart i x),
        ρ a (A.chart i y) * F a i y μ ν) x := ContDiffAt.sum fun a ha =>
      ((hρ i a).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).mul
        ((hF a).contDiffAt μ ν hx (hs a ((ρ.mem_fintsupport_iff _ a).1 ha)))
    refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(A.continuousAt_chart hx).eventually (ρ.eventually_finsupport_subset _)]
      with y hy
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_subset hy fun a _ ha => ?_
    rw [Function.notMem_support.1 (mt (ρ.mem_finsupport _).2 ha), zero_mul]
  · obtain ⟨a, ha⟩ := ρ.exists_pos (mem_univ (A.chart i x))
    refine Matrix.posDef_sum ⟨a, (ρ.mem_finsupport _).2 ha.ne'⟩ fun b hb => ?_
    exact ((hF b).posDef hx (h1 hb)).smul
      ((ρ.nonneg b _).lt_of_ne' ((ρ.mem_finsupport _).1 hb))
  · simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hψ.2.2.2.2 x hx]
    exact Finset.sum_congr rfl fun a ha => by rw [(hF a).gram_lift hψ hx (h1 ha)]
  · have h2 : ∑ a ∈ ρ.finsupport (A.chart i x), ρ a (A.chart i x) • F a i x =
        ∑ a ∈ ρ.finsupport (A.chart i x), ρ a (A.chart i x) • m :=
      Finset.sum_congr rfl fun a ha => by rw [hm a (h1 ha)]
    exact h2.trans (by rw [← Finset.sum_smul, ρ.sum_finsupport (mem_univ _), one_smul])

/-- **Metrics extend from closed sets** to the bifold. -/
theorem IsMetricIn.exists_metric (h : IsMetricIn A j G) {C : Set M} (hC : IsClosed C)
    (hj : C ⊆ ⋃ k, A.chart (j k) '' A.domain (j k)) : ∃ g : BifoldMetric A,
      ∀ k, ∀ x ∈ A.domain (j k), A.chart (j k) x ∈ C → g.gram (j k) x = G k x := by
  obtain ⟨F, hF, hF'⟩ := h.exists_isMetricOver (O := ⋃ k, A.chart (j k) '' A.domain (j k))
    fun p hp => ⟨.refl A p, hp⟩
  have h1 (i : A.Index) : ∃ F', IsMetricOver A (A.chart i '' A.domain i) F' := by
    obtain ⟨F', h1, -⟩ := (isMetricIn_one i).exists_isMetricOver
      (O := A.chart i '' A.domain i) fun p hp => ⟨.refl A p, mem_iUnion.2 ⟨(), hp⟩⟩
    exact ⟨F', h1⟩
  choose F' hF1 using h1
  have hi (i : A.Index) : IsOpen (A.chart i '' A.domain i) :=
    A.isOpen_image i _ (A.isOpen_domain i) subset_rfl
  let O (a : Option A.Index) : Set M :=
    a.elim (⋃ k, A.chart (j k) '' A.domain (j k)) fun i => A.chart i '' A.domain i \ C
  have hO (p : M) : ∃ a, p ∈ O a := by
    by_cases hp : p ∈ C
    · exact ⟨none, hj hp⟩
    · obtain ⟨i, x, hx, e⟩ := A.exists_chart p
      exact ⟨some i, ⟨x, hx, e⟩, hp⟩
  obtain ⟨g, hg⟩ := exists_glued (O := O) (F := fun a => a.elim F F')
    (Option.rec (isOpen_iUnion fun k => hi (j k)) fun i => (hi i).sdiff hC) hO
    (Option.rec hF fun i => ⟨fun μ ν hx h => (hF1 i).contDiffAt μ ν hx h.1,
      fun hx h => (hF1 i).posDef hx h.1, fun hψ hx h => (hF1 i).gram_lift hψ hx h.1⟩)
  refine ⟨g, fun k x hx hxC => hg _ x hx _ (Option.rec (fun _ => ?_) fun i h => (h.2 hxC).elim)⟩
  exact (hF' (j k) k x id ⟨hx, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x,
    .of_forall fun _ => rfl⟩).trans
      (by rw [jacobian_id, Matrix.transpose_one, one_mul, mul_one, id])

/-- **Near a point a metric may be replaced** by the metric of an isomorphic bifold. -/
theorem exists_metric_isIsometryAt (g : BifoldMetric A) (g' : BifoldMetric A') {η : M → M'} {p : M}
    (hη : A.IsIsoAt A' η p) {U : Set M} (hU : U ∈ 𝓝 p) : ∃ k : BifoldMetric A,
      (∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ U → k.gram i x = g.gram i x) ∧
        k.IsIsometryAt g' η p := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 (inter_mem hU hη.eventually)
  have h1 : IsMetricIn A' id g'.gram := ⟨g'.contDiffOn_gram, fun hx => g'.posDef_gram _ _ hx,
    fun h hx => g'.gram_lift _ _ _ _ h _ hx⟩
  obtain ⟨F, hF, hF'⟩ := h1.exists_isMetricOver (O := V) fun q hq =>
    ⟨(hV hq).2, mem_iUnion.2 (A'.exists_chart (η q))⟩
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((A.isOpen_domain i).mem_nhds hx) ((A.continuousAt_chart hx) (hVo.mem_nhds hpV)))
  set C := A.chart i '' Metric.closedBall x r
  have hC : IsClosed C := ((isCompact_closedBall x r).image_of_continuousOn
    ((A.continuousOn_chart i).mono fun y hy => (hrV hy).1)).isClosed
  obtain ⟨k, hk⟩ := exists_glued (A := A) (O := fun b : Bool => cond b V Cᶜ)
    (F := fun b => cond b F g.gram) (Bool.rec hC.isOpen_compl hVo) (fun q => by
      by_cases hq : q ∈ C
      · obtain ⟨y, hy, rfl⟩ := hq
        exact ⟨true, (hrV hy).2⟩
      · exact ⟨false, hq⟩)
    (Bool.rec ⟨fun μ ν hx _ => (g.contDiffOn_gram _ μ ν).contDiffAt
      ((A.isOpen_domain _).mem_nhds hx), fun hx _ => g.posDef_gram _ _ hx,
      fun h hx _ => g.gram_lift _ _ _ _ h _ hx⟩ hF)
  refine ⟨k, fun l y hy hyU => hk l y hy _ (Bool.rec (fun _ => rfl)
    fun h => (hyU (hV h).1).elim), ?_⟩
  obtain ⟨j, z, hz, hzp⟩ := A'.exists_chart (η (A.chart i x))
  obtain ⟨ψ, rfl, hψ, hc⟩ := hη.exists_lift hx rfl hz hzp
  have h2 : IsChangeAt (A'.domain j) (η ∘ A.chart i) (A'.chart j) ψ x := ⟨hz, hψ, hc⟩
  refine ⟨i, j, ψ, x, hx, rfl, hz, hψ, ?_⟩
  filter_upwards [h2.eventually (A'.isOpen_domain j), Metric.closedBall_mem_nhds x hr] with y h3 h4
  exact ⟨h3.chart_eq.self_of_nhds, (hk i y (hrV h4).1 _ (Bool.rec (fun h => (h ⟨y, h4, rfl⟩).elim)
    fun _ => hF' i j y ψ h3)).symm⟩

end FoamBifolds
