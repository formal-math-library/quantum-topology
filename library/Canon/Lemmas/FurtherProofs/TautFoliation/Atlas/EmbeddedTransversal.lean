/-
Taut foliations of three-manifolds: embedded closed transversals.
-/
import Canon.Lemmas.FurtherNotions.Taut.OneCurve
import Canon.Lemmas.FurtherNotions.Taut.Separate
import Canon.Lemmas.FurtherNotions.Taut.Smoothing
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Coorientation

/-!
# Embedded closed transversals of taut foliations

A foliation of codimension one is taut when every leaf meets a closed curve that is everywhere
transverse to the leaves.  For a foliation of a three-manifold with a continuous field of tangent
planes the curve can be taken embedded.  No differentiability across the leaves is assumed, so the
curve is not moved along the leaves but in the charts of the manifold: small moves keep it
transverse, since the tangent vectors across the leaves form an open set.

## Main definitions

* `FurtherProofs.TautFoliation.acrossLeaves`: the tangent vectors across the leaves.

## Main results

* `FurtherProofs.TautFoliation.isOpen_acrossLeaves`: they form an open set.
* `FurtherProofs.TautFoliation.isTaut_iff_forall_exists_isEmbedding`: a foliation is taut if and
  only if every leaf meets an embedded circle that is everywhere transverse to the leaves.
-/

open Set Filter Topology.Pseudogroup
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {F : CodimensionFoliation 3 1 M}

/-- The tangent vectors across the leaves of a foliation. -/
def acrossLeaves (F : CodimensionFoliation 3 1 M) : Set (TangentBundle (𝓡 3) M) :=
  {p | ∀ φ ∈ F.charts, IsLeafwiseC1Chart (𝓡 3) φ → p.1 ∈ φ.source → p.2 ∉ tangentPlane φ p.1}

/-- If the tangent planes are continuous, the tangent vectors across the leaves form an open
set. -/
theorem isOpen_acrossLeaves (hF : HasContinuousTangentField (𝓡 3) F) :
    IsOpen (acrossLeaves F) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨φ, hφ, hx, hL⟩ := hF p.1
  obtain ⟨χ, hχ, hxχ, hr⟩ : ∃ χ ∈ F.charts, p.1 ∈ χ.source ∧
      Rises (heightInChart χ p.1) (extChartAt (𝓡 3) p.1 p.1) p.2 := by
    rcases rises_or_falls hφ hL hx hφ hx (hp φ hφ hL hx) with h1 | h1
    · exact ⟨φ, hφ, hx, h1⟩
    · have hT : (transverseReflection 3).toHomeomorph.toOpenPartialHomeomorph ∈
          horizontal Plane Line := fun z _ =>
        ⟨(Homeomorph.neg _).toOpenPartialHomeomorph, mem_univ _, mem_univ _,
          Eventually.of_forall fun q => rfl⟩
      exact ⟨_, restr_trans_mem_charts F hφ isOpen_univ hT, ⟨⟨hx, mem_univ _⟩, mem_univ _⟩,
        h1.neg⟩
  filter_upwards [(isOpen_setOf_rises χ).mem_nhds ⟨hxχ, hr⟩] with q hq ψ hψ hLψ hqψ h
  exact not_rises_of_mem hψ hLψ hqψ hχ hq.1 h hq.2

/-- A closed transversal is a continuously differentiable periodic curve with its velocities across
the leaves. -/
theorem isC1ClosedTransversal_iff_acrossLeaves {γ : ℝ → M} :
    IsC1ClosedTransversal (𝓡 3) F γ ↔ HasContinuousTangentField (𝓡 3) F ∧
      Function.Periodic γ 1 ∧ ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 γ t ∧
        tangentMap 𝓘(ℝ, ℝ) (𝓡 3) γ ⟨t, (1 : ℝ)⟩ ∈ acrossLeaves F :=
  ⟨fun h => ⟨h.1, h.2.2.1, fun t => ⟨h.2.1 t, h.2.2.2 t⟩⟩,
    fun h => ⟨h.1, fun t => (h.2.2 t).1, h.2.1, fun t => (h.2.2 t).2⟩⟩

/-- A periodic curve is a closed transversal if it is one along a period. -/
theorem isC1ClosedTransversal_of_Icc (hF : HasContinuousTangentField (𝓡 3) F) {γ : ℝ → M}
    (hper : Function.Periodic γ 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 γ t ∧
      tangentMap 𝓘(ℝ, ℝ) (𝓡 3) γ ⟨t, (1 : ℝ)⟩ ∈ acrossLeaves F) :
    IsC1ClosedTransversal (𝓡 3) F γ := by
  refine isC1ClosedTransversal_iff_acrossLeaves.2 ⟨hF, hper, fun t => ?_⟩
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => s - ⌊t⌋) t :=
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  obtain ⟨h2, h3⟩ := h (t - ⌊t⌋) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h5 : γ = γ ∘ fun s : ℝ => s - ⌊t⌋ := funext fun s => by
    simpa using (hper.sub_int_mul_eq ⌊t⌋ (x := s)).symm
  have h6 : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - ⌊t⌋) ⟨t, (1 : ℝ)⟩ =
      ⟨t - ⌊t⌋, (1 : ℝ)⟩ := by
    have h7 : fderiv ℝ (fun s : ℝ => s - ⌊t⌋) t (1 : ℝ) = 1 :=
      fderiv_apply_one_eq_deriv.trans ((hasDerivAt_id t).sub_const _).deriv
    simp only [tangentMap, mfderiv_eq_fderiv]
    exact congrArg (fun w : ℝ => (⟨t - ⌊t⌋, w⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) h7
  rw [h5]
  refine ⟨h2.comp t h1, ?_⟩
  rw [tangentMap_comp_at (I' := 𝓘(ℝ, ℝ)) _ (h2.mdifferentiableAt one_ne_zero)
    (h1.mdifferentiableAt one_ne_zero), h6]
  exact h3

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a member of a family of curves is a derivative of the family. -/
theorem tangentMap_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : X × ℝ → M}
    {v : X} {t : ℝ} (h : ContMDiffAt 𝓘(ℝ, X × ℝ) (𝓡 3) 1 Φ (v, t)) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => Φ (v, t)) t ∧
      tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Φ (v, t)) ⟨t, (1 : ℝ)⟩ =
        tangentMap 𝓘(ℝ, X × ℝ) (𝓡 3) Φ ⟨(v, t), ((0, 1) : X × ℝ)⟩ := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, X × ℝ) 1 (fun t : ℝ => (v, t)) t :=
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  refine ⟨h.comp t h1, ?_⟩
  have h2 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, X × ℝ)) (I'' := 𝓡 3)
    (g := Φ) (f := fun t : ℝ => (v, t)) ⟨t, (1 : ℝ)⟩ (h.mdifferentiableAt one_ne_zero)
    (h1.mdifferentiableAt one_ne_zero)
  refine h2.trans (congrArg _ ?_)
  have h3 : HasDerivAt (fun t : ℝ => (v, t)) ((0, 1) : X × ℝ) t :=
    (hasDerivAt_const t v).prodMk (hasDerivAt_id t)
  have h4 : fderiv ℝ (fun t : ℝ => (v, t)) t (1 : ℝ) = ((0, 1) : X × ℝ) :=
    fderiv_apply_one_eq_deriv.trans h3.deriv
  simp only [tangentMap, mfderiv_eq_fderiv]
  exact congrArg (fun w : X × ℝ => (⟨(v, t), w⟩ : TangentBundle 𝓘(ℝ, X × ℝ) (X × ℝ))) h4

/-- The members of a continuously differentiable family of periodic curves near a closed
transversal are closed transversals. -/
theorem eventually_isC1ClosedTransversal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X × ℝ → M} (hΦ : ∀ t, ContMDiffAt 𝓘(ℝ, X × ℝ) (𝓡 3) 1 Φ (0, t))
    (hper : ∀ v, Function.Periodic (fun t => Φ (v, t)) 1)
    (h0 : IsC1ClosedTransversal (𝓡 3) F fun t => Φ (0, t)) :
    ∀ᶠ v in 𝓝 (0 : X), IsC1ClosedTransversal (𝓡 3) F fun t => Φ (v, t) := by
  obtain ⟨hF, -, h0⟩ := isC1ClosedTransversal_iff_acrossLeaves.1 h0
  let U : Set (X × ℝ) := {p | ContMDiffAt 𝓘(ℝ, X × ℝ) (𝓡 3) 1 Φ p}
  have hU : IsOpen U :=
    isOpen_iff_mem_nhds.2 fun p hp => (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hp
  let T : X × ℝ → TangentBundle (𝓡 3) M := fun p =>
    tangentMap 𝓘(ℝ, X × ℝ) (𝓡 3) Φ ⟨p, ((0, 1) : X × ℝ)⟩
  have hT : ContinuousOn T U := by
    have h1 := ContMDiffOn.continuousOn_tangentMapWithin (n := 1)
      (fun p (hp : p ∈ U) => ContMDiffAt.contMDiffWithinAt (s := U) hp) le_rfl hU.uniqueMDiffOn
    let c : X × ℝ → TangentBundle 𝓘(ℝ, X × ℝ) (X × ℝ) := fun p => ⟨p, ((0, 1) : X × ℝ)⟩
    have h2 : Continuous c := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, X × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact (h1.comp h2.continuousOn fun p hp => hp).congr fun p hp =>
      (tangentMapWithin_eq_tangentMap (p := c p) (hU.uniqueMDiffOn p hp)
        (ContMDiffAt.mdifferentiableAt hp one_ne_zero)).symm
  have hS : IsOpen (U ∩ T ⁻¹' acrossLeaves F) :=
    hT.isOpen_inter_preimage hU (isOpen_acrossLeaves hF)
  have h0S : ∀ t, ((0, t) : X × ℝ) ∈ U ∩ T ⁻¹' acrossLeaves F := fun t =>
    ⟨hΦ t, (congrArg (· ∈ acrossLeaves F) (tangentMap_family (hΦ t)).2).mp (h0 t).2⟩
  filter_upwards [(isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := (0 : X)) (P := fun v t => (v, t) ∈ U ∩ T ⁻¹' acrossLeaves F)
    fun t _ => hS.mem_nhds (h0S t)] with v hv
  refine isC1ClosedTransversal_of_Icc hF (hper v) fun t ht => ?_
  obtain ⟨h1, h2⟩ := tangentMap_family (hv t ht).1
  exact ⟨h1, (congrArg (· ∈ acrossLeaves F) h2).mpr (hv t ht).2⟩

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous family of curves is continuous for the compact-open topology. -/
theorem tendsto_family {X : Type*} [TopologicalSpace X] {x₀ : X} {Φ : X × ℝ → M}
    (hΦ : ∀ t, ContinuousAt Φ (x₀, t)) {G : X → C(ℝ, M)} (hG : ∀ᶠ v in 𝓝 x₀, ∀ t, G v t = Φ (v, t))
    {ρ : C(ℝ, M)} (hρ : ∀ t, Φ (x₀, t) = ρ t) : Tendsto G (𝓝 x₀) (𝓝 ρ) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_
  filter_upwards [hG, hK.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun v t => Φ (v, t) ∈ U) fun t ht =>
      (hΦ t).eventually (hU.mem_nhds (by rw [hρ]; exact hKU ht))] with v hv hv' t ht
  rw [hv]
  exact hv' t ht

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differences of the points of a curve, read in a chart, form a set of dimension at most
two. -/
theorem dimH_differences_le {γ : ℝ → M} (c : M)
    (h : ∀ t, γ t ∈ (extChartAt (𝓡 3) c).source →
      ContDiffAt ℝ 1 (fun s => extChartAt (𝓡 3) c (γ s)) t) :
    dimH {v : Space3 | ∃ s t, γ s ∈ (extChartAt (𝓡 3) c).source ∧
      γ t ∈ (extChartAt (𝓡 3) c).source ∧
        v = extChartAt (𝓡 3) c (γ s) - extChartAt (𝓡 3) c (γ t)} ≤ 2 := by
  let f : ℝ × ℝ → Space3 := fun p => extChartAt (𝓡 3) c (γ p.1) - extChartAt (𝓡 3) c (γ p.2)
  let A : Set (ℝ × ℝ) := {p | γ p.1 ∈ (extChartAt (𝓡 3) c).source ∧
    γ p.2 ∈ (extChartAt (𝓡 3) c).source}
  have h1 : dimH (f '' A) ≤ 2 := by
    refine (dimH_image_le_of_locally_lipschitzOn fun p hp => ?_).trans
      ((dimH_mono (subset_univ A)).trans ?_)
    · have h2 : ContDiffAt ℝ 1 f p := ((h p.1 hp.1).comp p contDiffAt_fst).sub
        ((h p.2 hp.2).comp p contDiffAt_snd)
      obtain ⟨K, U, hU, hK⟩ := h2.exists_lipschitzOnWith
      exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
    · rw [Real.dimH_univ_eq_finrank]
      simp
  refine (dimH_mono ?_).trans h1
  rintro _ ⟨s, t, hs, ht, rfl⟩
  exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

/-- A closed transversal can be moved by an arbitrarily small amount so that two pieces of it become
disjoint. -/
theorem exists_isC1ClosedTransversal_disjoint {ρ : C(ℝ, M)} (hρ : IsC1ClosedTransversal (𝓡 3) F ρ)
    (c : M) {s₀ t₀ r : ℝ} (hr : 0 < r) (hr' : 2 * r < 1 / 2)
    (hsrc : ∀ t ∈ Metric.closedBall t₀ (2 * r), ρ t ∈ (extChartAt (𝓡 3) c).source)
    (hsep : ∀ s ∈ Metric.closedBall s₀ r, ∀ k : ℤ, 2 * r < |s - t₀ - k|) {𝒰 : Set C(ℝ, M)}
    (h𝒰 : 𝒰 ∈ 𝓝 ρ) :
    ∃ ρ' ∈ 𝒰, IsC1ClosedTransversal (𝓡 3) F ρ' ∧
      Disjoint (ρ' '' Metric.closedBall s₀ r) (ρ' '' Metric.closedBall t₀ r) := by
  classical
  set e := extChartAt (𝓡 3) c with he
  obtain ⟨w, hwc, hwp, -, hw1, hwsupp⟩ := FurtherNotions.exists_periodic_plateau t₀ hr.le
    (show r < 2 * r by linarith) hr'
  have hin : ∀ s ∈ closure {s | w s ≠ 0}, ρ s ∈ e.source := fun s hs => by
    obtain ⟨k, hk⟩ := hwsupp s hs
    have h1 := hsrc (s - k) (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_right_comm])
    rwa [show ρ (s - k) = ρ s by simpa using hρ.2.2.1.sub_int_mul_eq k (x := s)] at h1
  -- the family of pushes in the chart
  let Φ : Space3 × ℝ → M := fun p =>
    if w p.2 = 0 then ρ p.2 else e.symm (e (ρ p.2) + w p.2 • p.1)
  have hΦ0 : ∀ v s, w s = 0 → Φ (v, s) = ρ s := fun v s hs => if_pos hs
  have hΦ1 : ∀ v s, ρ s ∈ e.source → Φ (v, s) = e.symm (e (ρ s) + w s • v) := fun v s hs => by
    by_cases h : w s = 0
    · rw [hΦ0 v s h, h, zero_smul, add_zero, e.left_inv hs]
    · exact if_neg h
  have hΦρ : ∀ t, Φ (0, t) = ρ t := fun t => by
    by_cases h : w t = 0
    · exact hΦ0 0 t h
    · rw [hΦ1 0 t (hin t (subset_closure h)), smul_zero, add_zero,
        e.left_inv (hin t (subset_closure h))]
  have hchart : ∀ t, ρ t ∈ e.source → ContDiffAt ℝ 1 (fun s => e (ρ s)) t := fun t ht =>
    ((contMDiffAt_extChartAt' (n := 1) (by rwa [← extChartAt_source (𝓡 3)])).comp t
      (hρ.2.1 t)).contDiffAt
  have hC : ∀ t, ContMDiffAt 𝓘(ℝ, Space3 × ℝ) (𝓡 3) 1 Φ (0, t) := fun t => by
    by_cases ht : ρ t ∈ e.source
    · have h1 : ContDiffAt ℝ 1 (fun p : Space3 × ℝ => e (ρ p.2) + w p.2 • p.1) (0, t) :=
        ((hchart t ht).comp (0, t) contDiffAt_snd).add
          ((hwc.contDiffAt.comp (0, t) contDiffAt_snd).smul contDiffAt_fst)
      have h2 : ContMDiffAt 𝓘(ℝ, Space3) (𝓡 3) 1 e.symm (e (ρ t) + w t • (0 : Space3)) := by
        rw [smul_zero, add_zero]
        exact (contMDiffOn_extChartAt_symm c).contMDiffAt
          ((isOpen_extChartAt_target c).mem_nhds (e.map_source ht))
      refine (ContMDiffAt.comp (0, t) h2 h1.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(ρ.continuous.comp continuous_snd).continuousAt.eventually
        ((isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds ht)] with p hp
      exact hΦ1 p.1 p.2 hp
    · refine (ContMDiffAt.comp ((0, t) : Space3 × ℝ) (hρ.2.1 t)
        (contDiff_snd (𝕜 := ℝ) (n := 1)).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        (isClosed_closure.isOpen_compl.mem_nhds fun h => ht (hin t h))] with p hp
      exact hΦ0 p.1 p.2 (by_contra fun h => hp (subset_closure h))
  have hper : ∀ v, Function.Periodic (fun t => Φ (v, t)) 1 := fun v t => by
    have h1 : ρ (t + 1) = ρ t := hρ.2.2.1 t
    simp only [Φ, hwp t, h1]
  have hT := eventually_isC1ClosedTransversal (F := F) hC hper (by simpa only [hΦρ] using hρ)
  let G : Space3 → C(ℝ, M) := fun v =>
    if h : Continuous fun t => Φ (v, t) then ⟨_, h⟩ else ρ
  have hG : ∀ v, IsC1ClosedTransversal (𝓡 3) F (fun t => Φ (v, t)) → ∀ t, G v t = Φ (v, t) :=
    fun v hv t => by simp only [G, dif_pos hv.2.1.continuous, ContinuousMap.coe_mk]
  have hlim : Tendsto G (𝓝 0) (𝓝 ρ) :=
    tendsto_family (fun t => (hC t).continuousAt) (hT.mono hG) hΦρ
  -- small pushes stay in the chart
  have htgt := (isCompact_closedBall t₀ r).eventually_forall_of_forall_eventually
    (x₀ := (0 : Space3)) (P := fun v t => e (ρ t) + v ∈ e.target) fun t ht => by
      have h1 := hsrc t (Metric.closedBall_subset_closedBall (by linarith) ht)
      have h2 : ContinuousAt (fun p : Space3 × ℝ => e (ρ p.2) + p.1) (0, t) :=
        (ContinuousAt.comp (g := fun s => e (ρ s)) (f := Prod.snd) (x := ((0, t) : Space3 × ℝ))
          (hchart t h1).continuousAt continuousAt_snd).add continuousAt_fst
      exact h2.eventually ((isOpen_extChartAt_target c).mem_nhds (by
        simpa only [add_zero] using e.map_source h1))
  -- a generic push separates the two pieces
  have hdense := dense_compl_of_dimH_lt_finrank ((dimH_differences_le c hchart).trans_lt (by
    rw [finrank_euclideanSpace_fin]
    norm_num))
  obtain ⟨v, hvB, hv𝒰, hvT, hvt⟩ := hdense.inter_nhds_nonempty
    (inter_mem (hlim h𝒰) (inter_mem hT htgt))
  have hGv : ⇑(G v) = fun t => Φ (v, t) := funext (hG v hvT)
  refine ⟨G v, hv𝒰, hGv ▸ hvT, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
  have hws : w s = 0 := by
    by_contra h0
    obtain ⟨k, hk⟩ := hwsupp s (subset_closure h0)
    exact (hsep s hs k).not_ge hk
  have hts := hsrc t (Metric.closedBall_subset_closedBall (by linarith) ht)
  rw [hGv] at h
  simp only [hΦ0 v s hws, hΦ1 v t hts, hw1 t (by simpa [Real.dist_eq] using ht), one_smul] at h
  refine hvB ⟨s, t, h ▸ e.map_target (hvt t ht), hts, ?_⟩
  rw [← h, e.right_inv (hvt t ht), add_sub_cancel_left]

/-- The curves near a closed transversal meet a leaf that it meets. -/
theorem eventually_meets_leaf {ρ : C(ℝ, M)} (hρ : IsC1ClosedTransversal (𝓡 3) F ρ) {x : M}
    (h : ∃ t, ρ t ∈ leaf F x) : ∀ᶠ f : C(ℝ, M) in 𝓝 ρ, ∃ t, f t ∈ leaf F x := by
  obtain ⟨t₁, h⟩ := h
  obtain ⟨φ, hφ, ht, -⟩ := hρ.1 (ρ t₁)
  obtain ⟨δ, hδ, hm⟩ := hρ.isClosedTransversal.2.2 t₁ φ hφ ht
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source ht)
  let O : Set M := φ.source ∩ φ ⁻¹' Metric.ball (φ (ρ t₁)) r
  have hO : IsOpen O := φ.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 (hO.preimage ρ.continuous) t₁
    ⟨ht, Metric.mem_ball_self hr⟩
  let y : M → ℝ := fun z => (φ z).2 0
  have hy : ContinuousOn y O := (PiLp.continuous_apply 2 _ 0).comp_continuousOn
    (continuous_snd.comp_continuousOn (φ.continuousOn.mono inter_subset_left))
  obtain ⟨d, hd, hdη, hdδ⟩ : ∃ d > 0, d < η ∧ d < δ := by
    obtain ⟨d, h1, h2⟩ := exists_between (lt_min hη hδ)
    exact ⟨d, h1, lt_min_iff.1 h2⟩
  have hI : MapsTo ρ (Icc (t₁ - d) (t₁ + d)) O := fun t ht => hηO (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have ha : t₁ - d ∈ Icc (t₁ - d) (t₁ + d) := ⟨le_rfl, by linarith⟩
  have hb : t₁ + d ∈ Icc (t₁ - d) (t₁ + d) := ⟨by linarith, le_rfl⟩
  have ha' : t₁ - d ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  have hb' : t₁ + d ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  have h1' : t₁ ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  have hev : ∀ t ∈ Icc (t₁ - d) (t₁ + d), Tendsto (fun f : C(ℝ, M) => y (f t)) (𝓝 ρ)
      (𝓝 (y (ρ t))) := fun t ht => (hy.continuousAt (hO.mem_nhds (hI ht))).tendsto.comp
    (continuous_eval_const t).continuousAt
  have hside : ∀ᶠ f : C(ℝ, M) in 𝓝 ρ, y (ρ t₁) ∈ uIcc (y (f (t₁ - d))) (y (f (t₁ + d))) := by
    rcases hm with hm | hm
    · filter_upwards [(hev _ ha).eventually (gt_mem_nhds (hm ha' h1' (by linarith))),
        (hev _ hb).eventually (lt_mem_nhds (hm h1' hb' (by linarith)))] with f h1 h2
      exact mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
    · filter_upwards [(hev _ ha).eventually (lt_mem_nhds (hm ha' h1' (by linarith))),
        (hev _ hb).eventually (gt_mem_nhds (hm h1' hb' (by linarith)))] with f h1 h2
      exact mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
  filter_upwards [hside, ContinuousMap.eventually_mapsTo isCompact_Icc hO hI] with f h1 h2
  obtain ⟨t, ht', hty⟩ := intermediate_value_uIcc (f := fun t => y (f t)) (a := t₁ - d)
    (b := t₁ + d) (by
      rw [uIcc_of_le (by linarith)]
      exact hy.comp f.continuous.continuousOn h2) h1
  rw [uIcc_of_le (by linarith)] at ht'
  refine ⟨t, leaf_eq_of_mem h ▸ mem_leaf_of_mem_box hφ hball ht (h2 ht').1
    (Metric.mem_ball_self hr) (h2 ht').2 ?_⟩
  rw [← coordOne_apply_zero (φ (f t)).2, ← coordOne_apply_zero (φ (ρ t₁)).2]
  exact congrArg coordOne hty

/-- A closed transversal that meets a leaf can be moved to one without double points that meets this
leaf. -/
theorem exists_isC1ClosedTransversal_injOn {γ : ℝ → M} (hγ : IsC1ClosedTransversal (𝓡 3) F γ)
    {x : M} (hx : ∃ t, γ t ∈ leaf F x) :
    ∃ ρ : ℝ → M, IsC1ClosedTransversal (𝓡 3) F ρ ∧ (∃ t, ρ t ∈ leaf F x) ∧ InjOn ρ (Ico 0 1) := by
  have := F.t2Space
  choose φ hφ hxφ hL using hγ.1
  let Q : C(ℝ, M) → Prop := fun ρ => IsC1ClosedTransversal (𝓡 3) F ρ ∧ ∃ t, ρ t ∈ leaf F x
  let O : M → Set M := fun z => (extChartAt (𝓡 3) z).source ∩ (φ z).source
  have hinj : ∀ ρ, Q ρ → ∀ z a b, MapsTo ρ (uIcc a b) (O z) → ρ a = ρ b → a = b := by
    intro ρ hρ z a b hab he
    have hc : ContinuousOn (fun t => (φ z (ρ t)).2 0) (uIcc a b) :=
      (PiLp.continuous_apply 2 _ 0).comp_continuousOn (continuous_snd.comp_continuousOn
        ((φ z).continuousOn.comp ρ.continuous.continuousOn fun t ht => (hab ht).2))
    have he' : (φ z (ρ a)).2 0 = (φ z (ρ b)).2 0 := by rw [he]
    exact (FurtherNotions.Smoothing.strictMonoOn_or_of_locally min_le_max hc fun t ht =>
      hρ.1.isClosedTransversal.2.2 t (φ z) (hφ z) (hab (Ioo_subset_Icc_self ht)).2).elim
        (fun h => h.injOn left_mem_uIcc right_mem_uIcc he')
        fun h => h.injOn left_mem_uIcc right_mem_uIcc he'
  obtain ⟨ρ, hρ, hi⟩ := FurtherNotions.exists_injOn_of_separate (fun ρ hρ => hρ.1.2.2.1)
    (fun z => (isOpen_extChartAt_source z).inter (φ z).open_source) hinj
    (fun ρ hρ z s₀ t₀ r hr hr' hsrc hsep 𝒰 h𝒰 =>
      let ⟨ρ', h1, h2, h3⟩ := exists_isC1ClosedTransversal_disjoint hρ.1 z hr hr'
        (fun t ht => (hsrc ht).1) hsep (inter_mem h𝒰 (eventually_meets_leaf hρ.1 hρ.2))
      ⟨ρ', h1.1, ⟨h2, h1.2⟩, h3⟩)
    (γ := ⟨γ, hγ.2.1.continuous⟩) ⟨hγ, hx⟩ fun t => ⟨γ t, mem_extChartAt_source _, hxφ _⟩
  exact ⟨ρ, hρ.1, hρ.2, hi⟩

/-- **Tautness by embedded circles.**  A foliation of codimension one of a three-manifold is taut if
and only if every leaf meets an embedded circle that is everywhere transverse to the leaves.
Differentiability across the leaves is not needed. -/
theorem isTaut_iff_forall_exists_isEmbedding :
    IsTaut (𝓡 3) F ↔ ∀ x, ∃ c : AddCircle (1 : ℝ) → M, Topology.IsEmbedding c ∧
      IsC1ClosedTransversal (𝓡 3) F (fun t : ℝ => c t) ∧ ∃ s, c s ∈ leaf F x := by
  refine ⟨fun h x => ?_, fun h => ⟨fun x => (h x).choose_spec.2.1.1 x, fun x => ?_⟩⟩
  · obtain ⟨γ, hγ, hx⟩ := h.2 x
    obtain ⟨ρ, hρ, ⟨t, ht⟩, hi⟩ := exists_isC1ClosedTransversal_injOn hγ hx
    have := F.t2Space
    exact ⟨hρ.2.2.1.lift, FurtherNotions.isEmbedding_lift hρ.2.1.continuous hρ.2.2.1 hi, hρ, t, ht⟩
  · obtain ⟨c, -, hc, s, hs⟩ := h x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact ⟨_, hc, t, hs⟩

end FurtherProofs.TautFoliation
