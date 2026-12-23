/-
Charts of the symmetric product with a constant form that tames all tamed structures.
-/
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Charts with taming forms

Near each point of the symmetric product of a based multi-diagram there is a chart with a
constant alternating form which tames every pair of vectors that is tamed by the product form
with a given constant, and is complex where the data ask for the complex structure; a given torus
goes into an isotropic subspace.  Off the set of the data this is the product form at the point,
near the diagonal the standard form of a holomorphic chart.

## Main results

* `FloerTheory.BorderedUniqueness.exists_tamingChart`: the chart.
-/

open Set Filter Metric Manifold HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.TorusChart
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The value on a vector of the derivative of a chart of the symmetric product. -/
private def chartDeriv (φ : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ))
    (y : SymmetricProductSpace S d) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ y

/-- The form `∑ g(i B v_k, B v'_k)` of linear maps `B k` of the coordinates. -/
private def pulledForm
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (p : Fin d → S) (B : Fin d → ℂ →L[ℝ] ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ k, (metricAt g (p k)).bilinearComp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
      ((B k).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)))
    ((B k).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k))

omit [Nonempty S] in
private theorem pulledForm_apply
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (p : Fin d → S) (B : Fin d → ℂ →L[ℝ] ℂ) (v w : Fin d → ℂ) :
    pulledForm g p B v w = ∑ k, metricAt g (p k) (Complex.I * B k (v k)) (B k (w k)) := by
  simp [pulledForm, sum_apply]

/-- **A chart with a form at a tuple of distinct points.**  Coordinates `L k` of the surface at
the entries give a chart of the symmetric product near the tuple with a constant form that
vanishes on pairs of vectors with entries on common real lines and tames, near the tuple, every
pair of vectors tamed by the product form with the given constant. -/
private theorem exists_formChart
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {p : Fin d → S} (hp : Function.Injective p)
    {L : Fin d → OpenPartialHomeomorph ℂ ℂ} (h0 : ∀ k, (0 : ℂ) ∈ (L k).source)
    (hL0 : ∀ k, L k 0 = chartAt ℂ (p k) (p k))
    (hs : ∀ k, ContDiffOn ℝ ∞ (L k) (L k).source)
    (hs' : ∀ k, ContDiffOn ℝ ∞ (L k).symm (L k).target)
    {O : Fin d → Set S} (hO : ∀ k, IsOpen (O k)) (hpO : ∀ k, p k ∈ O k)
    {W : Set (SymmetricProductSpace S d)} (hW : IsOpen W)
    (hpW : SymmetricProductSpace.mk p ∈ W) {C : ℝ} (hC : 0 < C) :
    ∃ (φ : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ))
      (Ω : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (c : ℝ),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) ∧
      SymmetricProductSpace.mk p ∈ φ.source ∧ 0 < c ∧ (∀ v, Ω v v = 0) ∧
      (∀ v v', (∀ k, (v k).im = 0 ∧ (v' k).im = 0) → Ω v v' = 0) ∧ φ.source ⊆ W ∧
      (∀ y ∈ φ.source, (∀ k, φ y k ∈ (L k).source ∧
          (chartAt ℂ (p k)).symm (L k (φ y k)) ∈ O k) ∧
        y = SymmetricProductSpace.mk fun k => (chartAt ℂ (p k)).symm (L k (φ y k))) ∧
      ∀ y ∈ φ.source, ∀ v v' : Fin d → ℂ,
        (∀ q : Fin d → S, Function.Injective q → SymmetricProductSpace.mk q = y →
          ∀ ξ ξ' : Fin d → ℂ, mkDeriv q ξ = v → mkDeriv q ξ' = v' →
            ∑ k, (metricAt g (q k) (ξ k) (ξ k) + metricAt g (q k) (ξ' k) (ξ' k)) ≤
              C * ∑ k, metricAt g (q k) (Complex.I * ξ k) (ξ' k)) →
        c * (‖chartDeriv φ y v‖ ^ 2 + ‖chartDeriv φ y v'‖ ^ 2) ≤
          Ω (chartDeriv φ y v) (chartDeriv φ y v') := by
  obtain ⟨G, hG0, hGe, hGt, hGs, hGs', hGO, hGsymm, hder⟩ :=
    exists_productCoordinates hp h0 hL0 hs hs' hO hpO
  set x : SymmetricProductSpace S d := SymmetricProductSpace.mk p with hx
  set φ := (chartAt (Fin d → ℂ) x).trans G.symm with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) :=
    chartAt_trans_symm_mem_maximalAtlas hGs hGs'
  obtain ⟨hxφ, hφx⟩ : x ∈ φ.source ∧ φ x = 0 := chartAt_trans_symm_centre hG0 hGe
  set pt : SymmetricProductSpace S d → Fin d → S :=
    fun y k => (chartAt ℂ (p k)).symm (L k (φ y k)) with hpt
  have hpty : ∀ y ∈ φ.source, (∀ k, φ y k ∈ (L k).source ∧ pt y k ∈ O k) ∧
      y = SymmetricProductSpace.mk (pt y) := by
    intro y hy
    have hz : φ y ∈ G.source := G.map_target hy.2
    refine ⟨fun k => hGO _ hz k, ?_⟩
    rw [← hGsymm _ hz]
    show y = (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G (G.symm (chartAt (Fin d → ℂ) x y)))
    rw [G.right_inv (show chartAt (Fin d → ℂ) x y ∈ G.target from hy.2)]
    exact ((chartAt (Fin d → ℂ) x).left_inv hy.1).symm
  have hptx : pt x = p := funext fun k => by
    show (chartAt ℂ (p k)).symm (L k (φ x k)) = p k
    rw [hφx, Pi.zero_apply, hL0, (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  have hptc : Tendsto pt (𝓝 x) (𝓝 p) := by
    suffices h : ContinuousAt pt x by simpa [ContinuousAt, hptx] using h
    refine continuousAt_pi.2 fun k => ?_
    have h1 : ContinuousAt (fun y => φ y k) x :=
      (continuous_apply k).continuousAt.comp (φ.continuousAt hxφ)
    have h2 : ContinuousAt (L k) (φ x k) := by
      rw [hφx]
      exact (L k).continuousAt (h0 k)
    refine ((chartAt ℂ (p k)).continuousAt_symm ?_).comp (h2.comp (f := fun y => φ y k) h1)
    show L k (φ x k) ∈ (chartAt ℂ (p k)).target
    rw [hφx, Pi.zero_apply, hL0]
    exact mem_chart_target ℂ (p k)
  -- the chart's derivative at the centre undoes that of the coordinates
  set B : Fin d → ℂ →L[ℝ] ℂ := fun k => fderiv ℝ (L k) 0 with hB
  have hBinv : ∀ ξ : Fin d → ℂ, ∀ k, B k (chartDeriv φ x (mkDeriv p ξ) k) = ξ k := by
    intro ξ k
    have hd : chartDeriv φ x = fderiv ℝ G.symm (G 0) := by
      have hmd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ x :=
        ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
          (φ.open_source.mem_nhds hxφ)).mdifferentiableAt (by simp)
      show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ x = _
      rw [hmd.mfderiv]
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rw [hGe]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [(chartAt (Fin d → ℂ) x).open_target.mem_nhds
        (mem_chart_target (Fin d → ℂ) x)] with b hb
      show G.symm (chartAt (Fin d → ℂ) x ((chartAt (Fin d → ℂ) x).symm b)) = G.symm b
      rw [(chartAt (Fin d → ℂ) x).right_inv hb]
    have h1 := fderiv_apply_fderiv_symm hGs hGs' hG0 (mkDeriv p ξ)
    rw [hder] at h1
    have h2 : (fun j => B j (fderiv ℝ G.symm (G 0) (mkDeriv p ξ) j)) = ξ :=
      (bijective_mkDeriv hp).1 h1
    rw [hd]
    exact congrFun h2 k
  set Ω := pulledForm g p B with hΩd
  -- continuity of the derivative of the chart along the tuples
  set T := fun (b : (Fin d → S) × (Fin d → ℂ)) =>
    chartDeriv φ (SymmetricProductSpace.mk b.1) (mkDeriv b.1 (tupleVector p b.1 b.2)) with hTd
  have hT : ∀ a, ContinuousAt T (p, a) := by
    intro a
    have h1 : ContinuousAt (fun b : (Fin d → S) × (Fin d → ℂ) =>
        (⟨SymmetricProductSpace.mk b.1, mkDeriv b.1 (tupleVector p b.1 b.2)⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (p, a) :=
      (contMDiff_mk_real.continuous_tangentMap le_rfl).continuousAt.comp
        (continuousAt_tupleVector p a)
    have hopen : IsOpen ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace S d) → SymmetricProductSpace S d) ⁻¹' φ.source) :=
      φ.open_source.preimage (FiberBundle.continuous_proj _ _)
    have h2 := (((contMDiffOn_of_mem_maximalAtlas hφ).continuousOn_tangentMapWithin (by simp)
      φ.open_source.uniqueMDiffOn).congr fun b hb => show tangentMap 𝓘(ℝ, Fin d → ℂ)
        𝓘(ℝ, Fin d → ℂ) φ b = tangentMapWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ φ.source b by
          rw [tangentMapWithin_eq_tangentMap (φ.open_source.uniqueMDiffOn _ hb)
            (((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
              (φ.open_source.mem_nhds hb)).mdifferentiableAt (by simp))]).continuousAt
      (hopen.mem_nhds (show (⟨x, mkDeriv p (tupleVector p p a)⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)).1 ∈ φ.source from hxφ))
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin d → ℂ)).continuous.continuousAt.comp
      (h2.comp_of_eq h1 rfl)).snd
  have hlin : ∀ (q : Fin d → S) (a : Fin d → ℂ) (r : ℝ), T (q, r • a) = r • T (q, a) :=
    fun q a r => by simp only [hTd, map_smul]
  have hT0 : ∀ a k, B k (T (p, a) k) = tupleVector p p a k := fun a k => hBinv _ k
  set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p with he
  have he₀ : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hzero : ∀ v, tupleVector p p v = 0 → v = 0 := fun v h0 => by
    rw [← e.continuousLinearMapAt_symmL (R := ℝ) he₀ v]
    exact (congrArg _ h0).trans (map_zero _)
  set Q := fun b : (Fin d → S) × ((Fin d → ℂ) × (Fin d → ℂ)) => ∑ k,
    (metricAt g (b.1 k) (tupleVector p b.1 b.2.1 k) (tupleVector p b.1 b.2.1 k) +
      metricAt g (b.1 k) (tupleVector p b.1 b.2.2 k) (tupleVector p b.1 b.2.2 k)) with hQd
  set A := fun b : (Fin d → S) × ((Fin d → ℂ) × (Fin d → ℂ)) => ∑ k,
    metricAt g (b.1 k) (Complex.I * tupleVector p b.1 b.2.1 k) (tupleVector p b.1 b.2.2 k) with hAd
  have hfst : ∀ a, ContinuousAt
      (fun b : (Fin d → S) × ((Fin d → ℂ) × (Fin d → ℂ)) => (b.1, b.2.1)) (p, a) := fun a =>
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have hsnd : ∀ a, ContinuousAt
      (fun b : (Fin d → S) × ((Fin d → ℂ) × (Fin d → ℂ)) => (b.1, b.2.2)) (p, a) := fun a =>
    (continuous_fst.prodMk continuous_snd.snd).continuousAt
  have hI : Continuous fun z : TangentBundle 𝓘(ℝ, ℂ) S =>
      (⟨z.1, Complex.I * (show ℂ from z.2)⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    (HeegaardFloer.ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := S)).continuous
  have hQc : ∀ a, ContinuousAt Q (p, a) := fun a =>
    tendsto_finsetSum _ fun k _ => (continuousAt_inner_surface g
        ((continuousAt_tupleVector_apply p a.1 k).comp_of_eq (hfst a) rfl)
        ((continuousAt_tupleVector_apply p a.1 k).comp_of_eq (hfst a) rfl)).add
      (continuousAt_inner_surface g
        ((continuousAt_tupleVector_apply p a.2 k).comp_of_eq (hsnd a) rfl)
        ((continuousAt_tupleVector_apply p a.2 k).comp_of_eq (hsnd a) rfl))
  have hAc : ∀ a, ContinuousAt A (p, a) := fun a =>
    tendsto_finsetSum _ fun k _ => continuousAt_inner_surface g
      (hI.continuousAt.comp ((continuousAt_tupleVector_apply p a.1 k).comp_of_eq (hfst a) rfl))
      ((continuousAt_tupleVector_apply p a.2 k).comp_of_eq (hsnd a) rfl)
  have hhom : ∀ q a, ∀ r : ℝ, Q (q, r • a) = r ^ 2 * Q (q, a) ∧
      A (q, r • a) = r ^ 2 * A (q, a) := fun q a r => by
    refine ⟨?_, ?_⟩
    · simp only [hQd, Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, Finset.mul_sum,
        smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp only [hAd, Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, Finset.mul_sum,
        mul_smul_comm, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨C', hC', hev⟩ := exists_eventually_forall_le_mul (x₀ := p) (U := univ) univ_mem
    (F := (Fin d → ℂ) × (Fin d → ℂ))
    (f := fun b => ‖T (b.1, b.2.1)‖ ^ 2 + ‖T (b.1, b.2.2)‖ ^ 2)
    (h := fun b => Ω (T (b.1, b.2.1)) (T (b.1, b.2.2))) (R := {b | Q b ≤ C * A b})
    (fun a => (((hT a.1).comp_of_eq (hfst a) rfl).norm.pow 2).add
      (((hT a.2).comp_of_eq (hsnd a) rfl).norm.pow 2))
    (fun a => (Ω.continuous.continuousAt.comp ((hT a.1).comp_of_eq (hfst a) rfl)).clm_apply
      ((hT a.2).comp_of_eq (hsnd a) rfl))
    (fun a ha => (((continuousAt_const.mul (hAc a)).eventually_lt (hQc a)
      (not_le.1 ha))).mono fun b hb => not_le.2 hb)
    (fun q _ a r h => by
      simp only [mem_ofPred_eq, (hhom q a r).1, (hhom q a r).2] at h ⊢
      nlinarith [sq_nonneg r])
    (fun q _ a r => by
      simp only [Prod.smul_fst, Prod.smul_snd, hlin, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring)
    (fun q _ a r => by
      simp only [Prod.smul_fst, Prod.smul_snd, hlin, map_smul, smul_apply, smul_eq_mul]
      ring)
    (fun a ha (hmem : Q (p, a) ≤ C * A (p, a)) => by
      have hval : Ω (T (p, a.1)) (T (p, a.2)) = A (p, a) := by
        rw [hΩd, pulledForm_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [hT0, hT0]
      have hnn : ∀ (k : Fin d) (u : ℂ), 0 ≤ metricAt g (p k) u u := fun k u =>
        inner_surface_self_nonneg g (p k) u
      have hpos : 0 < Q (p, a) := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => add_nonneg (hnn k _) (hnn k _))
          fun h => ha ?_
        have h' := (Finset.sum_eq_zero_iff_of_nonneg
          fun k _ => add_nonneg (hnn k _) (hnn k _)).1 h.symm
        have hsplit : ∀ k, tupleVector p p a.1 k = 0 ∧ tupleVector p p a.2 k = 0 := fun k => by
          obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hnn k _) (hnn k _)).1
            (h' k (Finset.mem_univ k))
          exact ⟨by_contra fun hne => (g.pos (p k) _ hne).ne' h1,
            by_contra fun hne => (g.pos (p k) _ hne).ne' h2⟩
        exact Prod.ext (hzero _ (funext fun k => (hsplit k).1))
          (hzero _ (funext fun k => (hsplit k).2))
      show 0 < Ω (T (p, a.1)) (T (p, a.2))
      rw [hval]
      exact pos_of_mul_pos_right (lt_of_lt_of_le hpos hmem) hC.le)
  have hinjev : ∀ᶠ q in 𝓝 p, Function.Injective q := by
    have h : ∀ᶠ q in 𝓝 p, ∀ i j : Fin d, i ≠ j → q i ≠ q j :=
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds (hp.ne hij)
    exact h.mono fun q hq i j e => by_contra fun hij => hq i j hij e
  obtain ⟨N, hN, hNo, hNx⟩ := eventually_nhds_iff.1 ((hptc.eventually (hev.and
    (hinjev.and (e.open_baseSet.mem_nhds he₀)))).and ((hW.inter φ.open_source).mem_nhds ⟨hpW, hxφ⟩))
  refine ⟨φ.restr N, Ω, C'⁻¹, restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ)) hφ hNo,
    ⟨hxφ, hNo.interior_eq.symm ▸ hNx⟩, inv_pos.2 hC', ?_, ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy v v' hv => ?_⟩
  · intro v
    rw [hΩd, pulledForm_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [inner_I_mul_eq hg, ← Complex.normSq_eq_conj_mul_self]
      simp
  · intro v v' h
    rw [hΩd, pulledForm_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show v k = (v k).re • (1 : ℂ) from Complex.ext (by simp) (by simp [(h k).1]),
      show v' k = (v' k).re • (1 : ℂ) from Complex.ext (by simp) (by simp [(h k).2]),
      map_smul, map_smul, inner_I_mul_eq hg]
    simp [Complex.mul_im]
    exact Or.inr (by ring)
  · exact (hN y (interior_subset hy.2)).2.1
  · exact hpty y hy.1
  · obtain ⟨⟨hyev, hinj, hybase⟩, -⟩ := hN y (interior_subset hy.2)
    obtain ⟨hymem, hymk⟩ := hpty y hy.1
    obtain ⟨ξ, hξ⟩ := (bijective_mkDeriv hinj).2 v
    obtain ⟨ξ', hξ'⟩ := (bijective_mkDeriv hinj).2 v'
    obtain ⟨a, rfl⟩ := exists_tupleVector_eq hybase ξ
    obtain ⟨a', rfl⟩ := exists_tupleVector_eq hybase ξ'
    have h := hyev (a, a') (hv (pt y) hinj hymk.symm _ _ hξ hξ')
    simp only [hTd, hξ, hξ', ← hymk] at h
    rw [inv_mul_le_iff₀ hC', show chartDeriv (φ.restr N) y = chartDeriv φ y from rfl]
    exact h

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- **A chart with a taming form** about a point, for one of the tori. -/
theorem exists_tamingChart (a : Fin N) {C : ℝ} (hC : 0 < C)
    (x : SymmetricProductSpace D.Surface D.d) :
    ∃ (φ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ))
      (Ω : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ) (L : Submodule ℝ (Fin D.d → ℂ)) (c : ℝ),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞ (SymmetricProductSpace D.Surface D.d) ∧
      x ∈ φ.source ∧ 0 < c ∧ (∀ v, Ω v v = 0) ∧ (∀ v ∈ L, ∀ v' ∈ L, Ω v v' = 0) ∧
      (∀ y ∈ φ.source, y ∈ torus (range ∘ D.curve a) → φ y ∈ L) ∧
      ∀ y ∈ φ.source, ∀ v v' : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) y,
        (y ∈ Δ.nearDiagonal → v' = Complex.I • (show Fin D.d → ℂ from v)) →
        (∀ p : Fin D.d → D.Surface, Function.Injective p → SymmetricProductSpace.mk p = y →
          ∀ ξ ξ' : Fin D.d → ℂ, mkDeriv p ξ = v → mkDeriv p ξ' = v' →
            ∑ k, (Δ.metric.inner (p k) (ξ k) (ξ k) + Δ.metric.inner (p k) (ξ' k) (ξ' k)) ≤
              C * ∑ k, Δ.metric.inner (p k) (Complex.I * ξ k) (ξ' k)) →
        c * (‖(show Fin D.d → ℂ from mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) φ y v)‖ ^ 2 +
            ‖(show Fin D.d → ℂ from mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) φ y v')‖ ^ 2) ≤
          Ω (show Fin D.d → ℂ from mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) φ y v)
            (show Fin D.d → ℂ from mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) φ y v') := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := hJ a a
  by_cases hxV : x ∈ Δ.nearDiagonal
  · -- near the diagonal a holomorphic chart and the standard form
    set pr := fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.d => ℂ) k
    set Ω : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ :=
      ∑ k, ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (Complex.reCLM.comp (pr k))
          (Complex.imCLM.comp (pr k)) -
        (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (Complex.imCLM.comp (pr k))
          (Complex.reCLM.comp (pr k))) with hΩ
    have hΩ' : ∀ v w, Ω v w = ∑ k, ((v k).re * (w k).im - (v k).im * (w k).re) := fun v w => by
      simp [hΩ, pr, sum_apply]
    refine ⟨(chartAt (Fin D.d → ℂ) x).restr Δ.nearDiagonal, Ω, ⊥, 1 / 2,
      restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, Fin D.d → ℂ))
        (IsManifold.chart_mem_maximalAtlas x) hV,
      ⟨mem_chart_source _ x, hV.interior_eq.symm ▸ hxV⟩, by norm_num,
      fun v => by simp [hΩ', mul_comm], ?_, ?_, ?_⟩
    · intro v hv v' _
      rw [(Submodule.mem_bot ℝ).1 hv]
      simp
    · exact fun y hy hya => absurd hya (Set.disjoint_left.1 (Δ.disjoint_closure a)
        (subset_closure (interior_subset hy.2)))
    · intro y hy v v' hI _
      rw [hI (interior_subset hy.2)]
      set Dy : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ)
        (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x) y
      show 1 / 2 * (‖Dy v‖ ^ 2 + ‖Dy (Complex.I • (show Fin D.d → ℂ from v))‖ ^ 2) ≤
        Ω (Dy v) (Dy (Complex.I • (show Fin D.d → ℂ from v)))
      have hDI : Dy (Complex.I • (show Fin D.d → ℂ from v)) = Complex.I • Dy v :=
        Scaling.mfderiv_chart_smul_I hy.1 _
      rw [hDI, hΩ', norm_smul, Complex.norm_I, one_mul]
      generalize Dy v = w
      have hw : ∀ k, (w k).re * ((Complex.I • w) k).im - (w k).im * ((Complex.I • w) k).re =
          ‖w k‖ ^ 2 := fun k => by
        rw [Complex.sq_norm, Complex.normSq_apply, Pi.smul_apply, smul_eq_mul]
        simp
      simp only [hw]
      have hle : ‖w‖ ^ 2 ≤ ∑ k, ‖w k‖ ^ 2 := by
        have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
        obtain ⟨k, hk⟩ : ∃ k, ‖w‖ = ‖w k‖ := by
          obtain ⟨k, hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖w k‖) Finset.univ_nonempty
          exact ⟨k, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
            fun j => hk.2 j (Finset.mem_univ j)) (norm_le_pi_norm w k)⟩
        rw [hk]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ k)
      linarith
  have hinj : ∀ p, SymmetricProductSpace.mk p = x → Function.Injective p := fun p hp =>
    not_not.1 fun h => hxV (hdiag ⟨p, h, hp⟩)
  have hcf := D.isCurveFamily_curve a
  by_cases hxa : x ∈ torus (range ∘ D.curve a)
  · -- on the torus the circles are straightened
    obtain ⟨p, hp, rfl⟩ := hxa
    choose s hps using hp
    choose L hL0 hLp _hLt hLs hLs' hLmem using fun k =>
      exists_circleStraightening (circle_facts (D.curve_isSmoothEmbedding a k)).2.1
        (hcf.continuous k) (hcf.injective k) (s := s k) (hcf.velocity_ne_zero k (s k))
    simp only [hps] at hLp hLmem
    set O : Fin D.d → Set D.Surface :=
      fun k => (⋃ j ∈ ({k}ᶜ : Set (Fin D.d)), range (D.curve a j))ᶜ
    have hpO : ∀ k, p k ∈ O k := fun k h => by
      obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hcf.disjoint (fun e : j = k => hj e)) hmem ⟨s k, hps k⟩
    obtain ⟨φ, Ω, c, hφ, hxφ, hc, halt, hiso, -, hpt, htame⟩ :=
      exists_formChart hg (hinj p rfl) hL0 hLp hLs hLs'
        (fun k => ((Set.toFinite _).isClosed_biUnion fun j _ =>
          (isCompact_range (hcf.continuous j)).isClosed).isOpen_compl) hpO isOpen_univ
        (mem_univ _) hC
    refine ⟨φ, Ω, LinearMap.ker (coordIm D.d).toLinearMap, c, hφ, hxφ, hc, halt, ?_, ?_,
      fun y hy v v' _ hv => htame y hy v v' hv⟩
    · exact fun v hv v' hv' => hiso v v' fun k =>
        ⟨coordIm_eq_zero_iff.1 hv k, coordIm_eq_zero_iff.1 hv' k⟩
    · intro y hy hya
      obtain ⟨hmem, hyeq⟩ := hpt y hy
      rw [hyeq, mk_mem_torus_iff (c := range ∘ D.curve a) (Equiv.refl _) fun k j hjk h =>
        (hmem k).2 (mem_iUnion₂.2 ⟨j, hjk, h⟩)] at hya
      exact coordIm_eq_zero_iff.2 fun k => (hLmem k _ (hmem k).1).1 (hya k)
  · -- off the torus translated charts of the surface
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    set L : Fin D.d → OpenPartialHomeomorph ℂ ℂ :=
      fun k => (Homeomorph.addLeft (chartAt ℂ (p k) (p k))).toOpenPartialHomeomorph
    have hclosed : IsClosed (torus (range ∘ D.curve a)) := by
      rw [show torus (range ∘ D.curve a) = SymmetricProductSpace.mk ''
          univ.pi (fun k => range (D.curve a k)) by ext y; simp [torus, torus.model]]
      exact ((isCompact_univ_pi fun k => isCompact_range (hcf.continuous k)).image
        SymmetricProductSpace.mk.continuous).isClosed
    obtain ⟨φ, Ω, c, hφ, hxφ, hc, halt, -, hsub, -, htame⟩ :=
      exists_formChart hg (hinj p rfl) (L := L) (fun k => mem_univ _) (fun k => add_zero _)
        (fun k => (contDiff_const.add contDiff_id).contDiffOn)
        (fun k => (contDiff_const.add contDiff_id).contDiffOn)
        (fun _ => isOpen_univ) (fun k => mem_univ (p k)) hclosed.isOpen_compl hxa hC
    refine ⟨φ, Ω, ⊥, c, hφ, hxφ, hc, halt, ?_, fun y hy hya => absurd hya (hsub hy),
      fun y hy v v' _ hv => htame y hy v v' hv⟩
    intro v hv v' _
    rw [(Submodule.mem_bot ℝ).1 hv]
    simp

end FloerTheory.BorderedUniqueness

end
