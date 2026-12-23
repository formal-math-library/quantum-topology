/-
Functions on a surface that jump along closed curves, as two-chains.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistWinding
import Canon.Lemmas.FloerTheory.CobordismDegree.ClosedDomain
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.Squashed
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros

/-!
# Functions with jumps as two-chains

An integral function on a closed Riemann surface that is locally constant off closed curves and
jumps across each of them by a constant is the multiplicity of a singular two-chain, whose boundary
is the combination of the curves with the jumps as coefficients.  Off finitely many points such a
chain exists, as every closed cochain there has on the curves its values on small circles round the
points; the points are filled by discs.

## Main results

* `FloerAnalysis.exists_coordDisc_chain`: a coordinate disc as a chain.
* `FloerAnalysis.homologousRel_of_boundary_eq`: chains with one boundary.
* `FloerAnalysis.exists_chain_of_hasJump`: the chain of a function with jumps.
-/

open AlgebraicTopology FloerTheory.NegativeDefinite HeegaardFloer Manifold Metric Set Topology
open FiniteTypeFoundations.BandTwist (circleIncl circleChain planeFrame planeFrame_apply)
open scoped Manifold

noncomputable section

namespace FloerAnalysis

/-- Two forms of the complex orientation of the plane. -/
theorem bandTwist_planeOrientation_eq :
    FiniteTypeFoundations.BandTwist.planeOrientation = SkeinCount.planeOrientation := by
  obtain ⟨h0, h1⟩ := planeFrame_apply
  have h : planeFrame.orientation = Complex.basisOneI.orientation := by
    refine ((Module.Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, h0, h1]
  rw [FiniteTypeFoundations.BandTwist.planeOrientation, SkeinCount.planeOrientation,
    Module.Basis.orientation_reindex, Module.Basis.orientation_reindex, h]

/-- The unit disc as a chain. -/
theorem exists_unitDisc_chain : ∃ D ∈ singularChainsIn ℂ (closedBall 0 1) 2,
    singularChainBoundary ℂ 2 D = loopChain circleIncl ∧
      IsLocalCycleAt SkeinCount.planeOrientation D (0 : ℂ) := by
  set σ : singularChain ℂ 2 := Finsupp.single
    (SingularSimplex.ofMap ⟨JHolomorphic.discSimplex, JHolomorphic.continuous_discSimplex⟩) 1
  have hσ : IsLocalCycleAt SkeinCount.planeOrientation σ (0 : ℂ) :=
    SkeinCount.isLocalCycleAt_discSimplex
  have hb : singularChainBoundary ℂ 2 σ ∈ singularChainsIn ℂ (sphere 0 1) 1 := by
    refine singularChainsIn_mono ?_ 1 (singularChainBoundary_single_mem (n := 2) _ 1)
    rintro _ ⟨t, ht, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (SkeinCount.norm_discSimplex_eq_one ht)
  have hr : range circleIncl = sphere 0 1 := Subtype.range_coe
  obtain ⟨a, ha⟩ := exists_singularChainPush_eq_of_isEmbedding (f := circleIncl)
    IsEmbedding.subtypeVal (hr ▸ hb)
  have hσ' : IsLocalCycleAt SkeinCount.planeOrientation σ (1 / 2 : ℂ) :=
    .of_isPreconnected Complex.finrank_real_complex isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (singularChainsIn_mono
        (fun w hw h => (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 hw)) _ hb)
      (mem_ball_self one_pos) (by simp; norm_num) hσ
  obtain ⟨b, hb'⟩ := FiniteTypeFoundations.BandTwist.exists_boundary_eq_sub_circleLoop
    (bandTwist_planeOrientation_eq ▸ hσ') ha.symm
  have hin : ∀ c : singularChain Circle 2, singularChainPush 2 circleIncl c ∈
      singularChainsIn ℂ (sphere 0 1) 2 := fun c =>
    singularChainPush_mem_singularChainsIn_of_forall 2 _ (fun z => hr ▸ mem_range_self z) c
  refine ⟨σ - singularChainPush 2 circleIncl b, Submodule.sub_mem _ ?_
    (singularChainsIn_mono sphere_subset_closedBall _ (hin b)), ?_, ?_⟩
  · exact single_mem_singularChainsIn_of_forall_mem _
      (fun t => JHolomorphic.discSimplex_mem_closedBall t) 1
  · rw [map_sub, singularChainBoundary_singularChainPush, hb', map_sub, ha, sub_sub_cancel,
      circleChain, singularChainPush_single]
    rfl
  · refine hσ.of_homologousRel (.of_sub (.of_mem ?_))
    rw [sub_sub_cancel_left]
    exact Submodule.neg_mem _
      (singularChainsIn_mono (fun w hw => ne_of_mem_sphere hw one_ne_zero) _ (hin b))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- A coordinate disc as a chain. -/
theorem exists_coordDisc_chain (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {q : S} {r : ℝ} (hr : 0 < r) (hq : closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target)
    {ρ : C(Circle, S)} (hρ : ∀ w, ρ w = coordCircle q r w) :
    ∃ D ∈ singularChainsIn S ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r) 2,
      singularChainBoundary S 2 D = loopChain ρ ∧ IsLocalCycleAt o D q := by
  obtain ⟨D, hD, hDb, hD0⟩ := exists_unitDisc_chain
  have hmem : ∀ w : ℂ, chartAt ℂ q q + r * ((max 1 ‖w‖)⁻¹ • w) ∈ closedBall (chartAt ℂ q q) r :=
    fun w => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right hr.le ?_
      rw [inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _
  have hone : ∀ w : ℂ, ‖w‖ ≤ 1 → (max 1 ‖w‖)⁻¹ • w = w := fun w hw => by
    rw [max_eq_left hw, inv_one, one_smul]
  let f : C(ℂ, S) := ⟨fun w => (chartAt ℂ q).symm (chartAt ℂ q q + r * ((max 1 ‖w‖)⁻¹ • w)),
    ((chartAt ℂ q).continuousOn_symm.mono hq).comp_continuous (continuous_const.add
      (continuous_const.mul (((continuous_const.max continuous_norm).inv₀
        fun w => by positivity).smul continuous_id))) hmem⟩
  have hf0 : f 0 = q := by
    simp [f, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
  have hfd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f 0 (r • ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨f.continuous.continuousAt, ?_⟩
    rw [writtenInExtChartAt, hf0]
    refine HasFDerivAt.hasFDerivWithinAt (HasFDerivAt.congr_of_eventuallyEq
      (f := fun w : ℂ => chartAt ℂ q q + r • w)
      ((r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.const_add _) ?_)
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
    have hw' := hone w (mem_closedBall_zero_iff.1 hw)
    have := (chartAt ℂ q).right_inv (hq (hmem w))
    refine this.trans ?_
    rw [hw', Complex.real_smul]
  have hdet : 0 < Complex.basisOneI.det
      fun i => (r • ContinuousLinearMap.id ℝ ℂ) (Complex.basisOneI i) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, hr]
  have key := hD0.push Complex.finrank_real_complex f BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint hfd.mdifferentiableAt
    (Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
      Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI rfl (ho _) (by
        rw [hfd.mfderiv]
        exact hdet)) (fun w hw => by
        have := ((chartAt ℂ q).right_inv (hq (hmem w))).symm.trans
          (congrArg (chartAt ℂ q) (hw.trans hf0))
        rw [add_eq_left, mul_eq_zero, smul_eq_zero] at this
        exact (this.resolve_left (by exact_mod_cast hr.ne')).resolve_left (by positivity))
  rw [hf0] at key
  have hfmem : ∀ w, f w ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r :=
    fun w => ⟨_, hmem w, rfl⟩
  refine ⟨singularChainPush 2 f D, singularChainPush_mem_singularChainsIn_of_forall 2 f hfmem D, ?_,
    key⟩
  · rw [singularChainBoundary_singularChainPush, hDb]
    refine (lmapDomain_loopChain f circleIncl).trans
      (congrArg loopChain (ContinuousMap.ext fun w => ?_))
    rw [hρ]
    change (chartAt ℂ q).symm (chartAt ℂ q q + r * ((max 1 ‖(w : ℂ)‖)⁻¹ • (w : ℂ))) =
      (chartAt ℂ q).symm (chartAt ℂ q q + r * w)
    rw [hone w (Circle.norm_coe w).le]

/-- A one-chain on which all closed cochains vanish is a boundary. -/
theorem exists_boundary_of_forall_cocycle {X : Type} [TopologicalSpace X] {z : singularChain X 1}
    (h : ∀ (G : Type) [AddCommGroup G] (φ : singularCochain X G 1),
      singularCoboundary ℤ X G 1 φ = 0 → Finsupp.linearCombination ℤ φ z = 0) :
    ∃ w, singularChainBoundary X 2 w = z := by
  let π := (LinearMap.range (singularChainBoundary X 2)).mkQ
  have hπ : Finsupp.linearCombination ℤ (fun σ => π (Finsupp.single σ 1)) = π :=
    Finsupp.lhom_ext fun σ n => by
      rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have := h _ (fun σ => π (Finsupp.single σ 1)) (funext fun τ => by
    have := linearCombination_singularCoboundary_eq (R := ℤ) 1
      (fun σ => π (Finsupp.single σ 1)) (Finsupp.single τ 1)
    rw [hπ, Finsupp.linearCombination_single, one_smul] at this
    exact this.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩))
  rw [hπ] at this
  exact (Submodule.Quotient.mk_eq_zero _).1 this

/-- The value of a cochain on the chain of a closed curve. -/
theorem linearCombination_loopChain {X : Type} [TopologicalSpace X] {G : Type*} [AddCommGroup G]
    (φ : singularCochain X G 1) (γ : C(Circle, X)) :
    Finsupp.linearCombination ℤ φ (loopChain γ) = loopValue φ γ := by
  rw [FloerTheory.CobordismDegree.loopChain_eq_single, Finsupp.linearCombination_single, one_smul,
    loopValue]
  congr 1
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
  refine congrArg γ (congrArg Circle.exp ?_)
  simp [mul_comm]

open scoped Classical in
/-- **A function with jumps along closed curves** is, at finitely many points off the curves, the
multiplicity of a chain bounded by the curves. -/
theorem exists_chain_of_hasJump_finset [CompactSpace S] (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {ζ : singularChain S 2} (hζ : IsFundamentalCycle o ζ) {ι : Type*} [Fintype ι]
    {c : ι → C(Circle, S)} (hc : IsArrangement fun i => c i) {g : S → ℤ}
    (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p) {A : ι → ℤ}
    (hA : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump g (c i) θ (A i))
    (E : Finset S) (hE : ∀ q ∈ E, q ∉ ⋃ i, range (c i)) :
    ∃ w : singularChain S 2, singularChainBoundary S 2 w = ∑ i, A i • loopChain (c i) ∧
      ∀ q ∈ E, HomologousRel {q}ᶜ w (g q • ζ) := by
  -- small discs
  obtain ⟨O, hO, hOd⟩ := E.finite_toSet.t2_separation
  have hcl : IsClosed (⋃ i, range (c i)) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (c i).continuous).isClosed
  have hrad : ∀ q : S, ∃ r : ℝ, q ∈ E → 0 < r ∧ closedBall (chartAt ℂ q q) r ⊆
      (chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' (O q ∩ (⋃ i, range (c i))ᶜ) := by
    intro q
    by_cases hq : q ∈ E
    · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
        ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
        (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
          (((hO q).2.inter hcl.isOpen_compl).mem_nhds (by
            rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
            exact ⟨(hO q).1, hE q hq⟩))))
      exact ⟨r, fun _ => ⟨hr, hsub⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hrad
  have hball : ∀ q ∈ E, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => ⟨(hr q hq).1, (hr q hq).2.trans inter_subset_left⟩
  have hsub : ∀ q ∈ E, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆
      O q ∩ (⋃ i, range (c i))ᶜ := fun q hq =>
    image_subset_iff.2 ((hr q hq).2.trans inter_subset_right)
  have hdisj : (E : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) := fun p hp q hq hne =>
    ((hOd hp hq hne).mono_left fun x hx => (hsub p hp hx).1).mono_right fun x hx => (hsub q hq hx).1
  obtain ⟨ρ, hρ⟩ := exists_coordLoops hball hdisj
  -- the chain off the points
  let γ (i : ι) : C(Circle, ↥(E : Set S)ᶜ) :=
    ⟨fun w => ⟨c i w, fun h => hE _ h (mem_iUnion.2 ⟨i, w, rfl⟩)⟩, by fun_prop⟩
  obtain ⟨u, hu⟩ := exists_boundary_of_forall_cocycle
    (z := ∑ i, A i • loopChain (γ i) - ∑ q : E, g q • loopChain (ρ q)) fun G _ φ hφ => by
      rw [map_sub, map_sum, map_sum, sub_eq_zero]
      simp only [map_zsmul, linearCombination_loopChain]
      exact sum_jump_loopValue_eq hc hg hA hball hdisj
        (fun q hq i => disjoint_left.2 fun x hx hi => (hsub q hq hx).2 (mem_iUnion.2 ⟨i, hi⟩))
        hφ (fun _ _ => rfl) hρ
  -- the discs
  let incl : C(↥(E : Set S)ᶜ, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hpush (f : C(Circle, ↥(E : Set S)ᶜ)) :
      singularChainPush 1 incl (loopChain f) = loopChain (incl.comp f) :=
    lmapDomain_loopChain incl f
  choose D hD hDb hDq using fun q : E =>
    exists_coordDisc_chain ho (hball q q.2).1 (hball q q.2).2 (ρ := incl.comp (ρ q)) (hρ q)
  refine ⟨singularChainPush 2 incl u + ∑ q : E, g q • D q, ?_, fun q hq => ?_⟩
  · rw [map_add, map_sum, singularChainBoundary_singularChainPush, hu, map_sub, map_sum, map_sum]
    simp only [map_zsmul, hpush, hDb]
    exact sub_add_cancel _ _
  · refine HomologousRel.trans (HomologousRel.symm (.of_sub (.of_mem ?_)))
      ((IsLocalCycleAt.homologousRel Complex.finrank_real_complex
        BoundarylessManifold.isInteriorPoint (hDq ⟨q, hq⟩)
        (hζ.2.2 q BoundarylessManifold.isInteriorPoint)).zsmul (g q))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨q, hq⟩ : E)), add_left_comm,
      add_sub_cancel_left]
    have hincl : ∀ x, incl x ∈ ({q}ᶜ : Set S) := fun x (h : (x : S) = q) => x.2 (h ▸ hq)
    refine Submodule.add_mem _ (singularChainPush_mem_singularChainsIn_of_forall 2 incl hincl u)
      (Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_)
    refine singularChainsIn_mono (fun x hx h => ?_) 2 (hD p)
    refine disjoint_left.1 (hdisj p.2 hq fun e => (Finset.mem_erase.1 hp).1 (Subtype.ext e)) hx ?_
    rw [mem_singleton_iff.1 h]
    exact ⟨_, mem_closedBall_self (hball q hq).1.le, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)⟩

/-- Two chains of a closed surface with the same boundary and the same multiplicity at one point
have the same multiplicity at every point. -/
theorem homologousRel_of_boundary_eq [CompactSpace S] [ConnectedSpace S] {ζ : singularChain S 2}
    (hζ : IsFundamentalCycle o ζ) {w w' : singularChain S 2}
    (h : singularChainBoundary S 2 w = singularChainBoundary S 2 w') {z : S}
    (hz : HomologousRel {z}ᶜ w w') (x : S) : HomologousRel {x}ᶜ w w' := by
  obtain ⟨m, v, hv⟩ := hζ.exists_boundary_eq_sub_zsmul (c := w' - w) (by rw [map_sub, h, sub_self])
  obtain rfl : m = 0 := by
    by_contra hm
    obtain ⟨v', u, hu, hv'⟩ := hz
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero Complex.finrank_real_complex
      BoundarylessManifold.isInteriorPoint (hζ.2.2 z BoundarylessManifold.isInteriorPoint) hm
      ⟨v - v', -u, Submodule.neg_mem _ hu, ?_⟩
    rw [map_sub, hv, hv']
    abel
  exact ⟨v, 0, Submodule.zero_mem _, by rw [hv]; simp⟩

/-- **A function with jumps along closed curves** is, off the curves, the multiplicity of a chain
bounded by the curves. -/
theorem exists_chain_of_hasJump [CompactSpace S] [ConnectedSpace S] (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {ζ : singularChain S 2} (hζ : IsFundamentalCycle o ζ) {ι : Type*} [Fintype ι]
    {c : ι → C(Circle, S)} (hc : IsArrangement fun i => c i) {g : S → ℤ}
    (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p) {A : ι → ℤ}
    (hA : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump g (c i) θ (A i))
    {z : S} (hz : z ∉ ⋃ i, range (c i)) :
    ∃ w : singularChain S 2, singularChainBoundary S 2 w = ∑ i, A i • loopChain (c i) ∧
      ∀ x ∉ ⋃ i, range (c i), HomologousRel {x}ᶜ w (g x • ζ) := by
  classical
  obtain ⟨w, hw, hwz⟩ := exists_chain_of_hasJump_finset ho hζ hc hg hA {z} (by simpa using hz)
  refine ⟨w, hw, fun x hx => ?_⟩
  obtain ⟨w', hw', hwx⟩ := exists_chain_of_hasJump_finset ho hζ hc hg hA {z, x} (by
    rintro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    exacts [hz, Finset.mem_singleton.1 hq ▸ hx])
  exact (homologousRel_of_boundary_eq hζ (hw.trans hw'.symm)
    ((hwz z (by simp)).trans (hwx z (by simp)).symm) x).trans (hwx x (by simp))

end FloerAnalysis
