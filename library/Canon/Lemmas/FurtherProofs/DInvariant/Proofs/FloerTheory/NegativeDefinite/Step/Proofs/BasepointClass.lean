import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# The base point in a region

The trajectories of points of the surface near one off the circles stay in any neighbourhood of
the closed trajectory of that point, as round balls about the source and the sink are carried
into themselves.  So the balls of a class serve all base points near the given one, and the class
of a generator is constant as the base point moves in a connected part of the surface off the
circles.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.eventually_closure_range_subset`: nearby
  trajectories.
* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.isGeneratorSpinClass_iff_of_isPreconnected`:
  one class in a region.
* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.exists_isGeneratorSpinClass_of_region`: the
  same for a diagram. -/

open scoped Manifold ContDiff Topology

open Set Filter Metric Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

open FurtherProofs.DInvariant

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- Near a point of the level off the circles the backward trajectories stay in an open set that
holds the source and the backward trajectory of the point. -/
theorem LowerFlow.eventually_closure_back_subset (F : LowerFlow w g) {z : M} (hz : z ∈ F.level)
    (hzc : ∀ i, z ∉ F.circle i) {U : Set M} (hU : IsOpen U)
    (hzU : closure ((fun t => F.Θ t z) '' Iic 0) ⊆ U) :
    ∀ᶠ q in 𝓝 z, closure ((fun t => F.Θ t q) '' Iic 0) ⊆ U := by
  have ha : F.a₀ ∈ U := by
    refine hzU ?_
    rcases F.tendsto_atBot_of_level hz with h | ⟨i, hi⟩
    · exact mem_closure_of_tendsto h ((eventually_le_atBot 0).mono fun t ht => ⟨t, ht, rfl⟩)
    · exact absurd hi (hzc i)
  have h0 : F.e₀.target ∩ F.e₀.symm ⁻¹' U ∈ 𝓝 (0 : R3) :=
    (F.e₀.isOpen_inter_preimage_symm hU).mem_nhds ⟨F.e₀_a₀ ▸ F.e₀.map_source F.mem_e₀, by
      show F.e₀.symm 0 ∈ U
      rwa [← F.e₀_a₀, F.e₀.left_inv F.mem_e₀]⟩
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 h0
  have hρt : ball 0 ρ ⊆ F.e₀.target := ball_subset_closedBall.trans fun y hy => (hρU hy).1
  obtain ⟨T, hT0, hT⟩ := F.exists_time_back isCompact_singleton (singleton_subset_iff.2 hz)
    (fun i => disjoint_singleton_left.2 (hzc i)) hρ hρt
  have hend : ∀ᶠ q in 𝓝 z, F.Θ (-T) q ∈ F.e₀.symm '' ball 0 ρ :=
    (F.continuous_flow_at (-T)).continuousAt.eventually_mem
      ((F.e₀.isOpen_image_symm_of_subset_target isOpen_ball hρt).mem_nhds (hT z rfl _ le_rfl))
  have hseg : ∀ᶠ q in 𝓝 z, ∀ t ∈ Icc (-T) 0, F.Θ t q ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (hU.preimage (F.continuous_flow.comp continuous_swap)).mem_nhds
      (show F.Θ t z ∈ U from hzU (subset_closure ⟨t, ht.2, rfl⟩))
  filter_upwards [hend, hseg] with q hq hqs
  have hsub : (fun t => F.Θ t q) '' Iic 0 ⊆
      F.e₀.symm '' closedBall 0 ρ ∪ (fun t => F.Θ t q) '' Icc (-T) 0 := by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t (-T) with h | h
    · obtain ⟨y, hy, hyq⟩ := hq
      refine Or.inl ⟨Real.exp (t + T) • y, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans
          (mem_ball_zero_iff.1 hy).le
      · rw [← F.flow_mem_ball₀ hρt hy (by linarith), hyq, ← F.flow_add, add_neg_cancel_right]
    · exact Or.inr ⟨t, ⟨h, ht⟩, rfl⟩
  refine (closure_minimal hsub (IsCompact.isClosed ?_)).trans (union_subset ?_ ?_)
  · exact ((isCompact_closedBall _ _).image_of_continuousOn (F.e₀.continuousOn_symm.mono
      fun y hy => (hρU hy).1)).union
        (isCompact_Icc.image (F.continuous_flow.comp (continuous_id.prodMk continuous_const)))
  · exact image_subset_iff.2 fun y hy => (hρU hy).2
  · exact image_subset_iff.2 fun t ht => hqs t ht

variable {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- **Nearby trajectories.**  An open set that holds the closed trajectory of a point of the
surface off the circles holds those of the points near it. -/
theorem eventually_closure_range_subset (hw : IsCompatibleField H₁ H₂ α β w)
    (hH : H₁ ∪ H₂ = univ) {z : M} (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j)) {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) (hγ0 : γ 0 = z)
    {U : Set M} (hU : IsOpen U) (hzU : closure (range γ) ⊆ U) :
    ∀ᶠ q in 𝓝 z, ∀ δ : ℝ → M, IsMIntegralCurve δ w → δ 0 = q → closure (range δ) ⊆ U := by
  obtain ⟨F, -, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, -, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  have hF : ∀ (δ : ℝ → M), IsMIntegralCurve δ w → ∀ t, F.Θ t (δ 0) = δ t := fun δ hδ =>
    congrFun (SpinBalls.curve_eq hw.1 (F.integral _) hδ (F.flow_zero _))
  have hG : ∀ (δ : ℝ → M), IsMIntegralCurve δ w → ∀ t, G.Θ t (δ 0) = δ (-t) := fun δ hδ =>
    congrFun (SpinBalls.curve_eq G.field_smooth (G.integral _) (isMIntegralCurve_comp_neg hδ)
      (by rw [G.flow_zero, neg_zero]))
  have h1 : closure ((fun t => F.Θ t z) '' Iic 0) ⊆ U :=
    (closure_mono (t := range γ) (by
      rintro _ ⟨t, -, rfl⟩
      exact ⟨t, show γ t = F.Θ t z by rw [← hγ0, hF γ hγ t]⟩)).trans hzU
  have h2 : closure ((fun t => G.Θ t z) '' Iic 0) ⊆ U :=
    (closure_mono (t := range γ) (by
      rintro _ ⟨t, -, rfl⟩
      exact ⟨-t, show γ (-t) = G.Θ t z by rw [← hγ0, hG γ hγ t]⟩)).trans hzU
  filter_upwards [F.eventually_closure_back_subset (hFl ▸ hz) (fun i => hFc i ▸ hzα i) hU h1,
    G.eventually_closure_back_subset (hGl ▸ ⟨hz.2, hz.1⟩) (fun j => hGc j ▸ hzβ j) hU h2]
    with q hqF hqG δ hδ hδ0
  refine (closure_mono (t := (fun t => F.Θ t q) '' Iic 0 ∪ (fun t => G.Θ t q) '' Iic 0) ?_).trans
    (closure_union.le.trans (union_subset hqF hqG))
  rintro _ ⟨t, rfl⟩
  rcases le_total t 0 with h | h
  · exact Or.inl ⟨t, h, show F.Θ t q = δ t by rw [← hδ0, hF δ hδ t]⟩
  · exact Or.inr ⟨-t, neg_nonpos.2 h, show G.Θ (-t) q = δ t by rw [← hδ0, hG δ hδ, neg_neg]⟩

variable {x : Fin g → M}

/-- The balls and the field of a class serve the base points near the given one. -/
theorem eventually_isGeneratorSpinClass (hw : IsCompatibleField H₁ H₂ α β w)
    (hH : H₁ ∪ H₂ = univ) {z : M} (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j)) {v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (h : SpinBalls.IsBallChange w z x v) :
    ∀ᶠ q in 𝓝 z, IsGeneratorSpinClass H₁ H₂ α β q x (Manifold.VectorFieldClass.mk v hv) := by
  obtain ⟨B₀, B, γ₀, γ, hB₀, hB, hd, hdd, ⟨hγ, hγ0, hsub⟩, hk, hvw⟩ := h
  filter_upwards [eventually_closure_range_subset hw hH hz hzα hzβ hγ hγ0 isOpen_interior hsub]
    with q hq
  obtain ⟨Θ, -, hΘ0, hint, -⟩ := exists_flow hw.1
  exact SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, ⟨B₀, B, fun t => Θ t q, γ, hB₀, hB, hd,
    hdd, ⟨hint q, hΘ0 q, hq _ (hint q) (hΘ0 q)⟩, hk, hvw⟩, rfl⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {x : Fin g → M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **One class in a region.**  In a connected part of the surface off the circles all base
points give a tuple the same class. -/
theorem isGeneratorSpinClass_iff_of_isPreconnected
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ) (hαc : ∀ i, Continuous (α i))
    (hβc : ∀ j, Continuous (β j)) (σ τ : Equiv.Perm (Fin g))
    (hxα : ∀ k, x k ∈ range (α (σ k))) (hxβ : ∀ k, x k ∈ range (β (τ k))) {R : Set M}
    (hR : IsPreconnected R) (hRs : R ⊆ H₁ ∩ H₂) (hRα : ∀ i, ∀ q ∈ R, q ∉ range (α i))
    (hRβ : ∀ j, ∀ q ∈ R, q ∉ range (β j)) {p q : M} (hp : p ∈ R) (hq : q ∈ R)
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    IsGeneratorSpinClass H₁ H₂ α β p x s ↔ IsGeneratorSpinClass H₁ H₂ α β q x s := by
  refine hR.induction₂' (fun a b => IsGeneratorSpinClass H₁ H₂ α β a x s ↔
    IsGeneratorSpinClass H₁ H₂ α β b x s) (fun a ha => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) hp hq
  obtain ⟨v, hv, hball⟩ := exists_isBallChange hw hH σ τ hxα hxβ (hRs ha)
    (fun i => hRα i a ha) fun j => hRβ j a ha
  have hs : IsGeneratorSpinClass H₁ H₂ α β a x (Manifold.VectorFieldClass.mk v hv) :=
    SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩
  filter_upwards [(eventually_isGeneratorSpinClass hw hH (hRs ha) (fun i => hRα i a ha)
    (fun j => hRβ j a ha) hv hball).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with b hb hbR
  have key : ∀ {c : M}, c ∈ R →
      IsGeneratorSpinClass H₁ H₂ α β c x (Manifold.VectorFieldClass.mk v hv) →
      (IsGeneratorSpinClass H₁ H₂ α β c x s ↔ s = Manifold.VectorFieldClass.mk v hv) :=
    fun {c} hc hcs => ⟨fun h => isGeneratorSpinClass_unique he hH hαc hβc σ τ hxα hxβ (hRs hc)
      (fun i => hRα i c hc) (fun j => hRβ j c hc) h hcs, fun h => h ▸ hcs⟩
  exact ⟨(key ha hs).trans (key hbR hb).symm, (key hbR hb).trans (key ha hs).symm⟩

/-- **The base point of a diagram moved in its region** leaves every generator its class. -/
theorem exists_isGeneratorSpinClass_of_region {o : Manifold.Orientation (𝓡 3) M}
    (D : AnalyticDiagram o) {R : Set D.Surface} (hR : IsPreconnected R)
    (hRα : ∀ i, Disjoint R (range (D.lower i))) (hRβ : ∀ j, Disjoint R (range (D.upper j)))
    (hz : D.basepoint ∈ R) {p : D.Surface} (hp : p ∈ R) {y : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hy : y ∈ D.spinGenerators s) :
    ∃ r, SymmetricProductSpace.mk r = y.1 ∧
      IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (D.inclusion p) (D.inclusion ∘ r) s := by
  classical
  obtain ⟨r, hr, hcls⟩ := hy
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  obtain ⟨e, he⟩ := exists_isLocalFrameOn o
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := y.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a r).1 (hax.trans hr.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b r).1 (hbx.trans hr.symm)
  have hC := D.isDiagram.complexStructure
  obtain ⟨hA, hB, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  refine ⟨r, hr, (isGeneratorSpinClass_iff_of_isPreconnected he hw hsp.union_eq_univ
    (fun i => hC.isEmbedding.continuous.comp (hA.continuous i))
    (fun j => hC.isEmbedding.continuous.comp (hB.continuous j)) σ τ
    (fun k => (ha (σ k)).imp fun c hc => congrArg D.inclusion (hc.trans (congrFun hσ k).symm))
    (fun k => (hb (τ k)).imp fun c hc => congrArg D.inclusion (hc.trans (congrFun hτ k).symm))
    (hR.image D.inclusion hC.isEmbedding.continuous.continuousOn)
    (fun _ ⟨q, _, hq⟩ => hC.range_eq ▸ ⟨q, hq⟩) ?_ ?_
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hp) s).1 hcls⟩
  · rintro i _ ⟨q, hq, rfl⟩ ⟨c, hc⟩
    exact disjoint_left.1 (hRα i) hq ⟨c, hC.isEmbedding.injective hc⟩
  · rintro j _ ⟨q, hq, rfl⟩ ⟨c, hc⟩
    exact disjoint_left.1 (hRβ j) hq ⟨c, hC.isEmbedding.injective hc⟩

end FurtherProofs.DInvariant.FloerAnalysis.SpinClass

end
