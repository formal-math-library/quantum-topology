/-
The value of a fundamental cycle on tuples of vertices is the Cheeger–Chern–Simons invariant.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegral
import Canon.Lemmas.Gauge.CheegerChernSimons.DevelopingMap
import Canon.Lemmas.Geometry.Manifold.InteriorSmoothing
import Canon.Lemmas.FurtherNotions.ComplexVolume.FundamentalChain
import Canon.Lemmas.FurtherNotions.ComplexVolume.VertexTuples
import Canon.Lemmas.Ptolemy.RegulatorSteps

/-!
# Fundamental cycles and the integral

Let `f` be an equivariant map of the universal cover of a compact oriented three-manifold to
`SL(n, ℂ)` whose left cosets of `N` are constant along paths in the boundary. On a fundamental cycle
of the manifold, the equivariant fillings of the tuples of values of `f` at the vertices of lifted
simplices have as value the Cheeger–Chern–Simons invariant given by an integral.

## Main results

* `Ptolemy.isFlatConnectionValue_tuples`: the value is that of a flat connection.
-/

noncomputable section

open Set Module AlgebraicTopology SingularSubdivision Finsupp Gauge Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

universe u

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M} {n : ℕ}

/-- The value of lifted simplices under an equivariant map to `SL(n, ℂ)` vanishes on boundaries. -/
theorem sum_chainCocycle_lift_sbdry_eq_zero
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    (F : C(UniversalCover M x₀, SpecialLinearGroup (Fin n) ℂ))
    (hF : ∀ (p : FundamentalGroup M x₀) z, F (p • z) = ρ p * F z)
    (s : C(Splx 3, M) → C(Splx 3, UniversalCover M x₀)) (hs : ∀ σ t, (s σ t).proj = σ t)
    (b : SChain M 4) :
    linearCombination ℤ (fun σ => chainCocycle n (single (F.comp (s σ)) 1)) (sbdry M 3 b) = 0 := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single τ m =>
    obtain ⟨τ', hτ'⟩ := UniversalCover.exists_lift_stdSimplex (x₀ := x₀)
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M) τ
    have hface : ∀ i : Fin 5, chainCocycle n (single (F.comp (s (τ.comp (face 3 i)))) 1) =
        chainCocycle n (single ((F.comp τ').comp (face 3 i)) 1) := fun i => by
      obtain ⟨p, hp⟩ := CosetChains.exists_smul_eq_of_proj_eq (τ'.comp (face 3 i))
        (s (τ.comp (face 3 i))) fun t => (hτ' _).trans (hs (τ.comp (face 3 i)) t).symm
      rw [← chainCocycle_push_mulLeft (ρ p) (single ((F.comp τ').comp (face 3 i)) 1), push_single,
        ← hp]
      exact congrArg (fun c => chainCocycle n (single c 1)) (ContinuousMap.ext fun t => hF p _)
    have h0 : chainCocycle n (sbdry _ 3 (single (F.comp τ') 1)) = 0 :=
      chainCocycle_eq_zero_of_cycle (sbdry_sbdry _)
    rw [← smul_single_one, map_smul, map_smul, sbdry_single, map_sum]
    simp only [map_smul, linearCombination_single, one_smul, hface]
    rw [sbdry_single, map_sum] at h0
    simp only [map_zsmul] at h0
    rw [h0, smul_zero]

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The value is the integral.** For an equivariant map `f` of the universal cover to `SL(n, ℂ)`
with cosets of `N` constant along paths in the boundary, the fillings of the tuples of values of
`f` at the vertices of a lifted fundamental cycle have as value the Cheeger–Chern–Simons
invariant. -/
theorem isFlatConnectionValue_tuples (o : Manifold.Orientation (𝓡∂ 3) M)
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    (f : UniversalCover M x₀ → SpecialLinearGroup (Fin n) ℂ)
    (hf : ∀ (p : FundamentalGroup M x₀) z, f (p • z) = ρ p * f z)
    (hfB : ∀ (a b : M) (c : Path.Homotopic.Quotient x₀ a) (γ : Path a b),
      (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
        (f ⟨b, c.trans (Path.Homotopic.Quotient.mk γ)⟩ :
          SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = f ⟨a, c⟩)
    {Φ : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k}
    (hΦ : CosetChains.IsTupleMap Φ) (c : singularChain M 3) (hc : Manifold.IsFundamentalCycle o c)
    (s : C(Splx 3, M) → C(Splx 3, UniversalCover M x₀)) (hs : ∀ σ t, (s σ t).proj = σ t) :
    IsFlatConnectionValue o ρ (CosetChains.value n (linearCombination ℤ
      (fun σ => Φ 3 fun i => f (s σ (vertices 3 i))) (schainEquiv M 3 c))) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨U, A, F, hU, hBU, hA, hAU, hCCS, hF, hFloc, hFD, hprim⟩ :=
    exists_developingMap x₀ ρ
      (fun z => (f z : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
      (fun p a c _ => congrArg (fun g : SpecialLinearGroup (Fin n) ℂ =>
        (g : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) (hf p ⟨a, c⟩)) hfB
  obtain ⟨z, hzb, hzint, hzc⟩ := exists_smoothChain_of_isFundamentalCycle o hU hBU
  obtain ⟨b, u, hbu, hu⟩ := hzc c hc
  set c₁ := schainEquiv M 3 c with hc₁
  let pr : C(UniversalCover M x₀, M) :=
    ⟨UniversalCover.proj, (isCoveringMap_coverProj x₀).continuous⟩
  have hpr : push pr 3 (mapDomain s c₁) = c₁ := by
    show mapDomain _ (mapDomain s c₁) = c₁
    rw [← mapDomain_comp, show (fun σ : C(Splx 3, UniversalCover M x₀) => pr.comp σ) ∘ s = id from
      funext fun σ => ContinuousMap.ext fun t => hs σ t, mapDomain_id]
  -- the fillings have the value of the developed chain
  have h1 := CosetChains.value_tuples_eq_chainCocycle ρ F hF f hf ((𝓡∂ 3).boundary M) hFD
    (fun k σ hσ => by
      obtain ⟨a, ha⟩ := exists_coset_of_isLocallyConstant F hFloc σ fun t => hBU (hσ t)
      exact fun t t' => (QuotientGroup.eq.2 (ha t)).symm.trans (QuotientGroup.eq.2 (ha t')))
    hΦ (mapDomain s c₁) (fun τ hτ => by
      have h2 : push pr 2 (sbdry _ 2 (mapDomain s c₁)) = sbdry M 2 c₁ := by
        rw [push_sbdry, hpr]
      rw [show (⟨UniversalCover.proj, (isCoveringMap_coverProj x₀).continuous⟩ :
        C(UniversalCover M x₀, M)) = pr from rfl, h2, hc₁, ← schainEquiv_boundary] at hτ
      obtain ⟨_, rfl, h⟩ := smallSupp_schainEquiv_iff.2 hc.2.1 τ hτ
      exact h)
  -- the value of developed simplices as a map of the chains of the manifold
  let W : SChain M 3 →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
    linearCombination ℤ fun σ => chainCocycle n (single (F.comp (s σ)) 1)
  have hW : ∀ x : SChain M 3, chainCocycle n (push F 3 (mapDomain s x)) = W x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mapDomain_add, map_add, map_add, map_add, ha, hb]
    | single σ m =>
      rw [mapDomain_single, push_single, ← smul_single_one, map_zsmul]
      simp only [W, linearCombination_single]
  have hWu : W u = 0 := by
    rw [linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => smul_eq_zero_of_right _ ?_
    obtain ⟨a, ha⟩ := exists_coset_of_isLocallyConstant F hFloc (s σ) fun t =>
      hs σ t ▸ hu σ hσ (mem_range_self t)
    exact chainCocycle_single_eq_zero a ha
  have hWb : W (sbdry M 3 b) = 0 := sum_chainCocycle_lift_sbdry_eq_zero ρ F hF s hs b
  have hWz : W (Manifold.toSChain 3 z) = W c₁ := by
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← map_sub, hbu, map_add, hWb, hWu, add_zero]
  -- on the smooth chain it is the integral
  have hsum : W (Manifold.toSChain 3 z) = chainCocycle n (z.sum fun σ k =>
      single (F.comp (s ⟨σ.1, σ.continuous⟩)) k) := by
    conv_lhs => rw [← z.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show Manifold.toSChain 3 (single σ (z σ)) =
      Finsupp.single (⟨σ.1, σ.continuous⟩ : C(Splx 3, M)) (z σ) from mapDomain_single,
      ← smul_single_one (F.comp _), map_zsmul]
    exact linearCombination_single ℤ (z σ) _
  have hcub : ∀ y ∈ U, A.cubicFormOf (traceCLM n) y = 0 := fun y hy =>
    cubicFormOf_eq_zero_of_strictUpper (hAU y hy)
  have hval : CosetChains.value n (linearCombination ℤ
      (fun σ => Φ 3 fun i => f (s σ (vertices 3 i))) c₁) = cheegerChernSimons o A := by
    have e : linearCombination ℤ (fun σ => Φ 3 fun i => f (s σ (vertices 3 i))) c₁ =
        linearCombination ℤ (fun σ : C(Splx 3, UniversalCover M x₀) =>
          Φ 3 fun i => f (σ (vertices 3 i))) (mapDomain s c₁) := by
      rw [linearCombination_mapDomain]
      rfl
    rw [e, h1, hW, ← hWz, hsum, chainCocycle_developedChain ρ F hF hprim
      (fun τ' hτ' => exists_coset_of_isLocallyConstant F hFloc τ' hτ') z hzb
      (fun σ => s ⟨σ.1, σ.continuous⟩) fun σ _ => hs _, ← hzint n A hcub,
      ← hA.cheegerChernSimons_eq o]
  rw [hval]
  exact hCCS o

end Ptolemy

end
