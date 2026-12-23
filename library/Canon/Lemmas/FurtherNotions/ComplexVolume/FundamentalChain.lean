/-
Fundamental cycles and the smooth chain that computes cubic integrals.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegral
import Canon.Lemmas.Gauge.CheegerChernSimons.RelativeFundamentalChain
import Canon.Lemmas.Manifold.SmallModel
import Canon.Lemmas.Ptolemy.RelativeClass

/-!
# Fundamental cycles and smooth chains

Let `U` be an open set containing the boundary of a compact oriented three-manifold. There is a
smooth chain with boundary in `U` that computes the cubic integrals of the connections with cubic
form zero on `U`, and every fundamental cycle of the manifold differs from it by a boundary and a
chain in `U`.

## Main results

* `Ptolemy.exists_smoothChain_of_isFundamentalCycle`.
-/

noncomputable section

open Set Module AlgebraicTopology SingularSubdivision Finsupp Gauge
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

universe u v

namespace Manifold

/-- The chain of continuous maps of the image of a chain under a homeomorphism. -/
theorem schainEquiv_singularChainEquivOfHomeomorph {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y] (e : X ≃ₜ Y) (k : ℕ) (c : singularChain X k) :
    schainEquiv Y k (singularChainEquivOfHomeomorph e k c) =
      push (e : C(X, Y)) k (schainEquiv X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one]
    simp only [map_smul]
    congr 1
    rw [singularChainEquivOfHomeomorph, Finsupp.domLCongr_single]
    exact (chainEquiv_single (X := TopCat.of Y) k _).trans
      ((congrArg (push (e : C(X, Y)) k) (chainEquiv_single (X := TopCat.of X) k σ)).trans
        (push_single _ _ _)).symm

end Manifold

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Fundamental cycles and smooth chains.** For an open set `U` containing the boundary there is a
smooth chain with boundary in `U` that computes the cubic integrals of the connections with cubic
form zero on `U`; every fundamental cycle differs from it by a boundary and a chain in `U`. -/
theorem exists_smoothChain_of_isFundamentalCycle (o : Manifold.Orientation (𝓡∂ 3) M) {U : Set M}
    (hU : IsOpen U) (hbU : (𝓡∂ 3).boundary M ⊆ U) :
    ∃ z : Manifold.SmoothSimplex (𝓡∂ 3) M 3 →₀ ℤ,
      (∀ σ ∈ (sbdry M 2 (Manifold.toSChain 3 z)).support, range σ ⊆ U) ∧
      (∀ (n : ℕ) (A : Connection (𝓡∂ 3) M (specialLinearMker n)),
        (∀ x ∈ U, A.cubicFormOf (traceCLM n) x = 0) →
        cubicIntegral o A =
          ⟨Manifold.chainIntegral (𝓡∂ 3) (fun x =>
              Complex.reCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z,
            Manifold.chainIntegral (𝓡∂ 3) (fun x =>
              Complex.imCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z⟩) ∧
      ∀ c : singularChain M 3, Manifold.IsFundamentalCycle o c →
        ∃ (b : SChain M 4) (u : SChain M 3),
          schainEquiv M 3 c - Manifold.toSChain 3 z = sbdry M 3 b + u ∧
            ∀ σ ∈ u.support, range σ ⊆ U := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : Small.{0} M := TopologicalSpace.small_of_secondCountable M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have := e.isManifold_pullback (𝓡∂ 3) ∞
  have := e.isManifold_pullback (𝓡∂ 3) 1
  let o' := e.orientationPullback (𝓡∂ 3) o
  have hbd : ∀ x, e x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 3).boundary (Shrink.{0} M) := fun _ => Iff.rfl
  obtain ⟨z', hzi, hzb, hzl, hz⟩ := Manifold.exists_relativeFundamentalChain o'
    (hU.preimage e.continuous) (fun x hx => hbU ((hbd x).2 hx))
  have he : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ e := e.contMDiff_pullback (𝓡∂ 3) ∞
  let f : C(Shrink.{0} M, M) := ⟨e, e.continuous⟩
  have hzf : Manifold.toSChain 3 (Manifold.pushChain (J := 𝓡∂ 3) he 3 z') =
      push f 3 (Manifold.toSChain 3 z') := Manifold.toSChain_pushChain he z'
  have hint : ∀ η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 3]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡∂ 3) η → (∀ x ∈ U, η x = 0) →
        Manifold.integral (𝓡∂ 3) o η =
          Manifold.chainIntegral (𝓡∂ 3) η (Manifold.pushChain (J := 𝓡∂ 3) he 3 z') := by
    intro η hη hηU
    have hp : Manifold.pullback (𝓡∂ 3) (𝓡∂ 3) e η = fun x => η (e x) :=
      funext fun x => e.pullback_pullback_apply (𝓡∂ 3) η x
    rw [Manifold.chainIntegral_pushChain, ← hz _ (hη.pullback he) fun x hx => by
        rw [hp]; exact hηU (e x) hx,
      hp, e.integral_pullback (𝓡∂ 3) o hη.continuousInCharts finrank_euclideanSpace_fin.symm]
  refine ⟨Manifold.pushChain (J := 𝓡∂ 3) he 3 z', fun σ hσ => ?_, fun n A hA => ?_,
    fun c hc => ?_⟩
  · rw [hzf, ← push_sbdry] at hσ
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    rintro _ ⟨t, rfl⟩
    have h1 := smallSupp_schainEquiv_iff.2 hzb
    rw [schainEquiv_boundary, Manifold.schainEquiv_toSingularChain] at h1
    obtain ⟨_, rfl, hs⟩ := h1 σ' hσ'
    exact hs (mem_range_self t)
  · have hs := A.isSmoothForm_cubicFormOf
    have h0 : ∀ (L : ℂ →L[ℝ] ℝ), ∀ x ∈ U,
        L.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x) = 0 := fun L x hx => by
      rw [hA x hx]
      ext v
      exact map_zero L
    rw [cubicIntegral, Manifold.integral_eq_re_im _ o hs finrank_euclideanSpace_fin.symm,
      hint _ (Manifold.IsSmoothForm.clm_comp contMDiff_const hs) (h0 _),
      hint _ (Manifold.IsSmoothForm.clm_comp contMDiff_const hs) (h0 _)]
  · have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    set c' := (singularChainEquivOfHomeomorph e 3).symm c with hc'
    have hcyc : Manifold.IsFundamentalCycle o' c' := by
      rw [← Manifold.isFundamentalCycle_transfer_iff (I := 𝓡∂ 3) e (fun _ => rfl) (o := o')
        (o' := o) (fun _ => rfl), hc', LinearEquiv.apply_symm_apply]
      exact hc
    rw [Manifold.isFundamentalCycle_iff] at hcyc
    have hi : ∀ x ∈ (e ⁻¹' U)ᶜ, (𝓡∂ 3).IsInteriorPoint x := fun x hx =>
      ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h =>
        hx (hbU ((hbd x).2 h))
    have hsub : (𝓡∂ 3).boundary (Shrink.{0} M) ⊆ e ⁻¹' U := fun x hx => hbU ((hbd x).2 hx)
    have hdb : singularChainBoundary (Shrink.{0} M) 3 (c' - Manifold.toSingularChain 3 z') ∈
        singularChainsIn (Shrink.{0} M) (e ⁻¹' U)ᶜᶜ (3 - 1) := by
      rw [map_sub, compl_compl]
      exact Submodule.sub_mem _ (singularChainsIn_mono hsub _ hcyc.2.1) hzb
    have hrel := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 3) hn
      (hU.preimage e.continuous).isClosed_compl.isCompact hi).2 _ hdb fun x hx => by
        obtain ⟨w, u, hu, hw⟩ := (hzl x hx).homologousRel hn (hi x hx) (hcyc.2.2 x (hi x hx))
        refine ⟨-w, -u, Submodule.neg_mem _ hu, ?_⟩
        rw [map_neg, hw]
        abel
    rw [compl_compl] at hrel
    obtain ⟨w, u, hu, hw⟩ := hrel
    have h1 := congrArg (fun x => push f 3 (schainEquiv (Shrink.{0} M) 3 x)) hw
    simp only [schainEquiv_boundary, map_sub, map_zero, push_sbdry,
      Manifold.schainEquiv_toSingularChain, ← hzf] at h1
    have h2 : push f 3 (schainEquiv (Shrink.{0} M) 3 c') = schainEquiv M 3 c := by
      rw [← LinearEquiv.apply_symm_apply (singularChainEquivOfHomeomorph e 3) c,
        Manifold.schainEquiv_singularChainEquivOfHomeomorph]
    rw [h2] at h1
    refine ⟨-push f 4 (schainEquiv (Shrink.{0} M) 4 w),
      -push f 3 (schainEquiv (Shrink.{0} M) 3 u), ?_, fun σ hσ => ?_⟩
    · rw [map_neg, h1]
      abel
    · rw [Finsupp.support_neg] at hσ
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
      obtain ⟨_, rfl, hs⟩ := smallSupp_schainEquiv_iff.2 hu σ' hσ'
      rintro _ ⟨t, rfl⟩
      exact hs (mem_range_self t)

end Ptolemy

end
