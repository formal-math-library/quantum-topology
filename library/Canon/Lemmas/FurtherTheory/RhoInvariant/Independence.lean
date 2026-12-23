/-
The rho invariant does not depend on the bounding four-manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.TopologicalTheories.Rho.Closed.ClosedSignature
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cycle
import Canon.Lemmas.TopologicalTheories.Rho.Seam.FundamentalGenerating
import Canon.Lemmas.TopologicalTheories.Rho.Seam.Nondegenerate
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Independence of the bounding manifold

Two bounding manifolds of one oriented 3-manifold that induce the same homomorphism glue to a
closed four-manifold, where the twisted and the ordinary signature agree; by additivity along the
seam their reduced signatures are equal.  So there is at most one rho invariant.  Read with the
same manifold and the trivial system on one side, it vanishes for the trivial homomorphism.

## Main results

* `FurtherTheory.Rho.exists_glued_signatures`: additivity, and so equal reduced signatures.
* `FurtherTheory.Rho.isRhoInvariant_unique`: at most one rho invariant.
* `FurtherTheory.Rho.isRhoInvariant_one_eq_zero`: it vanishes for the trivial homomorphism.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo FarTopology.Rho
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

variable {M V W : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [CompactSpace V] [CompactSpace W] [PathConnectedSpace M] {Γ : Type} [Group Γ]

/-- **Additivity of the signatures.**  Two bounding manifolds of one oriented 3-manifold that
induce one homomorphism glue to a closed manifold with a system that restricts to theirs, whose
twisted and ordinary signatures are the differences of theirs, and which are equal. -/
theorem exists_glued_signatures [NoZeroDivisors (MonoidAlgebra ℂ Γ)]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {iV : C(M, V)} {iW : C(M, W)}
    (hV : IsTopologicalManifold 4 V) (hW : IsTopologicalManifold 4 W) (hiV : IsEmbedding iV)
    (hiW : IsEmbedding iW) (hbV : range iV = boundary 4 V) (hbW : range iW = boundary 4 W)
    {zM : singularChain M 3} {zV bV : singularChain V 4} {zW bW : singularChain W 4}
    (hbV' : bV ∈ singularChainsIn V (boundary 4 V) 4)
    (hbW' : bW ∈ singularChainsIn W (boundary 4 W) 4)
    (hzV : singularChainBoundary V 4 zV =
      singularChainPush 3 iV zM + singularChainBoundary V 4 bV)
    (hzW : singularChainBoundary W 4 zW =
      singularChainPush 3 iW zM + singularChainBoundary W 4 bW)
    (hzV₀ : IsRelativeFundamentalCycle zV) (hzW₀ : IsRelativeFundamentalCycle zW)
    (hM : ∀ aM : singularCochain M Γ 1, IsGroupCocycle aM → IsSeamNondegenerate aM zM)
    (hM₁ : ∀ aM : singularCochain M Unit 1, IsGroupCocycle aM → IsSeamNondegenerate aM zM)
    {aV : singularCochain V Γ 1} {aW : singularCochain W Γ 1} (haV : IsGroupCocycle aV)
    (haW : IsGroupCocycle aW) {x : M}
    (hloop : ∀ γ : Path x x, pullCochain iV aV (ofPath γ) = pullCochain iW aW (ofPath γ))
    {sV sW tV tW : ℝ} (hsV : IsEquivariantL2Signature aV zV sV)
    (hsW : IsEquivariantL2Signature aW zW sW)
    (htV : IsEquivariantL2Signature (fun _ => (1 : Unit)) zV tV)
    (htW : IsEquivariantL2Signature (fun _ => (1 : Unit)) zW tW) :
    ∃ (X : Type) (_ : TopologicalSpace X) (eV : C(V, X)) (eW : C(W, X))
      (a : singularCochain X Γ 1),
      (CompactSpace X ∧ IsTopologicalManifold 4 X ∧ boundary 4 X = ∅) ∧
      (IsEmbedding eV ∧ IsEmbedding eW ∧ range eV ∪ range eW = univ ∧
        eV.comp iV = eW.comp iW) ∧
      IsGroupCocycle a ∧
      (∃ u, pullCochain eV a = Twisted.gauge u aV) ∧
      (∃ u, pullCochain eW a = Twisted.gauge u aW) ∧
      IsEquivariantL2Signature a
        (singularChainPush 4 eV (zV - bV) - singularChainPush 4 eW (zW - bW)) (sV - sW) ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit))
        (singularChainPush 4 eV (zV - bV) - singularChainPush 4 eW (zW - bW)) (tV - tW) ∧
      sV - sW = tV - tW := by
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  have hU := htV.1
  have hFU := hasFolnerSets_of_isPolyTorsionFreeAbelian hU
  have := uniqueProds_of_isPolyTorsionFreeAbelian hU
  have := hV.t2Space
  have := hW.t2Space
  have := hV.1
  have := hW.1
  have := compactSpace_of_range_eq_boundary (n := 3) hW hiW hbW
  have hzV0 := boundary_mem_of_eq hbV hbV' hzV
  have hzW0 := boundary_mem_of_eq hbW hbW' hzW
  let _ := TopologicalSpace.metrizableSpaceMetric V
  let _ := TopologicalSpace.metrizableSpaceMetric W
  obtain ⟨X, _, _, _, _, ⟨G⟩⟩ := exists_glued hV hW hiV hiW hbV hbW
  obtain ⟨a, uV, uW, ha, hA, hB⟩ := G.exists_cocycle haV haW x hloop
  set Z := singularChainPush 4 G.eA (zV - bV) - singularChainPush 4 G.eB (zW - bW) with hZ
  have hgen : IsLocallyGenerating Z :=
    G.isLocallyGenerating hV hW hbV hbW hzV₀ hbV' hzV hzW₀ hbW' hzW
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ => (1 : Γ) := fun _ =>
    one_mul 1
  have hu : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ => (1 : Unit) := fun _ =>
    rfl
  obtain ⟨s, hs, hs'⟩ := hasClosedSignatures hΓ X ‹_› ‹_› ‹_› G.exists_chart a _ ha hgen
  obtain ⟨t, ht, -⟩ := hasClosedSignatures hU X ‹_› ‹_› ‹_› G.exists_chart _ _ hu hgen
  have hzV' : singularChainBoundary V 4 (zV - bV) = singularChainPush 3 iV zM := by
    rw [map_sub, hzV, add_sub_cancel_right]
  have hzW' : singularChainBoundary W 4 (zW - bW) = singularChainPush 3 iW zM := by
    rw [map_sub, hzW, add_sub_cancel_right]
  have hV0 : singularChainBoundary V 4 (zV - bV) ∈ singularChainsIn V (range iV) 3 := by
    rw [hzV']
    exact singularChainPush_mem_singularChainsIn_of_forall 3 iV (fun m => mem_range_self m) zM
  have hW0' : singularChainBoundary W 4 (zW - bW) ∈ singularChainsIn W (range iW) 3 := by
    rw [hzW']
    exact singularChainPush_mem_singularChainsIn_of_forall 3 iW (fun m => mem_range_self m) zM
  have psV := (isEquivariantL2Signature_iff hV hΓ haV hzV0 (cocyclePairing_symm haV hzV0)).1 hsV
  have psW := (isEquivariantL2Signature_iff hW hΓ haW hzW0 (cocyclePairing_symm haW hzW0)).1 hsW
  have ptV := (isEquivariantL2Signature_iff hV hU (fun _ => rfl) hzV0
    (cocyclePairing_symm (fun _ => rfl) hzV0)).1 htV
  have ptW := (isEquivariantL2Signature_iff hW hU (fun _ => rfl) hzW0
    (cocyclePairing_symm (fun _ => rfl) hzW0)).1 htW
  rw [← hbV, ← cocyclePairing_sub_chain (hbV ▸ hbV')] at psV ptV
  rw [← hbW, ← cocyclePairing_sub_chain (hbW ▸ hbW')] at psW ptW
  have key : s = sV - sW := by
    refine G.signature_eq_sub hF ha (hM _ (isGroupCocycle_pullCochain ha _)) hzV' hzW' ?_ ?_ hs
    · rw [hA]
      exact hasPairingSignature_gauge uV
        (cocyclePairing_symm (isGroupCocycle_gauge haV uV) hV0) psV
    · rw [hB]
      exact hasPairingSignature_gauge uW
        (cocyclePairing_symm (isGroupCocycle_gauge haW uW) hW0') psW
  have key' : t = tV - tW :=
    G.signature_eq_sub hFU hu (hM₁ _ (isGroupCocycle_pullCochain hu _)) hzV' hzW' ptV ptW ht
  have hX : IsTopologicalManifold 4 X := ⟨‹_›, ‹_›, fun y => Or.inl (G.exists_chart y)⟩
  have hempty := boundary_eq_empty_of_forall_exists_chart G.exists_chart
  have hz : singularChainBoundary X 4 Z ∈ singularChainsIn X (boundary 4 X) 3 := by
    rw [hgen.1]
    exact zero_mem _
  have hzE : singularChainBoundary X 4 Z ∈ singularChainsIn X (∅ : Set X) 3 := by
    rw [← hempty]
    exact hz
  have hst : s = t :=
    hs'.unique hF (cocyclePairing_symm h1 hzE)
      (hasPairingSignature_trivial (cocyclePairing_symm h1 hzE) ht)
  let _ := TopologicalSpace.metrizableSpaceMetric X
  refine ⟨X, inferInstance, G.eA, G.eB, a, ⟨inferInstance, hX, hempty⟩,
    ⟨G.isEmbedding_eA, G.isEmbedding_eB, ?_, G.eA_comp.trans G.eB_comp.symm⟩, ha, ⟨uV, hA⟩,
    ⟨uW, hB⟩, ?_, ?_, by linarith⟩
  · rw [G.range_eA, G.range_eB, G.seam.union]
  · rw [← key]
    refine (isEquivariantL2Signature_iff hX hΓ ha hz (cocyclePairing_symm ha hz)).2 ?_
    rw [hempty]
    exact hs
  · rw [← key']
    refine (isEquivariantL2Signature_iff hX hU hu hz (cocyclePairing_symm hu hz)).2 ?_
    rw [hempty]
    exact ht

/-- The trivial system has reduced signature zero. -/
theorem reducedSignature_one_eq_zero [NoZeroDivisors (MonoidAlgebra ℂ Γ)]
    (hV : IsTopologicalManifold 4 V) (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {z : singularChain V 4}
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3) {s₀ : ℝ}
    (h₀ : IsEquivariantL2Signature (fun _ => (1 : Unit)) z s₀) :
    IsReducedSignature (fun _ => (1 : Γ)) z 0 := by
  have := hV.t2Space
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have := uniqueProds_of_isPolyTorsionFreeAbelian h₀.1
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of V)) _⦋1⦌ => (1 : Γ) := fun _ =>
    one_mul 1
  refine ⟨s₀, s₀, ?_, h₀, (sub_self s₀).symm⟩
  exact (isEquivariantL2Signature_iff hV hΓ h1 hz (cocyclePairing_symm h1 hz)).2
    (hasPairingSignature_trivial (cocyclePairing_symm h1 hz)
      ((isEquivariantL2Signature_iff hV h₀.1 (fun _ => rfl) hz
        (cocyclePairing_symm (fun _ => rfl) hz)).1 h₀))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [PathConnectedSpace M] in
/-- The fundamental cycles of a closed oriented 3-manifold pair non-degenerately the twisted
cocycles, over every PTFA group. -/
theorem isSeamNondegenerate_of_isFundamentalCycle (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    {o : Manifold.Orientation (𝓡 3) M} {zM : singularChain M 3}
    (hzM : Manifold.IsFundamentalCycle o zM) (aM : singularCochain M Γ 1)
    (haM : IsGroupCocycle aM) : IsSeamNondegenerate aM zM := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  exact isSeamNondegenerate (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
    (isLocallyGenerating_of_isFundamentalCycle hzM)
    (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) haM

variable {o : Manifold.Orientation (𝓡 3) M} {x : M} {φ : FundamentalGroup M x →* Γ}

omit [CompactSpace V] [CompactSpace W] [PathConnectedSpace M] in
/-- **The rho invariant is independent of the bounding manifold.** -/
theorem isRhoInvariant_unique {ρ ρ' : ℝ} (h : IsRhoInvariant o φ ρ)
    (h' : IsRhoInvariant o φ ρ') : ρ = ρ' := by
  obtain ⟨hMc, V, _, iV, zM, zV, bV, aV, hV, _, hiV, hbV, hzM, hzV₀, hbV', hzV, haV, hindV, hr⟩ := h
  obtain ⟨-, W, _, iW, zM', zW, bW, aW, hW, _, hiW, hbW, hzM', hzW₀, hbW', hzW, haW, hindW,
    hr'⟩ := h'
  have hΓ : Group.IsPolyTorsionFreeAbelian Γ := by
    obtain ⟨s, s₀, hs, -, -⟩ := hr
    exact hs.1
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := hV.t2Space
  have := hV.1
  have := compactSpace_of_range_eq_boundary (n := 3) hV hiV hbV
  have : T2Space M := hiV.t2Space
  have : SecondCountableTopology M := hiV.secondCountableTopology
  have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 hMc
  obtain ⟨w, hw⟩ := hzM'.exists_boundary_eq_sub hzM
  obtain ⟨sV, tV, hsV, htV, rfl⟩ := hr
  obtain ⟨sW, tW, hsW, htW, rfl⟩ := hr'
  -- the boundary of the second cycle, read on the first fundamental cycle
  have hmem : bW - singularChainPush 4 iW w ∈ singularChainsIn W (boundary 4 W) 4 :=
    sub_mem hbW'
      (singularChainPush_mem_singularChainsIn_of_forall 4 iW (fun m => hbW ▸ mem_range_self m) w)
  have hzW' : singularChainBoundary W 4 zW = singularChainPush 3 iW zM +
      singularChainBoundary W 4 (bW - singularChainPush 4 iW w) := by
    have e : singularChainBoundary W 4 zW =
        singularChainPush 3 iW zM' + singularChainBoundary W 4 bW := hzW
    rw [e, map_sub, singularChainBoundary_singularChainPush, hw, map_sub]
    abel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e⟩ := exists_glued_signatures hΓ hV hW hiV hiW hbV hbW
    (zM := zM) hbV' hmem hzV hzW' hzV₀ hzW₀ (isSeamNondegenerate_of_isFundamentalCycle hΓ hzM)
    (isSeamNondegenerate_of_isFundamentalCycle htV.1 hzM) haV haW (x := x)
    (apply_ofPath_eq_of_inducesHom hindV hindW) hsV hsW htV htW
  linarith

omit [CompactSpace V] [CompactSpace W] [PathConnectedSpace M] in
/-- **The rho invariant of the trivial homomorphism is zero**, over every PTFA group. -/
theorem isRhoInvariant_one_eq_zero {ρ : ℝ}
    (h : IsRhoInvariant o (1 : FundamentalGroup M x →* Γ) ρ) : ρ = 0 := by
  refine isRhoInvariant_unique h ?_
  obtain ⟨hMc, V, _, i, zM, z, b, a, hV, hc, hi, hr, hzM, hz, hb, hd, -, -, s, s₀, hs, hs₀, -⟩ := h
  have := uniqueProds_of_isPolyTorsionFreeAbelian hs.1
  exact ⟨hMc, V, inferInstance, i, zM, z, b, fun _ => 1, hV, hc, hi, hr, hzM, hz, hb, hd,
    fun _ => one_mul 1, fun _ => by simp,
    reducedSignature_one_eq_zero hV hs.1 hz.1 hs₀⟩

end FurtherTheory.Rho

end
