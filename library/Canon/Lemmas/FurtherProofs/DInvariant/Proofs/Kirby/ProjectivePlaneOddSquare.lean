import Canon.Lemmas.Kirby.ProjectivePlaneCycles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.FundamentalClassGenerator
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# The projective plane has an integral class of square one

The line at infinity generates the integral `2`-cycles of the projective plane up to boundaries,
so an integral cocycle takes the value one on it.  Read with real coefficients it is cohomologous
to the two cocycles that compute the signature, so its cup square is one on a fundamental cycle.
Reduced modulo two it shows that the plane has nonzero second Wu class.
-/

open scoped Manifold ContDiff Topology

open CategoryTheory Simplicial Opposite Set Function Module AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Kirby

open _root_.Kirby

open FurtherProofs.DInvariant

namespace ProjectivePlane

open _root_.Kirby.ProjectivePlane

/-- The two-sphere. -/
@[reducible] private def S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Every integral `2`-cycle is a multiple of the line up to a boundary. -/
theorem exists_boundary_eq_sub_zsmul_line {o : Manifold.Orientation (𝓡 2) S2}
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o μ)
    {c : singularChain ProjectivePlane 2}
    (hc : singularChainBoundary ProjectivePlane 2 c = 0) :
    ∃ (k : ℤ) (w : singularChain ProjectivePlane 3), singularChainBoundary ProjectivePlane 3 w =
      c - k • singularChainPush 2 (line isLinePair_infinity) μ := by
  obtain ⟨e, u, hu, he⟩ := homologousRel_compl_origin (j := 0) zero_le_one c
    (by rw [hc]; exact Submodule.zero_mem _)
  obtain ⟨v, rfl⟩ := hu
  let ι : C(↥({origin}ᶜ : Set ProjectivePlane), ProjectivePlane) :=
    (ContinuousMap.id _).restrict {origin}ᶜ
  change singularChainBoundary ProjectivePlane 3 e = 0 - c - singularChainPush 2 ι v at he
  have hv : singularChainBoundary _ 2 v = 0 := by
    apply singularChainPush_injective 1 (f := ι) fun _ _ h => Subtype.ext h
    have h0 := congrArg (singularChainBoundary ProjectivePlane 2) he
    have hdd : singularChainBoundary ProjectivePlane 2
        (singularChainBoundary ProjectivePlane 3 e) = 0 :=
      singularChainBoundary_singularChainBoundary 1 e
    rw [hdd, map_sub, map_sub, hc, map_zero, sub_zero, zero_sub, eq_comm, neg_eq_zero,
      singularChainBoundary_singularChainPush] at h0
    rw [map_zero]
    exact h0
  obtain ⟨H⟩ := homotopic_infinityLine_sphereProj
  obtain ⟨b, hb⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy
    ((ContinuousMap.Homotopy.refl ι).comp H) v hv
  have hr : singularChainBoundary S2 2 (singularChainPush 2 sphereProj v) = 0 := by
    rw [singularChainBoundary_singularChainPush, hv, map_zero]
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨k, w, hw⟩ := hμ.exists_boundary_eq_sub_zsmul hr
  have hline : ι.comp infinityLine = line isLinePair_infinity := rfl
  have hb' : singularChainBoundary ProjectivePlane 3 b = singularChainPush 2 ι v -
      singularChainPush 2 (line isLinePair_infinity) (singularChainPush 2 sphereProj v) := by
    rw [← singularChainPush_comp, ← hline]
    exact hb
  refine ⟨-k, -e - b - singularChainPush 3 (line isLinePair_infinity) w, ?_⟩
  rw [map_sub, map_sub, map_neg, he, hb', singularChainBoundary_singularChainPush, hw, map_sub,
    map_zsmul]
  module

/-- An integral cocycle takes the value one on the line. -/
theorem exists_int_cocycle_line_eq_one {o : Manifold.Orientation (𝓡 2) S2}
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o μ) :
    ∃ A : singularCochain ProjectivePlane ℤ 2,
      singularCoboundary ℤ ProjectivePlane ℤ 2 A = 0 ∧
        Finsupp.linearCombination ℤ A (singularChainPush 2 (line isLinePair_infinity) μ) = 1 := by
  set g := singularChainPush 2 (line isLinePair_infinity) μ with hg_def
  have hgc : singularChainBoundary ProjectivePlane 2 g = 0 := by
    rw [hg_def, singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
  have h0 : ∀ {k : ℕ} (x : singularChain ProjectivePlane k),
      x ∈ singularChainsIn ProjectivePlane ∅ k → x = 0 := fun x hx =>
    eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set _))) hx hx
  have hcyc : ∀ c : relativeCycles ProjectivePlane (∅ : Set ProjectivePlane) 2, ∃ k : ℤ, ∃ w,
      singularChainBoundary ProjectivePlane 3 w = c.1 - k • g := fun c =>
    exists_boundary_eq_sub_zsmul_line hμ (h0 _ c.2)
  choose deg W hW using hcyc
  have huniq : ∀ (c : relativeCycles ProjectivePlane (∅ : Set ProjectivePlane) 2) (k : ℤ) w,
      singularChainBoundary ProjectivePlane 3 w = c.1 - k • g → deg c = k := fun c k w hw => by
    by_contra hne
    refine zsmul_line_ne_boundary hμ (sub_ne_zero.2 hne) (w - W c) ?_
    rw [map_sub, hw, hW c, ← hg_def, sub_smul]
    abel
  have hadd : ∀ c c', deg (c + c') = deg c + deg c' := fun c c' =>
    huniq _ _ (W c + W c') (by rw [map_add, hW, hW, Submodule.coe_add, add_smul]; abel)
  obtain ⟨A, hA, hev⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' deg hadd).toIntLinearMap
    (fun c hc => huniq c 0 0 (by rw [map_zero, h0 _ hc, zero_smul, sub_zero]))
    (fun w c hc => huniq c 0 w (by rw [hc, zero_smul, sub_zero]))
  refine ⟨A, mem_singularCocycles_iff.1 hA.2, ?_⟩
  have hg : g ∈ relativeCycles ProjectivePlane (∅ : Set ProjectivePlane) 2 := by
    rw [mem_relativeCycles, hgc]
    exact Submodule.zero_mem _
  exact (hev ⟨g, hg⟩).trans (huniq ⟨g, hg⟩ 1 0 (by rw [map_zero, one_smul, sub_self]))

end ProjectivePlane

end FurtherProofs.DInvariant.Kirby
