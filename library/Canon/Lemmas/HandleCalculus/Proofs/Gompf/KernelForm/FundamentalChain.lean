/-
Fundamental cycles of a closed four-manifold with coefficients in a ring.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Transfer

/-!
# Fundamental cycles with coefficients in a ring

A closed oriented four-manifold has a fundamental cycle with coefficients in every commutative ring.
It is a generator at every point, so capping with it is a duality on every open set.  If an open set
of a manifold is carried to another one by a positive open embedding, then near each compact part of
it the two fundamental cycles come from one chain of the open set.

## Main definitions

* `HandleCalculus.Gompf.fundamentalChain`: the fundamental cycle.

## Main results

* `HandleCalculus.Gompf.isAcyclicOn_capTheory_fundamentalChain`: capping with it is a duality.
* `HandleCalculus.Gompf.exists_isRelNull_fundamentalChain`: the cycles in a common open set.
-/

open AlgebraicTopology Canon Function Manifold Set
open HandleCalculus.Wall (ClosedFour exists_fundamentalCycle boundary_fundamentalCycle)
open scoped ContDiff

noncomputable section

namespace HandleCalculus.Gompf

section Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The image of a chain under a continuous map. -/
theorem mapChain_singularChainPush (f : C(X, Y)) (c : singularChain X n) :
    mapChain n (singularChainPush n f c) = pushTwisted ℤ f n (mapChain n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [singularChainPush_single, mapChain_single, pushTwisted_single]
    exact mapChain_single (f.comp σ) a

/-- Chains are homologous if their difference is so to zero. -/
theorem homologousRel_sub_iff {S : Set X} {c c' : singularChain X n} :
    HomologousRel S (c - c') 0 ↔ HomologousRel S c c' := by
  simp only [HomologousRel, zero_sub, neg_sub]

/-- Chains that are homologous off a set agree on it. -/
theorem isRelNull_of_homologousRel (R : Type) [CommRing R] {S : Set X} {c c' : singularChain X n}
    (h : HomologousRel Sᶜ c c') :
    IsRelNull ∅ S (mapCoeffs (Int.castRingHom R) n (mapChain n c') -
      mapCoeffs (Int.castRingHom R) n (mapChain n c)) := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨mapCoeffs (Int.castRingHom R) (n + 1) (mapChain (n + 1) w), ?_⟩
  rw [awayChains_empty_left, ← mapCoeffs_chainBoundary, chainBoundary, ← mapChain_boundary, hw,
    ← map_sub, ← map_sub, ← map_sub, ← map_sub, sub_sub_cancel]
  refine mapCoeffs_mem_within _ fun σ hσ => ?_
  have h := (mem_singularChainsIn_iff u).1 hu (SingularSimplex.ofMap σ)
    (Finsupp.mem_support_iff.2 (show mapChain n u σ ≠ 0 from Finsupp.mem_support_iff.1 hσ))
  rintro _ ⟨t, rfl⟩
  simpa using h t

end Chains

variable (M : ClosedFour) (R : Type) [CommRing R]

/-- A fundamental cycle of a closed oriented four-manifold, with coefficients in a ring. -/
def fundamentalChain : TwistedChains M.carrier R 4 :=
  mapCoeffs (Int.castRingHom R) 4 (mapChain 4 (exists_fundamentalCycle M.orientation).choose)

/-- The fundamental chain is a cycle. -/
theorem boundary_fundamentalChain :
    (EdgeTwist.trivial M.carrier R).boundary 3 (fundamentalChain M R) = 0 := by
  refine (mapCoeffs_chainBoundary _).symm.trans ?_
  rw [chainBoundary, ← mapChain_boundary,
    boundary_fundamentalCycle (exists_fundamentalCycle M.orientation).choose_spec, map_zero,
    map_zero]

variable {R} in
/-- A ring homomorphism carries the fundamental chains to each other. -/
theorem mapCoeffs_fundamentalChain {R' : Type} [CommRing R'] (ψ : R →+* R') :
    mapCoeffs ψ 4 (fundamentalChain M R) = fundamentalChain M R' :=
  Finsupp.ext fun _ => map_intCast ψ _

/-- A closed four-manifold has no boundary points. -/
theorem manifoldInterior_carrier : manifoldInterior 4 M.carrier = univ :=
  manifoldInterior_eq_univ_of_chartedSpace (n := 4) (M := OverEuclidean 4 M.carrier)

/-- A closed four-manifold is a topological manifold. -/
theorem isTopologicalManifoldWithBoundary_carrier :
    IsTopologicalManifoldWithBoundary 4 M.carrier :=
  have : SecondCountableTopology M.carrier :=
    Manifold.secondCountableTopology_of_halfSpace (M := M.carrier) 4
  isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (manifoldInterior_carrier M)

/-- The fundamental chain is a generator at every point. -/
theorem isLocalGenerator_fundamentalChain (x : M.carrier) :
    IsLocalGenerator ∅ x (fundamentalChain M R) := by
  have : T2Space (OverEuclidean 4 M.carrier) := inferInstanceAs (T2Space M.carrier)
  have : SecondCountableTopology (OverEuclidean 4 M.carrier) :=
    Manifold.secondCountableTopology_of_halfSpace (M := M.carrier) 4
  have h := (isTopologicalManifoldWithBoundary_carrier M).mapCoeffs_isLocalGenerator (R := R)
    ((IsFundamentalCycle.toOther ((OverEuclidean.isFundamentalCycle_iff (m := 4) _ _).2
      (exists_fundamentalCycle M.orientation).choose_spec)).isLocalGenerator_scalarChain
        (m := 2) ℤ x)
  rwa [manifoldBoundary_eq_empty_iff.2 (manifoldInterior_carrier M), ← mapChain_eq_scalarChain] at h

variable {R} in
/-- Capping with the fundamental chain is a duality on every open set. -/
theorem isAcyclicOn_capTheory_fundamentalChain {W : Set M.carrier} (hW : IsOpen W)
    (θ : EdgeTwist W R) (hμ : (EdgeTwist.trivial M.carrier R).boundary 3 (fundamentalChain M R) ∈
      twistedWithin R ∅ 3) : (θ.capTheory (fundamentalChain M R) hW hμ).IsAcyclicOn univ := by
  have key : ∀ {B : Set M.carrier} (_ : manifoldBoundary 4 M.carrier = B)
      (hμ : (EdgeTwist.trivial M.carrier R).boundary 3 (fundamentalChain M R) ∈ twistedWithin R B 3)
      (_ : ∀ x, IsLocalGenerator B x (fundamentalChain M R)),
      (θ.capTheory (fundamentalChain M R) hW hμ).IsAcyclicOn univ := by
    rintro _ rfl hμ h
    exact θ.capTheory_isAcyclicOn_univ_of_isLocalGenerator
      (isTopologicalManifoldWithBoundary_carrier M) hW hμ fun x _ => h x
  exact key (manifoldBoundary_eq_empty_iff.2 (manifoldInterior_carrier M)) hμ
    (isLocalGenerator_fundamentalChain M R)

variable {M} {M' : ClosedFour} {V : TopologicalSpace.Opens M.carrier} {f : C(V, M'.carrier)}

/-- **Fundamental chains in a common open set.**  Let an open set of a closed four-manifold be
carried by a positive open embedding into another one.  For a compact part of it, there is a chain
of the open set which agrees there with the fundamental chains of both manifolds. -/
theorem exists_isRelNull_fundamentalChain (hf : Topology.IsOpenEmbedding f)
    (hd : ∀ p, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f p)
    (ho : ∀ p, (M.orientation.restrictOpens V).PreservesAt M'.orientation f p) {K : Set V}
    (hK : IsCompact K) :
    ∃ ν : TwistedChains V R 4,
      IsRelNull ∅ ((Subtype.val : V → M.carrier) '' K)
        (pushTwisted R ⟨Subtype.val, continuous_subtype_val⟩ 4 ν - fundamentalChain M R) ∧
      IsRelNull ∅ (f '' K) (pushTwisted R f 4 ν - fundamentalChain M' R) := by
  let ι : C(V, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Topology.IsOpenEmbedding ι := V.2.isOpenEmbedding_subtypeVal
  have hμ := (exists_fundamentalCycle M.orientation).choose_spec
  have hμ' := (exists_fundamentalCycle M'.orientation).choose_spec
  obtain ⟨hn, -, hloc⟩ := isFundamentalCycle_iff.1 hμ
  obtain ⟨-, -, hloc'⟩ := isFundamentalCycle_iff.1 hμ'
  obtain ⟨ν, hν, h⟩ := exists_homologousRel_singularChainPush hι (hK.image ι.continuous).isClosed
    (exists_fundamentalCycle M.orientation).choose
    (by rw [boundary_fundamentalCycle hμ]; exact Submodule.zero_mem _)
  have h' : HomologousRel (f '' K)ᶜ (exists_fundamentalCycle M'.orientation).choose
      (singularChainPush (2 + 2) f ν) := by
    refine homologousRel_sub_iff.1 ((isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 4) hn
      (hK.image f.continuous) fun _ _ => BoundarylessManifold.isInteriorPoint).2 _ ?_ ?_)
    · rw [map_sub, boundary_fundamentalCycle hμ', zero_sub, singularChainBoundary_singularChainPush]
      refine Submodule.neg_mem _ (singularChainPush_mem_singularChainsIn _ f (S := Kᶜ) ?_ hν)
      rintro y hy ⟨y', hy', e⟩
      exact hy (hf.injective e ▸ hy')
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨N, hN, -, -, ⟨z, -, hz⟩, -⟩ := exists_nhds_isLocalCycleAt
      (M.orientation.restrictOpens V) hn (x := p) BoundarylessManifold.isInteriorPoint
      Filter.univ_mem
    have hzp := hz p (mem_of_mem_nhds hN)
    have h1 := IsLocalCycleAt.push hn ι BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (M.orientation.restrictOpens_preserves V p) (fun y hy => hι.injective hy) hzp
    have h2 := (h1.homologousRel hn BoundarylessManifold.isInteriorPoint
      (hloc _ BoundarylessManifold.isInteriorPoint)).trans
        (h.mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem _ hp))))
    rw [← homologousRel_sub_iff, ← map_sub, ← image_singleton] at h2
    have h3 := hzp.of_homologousRel (homologousRel_sub_iff.1
      (homologousRel_compl_of_singularChainPush hι (by simp) h2))
    exact homologousRel_sub_iff.2 ((hloc' _ BoundarylessManifold.isInteriorPoint).homologousRel hn
      BoundarylessManifold.isInteriorPoint (IsLocalCycleAt.push hn f
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (hd p) (ho p)
        (fun y hy => hf.injective hy) h3))
  have e : ∀ {Y : Type} [TopologicalSpace Y] (g : C(V, Y)),
      mapCoeffs (Int.castRingHom R) 4 (mapChain 4 (singularChainPush (2 + 2) g ν)) =
        pushTwisted R g 4 (mapCoeffs (Int.castRingHom R) 4 (mapChain 4 ν)) := fun g => by
    rw [mapChain_singularChainPush]
    exact (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm
  exact ⟨mapCoeffs (Int.castRingHom R) 4 (mapChain 4 ν), e ι ▸ isRelNull_of_homologousRel R h,
    e f ▸ isRelNull_of_homologousRel R h'⟩

end HandleCalculus.Gompf
