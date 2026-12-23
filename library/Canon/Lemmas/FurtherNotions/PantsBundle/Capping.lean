/-
Capping a surface with one boundary circle does not change the signature of mapping classes.
-/
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.Duality.DualityDirected
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.StableMappingClass.Gluing.Bicollar
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle
import Canon.Lemmas.Surface.CoreCocycleBasis
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Lemmas.Surface.MeyerFormSignature
import Canon.StableMappingClass.Stability

/-!
# Capping and the signature of mapping classes

Let the closed surface `S'` be obtained from a surface `S` by gluing a disc to its boundary
circle.  The inclusion is an isomorphism on first homology which keeps the intersection form, and
the mapping classes of `S` act on the homology of `S'` through it.  So Meyer's signature of two
mapping classes of `S` is that of their extensions by the identity.

## Main results

* `FurtherNotions.PantsBundle.exists_isSymplecticBasis_map`: the inclusion carries symplectic bases to
  symplectic bases.
* `FurtherNotions.PantsBundle.homologySignature_eq_of_isExtensionHom`: the signatures are equal.
-/

open AlgebraicTopology CategoryTheory Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

/-- A cocycle of positive degree is cohomologous to one that vanishes on a given contractible
subset. -/
theorem exists_relativeCocycle_of_contractibleSpace {X : Type} [TopologicalSpace X] (D : Set X)
    [ContractibleSpace D] {n : ℕ} (β : singularCocyclesB ℤ X ℤ (n + 1)) :
    ∃ β' ∈ relativeCocycles ℤ X ℤ D (n + 1), β.1 - β' ∈ singularCoboundariesB ℤ X ℤ (n + 1) := by
  set ι := (ContinuousMap.id X).restrict D
  have hD := subsingleton_singularCohomology_of_contractibleSpace ℤ D ℤ (Nat.succ_ne_zero n)
  have h0 : (Submodule.Quotient.mk (singularCocycleMap ℤ ℤ (n + 1) ι β) :
      singularCohomologyB ℤ D ℤ (n + 1)) = 0 := hD.elim _ _
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)
  have hext := singularCochainMap_singularCochainExtend (R := ℤ) (A := ℤ) n ι
    (restrict_id_injective D) ψ
  refine ⟨β.1 - singularCoboundary ℤ X ℤ n (singularCochainExtend ℤ ℤ n ι ψ),
    mem_relativeCocycles_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, singularCochainMap_singularCoboundary,
      hext, hψ]
    exact sub_self _
  · rw [map_sub, singularCoboundary_sq_apply, mem_singularCocycles_iff.1 β.2, sub_zero]
  · rw [sub_sub_cancel]
    exact mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩

section Gluing

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'}

omit [CompactSpace S] [T2Space S'] [CompactSpace S'] [ConnectedSpace S'] in
/-- The part of the closed surface outside the glued one is contractible. -/
theorem contractibleSpace_of_isGluingOn (h : StableMappingClass.IsGluingOn o o' e 0 1) :
    ContractibleSpace ↥(closure (range e)ᶜ) := by
  obtain ⟨κ⟩ := h.isOfType.nonempty_homeomorph_complexClosedBall
  have : ContractibleSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact κ.toHomotopyEquiv.contractibleSpace

/-- **A fundamental cycle of the closed surface.**  The image of a fundamental cycle of the glued
surface is completed by a chain of the disc to a fundamental cycle. -/
theorem exists_isFundamentalCycle_push_add
    (h : StableMappingClass.IsGluingOn o o' e 0 1) {ν : singularChain S (1 + 1)}
    (hν : Manifold.IsFundamentalCycle o ν) :
    ∃ d ∈ singularChainsIn S' (closure (range e)ᶜ) (1 + 1), Manifold.IsFundamentalCycle o'
      (singularChainPush (1 + 1) ⟨e, h.isClosedEmbedding.continuous⟩ ν + d) := by
  have := contractibleSpace_of_isGluingOn h
  have : Nonempty S := h.2.2.2.2.1.nonempty
  have hd := StableMappingClass.disjoint_range_boundary_of_boundaryless (I' := 𝓡 2) e
  have hrange := StableMappingClass.range_inter_closure_compl h.isClosedEmbedding h.contMDiff
    h.preserves hd
  set eC : C(S, S') := ⟨e, h.isClosedEmbedding.continuous⟩
  have hb : singularChainBoundary S' (1 + 1) (singularChainPush (1 + 1) eC ν) ∈
      singularChainsIn S' (closure (range e)ᶜ) 1 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _
      (fun x hx => (hrange.ge (mem_image_of_mem e hx)).2) hν.2.1
  obtain ⟨d, hd, hd'⟩ := exists_boundary_eq_of_contractibleSpace (k := 0) hb
    (singularChainBoundary_comp_apply 1 _)
  have hb0 : singularChainBoundary S' (1 + 1) (singularChainPush (1 + 1) eC ν + -d) = 0 := by
    rw [map_add, map_neg, hd', add_neg_cancel]
  obtain ⟨x, hx⟩ : ∃ x : S, (𝓡∂ 2).IsInteriorPoint x :=
    ((𝓡∂ 2).dense_interior (M := S)).nonempty
  have hex : e x ∉ closure (range e)ᶜ := fun hx' => by
    obtain ⟨y, hy, hyx⟩ := hrange.le ⟨mem_range_self x, hx'⟩
    obtain rfl := h.isClosedEmbedding.injective hyx
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx hy
  have hloc : Manifold.IsLocalCycleAt o' (singularChainPush (1 + 1) eC ν) (e x) :=
    Manifold.IsLocalCycleAt.push hν.1 eC hx BoundarylessManifold.isInteriorPoint
      (h.contMDiff.mdifferentiable (by simp) x) (h.preserves x)
      (fun y hy => h.isClosedEmbedding.injective hy) (hν.2.2 x hx)
  have hloc' : Manifold.IsLocalCycleAt o' (singularChainPush (1 + 1) eC ν + -d) (e x) :=
    hloc.of_homologousRel ⟨0, -d, Submodule.neg_mem _ (singularChainsIn_mono
      (fun y hy hyx => hex ((mem_singleton_iff.1 hyx : y = e x) ▸ hy)) _ hd), by
        rw [map_zero]; abel⟩
  refine ⟨-d, Submodule.neg_mem _ hd, finrank_euclideanSpace_fin, ?_, fun y _ => ?_⟩
  · rw [hb0]
    exact Submodule.zero_mem _
  · refine hloc'.of_isPreconnected finrank_euclideanSpace_fin isOpen_univ isPreconnected_univ
      (fun p _ => BoundarylessManifold.isInteriorPoint) ?_ (mem_univ _) (mem_univ y)
    rw [hb0]
    exact Submodule.zero_mem _

omit [T2Space S'] [CompactSpace S'] [ConnectedSpace S'] [IsManifold (𝓡 2) ∞ S'] in
/-- A cocycle of a manifold without boundary is a relative cocycle. -/
theorem mem_relativeCocycles_boundary {β : singularCochain S' ℤ 1}
    (hβ : β ∈ singularCocyclesB ℤ S' ℤ 1) : β ∈ relativeCocycles ℤ S' ℤ ((𝓡 2).boundary S') 1 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, hβ⟩
  have h := hσ (stdSimplex.vertex 0)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h.elim

omit [ConnectedSpace S'] in
/-- **Cap classes under the gluing of a disc.**  Every cocycle of the closed surface is cohomologous
to one whose cap class is the image of the cap class of its restriction to the glued surface. -/
theorem exists_isCapClass_map (h : StableMappingClass.IsGluingOn o o' e 0 1)
    {ν : singularChain S (1 + 1)} (hν : Manifold.IsFundamentalCycle o ν)
    {d : singularChain S' (1 + 1)} (hd : d ∈ singularChainsIn S' (closure (range e)ᶜ) (1 + 1))
    (β₀ : singularCocyclesB ℤ S' ℤ 1) :
    ∃ β : singularCocyclesB ℤ S' ℤ 1, β₀.1 - β.1 ∈ singularCoboundariesB ℤ S' ℤ 1 ∧
      singularCochainMap ℤ ℤ 1 ⟨e, h.isClosedEmbedding.continuous⟩ β.1 ∈
        relativeCocycles ℤ S ℤ ((𝓡∂ 2).boundary S) 1 ∧
      ∃ x, Manifold.IsHomologyIntersectionForm.IsCapClass ν
          (singularCochainMap ℤ ℤ 1 ⟨e, h.isClosedEmbedding.continuous⟩ β.1) x ∧
        Manifold.IsHomologyIntersectionForm.IsCapClass
          (singularChainPush (1 + 1) ⟨e, h.isClosedEmbedding.continuous⟩ ν + d) β.1
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom ⟨e, h.isClosedEmbedding.continuous⟩)).hom x) := by
  have := contractibleSpace_of_isGluingOn h
  set eC : C(S, S') := ⟨e, h.isClosedEmbedding.continuous⟩
  obtain ⟨β, hβ, hββ⟩ := exists_relativeCocycle_of_contractibleSpace (closure (range e)ᶜ) (n := 0) β₀
  have hα : singularCochainMap ℤ ℤ 1 eC β ∈ relativeCocycles ℤ S ℤ ((𝓡∂ 2).boundary S) 1 := by
    have hrange := StableMappingClass.range_inter_closure_compl h.isClosedEmbedding h.contMDiff
      h.preserves (StableMappingClass.disjoint_range_boundary_of_boundaryless (I' := 𝓡 2) e)
    exact (relativeCocycleMap ℤ ℤ 1 eC
      (fun x hx => (hrange.ge (mem_image_of_mem e hx)).2) ⟨β, hβ⟩).2
  obtain ⟨x, hx⟩ := Manifold.IsHomologyIntersectionForm.exists_isCapClass hα hν.2.1
  refine ⟨⟨β, hβ.2⟩, hββ, hα, x, hx, ?_⟩
  obtain ⟨c, hc, hc'⟩ := hx.map eC
  exact ⟨c, hc, fun φ => by
    rw [hc', map_add, linearCombination_eq_zero_of_mem_relativeCochains
      (cochainCup_mem_relativeCochains_right (LinearMap.mul ℤ ℤ) 1 φ hβ.1) hd, add_zero]⟩

/-- **Dual classes under the gluing of a disc.**  Every class of the closed surface is the image of
a class of the glued one with the same intersection numbers. -/
theorem exists_map_eq_of_isGluingOn (h : StableMappingClass.IsGluingOn o o' e 0 1)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    {Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S'))}
    (hQ' : Manifold.IsHomologyIntersectionForm o' (k := 1) Q') (y) :
    ∃ x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨e, h.isClosedEmbedding.continuous⟩)).hom x = y ∧
      ∀ z, Q x z = Q' y ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨e, h.isClosedEmbedding.continuous⟩)).hom z) := by
  set eC : C(S, S') := ⟨e, h.isClosedEmbedding.continuous⟩
  obtain ⟨⟨ν, hν, hcap⟩, hval⟩ := hQ
  obtain ⟨⟨μ₀, hμ₀, hcap'⟩, hval'⟩ := hQ'
  obtain ⟨d, hd, hμ⟩ := exists_isFundamentalCycle_push_add h hν
  set μ := singularChainPush (1 + 1) eC ν + d
  obtain ⟨v, hv⟩ := hμ.exists_boundary_eq_sub hμ₀
  have hcapμ : ∀ u, ∃ β : relativeCocycles ℤ S' ℤ ((𝓡 2).boundary S') 1,
      Manifold.IsHomologyIntersectionForm.IsCapClass μ β.1 u := fun u => by
    obtain ⟨β, hβ⟩ := hcap' u
    exact ⟨β, hβ.of_sub_sub_mem β.2 hμ₀.2.1 hμ.2.1 (Submodule.zero_mem _) (by rw [hv, sub_zero])⟩
  obtain ⟨β₀, hβ₀⟩ := hcapμ y
  obtain ⟨β, hββ, hα, x, hx, hβx⟩ := exists_isCapClass_map h hν hd ⟨β₀.1, β₀.2.2⟩
  obtain rfl : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom eC)).hom x = y := by
    rw [hβx.eq_cycleClass, hβ₀.eq_cycleClass]
    exact (cycleClass_capChain_eq (mem_singularCocycles_iff.1 β₀.2.2)
      (mem_singularCocycles_iff.1 β.2) hββ hμ.boundary_eq_zero hμ.boundary_eq_zero
      ⟨0, by rw [map_zero, sub_self]⟩).symm
  refine ⟨x, rfl, fun z => ?_⟩
  obtain ⟨γ, hγ⟩ := hcap z
  obtain ⟨δ, hδ⟩ := hcapμ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom eC)).hom z)
  rw [hval ν ⟨_, hα⟩ γ x z hν hx hγ, hval' μ ⟨β, mem_relativeCocycles_boundary β.2⟩ δ _ _ hμ hβx hδ,
    hγ.eq_singularCocycleEval ⟨_, hα.2⟩, hδ.eq_singularCocycleEval β]
  refine Eq.trans ?_ (singularCohomologyB.kronecker_map ℤ eC (Submodule.Quotient.mk β) z)
  rw [singularCohomologyB.map_mk]
  rfl

variable {g : ℕ}
  {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {b' : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S'))}

/-- **Gluing a disc carries symplectic bases to symplectic bases** if the inclusion is an isomorphism
on first homology. -/
theorem isSymplecticBasis_map_of_bijective (h : StableMappingClass.IsGluingOn o o' e 0 1)
    (hb : Surface.IsSymplecticBasis o b)
    (hP : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨e, h.isClosedEmbedding.continuous⟩)).hom) :
    Surface.IsSymplecticBasis o' (b.map (LinearEquiv.ofBijective _ hP)) := by
  obtain ⟨Q, hQ, hv⟩ := hb
  have hnd : Q.Nondegenerate := Q.nondegenerate_of_det_ne_zero b (by
    rw [show LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ from Matrix.ext fun i j => by
      rw [LinearMap.BilinForm.toMatrix_apply, hv, Matrix.neg_apply], Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Matrix.isUnit_det_J _ _).ne_zero)
  -- every class of the closed surface is a cap class
  obtain ⟨Q', hQ'⟩ : ∃ Q', Manifold.IsHomologyIntersectionForm o' (k := 1) Q' := by
    obtain ⟨⟨ν, hν, hcap⟩, hval⟩ := hQ
    obtain ⟨d, hd, hμ⟩ := exists_isFundamentalCycle_push_add h hν
    refine (Manifold.existsUnique_isHomologyIntersectionForm (fun μ μ' hμ hμ' => ?_) hμ
      fun y => ?_).exists
    · obtain ⟨w, hw⟩ := hμ'.exists_boundary_eq_sub hμ
      exact ⟨0, zero_mem _, w, by rw [hw, sub_zero]⟩
    obtain ⟨x, rfl⟩ := hP.2 y
    obtain ⟨β₀, hβ₀⟩ := exists_singularCocycleEval_eq
      (Q x ∘ₗ (LinearEquiv.ofBijective _ hP).symm.toLinearMap)
    obtain ⟨β, hβ, hα, x', hx', hβx⟩ := exists_isCapClass_map h hν hd β₀
    obtain rfl : x' = x := by
      refine sub_eq_zero.1 (hnd.1 _ fun z => ?_)
      obtain ⟨γ, hγ⟩ := hcap z
      have h1 := singularCohomologyB.kronecker_map ℤ ⟨e, h.isClosedEmbedding.continuous⟩
        (Submodule.Quotient.mk β) z
      rw [singularCohomologyB.map_mk, ← show Submodule.Quotient.mk β₀ = Submodule.Quotient.mk β from
        (Submodule.Quotient.eq _).2 hβ] at h1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hval ν ⟨_, hα⟩ γ x' z hν hx' hγ,
        hγ.eq_singularCocycleEval ⟨_, hα.2⟩]
      exact h1.trans ((LinearMap.congr_fun hβ₀ _).trans
        (congrArg (Q x) ((LinearEquiv.ofBijective _ hP).symm_apply_apply z)))
    exact ⟨⟨β.1, mem_relativeCocycles_boundary β.2⟩, hβx⟩
  refine ⟨Q', hQ', fun i j => ?_⟩
  obtain ⟨x, hx, hz⟩ := exists_map_eq_of_isGluingOn h hQ hQ'
    (LinearEquiv.ofBijective _ hP (b i))
  obtain rfl : x = b i := hP.1 hx
  exact (hz (b j)).symm.trans (hv i j)

/-- **Gluing a disc carries symplectic bases to symplectic bases.**  The inclusion is an isomorphism
on first homology, and the images of a symplectic basis form one. -/
theorem exists_isSymplecticBasis_map (h : StableMappingClass.IsGluingOn o o' e 0 1)
    (hb : Surface.IsSymplecticBasis o b) (hb' : Surface.IsSymplecticBasis o' b') :
    ∃ T : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) ≃ₗ[ℤ]
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S')),
      Surface.IsSymplecticBasis o' (b.map T) ∧
        ∀ x, T x = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom ⟨e, h.isClosedEmbedding.continuous⟩)).hom x := by
  obtain ⟨Q, hQ, -⟩ := id hb
  obtain ⟨Q', hQ', -⟩ := hb'
  set P := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom ⟨e, h.isClosedEmbedding.continuous⟩)).hom
  have hsurj : Function.Surjective P := fun y =>
    (exists_map_eq_of_isGluingOn h hQ hQ' y).imp fun _ hx => hx.1
  have hinj : Function.Injective P := by
    have := Module.Finite.of_basis b
    refine Function.Injective.of_comp (f := b'.equiv b (Equiv.refl _))
      (OrzechProperty.injective_of_surjective_endomorphism
        ((b'.equiv b (Equiv.refl _)).toLinearMap ∘ₗ P)
          ((b'.equiv b (Equiv.refl _)).surjective.comp hsurj))
  exact ⟨_, isSymplecticBasis_map_of_bijective h hb ⟨hinj, hsurj⟩, fun x => rfl⟩

omit [T2Space S'] [CompactSpace S'] [ConnectedSpace S'] [CompactSpace S] in
/-- **Mapping classes act compatibly with the inclusion**: the extension by the identity acts on the
image of a class as the mapping class does on the class. -/
theorem homologyAction_map {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hcap : StableMappingClass.IsExtensionHom o o' e cap) (φ : Surface.Mod o (∅ : Set S)) (x) :
    Surface.HomeoMod.homologyAction o' (Surface.Mod.toHomeoMod o' ∅ (cap φ))
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨e, hcap.1.continuous⟩)).hom x) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨e, hcap.1.continuous⟩)).hom
          (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) x) := by
  obtain ⟨f, f', rfl, hf', -, hc, -⟩ := (hcap.2.2.2 φ (cap φ)).1 rfl
  rw [← hf']
  have hsq : TopCat.ofHom ⟨e, hcap.1.continuous⟩ ≫ TopCat.ofHom ((f' : S' ≃ₜ S') : C(S', S')) =
      TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)) ≫ TopCat.ofHom ⟨e, hcap.1.continuous⟩ :=
    TopCat.hom_ext (ContinuousMap.ext hc)
  have h := congrArg ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map hsq
  rw [Functor.map_comp, Functor.map_comp] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- **Capping does not change the signature of two mapping classes.** -/
theorem homologySignature_eq_of_isExtensionHom (h : StableMappingClass.IsGluingOn o o' e 0 1)
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hcap : StableMappingClass.IsExtensionHom o o' e cap) (hb : Surface.IsSymplecticBasis o b)
    (hb' : Surface.IsSymplecticBasis o' b') (φ ψ : Surface.Mod o (∅ : Set S)) :
    Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) =
      Surface.HomeoMod.homologySignature o' b'
        (Surface.Mod.toHomeoMod o' ∅ (cap φ), Surface.Mod.toHomeoMod o' ∅ (cap ψ)) := by
  obtain ⟨T, hc, hT⟩ := exists_isSymplecticBasis_map h hb hb'
  have key : ∀ φ, Surface.realHomologyMatrix o' (b.map T) (Surface.Mod.toHomeoMod o' ∅ (cap φ)) =
      Surface.realHomologyMatrix o b (Surface.Mod.toHomeoMod o ∅ φ) := fun φ => by
    refine Units.ext (congrArg (fun M : Matrix _ _ ℤ => M.map (Int.cast : ℤ → ℝ)) ?_)
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply, hT,
      homologyAction_map hcap, ← hT, Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  rw [Surface.homologySignature_eq_of_isSymplecticBasis hb' hc,
    Surface.meyerSignature_eq_meyerFormSig fun φ =>
      Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb φ,
    Surface.meyerSignature_eq_meyerFormSig fun φ =>
      Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hc φ, key, key]

end Gluing

end FurtherNotions.PantsBundle
