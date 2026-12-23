/-
The counted holomorphic disks of a diagram over a nice picture at the complex structure.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.CappedPolygons
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonCounts
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonDisc
import Canon.Lemmas.FloerTheory.SuturedTests.OuterMultiplicity
import Canon.Lemmas.Sutured.Orientations.JoiningPaths

/-!
# Disks over a nice picture

Let a balanced diagram lie over a nice picture.  At the complex structure every holomorphic disk of
a counted class between two generators over the outside of the region has a domain of index one over
the picture, and its points lie over the closed polygon or are common to the two generators.
Conversely every domain of index one has such a disk.

## Main results

* `FurtherNotions.InducedSystem.exists_hatClass_push`: the image of a counted disk in a capping.
* `FurtherNotions.InducedSystem.exists_mem_indexOneDomains_of_disc`: the domain of a counted disk.
* `FurtherNotions.InducedSystem.exists_disc_of_mem_indexOneDomains`: the disk of a domain.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Cells Sutured SymmetricProductSpace
open _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open FarFloer FarFloer.Sutured
open FarFloer.Based (AnalyticData Systems cappedDiagram IsHatClass)

noncomputable section

namespace FurtherNotions.InducedSystem

section Capping

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} [Nonempty E.Surface]

/-- The constant path at the complex structure is one of the paths of all data. -/
theorem complexStructurePath_mem_paths
    (T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)) :
    complexStructurePath (d := E.size) E.SymProduct ∈ T.paths := by
  obtain ⟨J, hJ, hi⟩ := T.exists_path_eq_I
  convert hJ
  funext s q
  exact ContinuousLinearMap.ext fun v => (hi s q v).symm

/-- A capping around a compact set that realises all domains, outside which tuples are near the
diagonal and regions are outer. -/
theorem exists_large_capping (T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)) :
    ∃ (K : Set E.Surface) (_ : E.Capping K), IsCompact K ∧
      (∀ z : E.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal) ∧
      (∀ p ∉ K, p ∉ Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper →
        p ∈ E.outerRegions) ∧ RealisesDomains E K := by
  obtain ⟨K₁, hK₁, hV, hout⟩ := E.exists_compact_inner T
  obtain ⟨K₂, hK₂, hreal⟩ := exists_compact_realisesDomains T
  obtain ⟨C⟩ := E.exists_capping (hK₁.union hK₂)
  exact ⟨_, C, hK₁.union hK₂, fun z ⟨a, ha, haK⟩ => hV z ⟨a, ha, fun h => haK (Or.inl h)⟩,
    fun p hp => hout p fun hm => hp (Or.inl hm), hreal.mono subset_union_right⟩

/-- A class of Maslov index one is counted. -/
theorem isCounted_of_hasClassMaslovIndex {x y : E.Generator}
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1}
    (hφ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) φ 1) :
    E.IsCounted x y φ :=
  (isCounted_iff φ).2 fun _ => ⟨fun hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex
    E.isCurveFamily_lower E.isCurveFamily_upper E.crosses φ).unique hμ hφ, fun h => h ▸ hφ⟩

/-- A class with the domain of a counted class between the same generators is counted. -/
theorem isCounted_of_isDomain (h : 0 < E.size) {x y : E.Generator}
    {φ ψ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1}
    {f : E.Surface → ℤ} (hφ : E.IsCounted x y φ)
    (hφf : IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f)
    (hψf : IsDomain (range ∘ E.lower) (range ∘ E.upper) ψ f) : E.IsCounted x y ψ := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses ψ
  suffices μ = 1 from isCounted_of_hasClassMaslovIndex (this ▸ hμ)
  obtain ⟨v, hv, rfl, hvμ⟩ := hμ
  obtain ⟨u, hu, rfl, huμ⟩ := (hφ.1 1).2 rfl
  obtain ⟨L, hL, hLv⟩ := E.exists_compact_points v
  obtain ⟨L', hL', hLu⟩ := E.exists_compact_points u
  obtain ⟨C⟩ := E.exists_capping (hL.union hL')
  obtain ⟨χ, g, hχ, hg, hgf⟩ := C.exists_class_image hv
    (fun z p hp => C.subset_source (Or.inl (hLv z p hp))) hvμ hψf
  obtain ⟨χ', g', hχ', hg', hgf'⟩ := C.exists_class_image hu
    (fun z p hp => C.subset_source (Or.inr (hLu z p hp))) huμ hφf
  exact Int.cast_injective (((cappedDiagram C h).maslovIndex_eq_measures _ _ hχ
    (hg.congr hgf)).trans ((cappedDiagram C h).maslovIndex_eq_measures _ _ hχ'
      (hg'.congr hgf')).symm)

variable {K : Set E.Surface} (C : E.Capping K)

/-- The constant path at the complex structure goes to that of the capping. -/
theorem pushPath_complexStructurePath :
    C.pushPath (complexStructurePath (d := E.size) E.SymProduct) =
      complexStructurePath (d := E.size) (SymmetricProductSpace C.Closed E.size) :=
  funext fun _ => funext fun _ => ContinuousLinearMap.ext fun v =>
    C.pushPath_eq_I (fun _ _ => rfl) v

variable {T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)}
  (hK : IsCompact K) (hV : ∀ z : E.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
  (hKout : ∀ p ∉ K, p ∉ Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper →
    p ∈ E.outerRegions) (h : 0 < E.size) {x y : E.Generator}

include hK hV hKout

/-- **The image of a counted disk** in a capping is a disk of a hat class, and its domain is the
extension of the domain. -/
theorem exists_hatClass_push
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1}
    (hφ : E.IsCounted x y φ) {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ) (complexStructurePath (d := E.size) _)
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ) :
    (∀ z, ∀ p ∈ points (u z), p ∈ C.map.source) ∧
    (∀ z, points (Stab.pushDisk C.map (C.generatorEquiv x).1 u z) = (points (u z)).map C.map) ∧
    ∃ ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (C.generatorEquiv x).1
        (C.generatorEquiv y).1,
      IsHatClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y) ψ ∧
      Stab.pushDisk C.map (C.generatorEquiv x).1 u ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ)
        (complexStructurePath (d := E.size) _) (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1 ψ ∧
      ∀ F G, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ F →
        IsDomain (range ∘ C.lower) (range ∘ C.upper) ψ G →
        EqOn G (C.extend F) (offCurves (range ∘ C.lower) (range ∘ C.upper)) := by
  set J₀ : T.Path := ⟨_, complexStructurePath_mem_paths T⟩
  obtain ⟨-, hW, rfl, hol⟩ := id hu
  have hus := C.forall_mem_source hV hKout J₀ hW hol hφ
  obtain ⟨ψ, hψ, hO⟩ := (C.bijOn_image_pushDisk hK hV hKout J₀ x y).mapsTo
    ⟨_, ⟨(hφ.1 1).2 rfl, hφ⟩, u, hu, rfl⟩
  change Stab.pushDisk C.map (C.generatorEquiv x).1 '' {v | IsTranslate u v} ∈ _ at hO
  rw [Stab.image_pushDisk_orbit hus, show C.pushPath J₀.1 = _ from
    pushPath_complexStructurePath C] at hO
  have hm := (GLUB.eq_setOf_isTranslate hO (IsTranslate.refl _)).2
  refine ⟨hus, fun z => ?_, ψ, ⟨fun μ => ⟨hψ.2.1 μ, fun hμ => hμ ▸ hψ.1⟩, hψ.2.2⟩, hm,
    fun F G hF hG q hq => ?_⟩
  · rw [Stab.pushDisk_apply hus]
    exact points_map _ _
  · obtain ⟨-, hW', rfl, -⟩ := hm
    exact C.domain_image_eq hW hus (fun z => Stab.pushDisk_apply hus z) hW' hF hG hq

/-- **A disk of a hat class** in a capping is the image of a counted disk. -/
theorem exists_counted_of_hatClass
    {ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (C.generatorEquiv x).1
        (C.generatorEquiv y).1}
    (hψ : IsHatClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y) ψ)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed E.size)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ) (complexStructurePath (d := E.size) _)
      (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (C.generatorEquiv x).1
      (C.generatorEquiv y).1 ψ) :
    ∃ (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1)
      (u : C(closedBall (0 : ℂ) 1, E.SymProduct)), E.IsCounted x y φ ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ) (complexStructurePath (d := E.size) _)
        (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ ∧
      Stab.pushDisk C.map (C.generatorEquiv x).1 u = v := by
  set J₀ : T.Path := ⟨_, complexStructurePath_mem_paths T⟩
  have hpath : C.pushPath J₀.1 = _ := pushPath_complexStructurePath C
  obtain ⟨O, ⟨φ, ⟨-, hφ⟩, hO⟩, hOv⟩ := (C.bijOn_image_pushDisk hK hV hKout J₀ x y).surjOn
    (a := {w | IsTranslate v w})
    ⟨ψ, ⟨(hψ.1 1).2 rfl, fun μ => (hψ.1 μ).1, hψ.2⟩, v, by rw [hpath]; exact hv, rfl⟩
  obtain ⟨u, hu, huv⟩ := (Set.ext_iff.1 hOv v).2 (IsTranslate.refl v)
  exact ⟨φ, u, hφ, (GLUB.eq_setOf_isTranslate hO hu).2, huv⟩

end Capping

section OverPicture

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C₀ : SurfaceCut D.Surface}
  {N : NicePicture D C₀} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {E : BalancedDiagram γ'}
  [Nonempty E.Surface] {L : N.LiftedPair E.Surface}
  {hd : E.size = D.size} (hl : ∀ k, range (E.lower k) = L.pair.circles false (Fin.cast hd k))
  (hu : ∀ k, range (E.upper k) = L.pair.circles true (Fin.cast hd k))
  {x y : E.Generator} {x₀ y₀ : SymmetricProductSpace E.Surface D.size}
  (hpx : points x₀ = points x.1) (hpy : points y₀ = points y.1)
  (hout : ∀ p, p ∈ points x₀ ∨ p ∈ points y₀ → L.proj p ∉ closure (N.inclusion '' C₀.region))
  (hedge : ∀ b, C₀.freeEdge b ⊆ frontier C₀.region)
  (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C₀.region,
    L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
  (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C₀.freeEdge b)
  (h : 0 < E.size)

include hl hu hpx hpy hout hedge hsep hfree h

/-- **The domain of a counted disk** has index one over the picture, and the points of the disk lie
over the closed polygon or are common to the generators. -/
theorem exists_mem_indexOneDomains_of_disc
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1}
    (hφ : E.IsCounted x y φ) {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hum : u ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ) (complexStructurePath (d := E.size) _)
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ) :
    ∃ f ∈ L.indexOneDomains x₀ y₀, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧
      ∀ z, ∀ p ∈ points (u z), p ∈ closure {q | q ∈ L.pair.off ∧ f q ≠ 0} ∨ p ∈ points x.1 := by
  obtain ⟨T⟩ := E.nonempty_surfaceFloerData
  obtain ⟨K, C, hK, hV, hKout, hreal⟩ := exists_large_capping T
  obtain ⟨A⟩ := Based.nonempty_analyticData (cappedDiagram C h)
  obtain ⟨hus, hpts, ψ, hψ, hv, hdom⟩ := exists_hatClass_push C hK hV hKout h hφ hum
  set v := Stab.pushDisk C.map (C.generatorEquiv x).1 u
  obtain ⟨G, ⟨-, -, hVA, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨F, hF, hpos⟩ := exists_nonneg_isDomain
    (fun i => ((cappedDiagram C h).isClosed_circles i).1)
    (fun i => ((cappedDiagram C h).isClosed_circles i).2) A.meetsEveryRegion hVA hBV
    A.isPath_complexStructurePath.2.1 hv
  obtain ⟨f, hf, hFf⟩ := exists_mem_indexOneDomains_of_isHatClass C hl hu hpx hpy hKout hK h hout
    hedge hsep hfree hψ hF hpos
  obtain ⟨g, hg⟩ := exists_isDomain φ
  obtain ⟨hlo, hup, hoff⟩ := union_eq_circleSet hl hu
  obtain ⟨hfK, -⟩ := exists_disc_of_isCountedDomain hl hu hpx hpy hreal hf.2
  refine ⟨f, hf, hg.congr fun q hq => ?_, fun z p hp => ?_⟩
  · by_cases hqs : q ∈ C.map.source
    · have hq' := (Sheet.mem_offCurves_iff C.carriesCurves hqs).1 hq
      have := (hdom g F hg hF hq').symm.trans (hFf _ hq')
      rwa [C.extend_map g hqs, C.extend_map f hqs] at this
    · obtain ⟨-, hW, rfl, -⟩ := id hum
      rw [hfK q (hoff ▸ hq) fun hqK => hqs (C.subset_source hqK)]
      exact ((hg q hq 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hW
        fun z hz => hqs (hus z q hz))).symm
  -- the disc of the polygon is a translate of the image
  have hpoly := isPolygonDomain_extend_of_mem C hl hu hpx hpy hK hreal hout hedge hsep hfree h hf
  obtain ⟨ψ₁, u₁, hψ₁, hu₁, hpts₁⟩ := exists_polygonDisc_points (P := cappedDiagram C h) hpoly
  obtain ⟨ψ₂, u₂, -, -, -, hsingle, hempty⟩ := exists_class_of_isPolygonDomain A hpoly
  have hone : ∀ {χ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1}
      {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed E.size)},
      IsDomain (range ∘ C.lower) (range ∘ C.upper) χ (C.extend f) →
      w ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ) (complexStructurePath (d := E.size) _)
        (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (C.generatorEquiv x).1
        (C.generatorEquiv y).1 χ → {v | IsTranslate w v} = {v | IsTranslate u₂ v} := by
    intro χ w hχ hw
    obtain rfl : χ = ψ₂ := by
      by_contra hne
      exact (hempty χ hχ hne).subset ⟨w, hw, rfl⟩
    exact hsingle.subset ⟨w, hw, rfl⟩
  have htr : IsTranslate u₁ v := by
    have := (hone hψ₁ hu₁).trans (hone (hF.congr hFf) hv).symm
    exact (Set.ext_iff.1 this v).2 (IsTranslate.refl v)
  have hmem := Stab.forall_mem_of_isTranslate
    (U := {p | p ∈ closure {q | q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) ∧
      C.extend f q ≠ 0} ∨ p ∈ points (C.generatorEquiv x).1}) hpts₁ htr z (C.map p)
    (hpts z ▸ Multiset.mem_map_of_mem _ hp)
  have hps := hus z p hp
  rcases hmem with hcl | hx
  · refine Or.inl ?_
    have := (C.map.preimage_closure {q | q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) ∧
      C.extend f q ≠ 0}).subset ⟨hps, hcl⟩
    rw [_root_.mem_closure_iff]
    intro W hW hpW
    obtain ⟨q, ⟨hqW, hqs⟩, hqo, hqf⟩ := _root_.mem_closure_iff.1 this.2 (W ∩ C.map.source)
      (hW.inter C.map.open_source) ⟨hpW, hps⟩
    rw [C.extend_map f hqs] at hqf
    exact ⟨q, hqW, hoff ▸ (Sheet.mem_offCurves_iff C.carriesCurves hqs).2 hqo, hqf⟩
  · rw [points_generatorEquiv C hpx, hpx] at hx
    obtain ⟨q, hq, hqp⟩ := Multiset.mem_map.1 hx
    exact Or.inr (C.map.injOn (C.torus_facts.1.2.2.1 x.2.1 q hq) hps hqp ▸ hq)

/-- **The disk of a domain** of index one over the picture. -/
theorem exists_disc_of_mem_indexOneDomains {f : E.Surface → ℤ} (hf : f ∈ L.indexOneDomains x₀ y₀) :
    ∃ (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1)
      (u : C(closedBall (0 : ℂ) 1, E.SymProduct)), E.IsCounted x y φ ∧
      IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ) (complexStructurePath (d := E.size) _)
        (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ := by
  obtain ⟨T⟩ := E.nonempty_surfaceFloerData
  obtain ⟨K, C, hK, hV, hKout, hreal⟩ := exists_large_capping T
  obtain ⟨A⟩ := Based.nonempty_analyticData (cappedDiagram C h)
  have hpoly := isPolygonDomain_extend_of_mem C hl hu hpx hpy hK hreal hout hedge hsep hfree h hf
  obtain ⟨ψ, v, hψ, hv, -⟩ := exists_class_of_isPolygonDomain A hpoly
  obtain ⟨χ, hχ, hχd⟩ := exists_isHatClass_extend C hl hu hpx hpy hK h hreal hout hf
  have hhat : IsHatClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y) ψ :=
    Based.isHatClass_of_isDomain hχd ((hχ.1 1).2 rfl)
      (fun _ => C.extend_of_notMem _ (by simpa using C.base_notMem)) hψ
  obtain ⟨φ, u, hφ, hum, rfl⟩ := exists_counted_of_hatClass C hK hV hKout h hhat hv
  obtain ⟨g, hg, hgd, -⟩ := exists_mem_indexOneDomains_of_disc hl hu hpx hpy hout hedge hsep hfree
    h hφ hum
  obtain ⟨-, -, ψ', -, hv', hdom⟩ := exists_hatClass_push C hK hV hKout h hφ hum
  obtain rfl : ψ' = ψ := by
    obtain ⟨-, hW, rfl, -⟩ := hv
    obtain ⟨-, hW', rfl, -⟩ := hv'
    rfl
  obtain rfl : g = f := eq_of_extend_eq C hl hu hpx hpy hreal hg hf fun q hq =>
    (hdom g (C.extend f) hgd hψ hq).symm
  exact ⟨φ, u, hφ, hgd, hum⟩

end OverPicture

end FurtherNotions.InducedSystem

end
