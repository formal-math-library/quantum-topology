/-
The hat classes of a capping of a domain over a nice picture with non-negative domains.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.Complexes
import Canon.Lemmas.FloerApplications.Based.CLS.DiagramPeriodic
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.NICE.CellsIndex
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerApplications.Sutured.RealisedDomains
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.CappedPolygon

/-!
# The hat classes on a capping of a domain over a nice picture

Let the diagram lie over a nice picture and let a compact set carry the inner regions and realise
all domains.  On a capping of it a non-negative domain of a hat class between ends over the outside
of the region vanishes off the image of the set, so it is the extension of a function on the
diagram, whose sum over the fibres has index one in the picture; thus it is the extension of a
domain of index one over the picture.  Conversely each of these extends to the domain of a hat
class, which is an empty bigon or square.  There is no flat domain at all: the Euler
measures are those of the fine pair, which are not negative, and the capped diagram is
admissible.

## Main results

* `FarFloer.Sutured.exists_mem_indexOneDomains_of_isHatClass`: the non-negative domains of hat
  classes come from the domains of index one.
* `FarFloer.Sutured.exists_isHatClass_extend`: each of these comes from a hat class.
* `FarFloer.Sutured.isPolygonDomain_extend_of_mem`, `FarFloer.Sutured.hasNoFlatDomainsBelow_cappedDiagram`:
  it is an empty bigon or square, and there are no flat domains.
* `FarFloer.Sutured.eq_of_extend_eq`: the extensions of different domains differ off the circles.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open _root_.Sutured _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open FarFloer.Based (cappedDiagram IsHatClass)
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C₀ : SurfaceCut D.Surface}
  {N : NicePicture D C₀} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {E : BalancedDiagram γ'}
  [Nonempty E.Surface] {L : N.LiftedPair E.Surface} {K : Set E.Surface} (C : E.Capping K)
  {hd : E.size = D.size} (hl : ∀ k, range (E.lower k) = L.pair.circles false (Fin.cast hd k))
  (hu : ∀ k, range (E.upper k) = L.pair.circles true (Fin.cast hd k))

include hl hu in
omit [Nonempty E.Surface] in
/-- The circles of the pair are those of the diagram. -/
theorem union_eq_circleSet :
    L.pair.union false = Manifold3.circleSet E.lower ∧
      L.pair.union true = Manifold3.circleSet E.upper ∧
      offCurves (range ∘ E.lower) (range ∘ E.upper) = L.pair.off := by
  have key : ∀ {c : Bool} {a : Fin E.size → Circle → E.Surface},
      (∀ k, range (a k) = L.pair.circles c (Fin.cast hd k)) →
        L.pair.union c = Manifold3.circleSet a := fun {c a} ha =>
    ((finCongr hd).surjective.iUnion_comp (L.pair.circles c)).symm.trans
      (iUnion_congr fun k => (ha k).symm)
  refine ⟨key hl, key hu, ?_⟩
  rw [offCurves, show curveUnion (range ∘ E.lower) = L.pair.union false from (key hl).symm,
    show curveUnion (range ∘ E.upper) = L.pair.union true from (key hu).symm]
  rfl

include hl hu in
omit [Nonempty E.Surface] in
/-- The images of the circles as a pair, numbered as those of the capping. -/
theorem exists_cappedPair_cast : ∃ Q : CurvePair C.Closed D.size,
    (∀ c i t, Q.curve c i t = C.map (L.pair.curve c i t)) ∧
    (∀ k, (range ∘ C.lower) k = Q.circles false (Fin.cast hd k)) ∧
    (∀ k, (range ∘ C.upper) k = Q.circles true (Fin.cast hd k)) ∧
    offCurves (range ∘ C.lower) (range ∘ C.upper) = Q.off := by
  obtain ⟨hlo, hup, -⟩ := union_eq_circleSet hl hu
  obtain ⟨Q, κ, hκ, -, -⟩ := exists_cappedPair C hlo hup
  have hQ : ∀ c i t, Q.curve c i t = C.map (L.pair.curve c i t) := fun c i t => (hκ c i t).1
  have hcirc : ∀ c i, Q.circles c i = C.map '' L.pair.circles c i := fun c i => by
    show range (Q.curve c i) = _
    rw [funext (hQ c i)]
    exact range_comp C.map _
  refine ⟨Q, hQ, fun k => ?_, fun k => ?_, ?_⟩
  · rw [hcirc, (C.range_lower_upper k).1, Function.comp_apply, hl]
  · rw [hcirc, (C.range_lower_upper k).2, Function.comp_apply, hu]
  · obtain ⟨-, hcl, hcu⟩ := curveUnion_lower_eq C hlo hup hQ
    rw [offCurves, hcl, hcu]
    rfl

variable {x y : E.Generator} {x₀ y₀ : SymmetricProductSpace E.Surface D.size}
  (hpx : SymmetricProductSpace.points x₀ = SymmetricProductSpace.points x.1)
  (hpy : SymmetricProductSpace.points y₀ = SymmetricProductSpace.points y.1)

include hl hu hpx in
omit [Nonempty E.Surface] in
/-- The tuple lies on both tori of the pair. -/
theorem mem_tori_of_points_eq :
    x₀ ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true) :=
  ((exists_class_cast (a' := range ∘ E.lower) (b' := range ∘ E.upper) hd hl hu hpx hpx).1).2 x.2

include hpx in
omit [Nonempty E.Surface] in
/-- The generator of the capping has the images of the points. -/
theorem points_generatorEquiv :
    SymmetricProductSpace.points (C.generatorEquiv x).1 =
      (SymmetricProductSpace.points x₀).map C.map := by
  rw [hpx]
  exact SymmetricProductSpace.points_map _ _

variable (hKout : ∀ p ∉ K, p ∉ Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper →
  p ∈ E.outerRegions)

include hl hu hKout in
omit [Nonempty E.Surface] in
/-- **A function on the capping read on the diagram.**  A function constant on the regions that is
zero at the basepoint is the extension of one that is constant on the regions, vanishes over the
marked points and off the compact set. -/
theorem exists_section {F : C.Closed → ℤ}
    (hF : ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper),
      ∀ r ∈ connectedComponentIn (offCurves (range ∘ C.lower) (range ∘ C.upper)) q, F r = F q)
    (h0 : F C.base = 0) :
    ∃ f : E.Surface → ℤ, f = L.pair.off.indicator f ∧ L.pair.IsRegionConstant f ∧
      (∀ z ∈ L.pair.off, z ∈ C.map.source →
        C.map z ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) ∧ f z = F (C.map z)) ∧
      (∀ z ∈ L.pair.off, z ∉ C.map.source → f z = 0) ∧
      (∀ z, L.proj z ∈ N.marked → f z = 0) ∧ (∀ z ∈ L.pair.off, z ∉ K → f z = 0) ∧
      ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), C.extend f q = F q := by
  classical
  have : T2Space E.Surface := E.t2Space_surface
  obtain ⟨hlo, hup, -⟩ := union_eq_circleSet hl hu
  obtain ⟨Q, hQ, -, -, hoffQ⟩ := exists_cappedPair_cast C hl hu
  obtain ⟨hunion, -, -⟩ := curveUnion_lower_eq C hlo hup hQ
  rw [hoffQ] at hF ⊢
  set T := L.pair.union false ∪ L.pair.union true with hT
  have hoffT : L.pair.off = Tᶜ := rfl
  have hTs : T ⊆ C.map.source := by
    rw [hT, hlo, hup]
    exact union_subset (iUnion_subset C.lower_mem_source) (iUnion_subset C.upper_mem_source)
  have hTc : IsCompact T := by
    rw [hT, hlo, hup]
    exact (E.isCompact_iUnion_range E.isCurveFamily_lower).union
      (E.isCompact_iUnion_range E.isCurveFamily_upper)
  have hQT : Q.off = (C.map '' T)ᶜ := by
    rw [hT, image_union, ← hunion, ← hunion]; rfl
  have hmap : ∀ z ∈ L.pair.off, z ∈ C.map.source → C.map z ∈ Q.off := fun z hz hzs => by
    rw [hQT]
    rintro ⟨p, hp, he⟩
    exact (show z ∈ Tᶜ from hz) (C.map.injOn (hTs hp) hzs he ▸ hp)
  have hbase : ∀ q ∉ C.map.target, q ∈ Q.off := fun q hq => by
    rw [hQT]
    rintro ⟨p, hp, rfl⟩
    exact hq (C.map.map_source (hTs hp))
  -- a point whose region leaves the domain has value zero
  have hzero : ∀ z ∈ C.map.source, z ∈ L.pair.off → ¬ L.pair.regionOf z ⊆ C.map.source →
      F (C.map z) = 0 := fun z hzs hz hsub => by
    have hmem := C.isCapOff.subset_connectedComponentIn hTc hTs hzs (show z ∈ Tᶜ from hz) hsub C.base_notMem
    rw [← hQT] at hmem
    rw [← h0]
    exact (hF _ (hmap z hz hzs) _ hmem).symm
  set f := L.pair.off.indicator (C.map.source.indicator (F ∘ C.map)) with hf
  have hfv : ∀ z ∈ L.pair.off, z ∈ C.map.source → f z = F (C.map z) := fun z hz hzs => by
    rw [hf, indicator_of_mem hz, indicator_of_mem hzs]; rfl
  have hfn : ∀ z ∈ L.pair.off, z ∉ C.map.source → f z = 0 := fun z hz hzs => by
    rw [hf, indicator_of_mem hz, indicator_of_notMem hzs]
  have hleave : ∀ z ∈ L.pair.off, ¬ L.pair.regionOf z ⊆ C.map.source → f z = 0 := fun z hz hsub => by
    by_cases hzs : z ∈ C.map.source
    · rw [hfv z hz hzs, hzero z hzs hz hsub]
    · exact hfn z hz hzs
  have hrc : L.pair.IsRegionConstant f := fun z hz w hw => by
    have hwo := connectedComponentIn_subset _ _ hw
    by_cases hsub : L.pair.regionOf z ⊆ C.map.source
    · have hzs := hsub (mem_connectedComponentIn hz)
      rw [hfv z hz hzs, hfv w hwo (hsub hw)]
      exact hF _ (hmap z hz hzs) _ ((isPreconnected_connectedComponentIn.image _
        (C.map.continuousOn.mono hsub)).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hz))
          (by rintro _ ⟨v, hv, rfl⟩; exact hmap v (connectedComponentIn_subset _ _ hv) (hsub hv))
          (mem_image_of_mem _ hw))
    · rw [hleave z hz hsub, hleave w hwo]
      rwa [show L.pair.regionOf w = L.pair.regionOf z from (connectedComponentIn_eq hw).symm]
  refine ⟨f, by rw [hf]; funext z; by_cases hz : z ∈ L.pair.off <;> simp [hz], hrc,
    fun z hz hzs => ⟨hmap z hz hzs, hfv z hz hzs⟩, hfn, fun z hz => ?_, fun z hz hzK => ?_,
    fun q hq => ?_⟩
  · have hzo := Sheet.mem_off_of_mem_off L.curve_eq (N.marked_subset_coarse_off hz)
    exact hleave z hzo fun hsub => L.not_isCompact_regionOf hz
      (C.isCapOff.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hsub))
  · refine hleave z hz fun hsub => ?_
    obtain ⟨q, hq, hzq⟩ := C.exists_notMem_source_of_mem_outerRegions
      (hKout z hzK (by rw [← hlo, ← hup]; exact hz))
    rw [← BalancedDiagram.circleSet_union_eq (D := E), ← hlo, ← hup] at hzq
    exact hq (hsub (show q ∈ connectedComponentIn Tᶜ z from connectedComponentIn_eq hzq ▸
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hzq⟩)))
  · by_cases hqt : q ∈ C.map.target
    · have hzs := C.map.map_target hqt
      have hzo : C.map.symm q ∈ L.pair.off := by
        rw [hoffT]
        intro hm
        rw [hQT] at hq
        exact hq ⟨_, hm, C.map.right_inv hqt⟩
      rw [← C.map.right_inv hqt, C.extend_map f hzs, hfv _ hzo hzs]
    · rw [C.extend_of_notMem f hqt, ← h0]
      refine (hF C.base (hbase _ C.base_notMem) q ?_).symm
      exact C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn C.base_notMem
        hbase hqt

variable (hK : IsCompact K) (h : 0 < E.size)

include hl hu hpx hpy hKout hK in
/-- **The non-negative domains of hat classes come from the picture.** -/
theorem exists_mem_indexOneDomains_of_isHatClass
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x₀ ∨ p ∈ SymmetricProductSpace.points y₀ →
      L.proj p ∉ closure (N.inclusion '' C₀.region))
    (hedge : ∀ b, C₀.freeEdge b ⊆ frontier C₀.region)
    (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C₀.region,
      L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
    (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C₀.freeEdge b)
    {φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (C.generatorEquiv x).1
      (C.generatorEquiv y).1}
    (hhat : IsHatClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y) φ)
    {F : C.Closed → ℤ} (hdom : IsDomain (range ∘ C.lower) (range ∘ C.upper) φ F)
    (hpos : ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), 0 ≤ F q) :
    ∃ f ∈ L.indexOneDomains x₀ y₀,
      ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), F q = C.extend f q := by
  classical
  obtain ⟨hlo, hup, -⟩ := union_eq_circleSet hl hu
  obtain ⟨Q, hQ, hQl, hQu, hoffQ⟩ := exists_cappedPair_cast C hl hu
  have hx := mem_tori_of_points_eq hl hu hpx
  have hy := mem_tori_of_points_eq hl hu hpy
  have hX := points_generatorEquiv C hpx
  have hY := points_generatorEquiv C hpy
  set P := cappedDiagram C h
  have hbase : C.base ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) := by
    simpa [offCurves, curveUnion, Capping.lower, Capping.upper] using C.base_notMem_circles
  have h0 : F C.base = 0 :=
    (hhat.2 0 (F C.base)).1 (by
      have := (hdom _ hbase (F C.base)).2 rfl
      simpa using this)
  obtain ⟨f, hind, hrc, hin, hnot, hW, hsupp, hext⟩ := exists_section C hl hu hKout
    (fun q hq r hr => (Based.Cells.cellPair P).isRegionConstant_of_isDomain hdom q hq r hr) h0
  have hdom' : IsDomain (range ∘ C.lower) (range ∘ C.upper) φ (C.extend f) := fun q hq n => by
    rw [hext q hq]; exact hdom q hq n
  have hposf : ∀ z ∈ L.pair.off, 0 ≤ f z := fun z hz => by
    by_cases hzs : z ∈ C.map.source
    · exact (hin z hz hzs).2 ▸ hpos _ (hin z hz hzs).1
    · exact (hnot z hz hzs).ge
  -- the corners
  have hpts : ∀ {w : SymmetricProductSpace E.Surface D.size},
      SymmetricProductSpace.points (SymmetricProductSpace.map C.map w) =
        (SymmetricProductSpace.points w).map C.map := SymmetricProductSpace.points_map _ _
  obtain ⟨-, hcast, -⟩ := exists_class_cast hd hQl hQu (x := SymmetricProductSpace.map C.map x₀)
    (y := SymmetricProductSpace.map C.map y₀) (x' := (C.generatorEquiv x).1)
    (y' := (C.generatorEquiv y).1) (hpts.trans hX.symm) (hpts.trans hY.symm)
  obtain ⟨ψ, hψ⟩ := hcast φ
  have hdef := hasDefect_of_hasDefect_extend C hlo hup hQ hrc hK C.subset_source hsupp hx hy hpts
    hpts (Q.hasDefect_of_isDomain (hψ _ hdom'))
  have hpic := L.isPictureDomain_fibreSum hx hy hrc hK hsupp hW hposf hdef
  -- the index
  have hind' : N.HasPictureIndex (SymmetricProductSpace.map L.proj x₀)
      (SymmetricProductSpace.map L.proj y₀) (Sheet.fibreSum L.proj f) 1 := by
    intro _ x' y' hx' hy' hqx hqy
    have h4 := measures_extend_eq C hlo hup hQ hrc hK C.subset_source hsupp hW hx hy hout hX hY
      hx' hy' hqx hqy
    rw [← P.maslovIndex_eq_measures (C.generatorEquiv x) (C.generatorEquiv y) ((hhat.1 1).2 rfl)
      hdom'] at h4
    exact_mod_cast h4.symm
  -- the lift
  obtain ⟨f₁, hf₁, heq₁⟩ := (L.bijOn_indexOneDomains hx hy hout hedge hsep hfree).surjOn
    (a := N.coarse.off.indicator (Sheet.fibreSum L.proj f))
    ⟨by simp only [indicator_indicator, inter_self],
      hpic.congr fun q hq => indicator_of_mem hq _, hind'.congr fun q hq => indicator_of_mem hq _⟩
  have hg : ∀ q ∈ N.coarse.off, Sheet.fibreSum L.proj f₁ q = Sheet.fibreSum L.proj f q :=
    fun q hq => by simpa [indicator_of_mem hq] using congrFun heq₁ q
  obtain ⟨⟨φ₁, hφ₁, -⟩, hpos₁, ⟨K₁, hK₁, hsupp₁⟩, hW₁⟩ := hf₁.2
  have hfeq : ∀ z ∈ L.pair.off, f₁ z = f z := by
    rcases hsep with hsep | hinj
    · exact L.eq_of_fibreSum_eq hedge hrc hK hsupp hW hposf hsep
        (L.pair.isRegionConstant_of_isDomain hφ₁) hK₁ hsupp₁ hW₁ hpos₁
        ⟨L.map_mem_torus hx.1, L.map_mem_torus hx.2⟩ ⟨L.map_mem_torus hy.1, L.map_mem_torus hy.2⟩
        hpic hg
    intro z hz
    have hq : L.proj z ∈ N.coarse.off := N.coarse.mem_off_iff.2 fun c hc => by
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
      rw [← L.curve_eq] at ht
      exact L.pair.mem_off_iff.1 hz c (mem_iUnion.2 ⟨i, t, hinj ht⟩)
    have hfib : L.proj ⁻¹' {L.proj z} = {z} :=
      Set.ext fun v => ⟨fun h => hinj h, fun h => h ▸ rfl⟩
    have := hg _ hq
    rwa [Sheet.fibreSum_of_unique hfib, Sheet.fibreSum_of_unique hfib] at this
  refine ⟨f, ?_, fun q hq => (hext q hq).symm⟩
  rwa [show f = f₁ by
    rw [hind, hf₁.1]
    funext z
    by_cases hz : z ∈ L.pair.off
    · simp only [indicator_of_mem hz, hfeq z hz]
    · simp only [indicator_of_notMem hz]]

variable (hreal : RealisesDomains E K)

include hl hu hpx hpy hreal in
/-- A domain over the picture is that of a class with a disc in the set, so it vanishes off the
set. -/
theorem exists_disc_of_isCountedDomain {μ : ℤ} {f : E.Surface → ℤ}
    (hf : L.IsCountedDomain x₀ y₀ μ f) :
    (∀ z ∈ L.pair.off, z ∉ K → f z = 0) ∧
    ∃ (u : C(closedBall (0 : ℂ) 1, E.SymProduct))
      (hu' : IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 u),
      (∀ z, ∀ p ∈ SymmetricProductSpace.points (u z), p ∈ K) ∧
      IsDomain (range ∘ E.lower) (range ∘ E.upper)
        (Quot.mk _ ⟨u, hu'⟩ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
          x.1 y.1) f := by
  obtain ⟨-, -, hoff⟩ := union_eq_circleSet hl hu
  obtain ⟨φ₀, hφ₀, -⟩ := hf.exists_class
  obtain ⟨φ, hφ⟩ := (exists_class_cast (a' := range ∘ E.lower) (b' := range ∘ E.upper) hd hl hu
    hpx hpy).2.2 φ₀
  have hdom := hφ f hφ₀
  obtain ⟨u, hu', f', hpts, h1, h2⟩ := hreal x y φ
  have heq : ∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), f' p = f p := fun p hp =>
    (hdom p hp (f' p)).1 ((h1 p hp (f' p)).2 rfl)
  have hdu : IsDomain (range ∘ E.lower) (range ∘ E.upper)
      (Quot.mk _ ⟨u, hu'⟩ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
        x.1 y.1) f := fun p hp n => by rw [← heq p hp]; exact h2 p hp n
  refine ⟨fun z hz hzK => ?_, u, hu', hpts, hdu⟩
  exact ((hdu z (hoff ▸ hz) 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hu'
    fun w hw => hzK (hpts w z hw))).symm

include hl hu hpx hpy hreal hK in
/-- **Each domain of index one is that of a hat class on the capping.** -/
theorem exists_isHatClass_extend
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x₀ ∨ p ∈ SymmetricProductSpace.points y₀ →
      L.proj p ∉ closure (N.inclusion '' C₀.region))
    {f : E.Surface → ℤ} (hf : f ∈ L.indexOneDomains x₀ y₀) :
    ∃ φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (C.generatorEquiv x).1
        (C.generatorEquiv y).1,
      IsHatClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y) φ ∧
        IsDomain (range ∘ C.lower) (range ∘ C.upper) φ (C.extend f) := by
  classical
  obtain ⟨hlo, hup, hoff⟩ := union_eq_circleSet hl hu
  obtain ⟨Q, hQ, -, -, hoffQ⟩ := exists_cappedPair_cast C hl hu
  obtain ⟨hunion, -, -⟩ := curveUnion_lower_eq C hlo hup hQ
  obtain ⟨hsupp, u, hu', hpts, hdu⟩ :=
    exists_disc_of_isCountedDomain hl hu hpx hpy hreal hf.2
  have : IsManifold 𝓘(ℂ, Fin E.size → ℂ) 1 (SymmetricProductSpace E.Surface E.size) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨μ, hμ, -⟩ := ClassMaslov.exists_maslovIndex_family
    SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) E.isCurveFamily_lower
    E.isCurveFamily_upper (ContinuousMap.HomotopicWith.refl u hu')
  obtain ⟨φ, g, hμφ, hg, hge⟩ := C.exists_class_image hu'
    (fun z p hp => C.subset_source (hpts z p hp)) hμ hdu
  set P := cappedDiagram C h
  have hdom : IsDomain (range ∘ C.lower) (range ∘ C.upper) φ (C.extend f) := fun q hq n => by
    rw [← hge q hq]; exact hg q hq n
  have hW := hf.2.marked
  have hrc : L.pair.IsRegionConstant f := by
    obtain ⟨φ₀, hφ₀, -⟩ := hf.2.exists_class
    exact L.pair.isRegionConstant_of_isDomain hφ₀
  have hx := mem_tori_of_points_eq hl hu hpx
  have hy := mem_tori_of_points_eq hl hu hpy
  have : Fintype N.fine.Dart := Fintype.ofFinite _
  have hx₀ := And.intro (L.map_mem_torus hx.1) (L.map_mem_torus hx.2)
  have hy₀ := And.intro (L.map_mem_torus hy.1) (L.map_mem_torus hy.2)
  obtain ⟨x', hx', hqx⟩ := N.refinement.exists_extension _ hx₀
  obtain ⟨y', hy', hqy⟩ := N.refinement.exists_extension _ hy₀
  have h4 := measures_extend_eq C hlo hup hQ hrc hK C.subset_source hsupp hW hx hy hout
    (points_generatorEquiv C hpx) (points_generatorEquiv C hpy) hx' hy' hqx hqy
  rw [← P.maslovIndex_eq_measures (C.generatorEquiv x) (C.generatorEquiv y) hμφ hdom,
    (hf.2.fibreSum hx hy hout).2 x' y' hx' hy' hqx hqy] at h4
  obtain rfl : μ = 1 := by
    have h5 : (4 : ℤ) * μ = 4 * 1 := by exact_mod_cast h4
    omega
  refine ⟨φ, ⟨fun ν => ⟨fun hν => ?_, fun hν => hν ▸ hμφ⟩, fun i n => ?_⟩, hdom⟩
  · exact (Based.TR.existsUnique_isMaslovIndex (D := P) φ).unique hν hμφ
  · have hbase : C.base ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) := by
      simpa [offCurves, curveUnion, Capping.lower, Capping.upper] using C.base_notMem_circles
    have := hdom _ hbase n
    rw [C.extend_of_notMem f C.base_notMem] at this
    simpa using this

include hl hu hpx hpy hreal hK in
/-- **Each domain of index one is an empty bigon or square on the capping.** -/
theorem isPolygonDomain_extend_of_mem
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x₀ ∨ p ∈ SymmetricProductSpace.points y₀ →
      L.proj p ∉ closure (N.inclusion '' C₀.region))
    (hedge : ∀ b, C₀.freeEdge b ⊆ frontier C₀.region)
    (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C₀.region,
      L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
    (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C₀.freeEdge b)
    (h : 0 < E.size) {f : E.Surface → ℤ} (hf : f ∈ L.indexOneDomains x₀ y₀) :
    IsPolygonDomain (range ∘ C.lower) (range ∘ C.upper) 1 (C.generatorEquiv x).1
        (C.generatorEquiv y).1 (C.extend f) ∨
      IsPolygonDomain (range ∘ C.lower) (range ∘ C.upper) 2 (C.generatorEquiv x).1
        (C.generatorEquiv y).1 (C.extend f) := by
  have : T2Space E.Surface := E.t2Space_surface
  obtain ⟨hlo, hup, -⟩ := union_eq_circleSet hl hu
  obtain ⟨Q, hQ, -, -, -⟩ := exists_cappedPair_cast C hl hu
  have hx := mem_tori_of_points_eq hl hu hpx
  have hy := mem_tori_of_points_eq hl hu hpy
  obtain ⟨φ, -, hdom⟩ := exists_isHatClass_extend C hl hu hpx hpy hK h hreal hout hf
  obtain ⟨hsupp, -⟩ := exists_disc_of_isCountedDomain hl hu hpx hpy hreal hf.2
  obtain ⟨r, hr, e, he, hn, hne⟩ :=
    exists_polygonDisc_lifted hx hy hout hedge hsep hfree hf.2
  have hpoly := isPolygonDomain_extend C hlo hup hQ
    (hK.union L.pair.finite_crossings_set.isCompact)
    (union_subset C.subset_source fun p hp => (map_mem_crossings C hlo hup hQ hp).1)
    (fun z hz hzn => hsupp z hz fun hzK => hzn (Or.inl hzK)) (x₀ := x₀) (y₀ := y₀)
    (fun p hp => Or.inr (hp.elim (CurvePair.mem_crossings_of_mem_points hx)
      (CurvePair.mem_crossings_of_mem_points hy)))
    he hn hne (points_generatorEquiv C hpx) (points_generatorEquiv C hpy) ⟨φ, hdom⟩
  rcases hr with rfl | rfl
  exacts [Or.inl hpoly, Or.inr hpoly]

include hl hu hKout hK in
/-- **No flat domains.**  On the capping a non-negative domain of index at most zero that is zero
at the basepoint vanishes and joins a generator to itself. -/
theorem hasNoFlatDomainsBelow_cappedDiagram (hE : E.IsAdmissible) (F : C.Closed → ℤ) :
    Based.Cells.HasNoFlatDomainsBelow (cappedDiagram C h) F := by
  classical
  set P := cappedDiagram C h
  intro a b φ g μ hg hw hpos _ hμ hμ0
  set Q := Based.Cells.cellPair P
  have : Fintype N.fine.Dart := Fintype.ofFinite _
  obtain ⟨hlo, hup, -⟩ := union_eq_circleSet hl hu
  have hrcg : Q.IsRegionConstant g := Q.isRegionConstant_of_isDomain hg
  obtain ⟨g', -, hrc, hin, hnot, hW, hsupp, hext⟩ := exists_section C hl hu hKout
    (fun q hq r hr => hrcg q hq r hr) (by simpa using hw 0)
  have hposg : ∀ z ∈ L.pair.off, 0 ≤ g' z := fun z hz => by
    by_cases hzs : z ∈ C.map.source
    · exact (hin z hz hzs).2 ▸ hpos _ (hin z hz hzs).1
    · exact (hnot z hz hzs).ge
  have he : 0 ≤ eulerMeasure (range ∘ C.lower) (range ∘ C.upper) g := by
    rw [← eulerMeasure_congr (fun q hq => hext q hq),
      eulerMeasure_extend_eq C hlo hup hrc hK C.subset_source hsupp]
    have hfg := Sheet.isRegionConstant_fibreSum L.curve_eq L.isLocalDiffeomorph L.finite_fibre
      hrc hK hsupp
    have h4 := N.fine.eulerMeasure_eq N.isNice (N.refinement.isRegionConstant hfg)
      fun q hq => Sheet.fibreSum_eq_zero fun z hz => hW z (hz.symm ▸ hq)
    have hnn : (0 : ℤ) ≤ ∑ d with N.fine.dartMap.next (N.fine.dartMap.next d) = d,
        N.fine.dartValue (Sheet.fibreSum L.proj g') d :=
      Finset.sum_nonneg fun d _ => Sheet.fibreSum_nonneg fun z hz =>
        hposg z (Sheet.mem_off_of_mem_off L.curve_eq
          (hz.symm ▸ N.off_subset (N.fine.cornerPoint_mem_off d)))
    have : (0 : ℚ) ≤ 4 * eulerMeasure (N.fine.circles false) (N.fine.circles true)
        (Sheet.fibreSum L.proj g') := by
      refine le_of_le_of_eq (Int.cast_nonneg hnn) ?_
      convert h4.symm
    linarith
  have hd : ∀ d, 0 ≤ Q.dartValue g d := fun d => hpos _ (Q.cornerPoint_mem_off d)
  have hsum : ∀ p : Q.Crossing, pointMeasureAt (range ∘ P.lower) (range ∘ P.upper) g p =
      ((∑ j, Q.dartValue g (p, j) : ℤ) : ℚ) / 4 := fun p =>
    CurvePair.pointMeasureAt_eq (P := Q) hrcg p
  have hat : ∀ (z : P.Generator), ∀ p ∈ SymmetricProductSpace.points z.1,
      ∃ hp : p ∈ Q.crossings, 0 ≤ pointMeasureAt (range ∘ P.lower) (range ∘ P.upper) g p ∧
        (pointMeasureAt (range ∘ P.lower) (range ∘ P.upper) g p = 0 →
          ∀ j, Q.dartValue g (⟨p, hp⟩, j) = 0) := fun z p hp => by
    have hp' := CurvePair.mem_crossings_of_mem_points (P := Q) z.2 hp
    have hs : 0 ≤ ∑ j, Q.dartValue g (⟨p, hp'⟩, j) := Finset.sum_nonneg fun j _ => hd _
    refine ⟨hp', ?_, fun h0 j => ?_⟩
    · rw [hsum ⟨p, hp'⟩]
      exact div_nonneg (Int.cast_nonneg hs) (by norm_num)
    · rw [hsum ⟨p, hp'⟩, div_eq_zero_iff, or_iff_left (by norm_num), Int.cast_eq_zero] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hd _).1 h0 j (Finset.mem_univ j)
  have hnn : ∀ z : P.Generator, 0 ≤ pointMeasure (range ∘ P.lower) (range ∘ P.upper) g z.1 :=
    fun z => Multiset.sum_nonneg fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      obtain ⟨-, h0, -⟩ := hat z q hq
      exact h0
  have hμ' : (μ : ℚ) ≤ 0 := by exact_mod_cast hμ0
  have hdarts : ∀ z : P.Generator, (z = a ∨ z = b) → ∀ p : Q.Crossing,
      (p : P.Surface) ∈ SymmetricProductSpace.points z.1 → ∀ j, Q.dartValue g (p, j) = 0 := by
    intro z hz p hp
    obtain ⟨hp', h0, hall⟩ := hat z p hp
    refine hall (le_antisymm ?_ h0)
    have hle : pointMeasureAt (range ∘ P.lower) (range ∘ P.upper) g p ≤
        pointMeasure (range ∘ P.lower) (range ∘ P.upper) g z.1 :=
      Multiset.single_le_sum (fun r hr => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
        obtain ⟨-, h0, -⟩ := hat z q hq
        exact h0) _ (Multiset.mem_map_of_mem _ hp)
    have ha := hnn a
    have hb := hnn b
    rcases hz with rfl | rfl <;> linarith
  obtain rfl : a = b := Subtype.ext (SymmetricProductSpace.ext (Multiset.ext' fun p => by
    by_cases hp : p ∈ Q.crossings
    · have hdef := CurvePair.hasDefect_of_isDomain Q hg ⟨p, hp⟩
      by_cases hm : p ∈ SymmetricProductSpace.points a.1 ∨ p ∈ SymmetricProductSpace.points b.1
      · obtain ⟨z, hz, hpz⟩ : ∃ z : P.Generator, (z = a ∨ z = b) ∧
            p ∈ SymmetricProductSpace.points z.1 :=
          hm.elim (fun h => ⟨a, Or.inl rfl, h⟩) fun h => ⟨b, Or.inr rfl, h⟩
        simp only [hdarts z hz ⟨p, hp⟩ hpz] at hdef
        omega
      · push Not at hm
        rw [Multiset.count_eq_zero_of_notMem hm.1, Multiset.count_eq_zero_of_notMem hm.2]
    · rw [Multiset.count_eq_zero_of_notMem fun h => hp
          (CurvePair.mem_crossings_of_mem_points (P := Q) a.2 h),
        Multiset.count_eq_zero_of_notMem fun h => hp
          (CurvePair.mem_crossings_of_mem_points (P := Q) b.2 h)]))
  refine ⟨fun q hq => ?_, rfl⟩
  have hset : univ \ (Manifold3.circleSet P.lower ∪ Manifold3.circleSet P.upper) =
      offCurves (range ∘ P.lower) (range ∘ P.upper) := by
    rw [← compl_eq_univ_sdiff]; rfl
  have hper := Based.isAdmissible_cappedDiagram C h hE _
    (P.isPeriodicDomain_sub_const hg (c := 0) hw) fun q hq => by
      simpa using hpos q (hset ▸ hq)
  simpa using hper q (hset.symm ▸ hq)

include hl hu hpx hpy hreal in
/-- **Different domains of index one have different extensions off the circles.** -/
theorem eq_of_extend_eq {f f' : E.Surface → ℤ} (hf : f ∈ L.indexOneDomains x₀ y₀)
    (hf' : f' ∈ L.indexOneDomains x₀ y₀)
    (heq : ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), C.extend f q = C.extend f' q) :
    f = f' := by
  obtain ⟨hlo, hup, -⟩ := union_eq_circleSet hl hu
  obtain ⟨Q, hQ, -, -, hoffQ⟩ := exists_cappedPair_cast C hl hu
  obtain ⟨hs, -⟩ := exists_disc_of_isCountedDomain hl hu hpx hpy hreal hf.2
  obtain ⟨hs', -⟩ := exists_disc_of_isCountedDomain hl hu hpx hpy hreal hf'.2
  rw [hf.1, hf'.1]
  funext z
  by_cases hz : z ∈ L.pair.off
  swap
  · simp only [indicator_of_notMem hz]
  simp only [indicator_of_mem hz]
  by_cases hzK : z ∈ K
  · have hzs := C.subset_source hzK
    have hmem : C.map z ∈ Q.off := Q.mem_off_iff.2 fun c hc => by
      rw [(curveUnion_lower_eq C hlo hup hQ).1] at hc
      obtain ⟨p, hp, he⟩ := hc
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact L.pair.mem_off_iff.1 hz c
        (C.map.injOn (curve_mem_source C hlo hup c i t) hzs he ▸ hp)
    have := heq _ (hoffQ.symm ▸ hmem)
    rwa [C.extend_map f hzs, C.extend_map f' hzs] at this
  · rw [hs z hz hzK, hs' z hz hzK]

end FarFloer.Sutured
