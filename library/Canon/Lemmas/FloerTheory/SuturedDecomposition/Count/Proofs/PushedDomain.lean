/-
Functions of a decomposed capped surface pushed to the capped surface.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.CappedPolygons
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.DecomposedCappings

/-!
# Domains pushed to the capped surface of the diagram

A function on the closed surface of a capping of the decomposed diagram, less its value at the
basepoint, is summed over the fibres of the projection and extended by zero to the closed surface
of a capping of the diagram.  The sum is additive, only sees values off the circles and forgets
constants, and it sends the domain of a class to a function constant on the regions with the
corners of the images of the ends, which need no class of their own.

## Main definitions

* `FarFloer.Sutured.pushedDomain`: the sum.

## Main results

* `FarFloer.Sutured.pushedDomain_add`, `FarFloer.Sutured.pushedDomain_congr`: additive, up to
  constants.
* `FarFloer.Sutured.pushedDomain_extend`: on extensions it is the extension of the sum.
* `FarFloer.Sutured.hasDefect_pushedDomain`: the corners of the images.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Cells Sutured SymmetricProductSpace
open _root_.Sutured.BalancedDiagram
open FarFloer.Based (cappedDiagram)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {D' : BalancedDiagram γ'}
  (e : D'.Surface ≃ₜ C.Decomposed)
  {K : Set D.Surface} (Cap : D.Capping K) {K' : Set D'.Surface} (Cap' : D'.Capping K')

/-- The function less its value at the basepoint, summed over the fibres and extended by zero. -/
def pushedDomain (F : Cap'.Closed → ℤ) : Cap.Closed → ℤ :=
  Cap.extend (FloerAnalysis.Sheet.fibreSum (fun p => C.proj (e p))
    (Cap'.map.source.indicator fun p => F (Cap'.map p) - F Cap'.base))

/-- The fibres of the projection are finite. -/
theorem finite_fibre_proj (q : D.Surface) : ((fun p => C.proj (e p)) ⁻¹' {q}).Finite := by
  refine Set.Finite.subset (((show (Subtype.val ⁻¹' {q} : Set C.pieceA).Subsingleton from
    fun a ha b hb => Subtype.ext ((ha : a.1 = q).trans (hb : b.1 = q).symm)).finite.image
      fun x => e.symm (C.liftA x)).union
    ((show (Subtype.val ⁻¹' {q} : Set C.pieceB).Subsingleton from
    fun a ha b hb => Subtype.ext ((ha : a.1 = q).trans (hb : b.1 = q).symm)).finite.image
      fun x => e.symm (C.liftB x))) fun p hp => ?_
  rcases C.exists_lift (e p) with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact Or.inl ⟨x, by simpa [← hx] using hp, by simp [hx]⟩
  · exact Or.inr ⟨x, by simpa [← hx] using hp, by simp [hx]⟩

/-- The sum is additive. -/
theorem pushedDomain_add (F G : Cap'.Closed → ℤ) :
    pushedDomain e Cap Cap' (F + G) = pushedDomain e Cap Cap' F + pushedDomain e Cap Cap' G := by
  classical
  funext q
  simp only [pushedDomain, BalancedDiagram.Capping.extend, Pi.add_apply, indicator_apply,
    Function.comp_apply]
  split_ifs with hq
  · simp only [FloerAnalysis.Sheet.fibreSum_eq_sum (finite_fibre_proj e _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ Cap'.map.source
    · simp only [indicator_of_mem hp]
      ring
    · simp [indicator_of_notMem hp]
  · simp

variable {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
  (ha : D.IsAdaptedTo C S)
include hel heu ha

/-- A point over a point off the circles lies off the circles. -/
theorem map_mem_offCurves_of_proj {q : Cap.Closed}
    (hq : q ∈ offCurves (range ∘ Cap.lower) (range ∘ Cap.upper)) {p : D'.Surface}
    (hp : p ∈ Cap'.map.source) (hpq : Cap.map (C.proj (e p)) = q) :
    Cap'.map p ∈ offCurves (range ∘ Cap'.lower) (range ∘ Cap'.upper) := by
  rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h <;> refine hq ?_
  · exact Or.inl (mem_iUnion.2 ⟨Fin.cast hd k, (pieceMap_lower e Cap Cap' hel ha k).2.subset
      ⟨_, hk, (pieceMap_map e Cap Cap' hp).trans hpq⟩⟩)
  · exact Or.inr (mem_iUnion.2 ⟨Fin.cast hd k, (pieceMap_upper e Cap Cap' heu ha k).2.subset
      ⟨_, hk, (pieceMap_map e Cap Cap' hp).trans hpq⟩⟩)

/-- The sum only sees the values off the circles, up to a constant. -/
theorem pushedDomain_congr {F G : Cap'.Closed → ℤ} (c : ℤ)
    (h : ∀ q ∈ offCurves (range ∘ Cap'.lower) (range ∘ Cap'.upper), F q = G q + c) :
    EqOn (pushedDomain e Cap Cap' F) (pushedDomain e Cap Cap' G)
      (offCurves (range ∘ Cap.lower) (range ∘ Cap.upper)) := by
  intro q hq
  simp only [pushedDomain, BalancedDiagram.Capping.extend]
  by_cases hqt : q ∈ Cap.map.target
  swap
  · rw [indicator_of_notMem hqt, indicator_of_notMem hqt]
  rw [indicator_of_mem hqt, indicator_of_mem hqt]
  refine FloerAnalysis.Sheet.fibreSum_congr fun p hp => ?_
  by_cases hps : p ∈ Cap'.map.source
  · have hb : Cap'.base ∈ offCurves (range ∘ Cap'.lower) (range ∘ Cap'.upper) := by
      simpa [offCurves, curveUnion, Capping.lower, Capping.upper] using Cap'.base_notMem_circles
    rw [indicator_of_mem hps, indicator_of_mem hps, h _ hb, h _
      (map_mem_offCurves_of_proj e Cap Cap' hel heu ha hq hps (hp ▸ Cap.map.right_inv hqt))]
    ring
  · rw [indicator_of_notMem hps, indicator_of_notMem hps]

omit hel heu ha in
/-- **On extensions** it is the extension of the sum. -/
theorem pushedDomain_extend {f : D'.Surface → ℤ} (hf : ∀ p ∉ Cap'.map.source, f p = 0) :
    pushedDomain e Cap Cap' (Cap'.extend f) =
      Cap.extend (FloerAnalysis.Sheet.fibreSum (fun p => C.proj (e p)) f) := by
  unfold pushedDomain
  congr 2
  funext p
  by_cases hp : p ∈ Cap'.map.source
  · rw [indicator_of_mem hp, Cap'.extend_map f hp, Cap'.extend_of_notMem f Cap'.base_notMem,
      sub_zero]
  · rw [indicator_of_notMem hp, hf p hp]

variable [Nonempty D.Surface] [Nonempty D'.Surface]
  (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e)) (N : D.NicePicture C)
  (hK : IsCompact K)
  (hKout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
    p ∈ D.outerRegions)
  (hK' : IsCompact K')
  (hKout' : ∀ p ∉ K', p ∉ Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper →
    p ∈ D'.outerRegions)
include he N hK hKout hK' hKout'

/-- **The corners of the images.**  The sum of the domain of a class is constant on the regions
and has the corners of the images of the ends. -/
theorem hasDefect_pushedDomain {h : 0 < D.size} {a b : D'.Generator} {α β : D.Generator}
    (hα : points α.1 = (points a.1).map fun p => C.proj (e p))
    (hβ : points β.1 = (points b.1).map fun p => C.proj (e p))
    {φ : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper))
      (Cap'.generatorEquiv a).1 (Cap'.generatorEquiv b).1}
    {F : Cap'.Closed → ℤ} (hF : IsDomain (range ∘ Cap'.lower) (range ∘ Cap'.upper) φ F) :
    (Based.Cells.cellPair (cappedDiagram Cap h)).IsRegionConstant (pushedDomain e Cap Cap' F) ∧
      (Based.Cells.cellPair (cappedDiagram Cap h)).HasDefect (Cap.generatorEquiv α).1
        (Cap.generatorEquiv β).1 (pushedDomain e Cap Cap' F) := by
  classical
  have : T2Space D'.Surface := D'.t2Space_surface
  have : T2Space D.Surface := D.t2Space_surface
  have hε := isLocalDiffeomorph_proj_comp e he
  set L' := N.decomposedPair e hε ha.disjoint_lower ha.disjoint_upper
  set P := N.surfacePair.pair
  have hl' : ∀ k, range (D'.lower k) = L'.pair.circles false (Fin.cast hd k) := fun k =>
    e.injective.image_injective ((hel k).trans
      (N.circles_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper _).1.symm)
  have hu' : ∀ k, range (D'.upper k) = L'.pair.circles true (Fin.cast hd k) := fun k =>
    e.injective.image_injective ((heu k).trans
      (N.circles_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper _).2.symm)
  obtain ⟨Q', hQ', hQl', hQu', hoff'⟩ := exists_cappedPair_cast Cap' hl' hu'
  obtain ⟨hlo', hup', hoffL'⟩ := union_eq_circleSet hl' hu'
  -- the function on the decomposed surface
  obtain ⟨x₀, hpx⟩ : ∃ x₀ : SymmetricProductSpace D'.Surface D.size, points x₀ = points a.1 := by
    obtain ⟨Ψ, hΨ, -⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd hl' hu'
    exact ⟨(Ψ a).1, hΨ a⟩
  obtain ⟨y₀, hpy⟩ : ∃ y₀ : SymmetricProductSpace D'.Surface D.size, points y₀ = points b.1 := by
    obtain ⟨Ψ, hΨ, -⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd hl' hu'
    exact ⟨(Ψ b).1, hΨ b⟩
  have hx := mem_tori_of_points_eq hl' hu' hpx
  have hy := mem_tori_of_points_eq hl' hu' hpy
  have hpts : ∀ {w : SymmetricProductSpace D'.Surface D.size},
      points (SymmetricProductSpace.map Cap'.map w) = (points w).map Cap'.map := points_map _ _
  obtain ⟨-, hcast, -⟩ := exists_class_cast hd hQl' hQu'
    (x := SymmetricProductSpace.map Cap'.map x₀) (y := SymmetricProductSpace.map Cap'.map y₀)
    (x' := (Cap'.generatorEquiv a).1) (y' := (Cap'.generatorEquiv b).1)
    (hpts.trans (points_generatorEquiv Cap' hpx).symm)
    (hpts.trans (points_generatorEquiv Cap' hpy).symm)
  obtain ⟨ψ, hψ⟩ := hcast φ
  have hrcF := Q'.isRegionConstant_of_isDomain (hψ F hF)
  have hdefF := Q'.hasDefect_of_isDomain (hψ F hF)
  obtain ⟨f, -, hrc, hin, hnot, -, hsupp, hext⟩ := exists_section Cap' hl' hu' hKout'
    (F := fun q => F q - F Cap'.base)
    (fun q hq r hr => by
      rw [hoff'] at hq hr
      simp only [hrcF q hq r hr]) (sub_self _)
  have hdef : L'.pair.HasDefect x₀ y₀ f := by
    refine hasDefect_of_hasDefect_extend Cap' hlo' hup' hQ' hrc hK' Cap'.subset_source hsupp hx hy
      hpts hpts fun p => ?_
    have := hdefF p
    simp only [CurvePair.dartValue, hext _ (hoff'.symm ▸ Q'.cornerPoint_mem_off (p, _))] at this ⊢
    linarith
  -- the function on the surface
  set π₀ : D'.Surface → D.Surface := fun p => C.proj (e p)
  have hcurve : ∀ c i, π₀ ∘ L'.pair.curve c i = P.curve c i := fun c i => funext fun t =>
    N.injective
      ((congrFun (L'.curve_eq c i) t).trans (congrFun (N.surfacePair.curve_eq c i) t).symm)
  set g := FloerAnalysis.Sheet.fibreSum π₀ f
  have hgrc : P.IsRegionConstant g := FloerAnalysis.Sheet.isRegionConstant_fibreSum hcurve hε
    (finite_fibre_proj e) hrc hK' hsupp
  have hgdef := FloerAnalysis.Sheet.hasDefect_fibreSum hcurve hε (finite_fibre_proj e) hrc hK'
    hsupp hx hy hdef
  obtain ⟨hlo, hup, hoffP⟩ := union_eq_circleSet (E := D) (L := N.surfacePair) (hd := rfl)
    (fun _ => rfl) fun _ => rfl
  -- it vanishes off the compact set, as the regions there are outer
  have hgK : ∀ p ∈ P.off, p ∉ K → g p = 0 := fun p hp hpK => by
    by_contra hne
    have hmem : p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper := by
      rw [← hlo, ← hup]; exact hp
    refine (D.mem_outerRegions_iff_not_isCompact hmem).1 (hKout p hpK hmem) ?_
    have hB : IsCompact (π₀ '' K') :=
      hK'.image hε.isLocalHomeomorph.continuous
    refine hB.of_isClosed_subset isClosed_closure (closure_minimal (fun r hr => ?_) hB.isClosed)
    have hr' : r ∈ P.regionOf p := by
      rw [← hlo, ← hup] at hr
      exact hr
    have hro : r ∈ P.off := connectedComponentIn_subset _ _ hr'
    by_contra hrB
    refine hne ((hgrc p hp r hr').symm.trans (FloerAnalysis.Sheet.fibreSum_eq_zero fun z hz =>
      hsupp z (FloerAnalysis.Sheet.mem_off_of_mem_off hcurve (hz ▸ hro)) fun hzK =>
        hrB ⟨z, hzK, hz⟩))
  -- the pair of the capped diagram
  set Q := Based.Cells.cellPair (cappedDiagram Cap h)
  have hQ : ∀ c i t, Q.curve c i t = Cap.map (P.curve c i t) := fun c i t => by
    cases c <;> rfl
  have hgQ := (isRegionConstant_extend Cap (curveUnion_lower_eq Cap hlo hup hQ).1 hgrc hK
    Cap.subset_source hgK).1
  have heq : EqOn (pushedDomain e Cap Cap' F) (Cap.extend g) Q.off := fun q hq => by
    simp only [pushedDomain, BalancedDiagram.Capping.extend]
    by_cases hqt : q ∈ Cap.map.target
    swap
    · rw [indicator_of_notMem hqt, indicator_of_notMem hqt]
    rw [indicator_of_mem hqt, indicator_of_mem hqt]
    refine FloerAnalysis.Sheet.fibreSum_congr fun p hp => ?_
    have hpo : p ∈ L'.pair.off := FloerAnalysis.Sheet.mem_off_of_mem_off hcurve
      (P.mem_off_iff.2 fun c hc => Q.mem_off_iff.1 hq c ((curveUnion_lower_eq Cap hlo hup hQ).1 c ▸
        ⟨_, hc, (congrArg Cap.map hp).trans (Cap.map.right_inv hqt)⟩))
    by_cases hps : p ∈ Cap'.map.source
    · rw [indicator_of_mem hps, (hin p hpo hps).2]
    · rw [indicator_of_notMem hps, hnot p hpo hps]
  refine ⟨fun q hq r hr => ?_, fun z => ?_⟩
  · rw [heq hq, heq (connectedComponentIn_subset _ _ hr), hgQ q hq r hr]
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ P.crossings, Cap.map w = (z : Cap.Closed) := by
    obtain ⟨v, hv, hvz⟩ := (curveUnion_lower_eq Cap hlo hup hQ).1 false ▸ z.2.1
    obtain ⟨v', hv', hv'z⟩ := (curveUnion_lower_eq Cap hlo hup hQ).1 true ▸ z.2.2
    have hs : ∀ c, ∀ u ∈ P.union c, u ∈ Cap.map.source := fun c u hu => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hu
      exact curve_mem_source Cap hlo hup c i t
    exact ⟨v, ⟨hv, Cap.map.injOn (hs _ v hv) (hs _ v' hv') (hvz.trans hv'z.symm) ▸ hv'⟩, hvz⟩
  have hcount : ∀ {η : D.Generator} {u : SymmetricProductSpace D'.Surface D.size}
      {c : D'.Generator}, points u = points c.1 → points η.1 = (points c.1).map π₀ →
      (points (Cap.generatorEquiv η).1).count (z : Cap.Closed) =
        (points (SymmetricProductSpace.map π₀ u)).count w := fun {η u c} hu hη => by
    rw [points_generatorEquiv Cap (x := η) (x₀ := η.1) rfl, points_map, hu, ← hη, ← hwz,
      Multiset.count_map, ← Multiset.countP_eq_card_filter, Multiset.count]
    refine Multiset.countP_congr rfl fun v hv => propext ⟨fun h => ?_, fun h => h ▸ rfl⟩
    exact Cap.map.injOn (map_mem_crossings Cap hlo hup hQ hw).1
      (map_mem_crossings Cap hlo hup hQ (CurvePair.mem_crossings_of_mem_points (P := P) η.2 hv)).1 h
  have hd' := hgdef ⟨w, hw⟩
  have hdart : ∀ j, P.dartValue g (⟨w, hw⟩, j) = Q.dartValue (Cap.extend g) (z, j) := fun j => by
    rw [dartValue_extend Cap hlo hup hQ hgrc hK Cap.subset_source hgK]
    congr 3
  simp only [show FloerAnalysis.Sheet.fibreSum π₀ f = g from rfl, hdart] at hd'
  simp only [CurvePair.dartValue, heq (Q.cornerPoint_mem_off (z, _))] at hd' ⊢
  rw [hcount hpx hα, hcount hpy hβ]
  exact hd'

end FarFloer.Sutured

end
