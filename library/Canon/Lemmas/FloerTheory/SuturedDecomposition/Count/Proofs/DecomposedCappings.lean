/-
The cappings of a diagram and of its decomposed diagram, compared.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.Complexes
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.PushedSystems
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterSelection
import Canon.Lemmas.RiemannSurface.LocalBiholomorphism
import Canon.Lemmas.Sutured.Decomposition.Outer.OuterCriterion
import Canon.Lemmas.Sutured.Decomposition.OuterGenerators

/-!
# The cappings of a diagram and of its decomposed diagram

The projection of the decomposed surface, read in cappings of the two diagrams, is a local
biholomorphism on an open piece of the closed surface that holds the circles.  It carries the
circles of each family one to one onto those of the diagram, so the generators of the decomposed
diagram go one to one onto the outer generators, and the two capped diagrams have systems with one
sign at an injectively projected disc and its image.

## Main results

* `FarFloer.Sutured.exists_outerEquiv`: the generators.
* `FarFloer.Sutured.exists_cappedSystems`: the two systems.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Sutured SymmetricProductSpace
open FarFloer.Based (AnalyticData Systems cappedDiagram)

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

/-- The projection of the decomposed surface read in the two cappings. -/
def pieceMap : Cap'.Closed → Cap.Closed :=
  fun q => Cap.map (C.proj (e (Cap'.map.symm q)))

/-- The part of the closed surface where the projection is read in the two cappings. -/
def pieceSet : Set Cap'.Closed :=
  Cap'.map.target ∩ (fun q => C.proj (e (Cap'.map.symm q))) ⁻¹' Cap.map.source

/-- On the image of the surface it is the projection. -/
theorem pieceMap_map {p : D'.Surface} (hp : p ∈ Cap'.map.source) :
    pieceMap e Cap Cap' (Cap'.map p) = Cap.map (C.proj (e p)) := by
  rw [pieceMap, Cap'.map.left_inv hp]

variable (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
include he

/-- The projection is a local biholomorphism. -/
theorem isLocalDiffeomorph_proj_comp :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (C.proj ∘ e) :=
  RiemannSurfaceInverse.isLocalDiffeomorph_of_mdifferentiable
    (C.isLocalDiffeomorph_proj.isLocalHomeomorph.comp e.isLocalHomeomorph) he

/-- The piece is open. -/
theorem isOpen_pieceSet : IsOpen (pieceSet e Cap Cap') :=
  ((isLocalDiffeomorph_proj_comp e he).isLocalHomeomorph.continuous.comp_continuousOn
    Cap'.map.continuousOn_symm).isOpen_inter_preimage Cap'.map.open_target Cap.map.open_source

/-- The projection read in the cappings is a local biholomorphism on the piece. -/
theorem isLocalDiffeomorphOn_pieceMap :
    IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω (pieceMap e Cap Cap') (pieceSet e Cap Cap') := by
  obtain ⟨h₁, h₁'⟩ := Cap.contMDiffOn_omega
  obtain ⟨h₂, h₂'⟩ := Cap'.contMDiffOn_omega
  intro q
  have hc : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω Cap.map (C.proj (e (Cap'.map.symm q.1))) :=
    ⟨{ toPartialEquiv := Cap.map.toPartialEquiv, open_source := Cap.map.open_source
       open_target := Cap.map.open_target, contMDiffOn_toFun := h₁, contMDiffOn_invFun := h₁' },
      q.2.2, fun _ _ => rfl⟩
  have hc' : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω Cap'.map.symm q.1 :=
    ⟨{ toPartialEquiv := Cap'.map.symm.toPartialEquiv, open_source := Cap'.map.open_target
       open_target := Cap'.map.open_source, contMDiffOn_toFun := h₂', contMDiffOn_invFun := h₂ },
      q.2.1, fun _ _ => rfl⟩
  exact (hc'.comp _ _ (isLocalDiffeomorph_proj_comp e he _)).comp _ _ hc

omit he
variable {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))

include hel in
/-- The lower circles of the decomposed diagram lie over those of the diagram. -/
theorem proj_image_lower (k : Fin D'.size) :
    (fun p => C.proj (e p)) '' range (D'.lower k) ⊆ range (D.lower (Fin.cast hd k)) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hx, hxp⟩ := (hel k).subset (mem_image_of_mem e hp)
  simpa [← hxp] using hx

include heu in
/-- The upper circles of the decomposed diagram lie over those of the diagram. -/
theorem proj_image_upper (k : Fin D'.size) :
    (fun p => C.proj (e p)) '' range (D'.upper k) ⊆ range (D.upper (Fin.cast hd k)) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hx, hxp⟩ := (heu k).subset (mem_image_of_mem e hp)
  simpa [← hxp] using hx

include hel in
/-- The projection is one to one on the lower circles of the decomposed diagram. -/
theorem injOn_proj_lower : InjOn (fun p => C.proj (e p)) (⋃ k, range (D'.lower k)) := by
  intro p hp q hq h
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨x, -, hx⟩ := (hel i).subset (mem_image_of_mem e hi)
  obtain ⟨y, -, hy⟩ := (hel j).subset (mem_image_of_mem e hj)
  have h' : C.proj (e p) = C.proj (e q) := h
  rw [← hx, ← hy, C.proj_liftA, C.proj_liftA] at h'
  exact e.injective (by rw [← hx, ← hy, Subtype.ext h'])

include heu in
/-- The projection is one to one on the upper circles of the decomposed diagram. -/
theorem injOn_proj_upper : InjOn (fun p => C.proj (e p)) (⋃ k, range (D'.upper k)) := by
  intro p hp q hq h
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨x, -, hx⟩ := (heu i).subset (mem_image_of_mem e hi)
  obtain ⟨y, -, hy⟩ := (heu j).subset (mem_image_of_mem e hj)
  have h' : C.proj (e p) = C.proj (e q) := h
  rw [← hx, ← hy, C.proj_liftB, C.proj_liftB] at h'
  exact e.injective (by rw [← hx, ← hy, Subtype.ext h'])

variable (ha : D.IsAdaptedTo C S)
include hel ha in
/-- The lower circles lie in the piece and go onto those of the diagram. -/
theorem pieceMap_lower (k : Fin D'.size) :
    range (Cap'.lower k) ⊆ pieceSet e Cap Cap' ∧
      pieceMap e Cap Cap' '' range (Cap'.lower k) = range (Cap.lower (Fin.cast hd k)) := by
  have hsub : range (D'.lower k) ⊆ Cap'.map.source := Cap'.lower_mem_source k
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨Cap'.map.map_source (hsub (mem_range_self t)), ?_⟩
    show C.proj (e (Cap'.map.symm (Cap'.map (D'.lower k t)))) ∈ Cap.map.source
    rw [Cap'.map.left_inv (hsub (mem_range_self t))]
    exact Cap.lower_mem_source _ (proj_image_lower e hel k ⟨_, mem_range_self t, rfl⟩)
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := proj_image_lower e hel k ⟨_, mem_range_self t, rfl⟩
    exact ⟨s, (congrArg Cap.map hs).trans
      (pieceMap_map e Cap Cap' (hsub (mem_range_self t))).symm⟩
  · rintro _ ⟨s, rfl⟩
    have hB : D.lower (Fin.cast hd k) s ∉ C.edgeB :=
      disjoint_left.1 (ha.disjoint_lower _) (mem_range_self s)
    have hmem : C.liftA ⟨_, hB⟩ ∈ C.lowerLift (range ∘ D.lower) (Fin.cast hd k) :=
      ⟨⟨_, hB⟩, mem_range_self s, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, hp⟩ := (hel k).symm.subset hmem
    refine ⟨_, mem_range_self t, ?_⟩
    show pieceMap e Cap Cap' (Cap'.map (D'.lower k t)) = _
    rw [pieceMap_map e Cap Cap' (hsub (mem_range_self t)), hp, C.proj_liftA]
    rfl

include heu ha in
/-- The upper circles lie in the piece and go onto those of the diagram. -/
theorem pieceMap_upper (k : Fin D'.size) :
    range (Cap'.upper k) ⊆ pieceSet e Cap Cap' ∧
      pieceMap e Cap Cap' '' range (Cap'.upper k) = range (Cap.upper (Fin.cast hd k)) := by
  have hsub : range (D'.upper k) ⊆ Cap'.map.source := Cap'.upper_mem_source k
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨Cap'.map.map_source (hsub (mem_range_self t)), ?_⟩
    show C.proj (e (Cap'.map.symm (Cap'.map (D'.upper k t)))) ∈ Cap.map.source
    rw [Cap'.map.left_inv (hsub (mem_range_self t))]
    exact Cap.upper_mem_source _ (proj_image_upper e heu k ⟨_, mem_range_self t, rfl⟩)
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := proj_image_upper e heu k ⟨_, mem_range_self t, rfl⟩
    exact ⟨s, (congrArg Cap.map hs).trans
      (pieceMap_map e Cap Cap' (hsub (mem_range_self t))).symm⟩
  · rintro _ ⟨s, rfl⟩
    have hA : D.upper (Fin.cast hd k) s ∉ C.edgeA :=
      disjoint_left.1 (ha.disjoint_upper _) (mem_range_self s)
    have hmem : C.liftB ⟨_, hA⟩ ∈ C.upperLift (range ∘ D.upper) (Fin.cast hd k) :=
      ⟨⟨_, hA⟩, mem_range_self s, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, hp⟩ := (heu k).symm.subset hmem
    refine ⟨_, mem_range_self t, ?_⟩
    show pieceMap e Cap Cap' (Cap'.map (D'.upper k t)) = _
    rw [pieceMap_map e Cap Cap' (hsub (mem_range_self t)), hp, C.proj_liftB]
    rfl

include hel in
/-- The map is one to one on the lower circles. -/
theorem injOn_pieceMap_lower :
    InjOn (pieceMap e Cap Cap') (⋃ k, range (Cap'.lower k)) := by
  rintro p hp q hq h
  obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨j, b, rfl⟩ := mem_iUnion.1 hq
  have ha' := Cap'.lower_mem_source i (mem_range_self a)
  have hb' := Cap'.lower_mem_source j (mem_range_self b)
  have h' : pieceMap e Cap Cap' (Cap'.map (D'.lower i a)) =
    pieceMap e Cap Cap' (Cap'.map (D'.lower j b)) := h
  rw [pieceMap_map e Cap Cap' ha', pieceMap_map e Cap Cap' hb'] at h'
  refine congrArg Cap'.map (injOn_proj_lower e hel (mem_iUnion.2 ⟨i, mem_range_self a⟩)
    (mem_iUnion.2 ⟨j, mem_range_self b⟩) (Cap.map.injOn ?_ ?_ h'))
  · exact Cap.lower_mem_source _ (proj_image_lower e hel i ⟨_, mem_range_self a, rfl⟩)
  · exact Cap.lower_mem_source _ (proj_image_lower e hel j ⟨_, mem_range_self b, rfl⟩)

include heu in
/-- The map is one to one on the upper circles. -/
theorem injOn_pieceMap_upper :
    InjOn (pieceMap e Cap Cap') (⋃ k, range (Cap'.upper k)) := by
  rintro p hp q hq h
  obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨j, b, rfl⟩ := mem_iUnion.1 hq
  have ha' := Cap'.upper_mem_source i (mem_range_self a)
  have hb' := Cap'.upper_mem_source j (mem_range_self b)
  have h' : pieceMap e Cap Cap' (Cap'.map (D'.upper i a)) =
    pieceMap e Cap Cap' (Cap'.map (D'.upper j b)) := h
  rw [pieceMap_map e Cap Cap' ha', pieceMap_map e Cap Cap' hb'] at h'
  refine congrArg Cap'.map (injOn_proj_upper e heu (mem_iUnion.2 ⟨i, mem_range_self a⟩)
    (mem_iUnion.2 ⟨j, mem_range_self b⟩) (Cap.map.injOn ?_ ?_ h'))
  · exact Cap.upper_mem_source _ (proj_image_upper e heu i ⟨_, mem_range_self a, rfl⟩)
  · exact Cap.upper_mem_source _ (proj_image_upper e heu j ⟨_, mem_range_self b, rfl⟩)

variable [Nonempty D.Surface] [Nonempty D'.Surface]

omit [Nonempty D.Surface] [Nonempty D'.Surface] in
include ha in
/-- The outer generators are those without a point in the region. -/
theorem mem_outerGenerators_iff_forall (x : D.Generator) :
    x ∈ outerGenerators S D ↔ ∀ p ∈ points (x : D.SymProduct), p ∉ C.region := by
  obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
  exact (mem_outerGenerators_iff hs).trans
    (BalancedDiagram.isOuter_iff_of_isAdaptedTo ha hs)

omit [Nonempty D.Surface] in
include hel heu ha in
/-- **The generators of the decomposed diagram** go one to one onto the outer generators of the
diagram, point by point. -/
theorem exists_outerEquiv :
    ∃ Φ : D'.Generator ≃ ↥(outerGenerators S D),
      ∀ x, points (Φ x).1.1 = (points x.1).map fun p => C.proj (e p) := by
  obtain ⟨Ψ, hΨ, -⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd
    (a := fun k => e ⁻¹' C.lowerLift (range ∘ D.lower) k)
    (b := fun k => e ⁻¹' C.upperLift (range ∘ D.upper) k)
    (fun k => by rw [← hel k, e.preimage_image])
    (fun k => by rw [← heu k, e.preimage_image])
  let Φ₁ : ↥(torus (fun k => e ⁻¹' C.lowerLift (range ∘ D.lower) k) ∩
      torus fun k => e ⁻¹' C.upperLift (range ∘ D.upper) k) ≃
      ↥(torus (C.lowerLift (range ∘ D.lower)) ∩ torus (C.upperLift (range ∘ D.upper))) :=
    BalancedDiagram.NicePicture.torusMapEquiv e (fun k => e.image_preimage _)
      fun k => e.image_preimage _
  refine ⟨(Ψ.trans (Φ₁.trans (C.outerEquiv (range ∘ D.lower) (range ∘ D.upper)))).trans
      (Equiv.subtypeEquivRight fun x => (mem_outerGenerators_iff_forall ha x).symm), fun x => ?_⟩
  show points (SymmetricProductSpace.map C.proj (SymmetricProductSpace.map e (Ψ x).1)) = _
  rw [points_map, points_map, hΨ x, Multiset.map_map]
  rfl

omit [Nonempty D.Surface] [Nonempty D'.Surface] in
include he hel heu ha in
/-- **Two systems with one sign** at the complex structure at a disc with points in a compact part
of the piece where the projection is one to one and at its image. -/
theorem exists_cappedSystems {h : 0 < D.size} {h' : 0 < D'.size}
    (A : AnalyticData (cappedDiagram Cap h)) (A' : AnalyticData (cappedDiagram Cap' h')) :
    ∃ (o' : Systems A') (o : Systems A),
      ∀ (x' y' : (cappedDiagram Cap' h').Generator) (x y : (cappedDiagram Cap h).Generator),
        points x.1 = (points x'.1).map (pieceMap e Cap Cap') →
        points y.1 = (points y'.1).map (pieceMap e Cap Cap') →
      ∀ (φ' : WhitneyClass (torus (range ∘ Cap'.lower)) (torus (range ∘ Cap'.upper)) x'.1 y'.1)
        (φ : WhitneyClass (torus (range ∘ Cap.lower)) (torus (range ∘ Cap.upper)) x.1 y.1)
        (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Cap'.Closed D'.size))
        (L : Set Cap'.Closed),
        IsCompact L → L ⊆ pieceSet e Cap Cap' → InjOn (pieceMap e Cap Cap') L →
        (∀ z, ∀ p ∈ points (u' z), p ∈ L) →
      ∀ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Cap.Closed D.size),
        (∀ z, points (v z) = (points (u' z)).map (pieceMap e Cap Cap')) →
        v ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ)
          (complexStructurePath (d := D.size) (SymmetricProductSpace Cap.Closed D.size))
          (torus (range ∘ Cap.lower)) (torus (range ∘ Cap.upper)) x.1 y.1 φ →
      ∀ ε, o'.HasDiskSign (x := x') (y := y')
          (complexStructurePath (d := D'.size) (SymmetricProductSpace Cap'.Closed D'.size)) φ'
          {w | IsTranslate u' w} ε →
        o.HasDiskSign (x := x) (y := y)
          (complexStructurePath (d := D.size) (SymmetricProductSpace Cap.Closed D.size)) φ
          {w | IsTranslate v w} ε :=
  exists_systems_push_cast hd (Cap'.isCurveFamily_lower'.continuous)
    (Cap'.isCurveFamily_upper'.continuous) Cap.isCurveFamily_lower' Cap.isCurveFamily_upper'
    (cappedDiagram Cap h).crosses
    (fun k => Based.contMDiff_circle_angle (D := cappedDiagram Cap h)
      (Cap.lower_isSmoothEmbedding k))
    (fun k => Based.contMDiff_circle_angle (D := cappedDiagram Cap h)
      (Cap.upper_isSmoothEmbedding k))
    (isOpen_pieceSet e Cap Cap' he) (isLocalDiffeomorphOn_pieceMap e Cap Cap' he)
    (fun k => (pieceMap_lower e Cap Cap' hel ha k).1)
    (fun k => (pieceMap_upper e Cap Cap' heu ha k).1)
    (injOn_pieceMap_lower e Cap Cap' hel) (injOn_pieceMap_upper e Cap Cap' heu)
    (fun k => (pieceMap_lower e Cap Cap' hel ha k).2)
    (fun k => (pieceMap_upper e Cap Cap' heu ha k).2)
    (fun _ hJ => Based.isTamedPath_of_isPath hJ) (fun _ hJ => Based.isTamedPath_of_isPath hJ)
    A'.isPath_complexStructurePath A.isPath_complexStructurePath

end FarFloer.Sutured

end
