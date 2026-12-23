/-
The complexes of diagrams with analytic data read on the surface of any pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.PathFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.AbstractReading

/-!
# Complexes on an abstract surface

A diffeomorphism that carries the circles and the basepoint of a pointed diagram to those of a
diagram with analytic data reads the complexes of the latter as those of paths over a marked surface
of the pointed diagram, and its continuation maps as those of these paths.

## Main definitions

* `FurtherProofs.FloerNaturality.spinComplex`: the complex of a path of a diagram.
* `FurtherProofs.FloerNaturality.ReadsGenerators`: the sets of tuples that are carried to the
  generators of a `Spin^c` structure.
* `FurtherProofs.FloerNaturality.IsDiagramMarking.complexIso`: the isomorphism of complexes.
* `FurtherProofs.FloerNaturality.IsDiagramMarking.vertexDatum`,
  `FurtherProofs.FloerNaturality.IsDiagramMarking.vertexIso`: the path and complex of a vertex.

## Main results

* `FurtherProofs.FloerNaturality.IsDiagramMarking.homMk_continuation`: continuation maps.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation) (f : Flavour)
  (s : X.SpinClass) {Q : PointedDiagram}

/-- The numbers of discs of a path of the diagram `D` between the generators of `s`. -/
abbrev spinCount (K : D.StructurePath) (x y : D.spinGenerators s) : ℤ → ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1.1 y.1.1

/-- The complex of a path of the diagram `D` on the generators of the `Spin^c` structure `s`. -/
abbrev spinComplex (K : D.StructurePath) : VariableComplex.{0, 0} (ZMod 2) :=
  .ofCoefficients (spinCount D s K) f.levels

/-- The tuples in `S` are those carried to generators of the `Spin^c` structure `s`. -/
def ReadsGenerators (Φ : Q.Surface → D.Surface) (S : Set Q.Generator) : Prop :=
  ∀ y, y ∈ S ↔ ∃ x : D.spinGenerators s, Carries Φ y.1 x.1.1

/-- The map of chains `[x, i] ↦ [y, i]`, where `y` is carried to `x`. -/
def complexMap (Φ : Q.Surface → D.Surface) (S : Set Q.Generator) :
    (D.spinGenerators s × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S × f.levels →₀ ZMod 2) :=
  levelMap (pointCoefficient fun (x : D.spinGenerators s) (y : S) => Carries Φ y.1.1 x.1.1) f.levels

variable {D f s}

/-- For paths with common data the isomorphism is that of the common data. -/
theorem pathIso_eq_lowIso [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin Q.k) (f : Flavour) {S : Set Q.Generator}
    (hk : Q.k = 1) (hS : IsDiscSetting Q f S) {Z : MarkedSurface Q.Surface}
    {P P' : (markedDiagram Q Z).target.Path Q.d} {A A' A'' : AnalyticData Q}
    (h : (markedData Z A).IsPath P ∧
      IsLowRegular (D := markedDiagram Q Z) 3 (markedGenerator Q Z '' S) P)
    (h' : (markedData Z A').IsPath P' ∧
      IsLowRegular (D := markedDiagram Q Z) 3 (markedGenerator Q Z '' S) P')
    (hP : (markedData Z A'').IsPath P) (hP' : (markedData Z A'').IsPath P') :
    pathIso m f hk hS (⟨A, P, h⟩ : PathDatum S Z) ⟨A', P', h'⟩ =
      lowIso m f hk hS (A := A'') ⟨P, hP, h.2⟩ ⟨P', hP', h'.2⟩ := by
  rw [← pathIso_trans m f hk hS ⟨A, P, h⟩ ⟨A'', P, hP, h.2⟩ ⟨A', P', h'⟩,
    ← pathIso_trans m f hk hS ⟨A'', P, hP, h.2⟩ ⟨A'', P', hP', h'.2⟩ ⟨A', P', h'⟩]
  have h1 : pathIso m f hk hS (⟨A, P, h⟩ : PathDatum S Z) ⟨A'', P, hP, h.2⟩ = Iso.refl _ :=
    pathIso_data m f hk hS ⟨A, P, h⟩ hP
  have h2 : pathIso m f hk hS (⟨A'', P', hP', h'.2⟩ : PathDatum S Z) ⟨A', P', h'⟩ = Iso.refl _ :=
    pathIso_data m f hk hS ⟨A'', P', hP', h'.2⟩ h'.1
  have h3 : pathIso m f hk hS (⟨A'', P, hP, h.2⟩ : PathDatum S Z) ⟨A'', P', hP', h'.2⟩ =
      lowIso m f hk hS (A := A'') ⟨P, hP, h.2⟩ ⟨P', hP', h'.2⟩ :=
    (pathIso_eq m f hk hS _ _ h'.2 hP' hP').trans (lowIso_trans m f hk hS _ _ _)
  refine Iso.ext ?_
  rw [h1, h2, h3]
  simp

namespace IsDiagramMarking

variable {Φ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (h : IsDiagramMarking Q D Φ)
  {S : Set Q.Generator} (hS : ReadsGenerators D s Φ S)

include h hS

/-- **The generators of the `Spin^c` structure** are the tuples in `S`. -/
theorem exists_spinEquiv :
    ∃ e : D.spinGenerators s ≃ S, ∀ x y, Carries Φ y.1.1 x.1.1 ↔ y = e x := by
  obtain ⟨e, he⟩ := h.exists_generatorEquiv
  have hmem : ∀ x, x ∈ D.spinGenerators s ↔ e x ∈ S := fun x => Iff.trans
    ⟨fun hx => ⟨⟨x, hx⟩, (he _ _).2 rfl⟩, fun ⟨x', hx'⟩ => e.injective ((he _ _).1 hx') ▸ x'.2⟩
    (hS _).symm
  refine ⟨e.subtypeEquiv hmem, fun x y => (he x.1 y.1).trans ?_⟩
  exact (Subtype.ext_iff (a1 := y) (a2 := e.subtypeEquiv hmem x)).symm

variable (m : Fin Q.k) (K : D.StructurePath)

/-- **The map of chains is an isomorphism of complexes.** -/
theorem isEquivariantChainMap_complexMap :
    IsEquivariantChainMap (lowerLevel (ZMod 2) (D.spinGenerators s) f.levels)
        (levelDifferential (spinCount D s K) f.levels) (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount m S h.surface (h.path K)) f.levels)
        (complexMap D f s Φ S) ∧ Bijective (complexMap D f s Φ S) := by
  obtain ⟨e, he⟩ := h.exists_spinEquiv hS
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  rw [show complexMap D f s Φ S = relabel (ZMod 2) f.levels e from
    levelMap_pointCoefficient_equiv e he f.levels]
  refine ⟨isEquivariantChainMap_relabel e fun x x' i => ?_, bijective_relabel e⟩
  have hw : spinCount D s K x x' i = levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (Φ (Q.w m)) K x.1.1 x'.1.1 i := by rw [h.basepoint m]
  refine Eq.trans ?_ hw.symm
  exact (levelCount_of_carries h.points_eq (h := Homeomorph.refl D.Surface)
    mdifferentiable_id mdifferentiable_id (h.intertwinesPaths K) (τ := π) (ρ := ρ)
    (fun i => (hπ i).trans (by simp)) (fun i => (hρ i).trans (by simp))
    (h.carries ((he _ _).2 rfl)) (h.carries ((he _ _).2 rfl)) _ i).symm

/-- The complex of a path is that of the path over the marked surface. -/
def complexIso : spinComplex D f s K ≅ lowComplex m f S h.surface (h.path K) :=
  VariableComplex.isoOfBijective (h.isEquivariantChainMap_complexMap hS m K).1
    (h.isEquivariantChainMap_complexMap hS m K).2

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m} (hk : Q.k = 1) (hS' : IsDiscSetting Q f S)
  {K₀ K₁ : D.StructurePath}
  (hK₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric K₀)
  (hK₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric K₁)
  {A₀ A₁ : AnalyticData Q} (h₀ : (markedData h.surface A₀).IsPath (h.path K₀) ∧
    IsLowRegular (D := markedDiagram Q h.surface) 3 (markedGenerator Q h.surface '' S) (h.path K₀))
  (h₁ : (markedData h.surface A₁).IsPath (h.path K₁) ∧
    IsLowRegular (D := markedDiagram Q h.surface) 3 (markedGenerator Q h.surface '' S) (h.path K₁))

include hK₀ hK₁

/-- **Continuation maps of the diagram** are those of the paths over the marked surface. -/
theorem homMk_continuation {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    {L : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hL : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U K₀ K₁
      T L) (ht : IsTransverseStripFamily L (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (hc : IsEquivariantChainMap (lowerLevel (ZMod 2) (D.spinGenerators s) f.levels)
      (levelDifferential (spinCount D s K₀) f.levels)
      (lowerLevel (ZMod 2) (D.spinGenerators s) f.levels)
      (levelDifferential (spinCount D s K₁) f.levels) (continuationChainMap D f s L)) :
    VariableComplex.homMk (C := spinComplex D f s K₀) (C' := spinComplex D f s K₁) _ hc ≫
        (h.complexIso hS m K₁).hom =
      (h.complexIso hS m K₀).hom ≫ (pathIso m f hk hS' (⟨A₀, h.path K₀, h₀⟩ : PathDatum S h.surface)
        ⟨A₁, h.path K₁, h₁⟩).hom := by
  obtain ⟨A, N, R, hA, hN, hcount⟩ := h.exists_joining h₀.2 h₁.2 hL ht
  rw [pathIso_eq_lowIso m f hk hS' h₀ h₁ (hA _ hK₀) (hA _ hK₁), ← homMk_joining hk hS' hN]
  obtain ⟨e, he⟩ := h.exists_spinEquiv hS
  have hcomp : complexMap D f s Φ S ∘ₗ continuationChainMap D f s L =
      levelMap (markedStrips m S h.surface N) f.levels ∘ₗ complexMap D f s Φ S := by
    rw [show complexMap D f s Φ S = relabel (ZMod 2) f.levels e from
      levelMap_pointCoefficient_equiv e he f.levels, continuationChainMap_eq_levelMap]
    refine (levelMap_comp_lmapDomain e e (fun x y i => ?_) f.levels).symm
    refine (hcount (h.carries ((he x _).2 rfl)) (h.carries ((he y _).2 rfl)) (Φ (Q.w m)) i).trans ?_
    rw [h.basepoint m]
  have h' := (h.isEquivariantChainMap_complexMap (f := f) hS m K₁).1.comp hc
  refine (VariableComplex.homMk_comp (C := spinComplex D f s K₀) (C' := spinComplex D f s K₁)
    (C'' := lowComplex m f S h.surface (h.path K₁)) hc _).trans
    ((VariableComplex.homMk_eq_iff _ _).2 ?_)
  rw [← hcomp]
  exact h'.homotopic

end IsDiagramMarking

section Vertex

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {n : FloerVertex X f s}
  {Φ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface} (h : IsDiagramMarking Q n.diagram Φ)

namespace IsDiagramMarking

/-- The path of a vertex is a regular path of data over the marked surface. -/
theorem exists_vertexData : ∃ A : AnalyticData Q, ∀ S : Set Q.Generator,
    (markedData h.surface A).IsPath (h.path n.path) ∧
      IsLowRegular (D := markedDiagram Q h.surface) 3 (markedGenerator Q h.surface '' S)
        (h.path n.path) := by
  obtain ⟨A, hA⟩ := h.exists_data
  obtain ⟨e, he⟩ := h.exists_generatorEquiv
  exact ⟨A, fun S => ⟨hA _ n.mem_generic.1, h.isLowRegular (T := univ)
    (Placement.isLowRegular_of_mem_genericPaths h.genus_pos n.mem_generic univ)
    fun x _ => ⟨e.symm x, trivial, (he _ _).2 (e.apply_symm_apply x).symm⟩⟩⟩

/-- The path of a vertex over the marked surface. -/
def vertexDatum (S : Set Q.Generator) : PathDatum S h.surface :=
  ⟨h.exists_vertexData.choose, h.path n.path, h.exists_vertexData.choose_spec S⟩

/-- The complex of a vertex is that of its path over the marked surface. -/
def vertexIso {S : Set Q.Generator} (hS : ReadsGenerators n.diagram s Φ S) (m : Fin Q.k) :
    vertexComplex n ≅ lowComplex m f S h.surface (h.vertexDatum S).2.1 :=
  h.complexIso hS m n.path

end IsDiagramMarking

end Vertex

end FurtherProofs.FloerNaturality
