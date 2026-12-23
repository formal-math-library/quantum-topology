/-
Slices which are made of others by cutting along surfaces and gluing crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Timed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Reglued

/-!
# Crossings of slices

Closed three-manifolds with data of instanton homology are cut along two copies of a surface and
glued again crosswise.  Their bundles are given by a line, which is constant along the collars.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceCrossing N N'`: the slices `N'` are made of the slices `N`.
* `FurtherProofs.InstantonKnot.SliceCrossing.symm`: the other way round.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (IsMappingTorusMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

/-- The slices `N'` are made of the slices `N`, cut along two copies of a surface and glued again
crosswise.  The bundles are those of a line which is constant along the collars. -/
structure SliceCrossing {ι ι' : Type} (N : ι → FloerSlice) (N' : ι' → FloerSlice) where
  /-- The surface. -/
  Surface : Type
  [topologicalSpace_surface : TopologicalSpace Surface]
  [chartedSpace_surface : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Surface]
  [isManifold_surface : IsManifold (𝓡 2) ∞ Surface]
  [compactSpace_surface : CompactSpace Surface]
  [nonempty_surface : Nonempty Surface]
  /-- The union of the slices `N`. -/
  Source : Type
  [topologicalSpace_source : TopologicalSpace Source]
  [chartedSpace_source : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Source]
  [isManifold_source : IsManifold (𝓡 3) ∞ Source]
  [compactSpace_source : CompactSpace Source]
  [t2Space_source : T2Space Source]
  /-- The union of the slices `N'`. -/
  Target : Type
  [topologicalSpace_target : TopologicalSpace Target]
  [chartedSpace_target : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Target]
  [isManifold_target : IsManifold (𝓡 3) ∞ Target]
  [compactSpace_target : CompactSpace Target]
  [t2Space_target : T2Space Target]
  /-- The orientation of the surface. -/
  surfaceOrientation : Manifold.Orientation (𝓡 2) Surface
  /-- The orientation of the first manifold. -/
  sourceOrientation : Manifold.Orientation (𝓡 3) Source
  /-- The orientation of the second manifold. -/
  targetOrientation : Manifold.Orientation (𝓡 3) Target
  /-- The collars in the first manifold. -/
  collar : (Surface ⊕ Surface) × ℝ → Source
  /-- The collars in the second manifold. -/
  collar' : (Surface ⊕ Surface) × ℝ → Target
  /-- The gluing. -/
  glue : Source ≃ Target
  isCrossing : IsCrossing surfaceOrientation sourceOrientation targetOrientation collar collar' glue
  /-- The slices in the first manifold. -/
  slice (i : ι) : (N i).Space → Source
  /-- The slices in the second manifold. -/
  slice' (k : ι') : (N' k).Space → Target
  isDivision : IsDivision sourceOrientation slice
  isDivision' : IsDivision targetOrientation slice'
  /-- The line. -/
  line : Source → Matrix (Fin 2) (Fin 2) ℂ
  /-- The line along the collars. -/
  surfaceLine : Surface → Matrix (Fin 2) (Fin 2) ℂ
  isLineField : IsLineField (𝓡 3) line
  line_collar (b : Bool) (s : Surface) (x : ℝ) : |x| ≤ far →
    line (collar (copy b s, x)) = surfaceLine s
  isOfLine (i : ι) : (N i).bundle.IsOfLine fun y => line (slice i y)
  isOfLine' (k : ι') : (N' k).bundle.IsOfLine fun y => line (glue.symm (slice' k y))
  /-- The product of the surface and the circle. -/
  product : FloerSlice
  /-- The product as the quotient of the product of the surface and the line. -/
  productMap : Surface × ℝ → product.Space
  isMappingTorusMap : IsMappingTorusMap surfaceOrientation (Diffeomorph.refl (𝓡 2) Surface ∞)
    product.marked.orientation productMap
  /-- The product with the circle turned round. -/
  productEquiv : product.Space ≃ₜ Surface × Circle
  productEquiv_apply (s : Surface) (x : ℝ) :
    productEquiv (productMap (s, x)) = (s, Circle.exp (-(2 * Real.pi * x)))
  isOfLine_product : product.bundle.IsOfLine fun y => surfaceLine (productEquiv y).1

namespace SliceCrossing

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} (C : SliceCrossing N N')

instance : TopologicalSpace C.Surface := C.topologicalSpace_surface
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.Surface := C.chartedSpace_surface
instance : IsManifold (𝓡 2) ∞ C.Surface := C.isManifold_surface
instance : CompactSpace C.Surface := C.compactSpace_surface
instance : Nonempty C.Surface := C.nonempty_surface
instance : TopologicalSpace C.Source := C.topologicalSpace_source
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.Source := C.chartedSpace_source
instance : IsManifold (𝓡 3) ∞ C.Source := C.isManifold_source
instance : CompactSpace C.Source := C.compactSpace_source
instance : T2Space C.Source := C.t2Space_source
instance : TopologicalSpace C.Target := C.topologicalSpace_target
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.Target := C.chartedSpace_target
instance : IsManifold (𝓡 3) ∞ C.Target := C.isManifold_target
instance : CompactSpace C.Target := C.compactSpace_target
instance : T2Space C.Target := C.t2Space_target

/-- Functions which are constant along the collars are functions on the new manifold. -/
theorem contMDiff_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : C.Source → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) {p : C.Surface → V}
    (hp : ∀ b s x, |x| ≤ far → g (C.collar (copy b s, x)) = p s) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (g ∘ C.glue.symm) ∧
      ∀ b s x, |x| ≤ far → g (C.glue.symm (C.collar' (copy b s, x))) = p s := by
  obtain ⟨h1, h2⟩ := C.isCrossing.contMDiff_comp_symm hg (Real.exp_pos _)
    fun s x hx => ⟨hp true s x hx, hp false s x hx⟩
  exact ⟨h1, fun b s x hx => b.rec (h2 s x hx).2 (h2 s x hx).1⟩

/-- The old slices are made of the new ones in the same way. -/
def symm : SliceCrossing N' N where
  Surface := C.Surface
  Source := C.Target
  Target := C.Source
  surfaceOrientation := C.surfaceOrientation
  sourceOrientation := C.targetOrientation
  targetOrientation := C.sourceOrientation
  collar := C.collar'
  collar' := C.collar
  glue := C.glue.symm
  isCrossing := C.isCrossing.symm
  slice := C.slice'
  slice' := C.slice
  isDivision := C.isDivision'
  isDivision' := C.isDivision
  line y := C.line (C.glue.symm y)
  surfaceLine := C.surfaceLine
  isLineField := ⟨fun a b => (C.contMDiff_comp_symm (C.isLineField.contMDiff a b)
    fun c s x hx => congrFun₂ (C.line_collar c s x hx) a b).1,
      fun y => C.isLineField.exists_projectsOnto (C.glue.symm y)⟩
  line_collar b s x hx := Matrix.ext fun a c => (C.contMDiff_comp_symm
    (C.isLineField.contMDiff a c) fun c' s x hx => congrFun₂ (C.line_collar c' s x hx) a c).2
      b s x hx
  isOfLine := C.isOfLine'
  isOfLine' k := by simpa using C.isOfLine k
  product := C.product
  productMap := C.productMap
  isMappingTorusMap := C.isMappingTorusMap
  productEquiv := C.productEquiv
  productEquiv_apply := C.productEquiv_apply
  isOfLine_product := C.isOfLine_product

end SliceCrossing

end FurtherProofs.InstantonKnot
