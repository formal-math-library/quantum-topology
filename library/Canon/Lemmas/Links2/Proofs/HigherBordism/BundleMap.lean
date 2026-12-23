import Canon.CobordismProgram.BaseChange.Proofs.BundleMap
import Canon.Published2.StructuredBordism.Map

/-!
# Structured bordisms under an isometric map of bundles

`CobordismProgram.BaseChange.bundleMap` changes the tangential structure of bordisms along a map of
vector bundles that is an isometry on the fibres. `Published2.StructuredBordism.map` does so for all
bundle maps.
-/

open CobordismProgram.BaseChange Bundle

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {E' : Y → Type} [∀ y, NormedAddCommGroup (E' y)] [∀ y, InnerProductSpace ℝ (E' y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
  (f : C(Y, X)) (ι : ∀ y, E' y ≃ₗᵢ[ℝ] E (f y))

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E'] in
/-- A continuous family of isometries of the fibres is a bundle map. -/
theorem isBundleMap_totalMap (hι : Continuous (totalMap (n := n) f ι)) :
    StructuredBordism.IsBundleMap (totalMap (n := n) f ι) :=
  ⟨hι, fun y => ⟨f y, (ι y).toLinearEquiv, fun _ => rfl⟩⟩

/-- The map of structured bordisms of an isometric map of vector bundles is the change of tangential
structure along this bundle map, for all dimensions and all numbers of directions. -/
theorem bundleMap_eq_map (hι : Continuous (totalMap (n := n) f ι)) (d : ℕ) :
    bundleMap f ι hι d = StructuredBordism.map (isBundleMap_totalMap f ι hι) n d :=
  rfl

end Published2.Links.HigherBordism
