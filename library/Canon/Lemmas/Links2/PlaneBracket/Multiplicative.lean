/-
The Kauffman bracket of links over a planar surface is multiplicative.
-/
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Published2.KauffmanBracket.Space

/-!
# The Kauffman bracket of links over a planar surface is multiplicative

A framed link in the thickening of a surface that is embedded in the plane is a framed link of `ℝ³`.
The skein algebra of the plane consists of the multiples of its unit, so the Kauffman bracket sends
the product of two skeins over the surface to the product of their values.

## Main results

* `Published2.PlaneBracket.eq_smul_one`: an element of the skein algebra of the plane is a multiple
  of the unit, by its Kauffman bracket.
* `Published2.PlaneBracket.spaceBracket_map_one`, `Published2.PlaneBracket.spaceBracket_map_mul`:
  the Kauffman bracket of the unit and of a product, over a surface embedded in the plane.
-/

open scoped Manifold ContDiff
open Set Function Skein

noncomputable section

namespace Published2.PlaneBracket

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The Kauffman bracket on the skein module of `ℝ³` is injective. -/
theorem injective_spaceBracket : Injective (KauffmanBracket.spaceBracket A) :=
  LinearEquiv.injective _

/-- The linear map from the skein algebra of the plane to the skein module of `ℝ³` is injective. -/
theorem injective_map_joinEuclidean : Injective
    (SkeinModule.map (thickenedOrientation (Manifold.Orientation.euclidean 2))
      (Manifold.Orientation.euclidean 3) R A joinEuclidean) := by
  have h := SkeinModule.map_comp_map_of_leftInverse (R := R) (A := A)
    (k := fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2))
    contMDiff_splitEuclidean injective_splitEuclidean preserves_splitEuclidean
    contMDiff_joinEuclidean injective_joinEuclidean preserves_joinEuclidean split_joinEuclidean
  exact LeftInverse.injective fun x => DFunLike.congr_fun h x

/-- The Kauffman bracket of the unit of the skein algebra of the plane is `1`. -/
theorem spaceBracket_map_joinEuclidean_one :
    KauffmanBracket.spaceBracket A
      (SkeinModule.map (thickenedOrientation (Manifold.Orientation.euclidean 2))
        (Manifold.Orientation.euclidean 3) R A joinEuclidean 1) = 1 := by
  rw [SkeinAlgebra.one_def, SkeinModule.map_mk contMDiff_joinEuclidean injective_joinEuclidean
    preserves_joinEuclidean, FramedLink.map_empty]
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact (one_smul R _).symm

/-- An element of the skein algebra of the plane is the multiple of the unit by its Kauffman
bracket. -/
theorem eq_smul_one (x : SkeinAlgebra (Manifold.Orientation.euclidean 2) R A) :
    x = KauffmanBracket.spaceBracket A
      (SkeinModule.map (thickenedOrientation (Manifold.Orientation.euclidean 2))
        (Manifold.Orientation.euclidean 3) R A joinEuclidean x) • 1 := by
  apply injective_map_joinEuclidean A
  apply injective_spaceBracket A
  rw [map_smul, map_smul, spaceBracket_map_joinEuclidean_one, smul_eq_mul, mul_one]

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I F} {f : F → EuclideanSpace ℝ (Fin 2)}

/-- The linear map from the skein algebra of a surface embedded in the plane to the skein module of
`ℝ³` is the composite of the one to the skein algebra of the plane and the one of the plane. -/
theorem map_over_apply (hf : ContMDiff I (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves (Manifold.Orientation.euclidean 2) f) (x : SkeinAlgebra o R A) :
    SkeinModule.map (thickenedOrientation o) (Manifold.Orientation.euclidean 3) R A
        (fun p => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))) x =
      SkeinModule.map (thickenedOrientation (Manifold.Orientation.euclidean 2))
        (Manifold.Orientation.euclidean 3) R A joinEuclidean
        (SkeinAlgebra.mapAlgHom hf hinj ho x) :=
  DFunLike.congr_fun (SkeinModule.map_comp contMDiff_joinEuclidean injective_joinEuclidean
    preserves_joinEuclidean (contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hf ho)) x

/-- The Kauffman bracket of the unit of the skein algebra of a surface embedded in the plane is
`1`. -/
theorem spaceBracket_map_one (hf : ContMDiff I (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves (Manifold.Orientation.euclidean 2) f) :
    KauffmanBracket.spaceBracket A
      (SkeinModule.map (thickenedOrientation o) (Manifold.Orientation.euclidean 3) R A
        (fun p => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))) 1) = 1 := by
  rw [map_over_apply A hf hinj ho, map_one, spaceBracket_map_joinEuclidean_one]

/-- The Kauffman bracket of a product of skeins over a surface embedded in the plane is the product
of their Kauffman brackets. -/
theorem spaceBracket_map_mul (hf : ContMDiff I (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : o.Preserves (Manifold.Orientation.euclidean 2) f) (x y : SkeinAlgebra o R A) :
    KauffmanBracket.spaceBracket A
      (SkeinModule.map (thickenedOrientation o) (Manifold.Orientation.euclidean 3) R A
        (fun p => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))) (x * y)) =
      KauffmanBracket.spaceBracket A
        (SkeinModule.map (thickenedOrientation o) (Manifold.Orientation.euclidean 3) R A
          (fun p => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))) x) *
      KauffmanBracket.spaceBracket A
        (SkeinModule.map (thickenedOrientation o) (Manifold.Orientation.euclidean 3) R A
          (fun p => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))) y) := by
  rw [map_over_apply A hf hinj ho, map_over_apply A hf hinj ho, map_over_apply A hf hinj ho, map_mul]
  generalize SkeinAlgebra.mapAlgHom hf hinj ho x = a
  generalize SkeinAlgebra.mapAlgHom hf hinj ho y = b
  conv_lhs => rw [eq_smul_one A a, smul_one_mul, map_smul, map_smul]
  rfl

end Surface

end Published2.PlaneBracket
