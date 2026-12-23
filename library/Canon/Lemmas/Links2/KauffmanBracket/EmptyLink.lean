import Canon.Lemmas.Skein.Bracket.Free

/-!
# The empty link is a basis of the skein modules of space and of the 3-sphere

The multiples of the class of the empty link fill the Kauffman bracket skein module of `ℝ³`, each
exactly once, and so do those in the skein module of the 3-sphere.

## Main results

* `Published2.KauffmanBracket.bijective_toSpanSingleton_mk_empty`: for `ℝ³`.
* `Published2.KauffmanBracket.bijective_toSpanSingleton_mk_empty_sphere`: for the 3-sphere with
  any orientation.
-/

open scoped Manifold

namespace Published2.KauffmanBracket

open Skein

variable {R : Type*} [CommRing R]

/-- Every element of the Kauffman bracket skein module of `ℝ³` is `r • [∅]` for exactly one `r`. -/
theorem bijective_toSpanSingleton_mk_empty (A : Rˣ) :
    Function.Bijective (LinearMap.toSpanSingleton R
      (SkeinModule (Manifold.Orientation.euclidean 3) R A)
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅)) :=
  (SkeinModule.bracketEquiv A).symm.bijective

/-- Every element of the Kauffman bracket skein module of the 3-sphere is `r • [∅]` for exactly one
`r`. -/
theorem bijective_toSpanSingleton_mk_empty_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : Rˣ) :
    Function.Bijective (LinearMap.toSpanSingleton R (SkeinModule o R A)
      (SkeinModule.mk o R A ∅)) := by
  obtain ⟨e, ε, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere o A
  have h : ⇑(LinearMap.toSpanSingleton R (SkeinModule o R A) (SkeinModule.mk o R A ∅)) =
      ⇑e.symm := by
    funext r
    rw [LinearMap.toSpanSingleton_apply, eq_comm, LinearEquiv.symm_apply_eq, map_smul, he,
      smul_eq_mul, mul_one]
  rw [h]
  exact e.symm.bijective

end Published2.KauffmanBracket
