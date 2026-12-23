import Canon.CobordismProgram.SpectrumRealisation

/-!
# Realisation and singular complex of spectra on the points of simplices

## Main results

* `Published2.RealisationAdjunction.counit_toTopSimplexMap`: the counit of the adjunction between
  realisation and singular complex evaluates singular simplices.
* `Published2.RealisationAdjunction.exists_eq_toTopSimplexMap`: a point of a realisation and a
  parameter in the interval come from a point of one simplex.
* `Published2.RealisationAdjunction.structMap_spectrumRealisation`: the structure map of the
  realisation of a spectrum on the points of a simplex.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite CobordismProgram

namespace Published2.RealisationAdjunction

/-- The counit `|S(T)| → T` evaluates a singular simplex at a point. -/
theorem counit_toTopSimplexMap {T : TopCat.{u}} {k : SimplexCategory}
    (x : (TopCat.toSSet.obj T).obj (op k)) (z : stdSimplex ℝ (Fin (k.len + 1))) :
    sSetTopAdj.counit.app T (SSet.toTopSimplexMap x z) = TopCat.toSSetObjEquiv T (op k) x z := by
  have h := ConcreteCategory.congr_hom
    (congr_app (sSetTopAdj.right_triangle_components T) (op k)) x
  exact congrArg (fun s => TopCat.toSSetObjEquiv T (op k) s z) h

/-- A point of a realisation and a parameter in the interval are given by a simplex, a simplex of
the interval of the same dimension, and one point of the topological simplex. -/
theorem exists_eq_toTopSimplexMap {K : SSet.{u}} (q : |K|) (t : unitInterval) :
    ∃ (k : SimplexCategory) (x : K.obj (op k)) (e : (Δ[1] : SSet.{u}).obj (op k))
      (z : stdSimplex ℝ (Fin (k.len + 1))),
      SSet.toTopSimplexMap x z = q ∧ intervalWeight e z = t := by
  obtain ⟨k, ⟨x, e⟩, z, h⟩ :=
    SSet.exists_toTopSimplexMap_eq ((Realization.prodInterval K).symm (q, t))
  have h' := (Homeomorph.symm_apply_eq _).1 h.symm
  exact ⟨k, x, e, z, (Realization.base_toTopSimplexMap (Y := K) (x, e) z).symm.trans
    (congrArg Prod.fst h').symm, (Realization.height_toTopSimplexMap (Y := K) (x, e) z).symm.trans
    (congrArg Prod.snd h').symm⟩

/-- The structure map of the realisation of `E` takes the point `z` of a simplex `x` and the
parameter `e(z)`, for a simplex `e` of the interval, to the point `z` of the simplex `σ(x, e)`. -/
theorem structMap_spectrumRealisation (E : SSet.Spectrum.{u}) (n : ℕ) {k : SimplexCategory}
    (x : (E.X n).obj (op k)) (e : (Δ[1] : SSet.{u}).obj (op k))
    (z : stdSimplex ℝ (Fin (k.len + 1))) :
    (spectrumRealisation.obj E).structMap n (intervalWeight e z, SSet.toTopSimplexMap x z) =
      SSet.toTopSimplexMap ((E.σ n).app (op k) (x, e)) z := by
  have h : (Realization.prodInterval (E.X n)).symm
      (SSet.toTopSimplexMap x z, intervalWeight e z) =
        SSet.toTopSimplexMap ((x, e) : (E.X n ⊗ Δ[1]).obj (op k)) z :=
    (Homeomorph.symm_apply_eq _).2 (Prod.ext
      (Realization.base_toTopSimplexMap (Y := E.X n) (x, e) z).symm
      (Realization.height_toTopSimplexMap (Y := E.X n) (x, e) z).symm)
  exact (congrArg (fun q => SSet.toTop.map (E.σ n) q) h).trans
    (SSet.toTop_map_toTopSimplexMap (E.σ n) _ z)

end Published2.RealisationAdjunction
