import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts

/-!
# Local square roots of lines

A line on a prestack in groupoids is trivial, and so has a square root, over a localisation of the
algebra of a point.

## Main results

* `LanglandsStatement.SquareRootPoint.exists_near`
-/

universe u

open DerivedGeometry

namespace LanglandsStatement

/-- **Near each prime a line has a square root.** -/
theorem SquareRootPoint.exists_near {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    (L : StackLine X) (a : X.obj) (p : PrimeSpectrum (X.p.obj a)) :
    ∃ (Q : SquareRootPoint L) (m : a ⟶ Q.point), (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  obtain ⟨x, φ, hφ⟩ := exists_dual_apply_notMem (M := L.module a) p
  let B := Localization.Away (φ x)
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) B))
  refine ⟨.ofGenerator b (L.map m x) (span_singleton_eq_top (σ := (X.p.map m).hom.toRingHom) _
    (L.map_smul m) (L.span_range_map m) x φ ?_), m, ?_, ?_⟩
  · rw [hm]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) (φ x)).map e.hom.hom.toRingHom
  · show (X.p.map m).hom.toRingHom.Smooth
    rw [hm]
    exact (RingHom.smooth_algebraMap.2 (inferInstance : Algebra.Smooth (X.p.obj a) B)).comp
      (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  · show p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)
    obtain ⟨q, hq⟩ := (PrimeSpectrum.localization_away_comap_range B (φ x)).ge hφ
    obtain ⟨q, rfl⟩ := (PrimeSpectrum.comapEquiv
      (CommAlgCat.algEquivOfIso e).toRingEquiv).symm.surjective q
    exact ⟨q, by rw [hm]; exact hq⟩

end LanglandsStatement
