import Canon.Lemmas.FurtherNotions.StableMap.Genus
import Canon.Lemmas.FurtherNotions.StableMap.LineGluing

/-!
# The genus of a glued curve

## Main results

* `FurtherNotions.StableMap.LineGluing.finrank_cohomology_glued`: the first cohomology of a scheme that
  is glued from its charts over the projective line.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry

namespace FurtherNotions.StableMap

namespace LineGluing

variable {k : Type u} [CommRing k] (D : LineGluing k)

/-- The structure map of the glued scheme in a chart. -/
theorem chart_toLine_hom (i : Fin 2) : D.chart i ≫ D.toLine ≫ (projectiveLine k).hom =
    Spec.map (CommRingCat.ofHom (algebraMap k (D.A i))) := by
  rw [chart_toLine_assoc, projectiveLine.chart_hom, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (MvPolynomial.aeval _).comp_algebraMap)

/-- The intersection of the charts. -/
theorem opensRange_incl_chart : (D.incl 0 ≫ D.chart 0).opensRange =
    (D.chart 0).opensRange ⊓ (D.chart 1).opensRange := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    refine ⟨⟨D.incl 0 z, rfl⟩, D.incl 1 z, ?_⟩
    exact congrArg (fun m : Spec (.of D.L) ⟶ D.glued => m z) (D.incl_chart 1 0)
  · rintro ⟨⟨y, rfl⟩, h⟩
    change D.chart 0 y ∈ (D.chart 1).opensRange at h
    rw [← D.preimage_opensRange] at h
    obtain ⟨z, rfl⟩ := (D.toLine_chart_mem_iff 0 y).1 h
    exact ⟨z, rfl⟩

/-- The charts cover the glued scheme. -/
theorem opensRange_chart_sup : (D.chart 0).opensRange ⊔ (D.chart 1).opensRange = ⊤ :=
  top_le_iff.1 fun x _ => by
    obtain ⟨i, y, rfl⟩ := D.exists_chart_eq x
    fin_cases i
    exacts [.inl ⟨y, rfl⟩, .inr ⟨y, rfl⟩]

/-- **The genus of a glued curve.** -/
theorem finrank_cohomology_glued [IsSeparated D.toLine] [HasDerivedCategory.{w} D.glued.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    Module.finrank k (Scheme.Modules.cohomologyModule (D.toLine ≫ (projectiveLine k).hom)
      (SheafOfModules.unit D.glued.ringCatSheaf) 1) = Module.finrank k
        (D.L ⧸ (LinearMap.range (D.res 0).toLinearMap ⊔ LinearMap.range (D.res 1).toLinearMap)) :=
  have := Scheme.Modules.isSeparated_of_spec (D.toLine ≫ (projectiveLine k).hom)
  finrank_cohomology_one _ D.chart D.chart_toLine_hom D.res (D.incl 0 ≫ D.chart 0)
    (fun i => D.incl_chart i 0) D.opensRange_chart_sup D.opensRange_incl_chart

end LineGluing

end FurtherNotions.StableMap
