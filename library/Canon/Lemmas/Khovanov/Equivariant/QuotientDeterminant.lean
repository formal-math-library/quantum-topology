/-
The quotient bundle along the map that sends a vector to its line.
-/
import Canon.Lemmas.Khovanov.Equivariant.PuncturedPlane
import Canon.Lemmas.Khovanov.Equivariant.QuotientComplement

/-!
# The quotient bundle over the punctured plane

Over the line of a non-zero vector `v` the quotient `ℂ²/L` is spanned by the class of the vector
orthogonal to `v`, on which a unitary matrix acts through its determinant.  So along `v ↦ [v]` the
Euler class of the quotient pulls back to the Euler class of the determinant.

## Main results

* `KhovanovB.map_lineOf_quotientEuler`.
-/

open AlgebraicTopology MulAction Topology Bundle BorelChart OpenCochains Set
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

attribute [local instance] GVectorBundle.lineQuotientTopology GVectorBundle.lineQuotientAction

/-- The orthogonal vector has a class other than zero modulo the line of a vector. -/
theorem quotientMk_perp_ne_zero (v : puncturedPlane) :
    (Submodule.Quotient.mk (perp v : Fin 2 → ℂ) :
      (GVectorBundle.tautologicalQuotient 1).Fiber (lineOf v)) ≠ 0 := fun h => by
  refine (perp v).2 (Submodule.disjoint_def.1 (isCompl_submodule_flip (lineOf v)).disjoint _
    ((Submodule.Quotient.mk_eq_zero _).1 h) ?_)
  rw [flip_lineOf]
  exact Submodule.mem_span_singleton_self (perp v : Fin 2 → ℂ)

/-- A number times the orthogonal vector, modulo the line of a vector, as a map of the line of the
determinant to the quotient bundle. -/
noncomputable def detToQuotient :
    C(TotalSpace ℂ (detBundle puncturedPlane).Fiber,
      TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber) :=
  ⟨fun z => GVectorBundle.quotientPoint
      (lineOf z.proj, (z.snd : Fin 1 → ℂ) 0 • (perp z.proj : Fin 2 → ℂ)), by
    have hz := continuous_detCoord
    exact GVectorBundle.isOpenQuotientMap_quotientPoint.continuous.comp
      ((lineOf.continuous.comp (continuous_fst.comp hz)).prodMk
        (((continuous_apply 0).comp (continuous_snd.comp hz)).smul
          (continuous_subtype_val.comp (perp.continuous.comp (continuous_fst.comp hz)))))⟩

/-- The map is equivariant. -/
theorem detToQuotient_smul (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (z : TotalSpace ℂ (detBundle puncturedPlane).Fiber) :
    detToQuotient (g • z) = g • detToQuotient z := by
  show GVectorBundle.quotientPoint (lineOf (g • z.proj),
      (g.1.det * (z.snd : Fin 1 → ℂ) 0) • (perp (g • z.proj) : Fin 2 → ℂ)) =
    GVectorBundle.quotientPoint (g • lineOf z.proj,
      g • ((z.snd : Fin 1 → ℂ) 0 • (perp z.proj : Fin 2 → ℂ)))
  rw [lineOf_smul, smul_smul_perp]

/-- The map is linear and injective on each fibre. -/
theorem isFibrewise_detToQuotient :
    LineAtlas.IsFibrewise quotientCover.atlas (detCover puncturedPlane).atlas detToQuotient :=
  fun i x => by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (quotientCover.cover.symm ▸ mem_univ (lineOf x.1) :
    lineOf x.1 ∈ ⋃ k, (quotientCover.triv k).baseSet)
  obtain ⟨g, hg, h⟩ := quotientCover.exists_fibre_smul k ⟨_, hk⟩ (quotientMk_perp_ne_zero x.1)
  exact ⟨k, ⟨_, hk⟩, g, hg, ContinuousMap.ext fun t => (h t).symm⟩

/-- Points off the zero section go off the zero section. -/
theorem mapsTo_detToQuotient :
    MapsTo detToQuotient {z | z.snd ≠ 0} {z | z.snd ≠ 0} := fun z hz h =>
  (smul_ne_zero (fun h0 => hz (funext fun l => by
      rw [Subsingleton.elim l 0]
      exact h0)) (quotientMk_perp_ne_zero z.proj) :
    (z.snd : Fin 1 → ℂ) 0 • (Submodule.Quotient.mk (perp z.proj : Fin 2 → ℂ) :
      (GVectorBundle.tautologicalQuotient 1).Fiber (lineOf z.proj)) ≠ 0) h

/-- Over the line of a vector the quotient is the determinant. -/
theorem map_lineOf_quotientEuler :
    singularCohomologyB.map ℤ ℤ 2 (mapSpace lineOf lineOf_smul) quotientEuler =
      detEuler puncturedPlane :=
  BorelChart.map_euler (GVectorBundle.tautologicalQuotient 1).projMap_smul LineCover.smul_mem_iff
    quotientCover.isLinear_atlas (detBundle puncturedPlane).projMap_smul LineCover.smul_mem_iff
    (detCover puncturedPlane).isLinear_atlas isFibrewise_detToQuotient detToQuotient_smul
    mapsTo_detToQuotient lineOf_smul fun _ => rfl

end KhovanovB
