/-
The surface and the sheet of a cobordism are thin.
-/
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeThin
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric

/-!
# Surfaces and sheets are thin

A cobordism between links is a surface in `ℝ × S³` with a sheet, another surface whose boundary lies
on it.  In the orbifold of a metric with cone angle `π` along the surface both have codimension two,
so they are thin.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.isThin`.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton Manifold
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

attribute [local instance] fact_finrank_four

variable {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **The surface and the sheet** of a cobordism are thin in its orbifold. -/
theorem IsStructureOf.isThin (hD : IsStructureOf D S G) (hP : IsSheet S P)
    (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4) :
    InstantonKnot.IsThin T.cover ((proj : _ → ConeManifold D) ⁻¹'
      {q | (q.1, toQuaternion q.2) ∈ S ∪ P}) := by
  let e := Quaternion.linearIsometryEquivTuple
  let f (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ × ℍ[ℝ] := (q.1, toQuaternion q.2)
  have hf : Continuous f := continuous_fst.prodMk
    (e.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have h := ConeManifold.isThin T (G := ℝ × ℝ) (by simp) (hP.1.preimage hf) fun q hq _ => ?_
  · refine (congrArg (InstantonKnot.IsThin T.cover) (congrArg _ (Set.ext fun q => ?_))).mp h
    exact or_congr_left (hD.mem_zeros_iff q)
  obtain ⟨φ, U, ε, -, hU, hqU, hφ, -, -, -, h⟩ := hP.2.2 _ hq
  have hPU : P ∩ U ⊆ range φ := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.trans_subset (inter_subset_left.trans
      (image_subset_range _ _))
  have hφ1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun v => (φ v).1 := hφ.fst.contMDiff
  have hφ2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun v => e (φ v).2 :=
    (e.toContinuousLinearEquiv.contDiff.comp hφ.snd).contMDiff
  refine ⟨_, hf.continuousAt (hU.mem_nhds hqU),
    fun v => ((φ v).1, SphereCone.radial q.2 (e (φ v).2)), {v | e (φ v).2 ≠ 0},
    isOpen_ne.preimage hφ2.continuous,
    (hφ1.contMDiffOn.prodMk ((SphereCone.contMDiffOn_radial q.2).comp hφ2.contMDiffOn
      fun _ hv => hv)).of_le (by simp), fun z hz => ?_⟩
  obtain ⟨v, hv⟩ := hPU hz
  have h1 : e (φ v).2 = z.2 := (congrArg (fun p => e p.2) hv).trans (e.apply_symm_apply _)
  exact ⟨v, fun h0 => ne_zero_of_mem_unit_sphere z.2 (h1.symm.trans h0),
    Prod.ext (congrArg Prod.fst hv : (φ v).1 = z.1)
      ((congrArg (SphereCone.radial q.2) h1).trans (SphereCone.radial_coe _ _))⟩

end FurtherProofs.Orbifold
