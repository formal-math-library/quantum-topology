/-
The signature of a pointed triple as a Maslov index, without a class of triangles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.NullBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleClasses

/-!
# The relations among the circles of a triple

The boundaries of the triply periodic domains of a pointed triple are the integral relations among
the classes of its circles.  So they span the real relations, and the signature of the triple is
minus the Maslov index of the spans of its three systems.

## Main results

* `FloerTheory.AbsoluteGrading.haveBoundaryRelations_of_isPointedTriple`: the relations.
* `FloerTheory.AbsoluteGrading.isTripleSignature_iff_eq_neg_maslovIndexB_systemSpan`: the signature.
-/

open scoped Manifold ContDiff
open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  LinearMap.BilinForm Matrix

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- **Boundaries give all relations** among the classes of the circles of a pointed triple. -/
theorem haveBoundaryRelations_of_isPointedTriple (hT : IsPointedTriple a b c z) :
    HaveBoundaryRelations a b c z (fun i => circleClass ℝ (circleMap (hT.2.1.1 i)))
      (fun i => circleClass ℝ (circleMap (hT.2.2.1.1 i)))
      (fun i => circleClass ℝ (circleMap (hT.2.2.2.1.1 i))) := by
  classical
  refine ⟨fun P ja jb jc hP => LinearMap.ext fun u => ?_, fun r s t hrst => ?_⟩
  · have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) u
    simp only [LinearMap.add_apply, sum_smul_circleClass_apply, LinearMap.zero_apply] at h ⊢
    exact_mod_cast h
  obtain ⟨hfin, -, -⟩ := hT.1.finrank_H1
  obtain ⟨n, gen, hgen⟩ := Module.Finite.exists_fin (R := ℤ) (M := H1 S)
  let D : Fin d ⊕ Fin d ⊕ Fin d → (H1 S →ₗ[ℤ] ℤ) :=
    Sum.elim (fun i => degree (circleMap (hT.2.1.1 i)))
      (Sum.elim (fun i => degree (circleMap (hT.2.2.1.1 i)))
        fun i => degree (circleMap (hT.2.2.2.1.1 i)))
  let A : Matrix (Fin n) (Fin d ⊕ Fin d ⊕ Fin d) ℤ := Matrix.of fun k i => D i (gen k)
  have hA : A.map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim r (Sum.elim s t) = 0 := funext fun k => by
    have h := LinearMap.congr_fun hrst (gen k)
    simp [LinearMap.sum_apply] at h
    simp [A, D, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm _ (r _), mul_comm _ (s _),
      mul_comm _ (t _), ← add_assoc]
    exact h
  let p : (Fin d ⊕ Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inl)).prod (LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inr))
  rw [show (s, t) = p (Sum.elim r (Sum.elim s t)) from rfl]
  refine (Submodule.span_mono ?_) (Submodule.apply_mem_span_image_of_mem_span p
    (mem_span_intCast_of_mulVec_eq_zero A hA))
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  obtain ⟨P, hP⟩ := exists_periodicBoundary hT (ja := fun i => m (Sum.inl i))
    (jb := fun i => m (Sum.inr (Sum.inl i))) (jc := fun i => m (Sum.inr (Sum.inr i))) (by
      refine LinearMap.ext_on_range hgen fun k => ?_
      have h := congrFun (show A *ᵥ m = 0 from hm) k
      simpa [A, D, circleSum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm,
        LinearMap.sum_apply, add_assoc] using h)
  exact ⟨P, _, _, _, hP, rfl⟩

/-- **The signature of a pointed triple** is minus the Maslov index of the spans of the classes of
its three systems. -/
theorem isTripleSignature_iff_eq_neg_maslovIndexB_systemSpan [CompactSpace S]
    [FiniteDimensional ℝ (H1 S →ₗ[ℤ] ℝ)] {Q : LinearMap.BilinForm ℝ (H1 S →ₗ[ℤ] ℝ)}
    (hQ : IsIntersectionForm ℝ Q) (halt : Q.IsAlt) (hT : IsPointedTriple a b c z) {σ : ℤ} :
    IsTripleSignature a b c z σ ↔
      σ = -maslovIndexB Q (systemSpan ℝ hT.2.1) (systemSpan ℝ hT.2.2.1)
        (systemSpan ℝ hT.2.2.2.1) := by
  have : Nonempty S := ⟨z⟩
  obtain ⟨-, ha, hb, hc, -, -, hbc, -⟩ := id hT
  have hiso : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) i j,
      Q (circleClass ℝ (circleMap (hg.1 i))) (circleClass ℝ (circleMap (hg.1 j))) = 0 :=
    fun hg i j => hQ.systemSpan_isotropic hg _ (Submodule.subset_span ⟨i, rfl⟩) _
      (Submodule.subset_span ⟨j, rfl⟩)
  exact isTripleSignature_iff_eq_neg_maslovIndexB hT halt (hiso ha) (hiso hb) (hiso hc)
    (fun i j => hQ.apply_eq_algebraicIntersection (hb.1 i) (hc.1 j) (hbc i j))
    (haveBoundaryRelations_of_isPointedTriple hT)

end FloerTheory.AbsoluteGrading
