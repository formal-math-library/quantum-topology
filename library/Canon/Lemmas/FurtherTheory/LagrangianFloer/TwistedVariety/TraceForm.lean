/-
The symplectic form in the trace coordinates of twisted representations.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Traces

/-!
# The symplectic form in trace coordinates

The form on the twisted representations is invariant under conjugation and has the infinitesimal
conjugations as radical, so it comes from forms on the space of trace coordinates.

## Main results

* `FurtherTheory.LagrangianFloer.exists_traceForm`
-/

open Matrix FarTopology.SkeinFloer CharacterVariety Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {g : ℕ} {y z : SurfaceTuple g}

/-- Conjugation does not change the traces. -/
theorem tupleTraces_conjugation (A : SL(2, ℂ)) (y : SurfaceTuple g) :
    tupleTraces (conjugation A y) = tupleTraces y := by
  funext I
  refine Eq.trans (congrArg Matrix.trace ?_) (trace_conjAction A _)
  show _ = conjHom A _
  rw [orderedProd, orderedProd, map_list_prod, List.map_map]
  rfl

/-- The derivative of the traces along a conjugated vector. -/
theorem fderiv_tupleTraces_conjugation (A : SL(2, ℂ)) (y v : SurfaceTuple g) :
    fderiv ℂ tupleTraces (conjugation A y) (conjugation A v) = fderiv ℂ tupleTraces y v := by
  have h := ((analyticAt_tupleTraces (conjugation A y)).differentiableAt.hasFDerivAt.comp y
    (conjugation (g := g) A).toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq
      (f₁ := tupleTraces) (Eventually.of_forall fun z => (tupleTraces_conjugation A z).symm)
  rw [h.fderiv]
  rfl

/-- **The traces separate the classes of twisted representations.** -/
theorem exists_conjugation_eq (hy : y ∈ twistedRepresentations g)
    (hz : ∀ s, (matrixAt z s).det = 1) (h : tupleTraces y = tupleTraces z) :
    ∃ A : SL(2, ℂ), conjugation A y = z := by
  rw [tupleTraces_eq hy.1, tupleTraces_eq hz] at h
  obtain ⟨A, hA⟩ := exists_conjRep_eq_of_character_eq
    (character_eq_of_traceCoordinates_eq _ (closure_range_rowGenerator g) h)
    (tupleRep_not_exists_eigenvector hy)
  refine ⟨A, ?_⟩
  have h1 := tupleArray_conjRep A (tupleRep hy.1)
  rw [hA] at h1
  simp only [FreeGroup.lift_apply_of] at h1
  exact h1.symm

/-- A bilinear form whose radical contains the kernel of a linear map comes from a form on the
target. -/
theorem exists_pullback_eq {K V : Type*} [AddCommGroup K] [Module ℂ K] [AddCommGroup V]
    [Module ℂ V] (b : LinearMap.BilinForm ℂ K) (hb : b.IsAlt) (L : K →ₗ[ℂ] V)
    (h : ∀ v, L v = 0 → b v = 0) :
    ∃ β : LinearMap.BilinForm ℂ V, β.IsAlt ∧ ∀ v w, β (L v) (L w) = b v w := by
  obtain ⟨r, hr⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨p, hp⟩ := (LinearMap.range L).subtype.exists_leftInverse_of_injective
    (LinearMap.range L).ker_subtype
  let s : V →ₗ[ℂ] K := r ∘ₗ p
  have hs : ∀ v, L (v - s (L v)) = 0 := fun v => by
    have h1 : p (L v) = L.rangeRestrict v := LinearMap.congr_fun hp (L.rangeRestrict v)
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hr (L.rangeRestrict v))
    rw [map_sub, sub_eq_zero]
    show L v = L (r (p (L v)))
    rw [h1]
    exact h2.symm
  refine ⟨b.compl₁₂ s s, fun v => hb _, fun v w => ?_⟩
  have h1 : b v = b (s (L v)) := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (hs v)
  have h2 : b w = b (s (L w)) := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (hs w)
  show b (s (L v)) (s (L w)) = b v w
  rw [← h1, ← hb.neg_eq, ← h2, hb.neg_eq]

/-- **The form in trace coordinates.** -/
theorem exists_traceForm (g : ℕ) : ∃ β : TraceSpace g → LinearMap.BilinForm ℂ (TraceSpace g),
    (∀ t, (β t).IsAlt) ∧ ∀ y ∈ twistedRepresentations g, ∀ v ∈ twistedTangent y,
      ∀ w ∈ twistedTangent y, β (tupleTraces y) (fderiv ℂ tupleTraces y v)
        (fderiv ℂ tupleTraces y w) = twistedCharacterForm g y v w := by
  have key : ∀ t : TraceSpace g, ∃ β : LinearMap.BilinForm ℂ (TraceSpace g), β.IsAlt ∧
      ∀ y ∈ twistedRepresentations g, tupleTraces y = t → ∀ v ∈ twistedTangent y,
        ∀ w ∈ twistedTangent y, β (fderiv ℂ tupleTraces y v) (fderiv ℂ tupleTraces y w) =
          twistedCharacterForm g y v w := by
    intro t
    by_cases ht : ∃ y ∈ twistedRepresentations g, tupleTraces y = t
    · obtain ⟨y, hy, rfl⟩ := ht
      obtain ⟨β, hβ, h⟩ := exists_pullback_eq
        ((twistedCharacterForm g y).compl₁₂ (twistedTangent y).subtype (twistedTangent y).subtype)
        (fun v => twistedCharacterForm_isAlt y _)
        ((fderiv ℂ tupleTraces y).toLinearMap ∘ₗ (twistedTangent y).subtype) fun v hv => by
          obtain ⟨X, hX, hvX⟩ := exists_eq_conjVector_of_fderiv_tupleTraces hy
            (mem_twistedTangent.1 v.2).1 hv
          ext w
          show twistedCharacterForm g y v.1 w.1 = 0
          rw [hvX, twistedCharacterForm_conjVector hy X (mem_twistedTangent.1 w.2).1,
            (mem_twistedTangent.1 w.2).2, map_zero, LinearMap.zero_apply]
      refine ⟨β, hβ, fun z hz hyz v hv w hw => ?_⟩
      obtain ⟨A, rfl⟩ := exists_conjugation_eq hy hz.1 hyz.symm
      have hA : ∀ u : SurfaceTuple g, conjugation A⁻¹ (conjugation A u) = u := fun u => by
        rw [conjugation_conjugation, inv_mul_cancel, conjugation_one]
      have hA' : ∀ u : SurfaceTuple g, conjugation A (conjugation A⁻¹ u) = u := fun u => by
        rw [conjugation_conjugation, mul_inv_cancel, conjugation_one]
      have hv' := conjugation_mem_twistedTangent A⁻¹ hv
      have hw' := conjugation_mem_twistedTangent A⁻¹ hw
      rw [hA] at hv' hw'
      rw [← hA' v, ← hA' w, fderiv_tupleTraces_conjugation, fderiv_tupleTraces_conjugation,
        twistedCharacterForm_conjugation]
      exact h ⟨_, hv'⟩ ⟨_, hw'⟩
    · exact ⟨0, fun v => rfl, fun y hy hyt => absurd ⟨y, hy, hyt⟩ ht⟩
  choose β hβ hβ' using key
  exact ⟨β, hβ, fun y hy v hv w hw => hβ' _ y hy rfl v hv w hw⟩

end FurtherTheory.LagrangianFloer

end
