/-
The tangent vectors of the twisted character variety as cocycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.ChangeGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Unique

/-!
# Tangent vectors as cocycles

Along a holomorphic family `ρ` of twisted representations `dρ ρ⁻¹` is a cocycle with values in the
traceless matrices.  It is a coboundary if and only if the derivative of the classes is zero, and
the symplectic form is the cup product of cocycles, followed by the trace form.

## Main results

* `FurtherNotions.twistedSurfaceForm_eq_of_traceCup`: the cup product.
* `FurtherNotions.mfderiv_classes_eq_zero_iff`: the coboundaries.
-/

open Matrix Filter Topology Manifold
open FarTopology.SkeinFloer hiding Coord
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.Operator

noncomputable section

namespace FurtherNotions

open FurtherTheory.LagrangianFloer

universe u

variable {π : Type u} [Group π] {n : ℕ}

/-- **The form is the cup product**: on the free group the cup product of the cocycles of two
directions is the coboundary of a function, whose value at the loop around the point is the form. -/
theorem twistedSurfaceForm_eq_of_traceCup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : E → π →* SL(2, ℂ)} {x : E} (e : FreeGroup (Fin n ⊕ Fin n) ≃* π)
    (hR : ∀ γ, AnalyticAt ℂ (fun y => (R y γ).1) x)
    (h1 : ∀ y, R y (e (Surface.surfaceRelator n)) = -1) {v w : E} {h : π → ℂ}
    (hh : ∀ γ δ, h (γ * δ) - h γ - h δ =
      traceCup (R x) (familyCocycle R x v) (familyCocycle R x w) γ δ) :
    twistedSurfaceForm (generatorTuple e R) x v w = h (e (Surface.surfaceRelator n)) := by
  have hz : ∀ v, familyCocycle R x v 1 = 0 := fun v =>
    familyCocycle_eq_zero (A := 1) (fun y => map_one _) v
  have h0 : h 1 = 0 := by
    have h2 := hh 1 1
    simp only [traceCup, hz, Matrix.zero_mul, trace_zero, mul_one] at h2
    linear_combination -h2
  rw [twistedSurfaceForm_generatorTuple e hR (H := h)
    (H' := fun γ => (familyCocycle R x v γ * familyCocycle R x w γ).trace - h γ)
    (funext₂ fun γ δ => (hh γ δ).symm) (funext₂ fun γ δ => ?_)]
  · simp only [hz, familyCocycle_eq_zero h1, h0, Matrix.zero_mul, trace_zero]
    ring
  · have hP : (R x γ)⁻¹.1 * (R x γ).1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    have h3 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, ((R x γ).1 * X * (R x γ)⁻¹.1 *
        ((R x γ).1 * Y * (R x γ)⁻¹.1)).trace = (X * Y).trace := fun X Y => by
      rw [show (R x γ).1 * X * (R x γ)⁻¹.1 * ((R x γ).1 * Y * (R x γ)⁻¹.1) =
          (R x γ).1 * (X * ((R x γ)⁻¹.1 * (R x γ).1) * Y * (R x γ)⁻¹.1) by
          simp only [Matrix.mul_assoc], hP, trace_mul_comm, Matrix.mul_one, Matrix.mul_assoc, hP,
        Matrix.mul_one]
    have h4 := hh γ δ
    simp only [traceCup, familyCocycle_mul hR, Matrix.add_mul, Matrix.mul_add, trace_add, h3]
      at h4 ⊢
    rw [trace_mul_comm (familyCocycle R x w γ)]
    linear_combination h4

/-- The traces do not change along an infinitesimal conjugation. -/
theorem fderiv_tupleTraces_conjVector (y : SurfaceTuple n) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.trace = 0) : fderiv ℂ tupleTraces y (conjVector y X) = 0 := by
  obtain ⟨a, rfl⟩ := exists_slMatrix_eq hX
  obtain ⟨L, hL, hLa⟩ := hasFDerivAt_conjugation_conjugator y
  have h0 : conjugation (conjugator 0) y = y := by rw [conjugator_zero, conjugation_one]
  have h1 : HasFDerivAt tupleTraces (fderiv ℂ tupleTraces y) (conjugation (conjugator 0) y) := by
    rw [h0]
    exact (analyticAt_tupleTraces y).differentiableAt.hasFDerivAt
  have h2 := h1.comp 0 hL
  have h3 := h2.unique ((hasFDerivAt_const (tupleTraces y) _).congr_of_eventuallyEq
    (Eventually.of_forall fun a => tupleTraces_conjugation _ y))
  rw [← hLa]
  exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] TraceSpace n => L a) h3

/-- The derivative of a family of representations is an infinitesimal conjugation if and only if the
cocycle is a coboundary. -/
theorem fderiv_eq_conjVector_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {e : FreeGroup (Fin n ⊕ Fin n) ≃* π} {ρ : E → TwistedRep e} {t : E}
    (hρ : AnalyticAt ℂ (fun t => (ρ t).matrices) t) (v : E) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℂ (fun t => (ρ t).matrices) t v = conjVector (ρ t).matrices X ↔
      ∀ γ, familyCocycle (fun t => (ρ t).1) t v γ = X - ((ρ t).1 γ).1 * X * ((ρ t).1 γ)⁻¹.1 := by
  have hR := analyticAt_apply (R := fun t => (ρ t).1) e hρ
  have hs : ∀ s, familyCocycle (fun t => (ρ t).1) t v (e (.of s)) =
      letterVariation (ρ t).matrices (fderiv ℂ (fun t => (ρ t).matrices) t v) s := fun s => by
    have h : HasFDerivAt (fun t => ((ρ t).1 (e (.of s))).1) _ t := arrayToMatrix.hasFDerivAt.comp t
      (hasFDerivAt_pi'.1 hρ.differentiableAt.hasFDerivAt s)
    exact congrArg (fun L : E →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ =>
      L v * ((ρ t).1 (e (.of s))).1.adjugate) h.fderiv
  have hc : ∀ s, letterVariation (ρ t).matrices (conjVector (ρ t).matrices X) s =
      X - ((ρ t).1 (e (.of s))).1 * X * ((ρ t).1 (e (.of s)))⁻¹.1 := fun s =>
    letterVariation_conjVector (ρ t).matrices_mem.1 X s
  have hA : ∀ γ (M : Matrix (Fin 2) (Fin 2) ℂ), ((ρ t).1 γ).1 * M * ((ρ t).1 γ)⁻¹.1 =
      conjAction ((ρ t).1 γ) M := fun γ M => by rw [conjAction_apply, SpecialLinearGroup.coe_inv]
  have h1 : familyCocycle (fun t => (ρ t).1) t v 1 = 0 :=
    familyCocycle_eq_zero (A := 1) (fun t => map_one _) v
  simp only [hA] at hc ⊢
  refine ⟨fun h γ => ?_, fun h => funext fun s => ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective γ
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, h1, map_one, map_one, Module.End.one_apply, sub_self]
    | of s => rw [hs, h, hc]
    | inv_of s h =>
      have h2 := familyCocycle_mul hR v (e (.of s))⁻¹ (e (.of s))
      rw [inv_mul_cancel, h1, h, hA, map_sub, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        inv_mul_cancel, map_one, map_one, Module.End.one_apply] at h2
      rw [map_inv, ← sub_eq_zero, h2]
      abel
    | mul a b ha hb =>
      rw [map_mul, familyCocycle_mul hR, ha, hb, hA, map_sub, map_mul, map_mul,
        Module.End.mul_apply]
      abel
  · have h2 := congrArg (fun M => M * matrixAt (ρ t).matrices s)
      ((hs s).symm.trans ((h _).trans (hc s).symm))
    simp only [letterVariation, Matrix.mul_assoc, adjugate_mul, (ρ t).matrices_mem.1 s, one_smul,
      Matrix.mul_one] at h2
    exact Matrix.of.injective h2

/-- **The derivative of the classes is zero if and only if the cocycle is a coboundary.** -/
theorem mfderiv_classes_eq_zero_iff {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M]
    [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M]
    {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}
    {c : TwistedRep e → M} (hc : IsTwistedCharacterVariety σ c) {m : ℕ}
    {ρ : Coord m → TwistedRep e} {t : Coord m}
    (hρ : ContDiffAt ℂ ω (fun t => (ρ t).matrices) t) (v : Coord m) :
    mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => c (ρ t)) t v = 0 ↔
      ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ ∀ γ,
        familyCocycle (fun t => (ρ t).1) t v γ = X - ((ρ t).1 γ).1 * X * ((ρ t).1 γ)⁻¹.1 := by
  simp only [← fderiv_eq_conjVector_iff hρ.analyticAt]
  obtain ⟨ψ, hψ, h0, hψt, hψs⟩ := exists_symplecticFamily (ρ t).matrices_mem
  choose q hq using fun u => TwistedRep.exists_matrices_eq e (hψt u)
  have hqf : (fun u => (q u).matrices) = ψ := funext hq
  have hl := isLocalDiffeomorphAt_classes hc (r := q) (hqf ▸ hψ) (hqf ▸ hψs)
  have hx : c (ρ t) = c (q 0) := (hc.2.1 _ _).2 ⟨1, TwistedRep.conjugation_matrices_eq_iff.1 (by
    rw [conjugation_one, hq, h0])⟩
  -- The family in the coordinates of the slice.
  let h : Coord m → Coord (n * 3 + n * 3) := fun s => hl.localInverse (c (ρ s))
  have ht : h t = 0 := (congrArg _ hx).trans (hl.localInverse_left_inv hl.localInverse_mem_target)
  have hcρ := (hc.2.2 m ρ t hρ).1
  have hh : DifferentiableAt ℂ h t :=
    (hl.localInverse_contMDiffAt.comp_of_eq hcρ hx).contDiffAt.differentiableAt (by simp)
  have he : ∀ᶠ s in 𝓝 t, c (ρ s) = c (q (h s)) := by
    have h1 : Tendsto (fun s => c (ρ s)) (𝓝 t) (𝓝 (c (q 0))) := hx ▸ hcρ.continuousAt
    filter_upwards [h1.eventually hl.localInverse_eventuallyEq_right] with s hs
    exact hs.symm
  have h1 : mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => c (ρ t)) t v = 0 ↔
      fderiv ℂ h t v = 0 := by
    let D : Coord (n * 3 + n * 3) →L[ℂ] Coord (n * 3) × Coord (n * 3) := mfderiv
      𝓘(ℂ, Coord (n * 3 + n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun u => c (q u)) 0
    have h2 : HasMFDerivAt 𝓘(ℂ, Coord (n * 3 + n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
        (fun u => c (q u)) (h t) D := by
      rw [ht]
      exact (hl.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [((h2.comp t hh.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq he).mfderiv]
    exact map_eq_zero_iff D (hl.mfderivToContinuousLinearEquiv (by simp)).injective
  have h2 : fderiv ℂ tupleTraces (ρ t).matrices (fderiv ℂ (fun t => (ρ t).matrices) t v) =
      fderiv ℂ tupleTraces (ρ t).matrices (fderiv ℂ ψ 0 (fderiv ℂ h t v)) := by
    have h3 : (fun s => tupleTraces (ρ s).matrices) =ᶠ[𝓝 t] fun s => tupleTraces (ψ (h s)) := by
      filter_upwards [he] with s hs
      obtain ⟨A, hA⟩ := (hc.2.1 _ _).1 hs
      rw [← hq, ← TwistedRep.conjugation_matrices_eq_iff.2 hA, tupleTraces_conjugation]
    have h4 : HasFDerivAt ψ (fderiv ℂ ψ 0) (h t) := ht ▸ hψ.differentiableAt.hasFDerivAt
    have h5 : HasFDerivAt tupleTraces (fderiv ℂ tupleTraces (ρ t).matrices) (ψ (h t)) := by
      rw [ht, h0]
      exact (analyticAt_tupleTraces _).differentiableAt.hasFDerivAt
    rw [← fderiv_tupleTraces_comp hρ.analyticAt, h3.fderiv_eq]
    exact congrArg (fun L : Coord m →L[ℂ] TraceSpace (n + 1) => L v)
      (h5.comp t (h4.comp t hh.hasFDerivAt)).fderiv
  have hT := fderiv_mem_twistedTangent hρ.analyticAt
    (Eventually.of_forall fun t => (ρ t).matrices_mem) v
  rw [h1]
  refine ⟨fun hv => exists_eq_conjVector_of_fderiv_tupleTraces (ρ t).matrices_mem
    (mem_twistedTangent.1 hT).1 (by rw [h2, hv, map_zero, map_zero]), fun ⟨X, hX, hv⟩ => ?_⟩
  rw [hv, fderiv_tupleTraces_conjVector _ hX, ← h0] at h2
  have hψT := fderiv_mem_twistedTangent hψ (Eventually.of_forall hψt)
  obtain ⟨Y, -, hY⟩ := exists_eq_conjVector_of_fderiv_tupleTraces (hψt 0)
    (mem_twistedTangent.1 (hψT _)).1 h2.symm
  refine hψs _ fun w => ?_
  rw [twistedSurfaceForm, LinearMap.compl₁₂_apply]
  refine (congrArg (fun a => twistedCharacterForm (n + 1) (ψ 0) a (fderiv ℂ ψ 0 w)) hY).trans ?_
  rw [twistedCharacterForm_conjVector (hψt 0) Y (mem_twistedTangent.1 (hψT w)).1,
    (mem_twistedTangent.1 (hψT w)).2, map_zero, LinearMap.zero_apply]

end FurtherNotions

end
