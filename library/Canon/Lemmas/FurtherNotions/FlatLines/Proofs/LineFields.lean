/-
Covariantly constant sections of the projectivised Verlinde bundle as parallel fields of lines.
-/
import Canon.Lemmas.FurtherNotions.FlatLines.Proofs.Unique

/-!
# Parallel fields of lines

A section of the projectivised Verlinde bundle is a field of lines, one in each fibre of the
Verlinde bundle.  It is covariantly constant exactly when parallel transport for Hitchin's
connection carries its lines to each other.

## Main results

* `FurtherNotions.FlatLines.exists_isCovariantConstant_iff`: the covariantly constant sections are the
  parallel fields of lines.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Submodule
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.FlatLines

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}

/-- Parallel transport along a path carries a value of a covariantly constant section to a multiple
of its value at the end. -/
private theorem exists_smul_apply_one (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (hu : Q.IsProjectiveHitchinConnection k u)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {R : ℝ → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hR : IsParallelAlong Q k u c R) {a : ℂ} (h0 : R 0 = a • S (c 0)) :
    ∃ b : ℂ, b ≠ 0 ∧ R 1 = (a * b) • S (c 1) := by
  have hQ := hasFlatVerlindeBundles hd Q
  have hJ := hQ.differentiableAt
  obtain ⟨R₀, hR₀, hp⟩ := exists_isParallelAlong hu.toIsConnectionForm hJ (hQ.hasSmoothFrames k) hc
    (hS.1 (c 0) (hc.1 0)).1
  obtain ⟨b, hb⟩ := exists_eq_smul_of_isFlatSection hu.toIsConnectionForm hJ (hQ.hasSmoothFrames k)
    hc hS hp hR₀
  have hb0 : b ≠ 0 := fun h => (hS.1 (c 1) (hc.1 1)).2 (by rw [hb, h, zero_smul])
  refine ⟨b⁻¹, inv_ne_zero hb0, ?_⟩
  rw [hb, smul_smul, inv_mul_cancel_right₀ hb0]
  exact eq_of_isParallelAlong hu.toIsConnectionForm hJ (hQ.hasSmoothFrames k) hc hR
    (R' := fun r => a • R₀ r) (fun r hr => ⟨⟨hc.1 r, Submodule.smul_mem _ _ (hp r hr).1.2⟩, fun p =>
      (((hp r hr).2 p).const_mul a).congr_deriv (by simp)⟩) (by simp only [hR₀, h0])

/-- **The covariantly constant sections of the projectivised Verlinde bundle are its parallel
fields of lines.**  Let a line `ℓ h` in the fibre of the Verlinde bundle be given at every point
`h` of Teichmüller space.  These are the lines of a covariantly constant section exactly when
parallel transport for Hitchin's connection along any path carries the line at its start to the
line at its end. -/
theorem exists_isCovariantConstant_iff (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (hu : Q.IsProjectiveHitchinConnection k u)
    {ℓ : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      Submodule ℂ ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hℓ : ∀ h hh, ∃ v ∈ Q.verlindeFibre k h hh, v ≠ 0 ∧ ℓ h = ℂ ∙ v)
    (hsame : ∀ h h', SameMarkedStructure h h' → ℓ h = ℓ h') :
    (∃ S, Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧
        ∀ h, IsTeichmullerPoint h → ℓ h = ℂ ∙ S h) ↔
      ∀ c, IsSmoothMarkingCurve c → ∀ R, IsParallelAlong Q k u c R →
        R 0 ∈ ℓ (c 0) → R 1 ∈ ℓ (c 1) := by
  constructor
  · rintro ⟨S, hS, hl⟩ c hc R hR h0
    rw [hl _ (hc.1 0), mem_span_singleton] at h0
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, -, hb⟩ := exists_smul_apply_one hd hu hS hc hR ha.symm
    rw [hl _ (hc.1 1), hb]
    exact smul_mem _ _ (mem_span_singleton_self _)
  intro H
  by_cases hne : ∃ h : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h
  swap
  · exact ⟨0, ⟨fun h hh => absurd ⟨h, hh⟩ hne, fun h _ hh => absurd ⟨h, hh⟩ hne,
      fun c hc => absurd ⟨_, hc.1 0⟩ hne⟩, fun h hh => absurd ⟨h, hh⟩ hne⟩
  obtain ⟨h₀, hh₀⟩ := hne
  obtain ⟨v, hv, hv0, hl₀⟩ := hℓ h₀ hh₀
  have hQ := hasFlatVerlindeBundles hd Q
  obtain ⟨T, hT, e, -⟩ := hQ.hasSmoothFlatSections hu.hasHeatLaws h₀ hh₀ v hv hv0
  refine ⟨T, hT, fun h hh => ?_⟩
  have hmem {x y} (hxy : SameMarkedStructure x y) : T x ∈ ℓ x ↔ T y ∈ ℓ y := by
    obtain ⟨r, hr⟩ := hT.2.1 x y hxy.1 hxy.2.1 hxy
    have hr0 : r ≠ 0 := fun h0 => (hT.1 y hxy.2.1).2 (by rw [hr, h0, zero_smul])
    rw [hsame x y hxy, hr, smul_mem_iff _ hr0]
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  let c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ) :=
    fun r => C.lift (C.coord h₀ + r • (C.coord h - C.coord h₀))
  have hc : IsSmoothMarkingCurve c := C.isSmoothMarkingCurve_line _ _
  have h0 : SameMarkedStructure (c 0) h₀ := by simpa [c] using C.same_lift_coord h₀ hh₀
  have h1 : SameMarkedStructure (c 1) h := by simpa [c] using C.same_lift_coord h hh
  obtain ⟨R, hR₀, hR⟩ := exists_isParallelAlong hu.toIsConnectionForm hQ.differentiableAt
    (hQ.hasSmoothFrames k) hc (hT.1 (c 0) (hc.1 0)).1
  obtain ⟨b, hb0, hb⟩ := exists_smul_apply_one hd hu hT hc hR (a := 1) (by rw [hR₀, one_smul])
  have hT1 : T h ∈ ℓ h := (hmem h1).1 ((smul_mem_iff _ (by rwa [one_mul])).1 (hb ▸ H c hc R hR
    (hR₀ ▸ (hmem h0).2 (by rw [e, hl₀]; exact mem_span_singleton_self v))))
  obtain ⟨w, -, -, hl⟩ := hℓ h hh
  rw [hl, mem_span_singleton] at hT1
  obtain ⟨r, hr⟩ := hT1
  have hr0 : r ≠ 0 := fun h0 => (hT.1 h hh).2 (by rw [← hr, h0, zero_smul])
  rw [hl, ← hr, span_singleton_smul_eq (IsUnit.mk0 r hr0)]

end FurtherNotions.FlatLines

end
