/-
The flat sections of the projectivised Verlinde bundle are the lines of each of its fibres.
-/
import Canon.QuantumRep.SUn.Representation.Proofs.FlatBundles

/-!
# Flat sections are the lines of a fibre

For coprime rank and degree, and for `(g, n, d) = (2, 2, 0)`, Hitchin's connection is projectively
flat, and exactly one flat section of the projectivised Verlinde bundle passes through every
non-zero vector of every fibre.  So the flat sections are the projective space of the fibre, which
is finite dimensional.

## Main results

* `FurtherNotions.FlatLines.existsUnique_isValueAt`: exactly one flat section through every vector.
-/

open FlatConnection FurtherTheory.Faithful QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.FlatLines

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}

/-- Flat families that are proportional at one point of Teichmüller space are proportional at all of
them. -/
theorem exists_eq_smul (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (hu : Q.IsProjectiveHitchinConnection k u)
    {T T' : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hT : Q.IsCovariantConstant k u hu.toIsHitchinOperator T)
    (hT' : Q.IsCovariantConstant k u hu.toIsHitchinOperator T')
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (h₀ : ∃ a : ℂ, T' h = a • T h) {h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh' : IsTeichmullerPoint h') : ∃ a : ℂ, T' h' = a • T h' := by
  have hQ := hasFlatVerlindeBundles hd Q
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  let c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ) :=
    fun r => C.lift (C.coord h + r • (C.coord h' - C.coord h))
  have hc : IsSmoothMarkingCurve c := C.isSmoothMarkingCurve_line _ _
  have h0 : SameMarkedStructure (c 0) h := by simpa [c] using C.same_lift_coord h hh
  have h1 : SameMarkedStructure (c 1) h' := by simpa [c] using C.same_lift_coord h' hh'
  have hsame : ∀ {a b}, SameMarkedStructure a b → ((∃ r : ℂ, T' a = r • T a) ↔
      ∃ r : ℂ, T' b = r • T b) := fun {a b} e => by
    obtain ⟨r, hr⟩ := hT.2.1 a b e.1 e.2.1 e
    obtain ⟨r', hr'⟩ := hT'.2.1 a b e.1 e.2.1 e
    have hr0 : r ≠ 0 := fun h0 => (hT.1 b e.2.1).2 (by rw [hr, h0, zero_smul])
    have hr0' : r' ≠ 0 := fun h0 => (hT'.1 b e.2.1).2 (by rw [hr', h0, zero_smul])
    rw [hr, hr']
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨r' * x * r⁻¹, by rw [hx, smul_smul, smul_smul, inv_mul_cancel_right₀ hr0]⟩
    · rintro ⟨x, hx⟩
      exact ⟨r'⁻¹ * x * r, by rw [mul_assoc, mul_smul, mul_smul, ← hx, inv_smul_smul₀ hr0']⟩
  obtain ⟨a, ha⟩ := (hsame h0).2 h₀
  rw [← hsame h1]
  have hJ := hQ.differentiableAt
  obtain ⟨R, hR₀, hR⟩ := exists_isParallelAlong hu.toIsConnectionForm hJ (hQ.hasSmoothFrames k) hc
    (hT.1 (c 0) (hc.1 0)).1
  obtain ⟨b, hb⟩ := exists_eq_smul_of_isFlatSection hu.toIsConnectionForm hJ
    (hQ.hasSmoothFrames k) hc hT hR hR₀
  obtain ⟨b', hb'⟩ := exists_eq_smul_of_isFlatSection hu.toIsConnectionForm hJ
    (hQ.hasSmoothFrames k) hc hT' (R := fun r => a • R r)
    (fun r hr => ⟨⟨hc.1 r, Submodule.smul_mem _ _ (hR r hr).1.2⟩, fun p =>
      (((hR r hr).2 p).const_mul a).congr_deriv (by simp)⟩) (by simp only [hR₀, ha])
  have hb0 : b ≠ 0 := fun h0 => (hT.1 (c 1) (hc.1 1)).2 (by rw [hb, h0, zero_smul])
  exact ⟨b' * a * b⁻¹, by rw [hb', hb, smul_smul, smul_smul, inv_mul_cancel_right₀ hb0]⟩

/-- **Exactly one flat section passes through every non-zero vector** of every fibre of the Verlinde
bundle: the flat sections of the projectivised bundle are the lines of the fibre. -/
theorem existsUnique_isValueAt (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (hu : Q.IsProjectiveHitchinConnection k u) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {v : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hv : v ∈ Q.verlindeFibre k h hh) (hne : v ≠ 0) :
    ∃! x : Q.FlatProjectiveSection k u hu, Q.IsValueAt k u hu h x v := by
  obtain ⟨T, hT, e, -⟩ :=
    (hasFlatVerlindeBundles hd Q).hasSmoothFlatSections hu.hasHeatLaws h hh v hv hne
  refine ⟨Quotient.mk _ ⟨T, hT⟩, ⟨⟨T, hT⟩, rfl, e⟩, ?_⟩
  rintro _ ⟨T', rfl, e'⟩
  exact Quotient.sound fun h' hh' =>
    exists_eq_smul hd hu T'.2 hT hh ⟨1, by rw [e, e', one_smul]⟩ hh'

end FurtherNotions.FlatLines

end
