/-
The classes of flat connections over products with the circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SimplyConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Join.RingSection
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidRing
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# The classes of flat connections over products with the circle

Let flat connections be rigid over two parts of the product of `S` and the circle, the one without
`1` and the one without `-1`.  Then they are non-degenerate, and irreducible over half of the
product.  There are two classes, and the automorphism dual to `S` exchanges them.

## Main results

* `FurtherProofs.Orbifold.Join.isRegular_zero_ring`: they are non-degenerate.
* `FurtherProofs.Orbifold.Join.isIrreducibleOver_ring`: they are irreducible over one half.
* `FurtherProofs.Orbifold.Join.isGaugeEquivalent_ring`: **there are two classes**.
-/

open scoped Manifold ContDiff Quaternion Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

variable {S : Type*} [TopologicalSpace S] [OrbifoldSpace (𝓡 3) (S × Circle)]
  {T : MetricFrame (𝓡 3) (S × Circle) 3} {F : QuaternionBundle T}
  (hR : F.IsRigidRing {p | (p.2 : ℂ) ≠ 1} {p | (p.2 : ℂ) ≠ -1} {p | 0 < (p.2 : ℂ).im}
    {p | (p.2 : ℂ).im < 0})
include hR

/-- **Flat connections over the product with the circle** are non-degenerate. -/
theorem isRegular_zero_ring [T2Space S] [CompactSpace S] [MeasurableSpace (S × Circle)]
    [BorelSpace (S × Circle)] : (0 : SliceTerm F).IsRegular :=
  SliceTerm.isRegular_zero (fun _ hA _ hf h0 hfA => hR.eq_zero (SliceTerm.isCritical_zero_iff.1 hA)
    hf.isSmoothAt h0 hfA) fun _ hA _ ha hd =>
      hR.exists_covForm_eq (SliceTerm.isCritical_zero_iff.1 hA) ha hd

/-- They are irreducible over the upper half of the circle. -/
theorem isIrreducibleOver_ring [MeasurableSpace (S × Circle)] [BorelSpace (S × Circle)]
    {A : S × Circle → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : (0 : SliceTerm F).IsCritical A) :
    F.IsIrreducibleOver {p | 0 < (p.2 : ℂ).im} A := by
  intro f hf x hx
  have h1 : F.IsFlat A := SliceTerm.isCritical_zero_iff.1 hA
  obtain ⟨r, hr⟩ := hR.pos.exists_eq_const (h1.isFlatOver _) fun x hx =>
    ⟨(hf x hx).1, (hf x hx).2.2⟩
  have h2 := (hf x hx).2.1
  rw [hr x hx, Quaternion.re_coe] at h2
  rw [hr x hx, h2, Quaternion.coe_zero]

/-- **There are two classes**, and the automorphism dual to `S` exchanges them. -/
theorem isGaugeEquivalent_ring [T2Space S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [OrbifoldSpace I S] {TS : MetricFrame I S 2} {G : QuaternionBundle TS}
    (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p)
    {ξ : S → ℍ[ℝ]} (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
    {A : S × Circle → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsFlat A)
    {U : S × Circle → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : S × Circle → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : F.IsTurn F U b) (hU : ∀ x q, U x q = ringRotor ξ x * q * (ringRotor ξ x)⁻¹) :
    ¬F.IsGaugeEquivalent (h.carry A) A ∧ ∀ B, F.IsFlat B →
      F.IsGaugeEquivalent B A ∨ F.IsGaugeEquivalent B (h.carry A) := by
  have hs (x : S × Circle) : ringSign x = 1 ∨ ringSign x = -1 :=
    (le_or_gt 0 (x.2 : ℂ).im).imp ringSign_eq_one ringSign_eq_neg_one
  refine hR.isGaugeEquivalent_carry hA h (u := ringRotor ξ)
    (v := fun q => ringSign q • ringRotor ξ q) (fun x hx => ⟨isSmoothAt_ringRotor hF hξ hx,
      norm_ringRotor h1 x, hU x⟩) (fun x hx => ⟨isSmoothAt_ringSign_smul_ringRotor hF hξ hx, ?_,
        fun q => ?_⟩) (fun x hx => ?_) fun x hx => ?_
  · obtain h2 | h2 := hs x <;> simp [h2, norm_ringRotor h1]
  · obtain h2 | h2 := hs x <;> simp [h2, hU, inv_neg]
  · rw [ringSign_eq_one (le_of_lt hx), one_smul]
  · rw [ringSign_eq_neg_one hx, neg_one_smul, neg_neg]

end FurtherProofs.Orbifold.Join
