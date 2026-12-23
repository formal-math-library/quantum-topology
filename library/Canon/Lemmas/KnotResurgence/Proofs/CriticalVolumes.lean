/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.KnotResurgence.OtherFlattening
import Canon.Lemmas.Supplements.KnotResurgence.TurnedLeadingValue
import Canon.Lemmas.KnotResurgence.GaussianExpansion
import Canon.Lemmas.KnotResurgence.Proofs.PrintedVolumes

/-!
# Complex volumes as critical values of the state integral

The complex volumes at the Galois conjugates of a solution are the values at its critical points of
the leading exponent in the integrand of the state integral.  They do not depend on the flattening
and the quad types with which the integral is written.

## Main results

* `Supplements.isComplexVolumeLift_iff_criticalValue`: the critical values.
* `Supplements.isComplexVolumeLift_withFlattening_iff`: another flattening.
* `Supplements.isComplexVolumeLift_withQuadTypes_iff`: other quad types.
-/

noncomputable section

open Complex Matrix NeumannZagierDatum

open scoped ComplexConjugate Real

namespace Supplements

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}

/-- **The complex volumes are the critical values of the state integral.**  With `b = B⁻¹ ν` and
`Q = B⁻¹ A` the integrand of Dimofte and Garoufalidis is the exponential of `W₀(Z) / ħ + ⋯`.  At the
critical points `Z` over the Galois conjugates of the solution the values of `W₀` are the complex
conjugates of the volumes, up to multiples of `4 π²` and one multiple of `π² / 6` for all. -/
theorem isComplexVolumeLift_iff_criticalValue (hB : D.B.det ≠ 0) {V : D.galoisOrbit → ℂ}
    {b f : ι → ℂ} {Q : Matrix ι ι ℂ} {W₀ : (ι → ℂ) → (ι → ℂ) → ℂ}
    (hb : b = (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) (hf : ∀ j, f j = D.f j)
    (hQ : Q = (D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ))
    (hW₀ : ∀ Z Z'', W₀ Z Z'' = -(π ^ 2 / 2) * (f ⬝ᵥ b) - π * I * (Z ⬝ᵥ b) + Z ⬝ᵥ Q *ᵥ Z / 2 +
      ∑ j, (dilog (exp (-Z j)) + (Z'' j - log (1 - exp (-Z j))) * Z j)) :
    IsComplexVolumeLift D V ↔ ∃ m : ℤ, ∀ p : D.galoisOrbit, ∃ (Z Z'' : ι → ℂ) (k : ℤ),
      (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ∧
      -(π * I : ℂ) • b + Q *ᵥ Z + Z'' = 0 ∧
      conj (V p) = W₀ Z Z'' + m * (π ^ 2 / 6 : ℝ) + 4 * π ^ 2 * k := by
  obtain rfl : f = fun j => (D.f j : ℂ) := funext hf
  obtain rfl : b = D.linearPart := hb
  obtain rfl : Q = D.quadraticMatrix := hQ
  let l : ℤ := ∑ j, D.f j * D.f'' j
  have key (m : ℤ) (p : D.galoisOrbit) (σ : ℂ →+* ℂ) (hσ : ∀ t, (p : ι → ℂ) t = σ (D.z t)) :
      (∃ k : ℤ, (D.conjugate σ).IsLeadingValue m (conj (V p) + 4 * π ^ 2 * k)) ↔
      ∃ (Z Z'' : ι → ℂ) (k : ℤ),
        (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ∧
        -(π * I : ℂ) • D.linearPart + D.quadraticMatrix *ᵥ Z + Z'' = 0 ∧
        conj (V p) = W₀ Z Z'' + (m - 3 * l : ℤ) * (π ^ 2 / 6 : ℝ) + 4 * π ^ 2 * k := by
    let D' := D.conjugate σ
    have hz (Z Z'' : ι → ℂ) :
        (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ↔
          ∀ j, exp (Z j) = D'.z j ∧ exp (Z'' j) = 1 - 1 / D'.z j := by
      refine forall_congr' fun j => ?_
      rw [hσ j]
      refine and_congr_right fun h => ?_
      rw [exp_neg, h, one_div]
      rfl
    have hs (Z Z'' : ι → ℂ) : -(π * I : ℂ) • D.linearPart + D.quadraticMatrix *ᵥ Z + Z'' = 0 ↔
        ∀ i, ∑ j, ((D'.A i j : ℂ) * Z j + (D'.B i j : ℂ) * Z'' j) = π * I * D'.ν i := by
      rw [← stationary_iff (D := D') hB, add_assoc, neg_smul, neg_add_eq_zero, eq_comm]
      rfl
    have hW {Z Z'' : ι → ℂ} (h : ∀ j, exp (Z j) = D'.z j ∧ exp (Z'' j) = 1 - 1 / D'.z j)
        (h' : ∀ i, ∑ j, ((D'.A i j : ℂ) * Z j + (D'.B i j : ℂ) * Z'' j) = π * I * D'.ν i) :
        W₀ Z Z'' = ∑ j, (dilog (1 / D'.z j) + (Z'' j - log (1 - 1 / D'.z j)) * Z j -
          (Z j - π * I * D'.f j) * (Z'' j + π * I * D'.f'' j) / 2) + π ^ 2 / 2 * (l : ℂ) := by
      have e (j) : exp (-Z j) = 1 / D'.z j := by rw [exp_neg, (h j).1, one_div]
      rw [hW₀]
      simp only [e]
      exact leadingExponent_eq (D := D') hB ((stationary_iff (D := D') hB).2 h') _
    constructor
    · rintro ⟨k, Z, Z'', h, h', hV⟩
      refine ⟨Z, Z'', -k, (hz Z Z'').2 h, (hs Z Z'').2 h', ?_⟩
      rw [hW h h']
      push_cast at hV ⊢
      linear_combination hV
    · rintro ⟨Z, Z'', k, h, h', hV⟩
      rw [hz] at h
      rw [hs] at h'
      refine ⟨-k, Z, Z'', h, h', ?_⟩
      rw [hW h h'] at hV
      push_cast at hV ⊢
      linear_combination hV
  rw [isComplexVolumeLift_iff_printed]
  constructor
  · rintro ⟨m, h⟩
    refine ⟨m - 3 * l, fun p => ?_⟩
    obtain ⟨σ, hσ⟩ := p.2
    exact (key m p σ hσ).1 (h p σ hσ)
  · rintro ⟨m, h⟩
    refine ⟨m + 3 * l, fun p σ hσ => (key _ p σ hσ).2 ?_⟩
    rw [add_sub_cancel_right]
    exact h p

/-- **The complex volumes do not depend on the flattening** of the datum. -/
theorem isComplexVolumeLift_withFlattening_iff {f f'' : ι → ℤ}
    (h : D.A.mulVec f + D.B.mulVec f'' = D.ν) {V : D.galoisOrbit → ℂ} :
    IsComplexVolumeLift (NeumannZagierDatum.withFlattening D h) V ↔ IsComplexVolumeLift D V := by
  have key (σ : ℂ →+* ℂ) (m : ℤ) (v : ℂ) :
      ((NeumannZagierDatum.withFlattening D h).conjugate σ).IsLeadingValue m v ↔
        (D.conjugate σ).IsLeadingValue (m - 3 * ∑ j, (f j - D.f j) * (D.f'' j + f'' j)) v :=
    NeumannZagierDatum.isLeadingValue_withFlattening_iff (D.conjugate σ) h
  refine (Equiv.subRight (3 * ∑ j, (f j - D.f j) * (D.f'' j + f'' j))).exists_congr fun m => ?_
  exact forall₃_congr fun p σ _ => exists_congr fun k => key σ m _

open FurtherTheory.QuadType in
/-- **The complex volumes do not depend on the quad types** of the datum.  With other quad types the
conjugates of the solution have `1 - 1 / z` in place of `z` for the tetrahedra of a set `s`. -/
theorem isComplexVolumeLift_withQuadTypes_iff (s : Finset ι) {V : D.galoisOrbit → ℂ}
    {W : (withQuadTypes D s).galoisOrbit → ℂ}
    (h : ∀ (p : D.galoisOrbit) (q : (withQuadTypes D s).galoisOrbit),
      (∀ j, (q : ι → ℂ) j = if j ∈ s then 1 - 1 / (p : ι → ℂ) j else (p : ι → ℂ) j) → W q = V p) :
    IsComplexVolumeLift (withQuadTypes D s) W ↔ IsComplexVolumeLift D V := by
  have hz (σ : ℂ →+* ℂ) (j : ι) : σ ((withQuadTypes D s).z j) =
      if j ∈ s then 1 - 1 / σ (D.z j) else σ (D.z j) := by
    simp only [withQuadTypes]
    split_ifs <;> simp
  have hc (σ : ℂ →+* ℂ) : (withQuadTypes D s).conjugate σ = withQuadTypes (D.conjugate σ) s := by
    have e := funext (hz σ)
    simp only [withQuadTypes] at e
    simp only [NeumannZagierDatum.conjugate, withQuadTypes, e]
  -- the point over the conjugate by an embedding
  have hp (σ : ℂ →+* ℂ) : ∃ (p : D.galoisOrbit) (q : (withQuadTypes D s).galoisOrbit),
      (∀ t, conj ((p : ι → ℂ) t) = σ (D.z t)) ∧
        (∀ t, conj ((q : ι → ℂ) t) = σ ((withQuadTypes D s).z t)) ∧ W q = V p := by
    let ρ := (starRingEnd ℂ).comp σ
    refine ⟨⟨fun t => ρ (D.z t), ρ, fun _ => rfl⟩, ⟨fun t => ρ ((withQuadTypes D s).z t), ρ,
      fun _ => rfl⟩, fun t => conj_conj _, fun t => conj_conj _, h _ _ fun j => hz ρ j⟩
  have hu {E : NeumannZagierDatum ι} {σ : ℂ →+* ℂ} {p q : E.galoisOrbit}
      (hp : ∀ t, conj ((p : ι → ℂ) t) = σ (E.z t)) (hq : ∀ t, conj ((q : ι → ℂ) t) = σ (E.z t)) :
      p = q := Subtype.ext (funext fun t => star_injective ((hp t).trans (hq t).symm))
  refine (Equiv.addRight (∑ j, if j ∈ s then 1 + 3 * D.f'' j * (2 * D.f j + D.f'' j - 2)
    else 0)).exists_congr fun m => ⟨fun H p σ hσ => ?_, fun H q σ hσ => ?_⟩
  · obtain ⟨p', q, hp', hq, e⟩ := hp σ
    obtain rfl := hu hσ hp'
    have := H q σ hq
    rw [hc, e] at this
    exact (NeumannZagierDatum.exists_isLeadingValue_withQuadTypes_iff (D.conjugate σ) s).1 this
  · obtain ⟨p, q', hp', hq, e⟩ := hp σ
    obtain rfl := hu hσ hq
    rw [hc, e]
    exact (NeumannZagierDatum.exists_isLeadingValue_withQuadTypes_iff (D.conjugate σ) s).2
      (H p σ hp')

end Supplements

end
