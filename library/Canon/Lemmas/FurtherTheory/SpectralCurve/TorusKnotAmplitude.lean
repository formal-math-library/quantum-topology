/-
Ramification points and amplitudes of genus one of a torus knot.
-/
import Canon.Lemmas.FurtherTheory.SpectralCurve.TorusKnotGenusOne

/-!
# Ramification points and amplitudes of genus one

## Main results

* `FurtherTheory.SpectralCurve.torusKnot_ramification`: the two ramification points.
* `FurtherTheory.SpectralCurve.hasResidue_amplitude`: the residue of `ω₁,₁ / X` at the origin
  for `P = 1, 2, 3`.
-/

noncomputable section

namespace FurtherTheory.SpectralCurve

open Filter TopologicalRecursion
open scoped Topology

variable {P Q : ℕ} {l : ℂˣ} {c d : ℤ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
  {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- **The ramification points of the torus knot `T(P, Q)`**, in the coordinate `w / s`. -/
theorem torusKnot_ramification (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1) {dy : ℂ → ℂ}
    (h : IsGenusZeroInvariants (Homfly.TorusKnot.spectralDx P Q l) dy R σ ω) {w δ : ℂ}
    (hδ : δ ^ 2 = ((l : ℂ) ^ 2 - 1) * (((l : ℂ) ^ 2 - 1) * Q ^ 2 +
      2 * ((l : ℂ) ^ 2 + 1) * Q * P + ((l : ℂ) ^ 2 - 1) * P ^ 2)) :
    R.image (fun s => w / s) =
      {w * (δ + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P),
        w * (-δ + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P)} := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hl0 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 l.ne_zero
  set b : ℂ := (Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2) with hb
  have hroot : ∀ s, (P : ℂ) * (l : ℂ) ^ 2 * (s * s) + b * s + P = 0 ↔
      s = (-b + δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2)) ∨ s = (-b - δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2)) :=
    quadratic_eq_zero_iff (mul_ne_zero hP0 hl0) (by rw [discrim, ← sq, hδ, hb]; ring)
  have hout : ∀ s, (P : ℂ) * (l : ℂ) ^ 2 * (s * s) + b * s + P = 0 →
      s ≠ 0 ∧ s ≠ 1 ∧ (l : ℂ) ^ 2 * s ≠ 1 := fun s hs => by
    refine ⟨fun h => hP0 (by simpa [h] using hs), fun h => ?_, fun h => ?_⟩ <;>
      refine mul_ne_zero hQ0 (sub_ne_zero.2 (Ne.symm hl)) ?_
    · rw [h, hb] at hs
      linear_combination hs
    · rw [hb] at hs
      linear_combination (l : ℂ) ^ 2 * hs - ((P : ℂ) * ((l : ℂ) ^ 2 * s + 1) +
        ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2))) * h
  have hR : R = {(-b + δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2)),
      (-b - δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2))} := by
    ext a
    rw [h.1.1, ← Homfly.TorusKnot.mem_iff_analyticAt_spectralDx (fun s => ?_) hP hQ hl]
    rw [Finset.mem_insert, Finset.mem_singleton, ← hroot]
    refine ⟨fun hs => ?_, fun ⟨e0, e1, e2, hs⟩ => ?_⟩
    · obtain ⟨e0, e1, e2⟩ := hout s hs
      exact ⟨e0, e1, e2, by
        rw [Homfly.TorusKnot.spectralDx_eq_div e0 e1 e2, ← hb, hs, zero_div]⟩
    · rw [Homfly.TorusKnot.spectralDx_eq_div e0 e1 e2, ← hb, div_eq_zero_iff] at hs
      exact hs.resolve_right (by simp [sub_ne_zero, e0, Ne.symm e1, Ne.symm e2])
  have hprod : (-b + δ) * (-b - δ) = 4 * P ^ 2 * (l : ℂ) ^ 2 := by
    rw [hb]
    linear_combination -hδ
  have h1 : -b + δ ≠ 0 := fun e => by simp [e, hP0] at hprod
  have h2 : -b - δ ≠ 0 := fun e => by simp [e, hP0] at hprod
  have e1 : w / ((-b + δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2))) =
      w * (-δ + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P) := by
    rw [div_div_eq_mul_div, div_eq_div_iff h1 (by simpa using hP0)]
    linear_combination (-w) * hprod + w * (-b + δ) * hb
  have e2 : w / ((-b - δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2))) =
      w * (δ + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P) := by
    rw [div_div_eq_mul_div, div_eq_div_iff h2 (by simpa using hP0)]
    linear_combination (-w) * hprod + w * (-b - δ) * hb
  rw [hR, Finset.image_insert, Finset.image_singleton, e1, e2, Finset.pair_comm]

theorem HasJet.pow {f : ℂ → ℂ} {a u v : ℂ} (h : HasJet f a 1 u v) (n : ℕ) :
    HasJet (fun z => f z ^ n) a 1 (n * u) (n * v + n * (n - 1) / 2 * u ^ 2) := by
  induction n with
  | zero => simpa using hasJet_const (a := a) 1
  | succ n ih =>
    refine HasJet.congr (f := fun z => f z ^ n * f z) ?_
      (Eventually.of_forall fun z => pow_succ _ _)
    convert ih.mul h using 1 <;> (push_cast; ring)

/-- The residue of a pole of order at most three at the origin. -/
theorem HasJet.hasResidue_div_pow {T F : ℂ → ℂ} {t₀ t₁ t₂ v : ℂ} (hT : HasJet T 0 t₀ t₁ t₂)
    (hF : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = T s / s ^ P)
    (hv : (P = 1 ∧ v = t₀) ∨ (P = 2 ∧ v = t₁) ∨ (P = 3 ∧ v = t₂)) : HasResidue F 0 v := by
  have hA := hasJet_affine (a := 0) 0 1
  have hF' : ∀ k, P + k = 3 → ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = s ^ k * T s / (s - 0) ^ 3 := by
    intro k hk
    filter_upwards [hF, self_mem_nhdsWithin] with s h1 (h2 : s ≠ 0)
    rw [h1, sub_zero, ← hk, pow_add]
    field_simp
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using (hA.mul (hA.mul hT)).hasResidue (f := F) ((hF' 2 rfl).mono fun s h => by
      rw [h]; ring)
  · simpa using (hA.mul hT).hasResidue (f := F) ((hF' 1 rfl).mono fun s h => by rw [h]; ring)
  · exact hT.hasResidue ((hF' 0 rfl).mono fun s h => by rw [h, pow_zero, one_mul])

/-- **The amplitudes of genus one with one hole** of `T(1, Q)`, `T(2, Q)` and `T(3, Q)`: the
residue of `ω₁,₁ / X` at the origin. -/
theorem hasResidue_amplitude (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) (hcd : (P : ℤ) * d + (Q : ℤ) * c = 1)
    (h : IsGenusZeroInvariants (Homfly.TorusKnot.spectralDx P Q l)
      (Homfly.TorusKnot.spectralDy c d l) R σ ω) {v : ℂ}
    (hv : (P = 1 ∧ v = ((l : ℂ) ^ 2 - 1) / 24) ∨
      (P = 2 ∧ v = -(((l : ℂ) ^ 2 - 1) * ((l : ℂ) ^ 2 * (Q + 1) * (Q * (Q + 2) - 4) +
        (1 - Q) * ((Q - 2) * Q - 4)) / 48)) ∨
      (P = 3 ∧ v = -(((l : ℂ) ^ 6 * (Q + 1) * (Q + 2) * (2 * Q * (Q + 3) - 9) -
        3 * (l : ℂ) ^ 4 * Q * (Q + 1) * (2 * Q * (Q + 1) - 5) +
        3 * (l : ℂ) ^ 2 * (Q - 1) * Q * (2 * (Q - 1) * Q - 5) +
        (2 - Q) * (Q - 1) * (2 * (Q - 3) * Q - 9)) / 144))) :
    HasResidue (fun s => ω 1 1 (fun _ => s) / Homfly.TorusKnot.spectralX P Q l s) 0
      ((l : ℂ) ^ ((Q : ℤ) - P) * v) := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  set L : ℂ := (l : ℂ) ^ 2 with hL
  have j1 : HasJet (fun s => (1 - L) * (L * s ^ 2 - 1)) 0 (-(1 - L)) 0 ((1 - L) * L) :=
    ⟨0, analyticAt_const, Eventually.of_forall fun s => by simp only [Pi.zero_apply]; ring⟩
  have j2 : HasJet (fun s => (P : ℂ) ^ 4 * ((l : ℂ) ^ 4 * s ^ 4 + 1) -
      2 * P * (L * (Q + P) * (2 * Q ^ 2 + P * Q + P ^ 2) -
        (Q - P) * (2 * Q ^ 2 - P * Q + P ^ 2)) * s * (L * s ^ 2 + 1) +
      ((l : ℂ) ^ 4 * (Q + P) ^ 4 - 2 * L * (Q ^ 4 - 6 * (P : ℂ) ^ 2 * Q ^ 2 - 2 * P ^ 4) +
        (Q - P) ^ 4) * s ^ 2) 0 (P ^ 4)
      (-2 * P * (L * (Q + P) * (2 * Q ^ 2 + P * Q + P ^ 2) -
        (Q - P) * (2 * Q ^ 2 - P * Q + P ^ 2)))
      (L ^ 2 * (Q + P) ^ 4 - 2 * L * (Q ^ 4 - 6 * (P : ℂ) ^ 2 * Q ^ 2 - 2 * P ^ 4) + (Q - P) ^ 4) :=
    ⟨fun s => (P : ℂ) ^ 4 * (l : ℂ) ^ 4 * s - 2 * P * (L * (Q + P) * (2 * Q ^ 2 + P * Q + P ^ 2) -
        (Q - P) * (2 * Q ^ 2 - P * Q + P ^ 2)) * L, by fun_prop,
      Eventually.of_forall fun s => by rw [hL]; ring⟩
  have j3 : HasJet (fun s => P * L * s ^ 2 - (P * (1 + L) - Q * (1 - L)) * s + P) 0 P
      (-(P * (1 + L) - Q * (1 - L))) (P * L) :=
    ⟨0, analyticAt_const, Eventually.of_forall fun s => by simp only [Pi.zero_apply]; ring⟩
  have j4 := (((j3.mul j3).mul (j3.mul j3)).const_mul 24).inv (by simp [hP0])
  have j5 := ((hasJet_affine (a := 0) 1 (-1)).mul ((hasJet_affine (a := 0) 1 (-L)).inv one_ne_zero))
  have j6 := HasJet.pow (u := L - 1) (v := L ^ 2 - L) (by convert j5 using 1 <;> ring) Q
  have hT := ((((j1.mul j2).mul j4).mul j6).const_mul ((l : ℂ) ^ ((Q : ℤ) - P)))
  refine hT.hasResidue_div_pow (P := P) ?_ ?_
  · have hR : ∀ᶠ s in 𝓝 (0 : ℂ), s ∉ (R : Set ℂ) \ {0} :=
      (R.finite_toSet.sdiff (t := {0})).isClosed.isOpen_compl.eventually_mem (by simp)
    filter_upwards [nhdsWithin_le_nhds hR, self_mem_nhdsWithin] with s h1 (h2 : s ≠ 0)
    rw [torusKnot_one_one hP hQ hl hD hcd h (by simpa [h2] using h1),
      Homfly.TorusKnot.spectralX_natCast,
      show (1 + -1 * (s - 0)) * (1 + -L * (s - 0))⁻¹ = ((1 - (l : ℂ) ^ 2 * s) / (1 - s))⁻¹ by
        rw [inv_div, div_eq_mul_inv, hL]
        congr 2 <;> ring,
      show (l : ℂ) ^ ((P : ℤ) - Q) = ((l : ℂ) ^ ((Q : ℤ) - P))⁻¹ by rw [← zpow_neg, neg_sub],
      inv_pow, ← hL, ← sq, ← sq, ← pow_mul, mul_comm _ (s ^ P), mul_assoc (s ^ P),
      div_mul_eq_div_div_swap]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨rfl, ?_⟩
      push_cast
      field_simp
      ring
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      push_cast
      field_simp
      ring
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      push_cast
      field_simp
      ring

end FurtherTheory.SpectralCurve
