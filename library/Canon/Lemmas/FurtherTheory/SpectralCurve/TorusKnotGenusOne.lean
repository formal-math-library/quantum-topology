/-
The first invariant of genus one of the spectral curve of a torus knot.
-/
import Canon.Lemmas.FurtherTheory.SpectralCurve.GenusOne
import Canon.Lemmas.Homfly.TorusKnot.Invariants

/-!
# The invariant `ω₁,₁` of a torus knot

The residues at the two ramification points `a`, `b` add up to a rational function whose
denominator is the fourth power of the numerator of `dx`.

## Main results

* `FurtherTheory.SpectralCurve.torusKnot_one_one`: `ω₁,₁` for the torus knot `T(P, Q)`.
-/

noncomputable section

namespace FurtherTheory.SpectralCurve

open Filter TopologicalRecursion
open scoped Topology

variable {a b : ℂ}

/-- The sum of the simple fractions of the logarithmic derivative, times their denominators. -/
def jetSlope (a b : ℂ) : ℂ :=
  a * (1 - a) * (b - 1) - (a - b) * (1 - a) * (b - 1) + a * (a - b) * (b - 1) + (a - b) * (1 - a)

/-- The same for the derivative of the logarithmic derivative. -/
def jetBend (a b : ℂ) : ℂ :=
  -a ^ 2 * (1 - a) ^ 2 * (b - 1) ^ 2 + (a - b) ^ 2 * (1 - a) ^ 2 * (b - 1) ^ 2 +
    a ^ 2 * (a - b) ^ 2 * (b - 1) ^ 2 + (a - b) ^ 2 * (1 - a) ^ 2

theorem hasJet_quotient {P : ℂ} (ha : a ≠ 0) (ha1 : 1 - a ≠ 0) (hb1 : b - 1 ≠ 0) (hab : a - b ≠ 0) :
    HasJet (fun z => P * (z - b) / (z * (1 - z) * (a * b - z))) a
      (P * (a - b) / (a ^ 2 * (1 - a) * (b - 1)))
      (P * (a - b) / (a ^ 2 * (1 - a) * (b - 1)) *
        (jetSlope a b / (a * (a - b) * (1 - a) * (b - 1))))
      (P * (a - b) / (a ^ 2 * (1 - a) * (b - 1)) *
        ((jetSlope a b ^ 2 + jetBend a b) / (2 * (a * (a - b) * (1 - a) * (b - 1)) ^ 2))) := by
  have h := ((hasJet_affine (a := a) (P * (a - b)) P).mul
    ((((hasJet_affine (a := a) a 1).mul (hasJet_affine (1 - a) (-1))).mul
      (hasJet_affine (a * (b - 1)) (-1))).inv (by simp [ha, ha1, hb1])))
  refine HasJet.congr (f := fun z => (P * (a - b) + P * (z - a)) *
    ((a + 1 * (z - a)) * (1 - a + -1 * (z - a)) * (a * (b - 1) + -1 * (z - a)))⁻¹) ?_
      (Eventually.of_forall fun z => ?_)
  · convert h using 1
    · field_simp
    · rw [jetSlope]
      field_simp
      ring
    · rw [jetSlope, jetBend]
      field_simp
      ring
  · rw [div_eq_mul_inv]
    congr 1
    · ring
    · congr 1
      ring

/-- The numerator of the residue at `a`, for the other ramification point `b`. -/
def residueNumerator (a b p : ℂ) : ℂ :=
  -3 * a ^ 3 * (1 - a) ^ 2 * (1 - b) ^ 2 * (a - b) ^ 2 +
    2 * a ^ 2 * (1 - a) * (b - 1) * jetSlope a b * (a - b) * (p - a) -
    a * (jetSlope a b ^ 2 / 2 - 3 / 2 * jetBend a b -
      jetSlope a b * (a - b) * (1 - a) * (b - 1) - ((a - b) * (1 - a) * (b - 1)) ^ 2) * (p - a) ^ 2

/-- The residue at the ramification point `a`, for `dy = ds / (q P s)` there. -/
theorem residue_quotient {P q d p : ℂ} (hP : P ≠ 0) (ha : a ≠ 0) (ha1 : 1 - a ≠ 0) (hb1 : b - 1 ≠ 0)
    (hab : a - b ≠ 0) (hm : a * b - 1 ≠ 0) (hpa : p - a ≠ 0)
    (hq : q * (a * b - 1) = P * (1 - a) * (1 - b)) {h₀ h₁ h₂ y₀ y₁ y₂ : ℂ}
    (e0 : h₀ = P * (a - b) / (a ^ 2 * (1 - a) * (b - 1)))
    (e1 : h₁ = h₀ * (jetSlope a b / (a * (a - b) * (1 - a) * (b - 1))))
    (e2 : h₂ = h₀ * ((jetSlope a b ^ 2 + jetBend a b) /
      (2 * (a * (a - b) * (1 - a) * (b - 1)) ^ 2)))
    (f0 : y₀ = 1 / (q * a)) (f1 : y₁ = -1 / (q * a ^ 2) - d * h₀)
    (f2 : y₂ = 1 / (q * a ^ 3) - d * h₁) :
    1 / (8 * h₀ * y₀) * (1 / (p - a) ^ 4 - 2 * h₁ / (3 * h₀) / (p - a) ^ 3 +
      (2 * h₁ ^ 2 / h₀ ^ 2 - 3 * h₂ / h₀ + h₁ * y₁ / (h₀ * y₀) - y₂ / y₀) / 3 / (p - a) ^ 2) =
    residueNumerator a b p / (24 * (a * b - 1) * (a - b) ^ 3 * (p - a) ^ 4) := by
  have hb2 : 1 - b ≠ 0 := fun h => hb1 (by linear_combination -h)
  have hq0 : q ≠ 0 := fun h => by
    rw [h, zero_mul] at hq
    exact mul_ne_zero (mul_ne_zero hP ha1) hb2 hq.symm
  have h0 : h₀ ≠ 0 := by simp [e0, hP, hab, ha, ha1, hb1]
  have hM : a * (a - b) * (1 - a) * (b - 1) ≠ 0 := by simp [hab, ha, ha1, hb1]
  have t1 : (2 * h₁ ^ 2 / h₀ ^ 2 - 3 * h₂ / h₀ + h₁ * y₁ / (h₀ * y₀) - y₂ / y₀) =
      (jetSlope a b ^ 2 / 2 - 3 / 2 * jetBend a b -
        jetSlope a b * (a - b) * (1 - a) * (b - 1) - ((a - b) * (1 - a) * (b - 1)) ^ 2) /
          (a * (a - b) * (1 - a) * (b - 1)) ^ 2 := by
    rw [f2, f1, f0, e2, e1]
    field_simp
    ring
  have t2 : 1 / (8 * h₀ * y₀) =
      -a ^ 3 * (1 - a) ^ 2 * (1 - b) ^ 2 / (8 * (a * b - 1) * (a - b)) := by
    rw [f0, e0, (eq_div_iff hm).2 hq]
    field_simp
    ring
  rw [t1, t2, e1, residueNumerator]
  field_simp
  ring

/-- The polynomial identity behind the sum of the two residues. -/
theorem residueNumerator_sub (a b p : ℂ) :
    (p - b) ^ 4 * residueNumerator a b p - (p - a) ^ 4 * residueNumerator b a p =
      (a - b) ^ 3 * (p ^ 2 - a * b) * ((a * b - 1) ^ 2 * (p ^ 4 + (a * b) ^ 2) -
        2 * p * (p ^ 2 + a * b) * (-2 * ((1 - a) * (1 - b)) ^ 3 +
          3 * ((1 - a) * (1 - b)) ^ 2 * (a * b + 1) - 2 * ((1 - a) * (1 - b)) * (a * b - 1) ^ 2 +
            (a * b + 1) * (a * b - 1) ^ 2) +
        p ^ 2 * (((1 - a) * (1 - b)) ^ 4 - 4 * ((1 - a) * (1 - b)) ^ 3 * (a * b + 1) +
          6 * ((1 - a) * (1 - b)) ^ 2 * (a * b + 1) ^ 2 -
          4 * ((1 - a) * (1 - b)) * (a * b + 1) * (a * b - 1) ^ 2 +
            (1 + 4 * (a * b) + (a * b) ^ 2) * (a * b - 1) ^ 2)) := by
  simp only [residueNumerator, jetSlope, jetBend]
  ring

/-- The sum of the two residues in terms of `P`, `Q` and `λ`. -/
theorem residueNumerator_div_add {P Q L p : ℂ} (hP : P ≠ 0) (hab : a - b ≠ 0)
    (hm : a * b - 1 ≠ 0) (hpa : p - a ≠ 0) (hpb : p - b ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hprod : L * (a * b) = 1) (hq : Q * (a * b - 1) = P * (1 - a) * (1 - b)) :
    residueNumerator a b p / (24 * (a * b - 1) * (a - b) ^ 3 * (p - a) ^ 4) +
      residueNumerator b a p / (24 * (b * a - 1) * (b - a) ^ 3 * (p - b) ^ 4) =
    (1 - L) * (L * p ^ 2 - 1) * (P ^ 4 * (L ^ 2 * p ^ 4 + 1) -
        2 * P * (L * (Q + P) * (2 * Q ^ 2 + P * Q + P ^ 2) -
          (Q - P) * (2 * Q ^ 2 - P * Q + P ^ 2)) * p * (L * p ^ 2 + 1) +
        (L ^ 2 * (Q + P) ^ 4 - 2 * L * (Q ^ 4 - 6 * P ^ 2 * Q ^ 2 - 2 * P ^ 4) +
          (Q - P) ^ 4) * p ^ 2) / (24 * (P * L * ((p - a) * (p - b))) ^ 4) := by
  have h1 : residueNumerator a b p / (24 * (a * b - 1) * (a - b) ^ 3 * (p - a) ^ 4) +
      residueNumerator b a p / (24 * (b * a - 1) * (b - a) ^ 3 * (p - b) ^ 4) =
      ((p - b) ^ 4 * residueNumerator a b p - (p - a) ^ 4 * residueNumerator b a p) /
        (24 * (a * b - 1) * (a - b) ^ 3 * ((p - a) * (p - b)) ^ 4) := by
    have hba : b - a ≠ 0 := fun h => hab (by linear_combination -h)
    have hm' : b * a - 1 ≠ 0 := by rwa [mul_comm]
    rw [div_add_div _ _ (by simp [hm, hab, hpa]) (by simp [hm', hba, hpb]),
      div_eq_div_iff (by simp [hm, hab, hpa, hm', hba, hpb]) (by simp [hm, hab, hpa, hpb])]
    ring
  rw [h1, residueNumerator_sub]
  have hw : (p - a) * (p - b) ≠ 0 := mul_ne_zero hpa hpb
  have he : a * b ≠ 0 := mul_ne_zero ha hb
  rw [mul_assoc] at hq
  generalize (1 - a) * (1 - b) = r at *
  generalize (p - a) * (p - b) = w at *
  generalize a * b = e at *
  have hL : L = 1 / e := by field_simp; linear_combination hprod
  have hQ : Q = P * r / (e - 1) := (eq_div_iff hm).2 hq
  rw [hL, hQ]
  field_simp
  ring

/-- The differentials of the curve at a ramification point `a`; the other one is `b`. -/
theorem spectralDx_spectralDy_jets {P Q : ℕ} (hQ : 0 < Q) {l : ℂˣ}
    {c d : ℤ} (hcd : (P : ℤ) * d + (Q : ℤ) * c = 1) (ha : a ≠ 0) (ha1 : a ≠ 1)
    (ha2 : (l : ℂ) ^ 2 * a ≠ 1) (hprod : (l : ℂ) ^ 2 * (a * b) = 1)
    (hsum : (P : ℂ) * (l : ℂ) ^ 2 * (a + b) +
      (Q * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) = 0) {h₀ h₁ h₂ : ℂ}
    (hH : HasJet (fun z => P * (z - b) / (z * (1 - z) * (a * b - z))) a h₀ h₁ h₂) :
    (∀ᶠ z in 𝓝 a, Homfly.TorusKnot.spectralDx P Q l z =
      (z - a) * (P * (z - b) / (z * (1 - z) * (a * b - z)))) ∧
    HasJet (Homfly.TorusKnot.spectralDy c d l) a (1 / (Q * a)) (-1 / (Q * a ^ 2) - d / Q * h₀)
      (1 / (Q * a ^ 3) - d / Q * h₁) := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hne : ∀ᶠ z in 𝓝 a, z ≠ 0 ∧ z ≠ 1 ∧ (l : ℂ) ^ 2 * z ≠ 1 :=
    (eventually_ne_nhds ha).and ((eventually_ne_nhds ha1).and
      ((continuousAt_const.mul continuousAt_id).eventually_ne ha2))
  have hdx : ∀ᶠ z in 𝓝 a, Homfly.TorusKnot.spectralDx P Q l z =
      (z - a) * (P * (z - b) / (z * (1 - z) * (a * b - z))) := by
    filter_upwards [hne] with z ⟨h0, h1, h2⟩
    have hl : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 l.ne_zero
    rw [Homfly.TorusKnot.spectralDx_eq_div h0 h1 h2,
      show 1 - (l : ℂ) ^ 2 * z = (l : ℂ) ^ 2 * (a * b - z) by linear_combination -hprod,
      show (P : ℂ) * (l : ℂ) ^ 2 * (z * z) +
          (Q * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) * z + P =
        (l : ℂ) ^ 2 * ((z - a) * (P * (z - b))) by linear_combination z * hsum - P * hprod,
      mul_left_comm (z * (1 - z)), mul_div_mul_left _ _ hl, mul_div_assoc]
  refine ⟨hdx, ?_⟩
  have h := (((hasJet_affine (a := a) a 1).inv ha).const_mul (1 / Q : ℂ)).sub
    (((hasJet_affine (a := a) 0 1).mul hH).const_mul (d / Q : ℂ))
  refine HasJet.congr (by convert h using 1 <;> (field_simp; try ring)) ?_
  filter_upwards [hne, hdx] with z ⟨h0, h1, h2⟩ h3
  have hcd' : (P : ℂ) * d + (Q : ℂ) * c = 1 := by exact_mod_cast hcd
  rw [zero_add, one_mul, ← h3, Homfly.TorusKnot.spectralDx_eq h0 h1 h2,
    Homfly.TorusKnot.spectralDy_eq h0 h1 h2, add_sub_cancel]
  refine mul_left_cancel₀ hQ0 ?_
  have e1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e2 : (1 : ℂ) - (l : ℂ) ^ 2 * z ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  generalize 1 - (l : ℂ) ^ 2 * z = w at *
  field_simp
  linear_combination (w * (1 - z)) * hcd'

/-- **The invariant `ω₁,₁` of the torus knot `T(P, Q)`**, with `λ = l²`. -/
theorem torusKnot_one_one {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {l : ℂˣ} (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) {c d : ℤ} (hcd : (P : ℤ) * d + (Q : ℤ) * c = 1)
    {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (Homfly.TorusKnot.spectralDx P Q l)
      (Homfly.TorusKnot.spectralDy c d l) R σ ω) {s : ℂ} (hs : s ∉ R) :
    ω 1 1 (fun _ => s) = (1 - (l : ℂ) ^ 2) * ((l : ℂ) ^ 2 * s ^ 2 - 1) *
      ((P : ℂ) ^ 4 * ((l : ℂ) ^ 4 * s ^ 4 + 1) -
        2 * P * ((l : ℂ) ^ 2 * (Q + P) * (2 * Q ^ 2 + P * Q + P ^ 2) -
          (Q - P) * (2 * Q ^ 2 - P * Q + P ^ 2)) * s * ((l : ℂ) ^ 2 * s ^ 2 + 1) +
        ((l : ℂ) ^ 4 * (Q + P) ^ 4 -
          2 * (l : ℂ) ^ 2 * (Q ^ 4 - 6 * (P : ℂ) ^ 2 * Q ^ 2 - 2 * P ^ 4) + (Q - P) ^ 4) * s ^ 2) /
      (24 * (P * (l : ℂ) ^ 2 * s ^ 2 -
        (P * (1 + (l : ℂ) ^ 2) - Q * (1 - (l : ℂ) ^ 2)) * s + P) ^ 4) := by
  obtain ⟨R', hcard, hR', -⟩ := Homfly.TorusKnot.exists_ramificationPoints hP hQ hl hD
  obtain rfl : R' = R := by
    ext a
    rw [Homfly.TorusKnot.mem_iff_analyticAt_spectralDx hR' hP hQ hl, h.1.1]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have hl0 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 l.ne_zero
  have hN : ∀ x ∈ ({a, b} : Finset ℂ), x ≠ 0 ∧ x ≠ 1 ∧ (l : ℂ) ^ 2 * x ≠ 1 ∧
      (P : ℂ) * (l : ℂ) ^ 2 * (x * x) +
        (Q * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) * x + P = 0 := fun x hx => by
    obtain ⟨h0, h1, h2, h3⟩ := (hR' x).1 hx
    refine ⟨h0, h1, h2, ?_⟩
    rw [Homfly.TorusKnot.spectralDx_eq_div h0 h1 h2, div_eq_zero_iff] at h3
    exact h3.resolve_right (by simp [sub_ne_zero, h0, Ne.symm h1, Ne.symm h2])
  obtain ⟨a0, a1, a2, a3⟩ := hN a (by simp)
  obtain ⟨b0, b1, b2, b3⟩ := hN b (by simp)
  have hsum : (P : ℂ) * (l : ℂ) ^ 2 * (a + b) +
      (Q * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) = 0 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hab) ?_
    linear_combination a3 - b3
  have hprod : (l : ℂ) ^ 2 * (a * b) = 1 := by
    refine mul_left_cancel₀ hP0 ?_
    linear_combination a * hsum - a3
  have hm : a * b - 1 ≠ 0 := fun e => hl (by linear_combination hprod - (l : ℂ) ^ 2 * e)
  have hq : (Q : ℂ) * (a * b - 1) = P * (1 - a) * (1 - b) := by
    linear_combination (a * b) * hsum - (P * (a + b) - P - Q) * hprod
  have hsa : s ≠ a := fun e => hs (by simp [e])
  have hsb : s ≠ b := fun e => hs (by simp [e])
  obtain ⟨v, hv, hval⟩ := h.2.2.2 1 0 (by norm_num) (fun _ => s) (by simpa using hs)
  have ja := hasJet_quotient (P := P) a0 (sub_ne_zero.2 a1.symm) (sub_ne_zero.2 b1)
    (sub_ne_zero.2 hab)
  have jb := hasJet_quotient (P := P) b0 (sub_ne_zero.2 b1.symm) (sub_ne_zero.2 a1)
    (sub_ne_zero.2 hab.symm)
  obtain ⟨ka, ka'⟩ := spectralDx_spectralDy_jets hQ hcd a0 a1 a2 hprod hsum ja
  obtain ⟨kb, kb'⟩ := spectralDx_spectralDy_jets hQ hcd b0 b1 b2 (by rwa [mul_comm b])
    (by rwa [add_comm b]) jb
  rw [hval, Finset.sum_pair hab,
    eq_of_hasResidue_one_one h (by simp) ka ja ka' hsa (hv a (by simp)),
    eq_of_hasResidue_one_one h (by simp) kb jb kb' hsb (hv b (by simp)),
    residue_quotient (P := P) (q := Q) hP0 a0 (sub_ne_zero.2 a1.symm) (sub_ne_zero.2 b1)
      (sub_ne_zero.2 hab) hm (sub_ne_zero.2 hsa) hq rfl rfl rfl rfl rfl rfl,
    residue_quotient (P := P) (q := Q) hP0 b0 (sub_ne_zero.2 b1.symm) (sub_ne_zero.2 a1)
      (sub_ne_zero.2 hab.symm) (by rwa [mul_comm b]) (sub_ne_zero.2 hsb)
      (by linear_combination hq) rfl rfl rfl rfl rfl rfl,
    residueNumerator_div_add hP0 (sub_ne_zero.2 hab) hm (sub_ne_zero.2 hsa) (sub_ne_zero.2 hsb)
      a0 b0 hprod hq]
  congr 1
  · ring
  · congr 2
    linear_combination -s * hsum + P * hprod

end FurtherTheory.SpectralCurve
