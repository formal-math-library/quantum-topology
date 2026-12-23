/-
Recursions of least order and their primitive representatives.
-/
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Canon.QHolonomic.RecursionPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Recursions of least order

Two recursions of least order of a sequence are proportional over the rational functions in `M`.
A nonzero operator over the field of fractions of a factorial domain is a nonzero coefficient
times a primitive one, and a primitive one is determined up to a unit.  A primitive operator in
`ℚ[a, q, M]` does not vanish at `q = 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.recursion_C_mul_eq`: two of least order;
* `Homfly.SymColour.exists_isPrimitive`, `Homfly.SymColour.exists_isUnit_mul_eq`: representatives;
* `Homfly.SymColour.eventually_of_C_mul`: cancelling a coefficient;
* `Homfly.SymColour.map_aeval_one_ne_zero`: the value at `q = 1`.
-/

noncomputable section

open Polynomial

namespace Homfly.SymColour

section Recursion

variable {K : Type*} [CommRing K] {q : K} {f : ℕ → K}

/-- The value of an operator on a sequence at one place. -/
def opValue (q : K) (f : ℕ → K) (n : ℕ) (α : K[X][X]) : K :=
  α.sum fun i c => c.eval (q ^ n) • f (n + i)

/-- Being a recursion, in terms of the values. -/
theorem isRecursion_iff {α : K[X][X]} :
    QHolonomic.IsRecursion q f α ↔ ∀ n, opValue q f n α = 0 :=
  Iff.rfl

/-- A coefficient on the left multiplies the values. -/
theorem opValue_C_mul (n : ℕ) (u : K[X]) (α : K[X][X]) :
    opValue q f n (C u * α) = u.eval (q ^ n) * opValue q f n α := by
  rw [opValue, opValue, Polynomial.C_mul', sum_smul_index _ _ _ fun i => by simp,
    Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

/-- The values of a difference. -/
theorem opValue_sub (n : ℕ) (α β : K[X][X]) :
    opValue q f n (α - β) = opValue q f n α - opValue q f n β := by
  have h := fun γ δ : K[X][X] => sum_add_index γ δ (fun i c => c.eval (q ^ n) • f (n + i))
    (fun i => by simp) (fun i c d => by simp [eval_add, add_mul])
  refine eq_sub_of_add_eq ?_
  rw [opValue, opValue, opValue, ← h, sub_add_cancel]

/-- **Two recursions of least order are proportional.** -/
theorem recursion_C_mul_eq [IsDomain K] {α β : K[X][X]}
    (hα : QHolonomic.IsRecursion q f α) (hβ : QHolonomic.IsRecursion q f β) (hα0 : α ≠ 0)
    (hβ0 : β ≠ 0) (hmin : ∀ γ, γ ≠ 0 → QHolonomic.IsRecursion q f γ → α.natDegree ≤ γ.natDegree)
    (hminβ : β.natDegree ≤ α.natDegree) :
    ∃ u v : K[X], u ≠ 0 ∧ v ≠ 0 ∧ C u * α = C v * β := by
  refine ⟨β.leadingCoeff, α.leadingCoeff, leadingCoeff_ne_zero.2 hβ0, leadingCoeff_ne_zero.2 hα0,
    ?_⟩
  by_contra hne
  have hdeg : β.natDegree = α.natDegree := le_antisymm hminβ (hmin β hβ0 hβ)
  have h0 : C β.leadingCoeff * α - C α.leadingCoeff * β ≠ 0 := sub_ne_zero.2 hne
  have hrec : QHolonomic.IsRecursion q f (C β.leadingCoeff * α - C α.leadingCoeff * β) :=
    isRecursion_iff.2 fun n => by
      rw [opValue_sub, opValue_C_mul, opValue_C_mul, isRecursion_iff.1 hα, isRecursion_iff.1 hβ,
        mul_zero, mul_zero, sub_zero]
  have h1 := hmin _ h0 hrec
  have h2 : (C β.leadingCoeff * α - C α.leadingCoeff * β).natDegree < α.natDegree := by
    refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) fun he => ?_
    · exact natDegree_C_mul_le _ _
    · exact (natDegree_C_mul_le _ _).trans hdeg.le
    · refine h0 (leadingCoeff_eq_zero.1 ?_)
      rw [leadingCoeff, he, coeff_sub, coeff_C_mul, coeff_C_mul, ← leadingCoeff,
        ← hdeg, ← leadingCoeff]
      ring
  omega

open Classical in
/-- A nonzero coefficient on the left of a recursion can be cancelled for large `n`. -/
theorem eventually_of_C_mul [IsDomain K] (hq : Function.Injective fun n : ℕ => q ^ n) {c : K[X]}
    (hc : c ≠ 0) {α : K[X][X]} (h : QHolonomic.IsRecursion q f (C c * α)) :
    ∃ n₀, ∀ n, n₀ ≤ n → opValue q f n α = 0 := by
  have hfin : {n : ℕ | c.eval (q ^ n) = 0}.Finite :=
    ((c.roots.toFinset.finite_toSet.subset fun x hx => Multiset.mem_toFinset.2
      ((mem_roots hc).2 hx)).preimage hq.injOn)
  obtain ⟨n₀, hn₀⟩ := hfin.bddAbove
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  have h1 := isRecursion_iff.1 h n
  rw [opValue_C_mul, mul_eq_zero] at h1
  exact h1.resolve_left fun h0 => absurd (hn₀ h0) (by omega)

end Recursion

section Primitive

variable {R F : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field F]
  [Algebra R F] [IsFractionRing R F]

/-- The inclusion of the operators. -/
def opMap (R F : Type*) [CommRing R] [Field F] [Algebra R F] : R[X][X] →+* F[X][X] :=
  mapRingHom (mapRingHom (algebraMap R F))

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- The inclusion is injective. -/
theorem opMap_injective : Function.Injective (opMap R F) :=
  map_injective _ (map_injective _ (IsFractionRing.injective R F))

omit [UniqueFactorizationMonoid R] in
/-- Finitely many polynomials over the fractions have a common denominator. -/
theorem exists_opMap_eq_C_mul (α : F[X][X]) :
    ∃ (d : R) (γ : R[X][X]), d ≠ 0 ∧ opMap R F γ = C (C (algebraMap R F d)) * α := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (α.support.biUnion fun i => (α.coeff i).support.image fun l => (α.coeff i).coeff l)
  have key : ∀ i l, ∃ r, algebraMap R F r = algebraMap R F d * (α.coeff i).coeff l := by
    intro i l
    by_cases h : i ∈ α.support ∧ l ∈ (α.coeff i).support
    · obtain ⟨r, hr⟩ := hd _ (Finset.mem_biUnion.2 ⟨i, h.1, Finset.mem_image.2 ⟨l, h.2, rfl⟩⟩)
      exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
    · refine ⟨0, ?_⟩
      rw [not_and_or] at h
      rcases h with h | h
      · simp [notMem_support_iff.1 h]
      · simp [notMem_support_iff.1 h]
  have hmem : C (C (algebraMap R F d)) * α ∈ lifts (mapRingHom (algebraMap R F)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      have : (C (C (algebraMap R F d)) * α).coeff i ∈ lifts (algebraMap R F) :=
        (lifts_iff_coeff_lifts _).2 fun l => by
          rw [coeff_C_mul, coeff_C_mul]
          exact key i l
      obtain ⟨p, hp⟩ := (mem_lifts _).1 this
      exact ⟨p, hp⟩
  obtain ⟨γ, hγ⟩ := (mem_lifts _).1 hmem
  exact ⟨d, γ, nonZeroDivisors.ne_zero d.2, hγ⟩

/-- **A nonzero operator is a coefficient times a primitive one.** -/
theorem exists_isPrimitive {α : F[X][X]} (hα : α ≠ 0) :
    ∃ (c : F[X]) (γ : R[X][X]), c ≠ 0 ∧ γ.IsPrimitive ∧ C c * opMap R F γ = α := by
  obtain ⟨d, γ, hd, hγ⟩ := exists_opMap_eq_C_mul (R := R) α
  let : StrongNormalizationMonoid R[X] := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : StrongNormalizedGCDMonoid R[X] :=
    UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid R[X]
  have hd' : (C ((algebraMap R F d)⁻¹) : F[X]) ≠ 0 := C_ne_zero.2 (inv_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hd))
  refine ⟨C ((algebraMap R F d)⁻¹) * (γ.content).map (algebraMap R F), γ.primPart,
    mul_ne_zero hd' ?_, γ.isPrimitive_primPart, ?_⟩
  · rw [Ne, Polynomial.map_eq_zero_iff (IsFractionRing.injective R F), content_eq_zero_iff]
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero, C_eq_zero, C_eq_zero] at hγ
    exact hγ.elim ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hd) hα
  · have e : opMap R F γ = C (γ.content.map (algebraMap R F)) * opMap R F γ.primPart := by
      conv_lhs => rw [γ.eq_C_content_mul_primPart, map_mul]
      simp [opMap]
    rw [map_mul C, mul_assoc, ← e, hγ, ← mul_assoc, ← map_mul, ← map_mul,
      inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hd), map_one, map_one,
      one_mul]

/-- **Primitive operators that are proportional differ by a unit.** -/
theorem exists_isUnit_mul_eq {γ γ' : R[X][X]} (hγ : γ.IsPrimitive) (hγ' : γ'.IsPrimitive)
    {u v : F[X]} (hu : u ≠ 0) (hv : v ≠ 0) (h : C u * opMap R F γ = C v * opMap R F γ') :
    ∃ r : R, IsUnit r ∧ γ' = C (C r) * γ := by
  obtain ⟨d, hd, hdu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨e, he, hev⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  set u₀ := IsLocalization.integerNormalization (nonZeroDivisors R) u
  set v₀ := IsLocalization.integerNormalization (nonZeroDivisors R) v
  have h1 : (C (u₀ * C e) : R[X][X]) * γ = C (v₀ * C d) * γ' := by
    apply opMap_injective (F := F)
    have hu' : u₀.map (algebraMap R F) = C (algebraMap R F d) * u := by
      rw [hdu, C_mul', algebraMap_smul]
    have hv' : v₀.map (algebraMap R F) = C (algebraMap R F e) * v := by
      rw [hev, C_mul', algebraMap_smul]
    simp only [map_mul, opMap, coe_mapRingHom, map_C, hu', hv'] at h ⊢
    linear_combination C (C (algebraMap R F d)) * C (C (algebraMap R F e)) * h
  let : StrongNormalizationMonoid R[X] := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : StrongNormalizedGCDMonoid R[X] :=
    UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid R[X]
  have hne : ∀ {w : F[X]} {w₀ : R[X]} {d e : R}, d ≠ 0 → e ≠ 0 → w ≠ 0 →
      w₀.map (algebraMap R F) = d • w → w₀ * C e ≠ 0 := by
    intro w w₀ d e hd he hw hmap
    refine mul_ne_zero (fun h0 => ?_) (C_ne_zero.2 he)
    rw [h0, Polynomial.map_zero, eq_comm, smul_eq_zero] at hmap
    exact hmap.elim hd hw
  have hu0 := hne (nonZeroDivisors.ne_zero hd) (nonZeroDivisors.ne_zero he) hu hdu
  have hc := congrArg content h1
  rw [content_C_mul, content_C_mul, hγ.content_eq_one, hγ'.content_eq_one, mul_one, mul_one,
    normalize_eq_normalize_iff] at hc
  obtain ⟨w, hw⟩ := associated_of_dvd_dvd hc.1 hc.2
  obtain ⟨r, hr, hrw⟩ := Polynomial.isUnit_iff.1 (w⁻¹).isUnit
  refine ⟨r, hr, mul_left_cancel₀ (C_ne_zero.2 (hne (nonZeroDivisors.ne_zero he)
    (nonZeroDivisors.ne_zero hd) hv hev)) ?_⟩
  rw [← h1, ← mul_assoc, ← map_mul, hrw, ← hw, mul_assoc, Units.mul_inv, mul_one]

end Primitive

open MvPolynomial in
/-- A polynomial minus its value at `q = 1` is a multiple of `q - 1`. -/
theorem sub_dvd_sub_aeval (p : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.X 1 - 1) ∣ p - aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), 1] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, show ∀ a b x y : MvPolynomial (Fin 2) ℚ,
      a * x - b * y = (a - b) * x + b * (x - y) from fun a b x y => by ring]
    refine dvd_add (hp.mul_right _) (Dvd.dvd.mul_left ?_ _)
    fin_cases i <;> simp

/-- **A primitive operator does not vanish at `q = 1`.** -/
theorem map_aeval_one_ne_zero {γ : (MvPolynomial (Fin 2) ℚ)[X][X]} (hγ : γ.IsPrimitive) :
    γ.map (mapRingHom (MvPolynomial.aeval (R := ℚ)
      ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), 1]).toRingHom) ≠ 0 := by
  intro h
  have hdvd : C (C (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℚ)) ∣ γ := by
    refine C_dvd_iff_dvd_coeff _ _ |>.2 fun i => C_dvd_iff_dvd_coeff _ _ |>.2 fun l => ?_
    have h0 := congrArg (fun p => (p.coeff i).coeff l) h
    simp only [coeff_map, coe_mapRingHom, coeff_zero] at h0
    simpa [show MvPolynomial.aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), 1]
      ((γ.coeff i).coeff l) = 0 from h0] using sub_dvd_sub_aeval ((γ.coeff i).coeff l)
  have hunit := isUnit_C.1 (hγ _ hdvd)
  have h1 := (hunit.map (MvPolynomial.eval fun _ : Fin 2 => (1 : ℚ)))
  simp at h1

end Homfly.SymColour
