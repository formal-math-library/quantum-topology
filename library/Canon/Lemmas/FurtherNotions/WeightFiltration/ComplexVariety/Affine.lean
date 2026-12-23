/-
Affine varieties as complex varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Affine varieties

An algebraic subset of `ℂ^n` is a complex variety.  Its regular functions are the polynomials in the
coordinates, and regular maps are given by polynomials.

## Main definitions

* `FurtherNotions.ComplexVariety.affine hV`: an algebraic subset of `ℂ^n` as a complex variety.

## Main results

* `FurtherNotions.IsRegularChart.exists_pow_mul_eq_eval`: functions that are regular where a polynomial
  is not zero are fractions.
* `FurtherNotions.ComplexVariety.exists_eq_eval`: everywhere regular functions are polynomials.
* `FurtherNotions.ComplexVariety.isRegularMap_affine_iff`: regular maps are given by polynomials.
-/

open MvPolynomial Set Topology

namespace FurtherNotions

namespace IsRegularChart

variable {M : Type} [TopologicalSpace M] {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ}
  {f : M → Fin n → ℂ} (h : IsRegularChart R U f)

include h

/-- A function that is regular where a polynomial is not zero becomes a polynomial when it is
multiplied with a power of the polynomial. -/
theorem exists_pow_mul_eq_eval {G : MvPolynomial (Fin n) ℂ} {z : M → ℂ}
    (hz : ∀ x ∈ U, eval (f x) G ≠ 0 → R z x) : ∃ (m : ℕ) (P : MvPolynomial (Fin n) ℂ),
      ∀ x ∈ U, eval (f x) G ≠ 0 → eval (f x) G ^ m * z x = eval (f x) P := by
  -- the polynomials `Q` for which `Q z` is a polynomial form an ideal
  let I : Ideal (MvPolynomial (Fin n) ℂ) :=
    { carrier := {Q | ∃ P, ∀ x ∈ U, eval (f x) G ≠ 0 → eval (f x) Q * z x = eval (f x) P}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro Q Q' ⟨P, hP⟩ ⟨P', hP'⟩
        exact ⟨P + P', fun x hx hG => by
          rw [map_add, add_mul, hP x hx hG, hP' x hx hG, map_add]⟩
      smul_mem' := by
        rintro S Q ⟨P, hP⟩
        exact ⟨S * P, fun x hx hG => by rw [smul_eq_mul, map_mul, mul_assoc, hP x hx hG, map_mul]⟩ }
  have hI : G ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    refine (mem_vanishingIdeal_iff).2 fun v hv => ?_
    by_contra hG
    by_cases hvU : v ∈ f '' U
    · obtain ⟨x, hx, rfl⟩ := hvU
      obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx z).1 (hz x hx hG)
      exact hQ (hv Q ⟨P, fun y hy _ => hP y hy⟩)
    · obtain ⟨Q, hQ, hQU⟩ := exists_eval_ne_zero_of_notMem h.2.2.1 hvU
      exact hQ (hv Q ⟨0, fun y hy _ => by rw [hQU _ ⟨y, hy, rfl⟩, zero_mul, map_zero]⟩)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hI
  obtain ⟨m, P, hP⟩ := hI
  exact ⟨m, P, fun x hx hG => by rw [← map_pow, hP x hx hG]⟩

/-- Regular functions on a chart are polynomials in the coordinates. -/
theorem exists_eq_eval {z : M → ℂ} (hz : ∀ x ∈ U, R z x) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ x ∈ U, z x = eval (f x) P := by
  obtain ⟨m, P, hP⟩ := h.exists_pow_mul_eq_eval (G := 1) fun x hx _ => hz x hx
  exact ⟨P, fun x hx => by simpa using hP x hx (by simp)⟩

end IsRegularChart

namespace ComplexVariety

variable {n m : ℕ} {V : Set (Fin n → ℂ)} {W : Set (Fin m → ℂ)}

/-- The function on an algebraic subset of `ℂ^n` is a quotient of polynomials, the denominator not
zero at the point. -/
def IsQuotientOn (z : V → ℂ) (x : V) : Prop :=
  ∃ P Q : MvPolynomial (Fin n) ℂ, eval x.1 Q ≠ 0 ∧ ∀ y : V, eval y.1 Q * z y = eval y.1 P

theorem isRegularChart_subtypeVal (hV : AffineVariety.IsAlgebraicSet V) :
    IsRegularChart IsQuotientOn (univ : Set V) Subtype.val := by
  refine ⟨isOpen_univ, IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_, fun x _ z => ?_⟩
  · rwa [image_univ, Subtype.range_coe]
  · simp [IsQuotientOn]

/-- An algebraic subset of `ℂ^n`, as a variety. -/
noncomputable def affine (hV : AffineVariety.IsAlgebraicSet V) : ComplexVariety V :=
  .ofRegularAt (R := IsQuotientOn) ⟨{univ}, finite_singleton _, sUnion_singleton _, by
    rintro _ rfl
    exact ⟨n, _, isRegularChart_subtypeVal hV⟩⟩

theorem isRegularAt_affine (hV : AffineVariety.IsAlgebraicSet V) {z : V → ℂ} {x : V} :
    (affine hV).IsRegularAt z x ↔ IsQuotientOn z x :=
  isRegularAt_ofRegularAt _

/-- The Zariski closed subsets of an affine variety are the algebraic ones. -/
theorem isOpen_affine_iff (hV : AffineVariety.IsAlgebraicSet V) {T : Set V} :
    IsOpen[(affine hV).regular.1] T ↔ AffineVariety.IsAlgebraicSet (Subtype.val '' Tᶜ) := by
  rw [compl_eq_univ_sdiff]
  exact (isRegularChart_subtypeVal hV).forall_indicator_iff (subset_univ T)

/-- **Everywhere regular functions on an affine variety are polynomials.** -/
theorem exists_eq_eval {z : V → ℂ} (hV : AffineVariety.IsAlgebraicSet V)
    (hz : ∀ x, IsQuotientOn z x) : ∃ P : MvPolynomial (Fin n) ℂ, ∀ x : V, z x = eval x.1 P := by
  simpa using (isRegularChart_subtypeVal hV).exists_eq_eval fun x _ => hz x

/-- **Regular maps of affine varieties are given by polynomials.** -/
theorem isRegularMap_affine_iff (hV : AffineVariety.IsAlgebraicSet V)
    (hW : AffineVariety.IsAlgebraicSet W) {ε : V → W} :
    (affine hV).IsRegularMap (affine hW) (fun x => (ε x : OnePoint W)) ↔
      ∃ P : Fin m → MvPolynomial (Fin n) ℂ, ∀ x j, (ε x).1 j = eval x.1 (P j) := by
  rw [isRegularMap_iff]
  constructor
  · intro h
    have hj (j) : ∃ P : MvPolynomial (Fin n) ℂ, ∀ x, (ε x).1 j = eval x.1 P := by
      refine exists_eq_eval hV fun x => (isRegularAt_affine hV).1 ?_
      refine h x (ε x) rfl (fun y => y.elim 0 fun y => y.1 j) ((isRegularAt_affine hW).2 ?_)
      exact ⟨X j, 1, by simp, fun y => by simp⟩
    exact ⟨fun j => (hj j).choose, fun x j => (hj j).choose_spec x⟩
  · rintro ⟨F, hF⟩ y x hyx z hz
    obtain rfl := OnePoint.coe_injective hyx
    obtain ⟨P, Q, hQ, hP⟩ := (isRegularAt_affine hW).1 hz
    have key (R : MvPolynomial (Fin m) ℂ) (x : V) : eval x.1 (bind₁ F R) = eval (ε x).1 R := by
      rw [show (ε x).1 = fun j => eval x.1 (F j) from funext (hF x)]
      exact eval₂Hom_bind₁ _ _ _ _
    exact (isRegularAt_affine hV).2 ⟨bind₁ F P, bind₁ F Q, by rwa [key], fun x => by
      rw [key, key, ← hP, Function.comp_apply]⟩

end ComplexVariety

end FurtherNotions
