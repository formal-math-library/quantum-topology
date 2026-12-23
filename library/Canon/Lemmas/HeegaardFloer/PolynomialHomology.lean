/-
Classes, homogeneous pieces and functionals of the homology of an endomorphism.
-/
import Canon.HeegaardFloer.RelativeGrading
import Mathlib.Tactic.ComputeDegree

/-!
# The homology of an endomorphism commuting with `U`

For endomorphisms `U` and `δ` of a module that commute, `HeegaardFloer.polynomialHomology U δ` is
the quotient of the kernel of `δ` by its image.  This file gives the classes of cycles
(`cycleClass`), the cycles behind a homogeneous piece and the functional on the homology given by
a functional that kills the image of `δ`.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.PolynomialHomology

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {U δ : Module.End R M}

/-- Polynomials in `U` commute with `δ`. -/
theorem aeval_commute (h : Commute U δ) (P : R[X]) : Commute (aeval U P) δ := by
  induction P using Polynomial.induction_on with
  | C r =>
    rw [aeval_C]
    exact Algebra.commute_algebraMap_left r δ
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n r _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact (Algebra.commute_algebraMap_left r δ).mul_left (h.pow_left _)

/-- The stable cycles are the kernel of the differential. -/
theorem mem_stableCycles (h : Commute U δ) {v : M} :
    Module.AEval'.of U v ∈ stableCycles U δ ↔ δ v = 0 := by
  refine ⟨fun hv => ?_, fun hv P => ?_⟩
  · simpa [Module.AEval'.of] using hv 1
  · have e : (Module.AEval'.of U).symm (P • Module.AEval'.of U v) = aeval U P v := by
      simp [Module.AEval'.of]
    rw [e, ← Module.End.mul_apply, ← (aeval_commute h P).eq, Module.End.mul_apply, hv, map_zero]

/-- The span of the boundaries is the image of the differential. -/
theorem mem_span_range (h : Commute U δ) {v : M} :
    Module.AEval'.of U v ∈
        Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M)) ↔
      v ∈ LinearMap.range δ := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span ⟨v, hv, rfl⟩⟩
  suffices ∀ a ∈ Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M)),
      (Module.AEval'.of U).symm a ∈ LinearMap.range δ by simpa using this _ hv
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    simpa using hu
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul P x _ hx =>
    obtain ⟨u, hu⟩ := hx
    refine ⟨aeval U P u, ?_⟩
    rw [← Module.End.mul_apply, ← (aeval_commute h P).eq, Module.End.mul_apply, hu]
    simp [Module.AEval'.of]

/-- The class of a cycle. -/
noncomputable def cycleClass (h : Commute U δ) (v : M) (hv : δ v = 0) : polynomialHomology U δ :=
  Submodule.Quotient.mk ⟨Module.AEval'.of U v, (mem_stableCycles h).2 hv⟩

/-- A class vanishes exactly when the cycle is a boundary. -/
theorem cycleClass_eq_zero (h : Commute U δ) {v : M} {hv : δ v = 0} :
    cycleClass h v hv = 0 ↔ v ∈ LinearMap.range δ := by
  rw [← mem_span_range h]
  exact Submodule.Quotient.mk_eq_zero _

/-- Two cycles that differ by a boundary have the same class. -/
theorem cycleClass_eq (h : Commute U δ) {v w : M} {hv : δ v = 0} {hw : δ w = 0}
    (hb : v - w ∈ LinearMap.range δ) : cycleClass h v hv = cycleClass h w hw :=
  (Submodule.Quotient.eq _).2 (by
    rw [Submodule.submoduleOf, Submodule.mem_comap, map_sub]
    simpa [map_sub] using (mem_span_range h).2 hb)

/-- A power of `U` applied to a cycle is a cycle. -/
theorem pow_apply_cycle (h : Commute U δ) {v : M} (hv : δ v = 0) (n : ℕ) : δ ((U ^ n) v) = 0 := by
  rw [← Module.End.mul_apply, ← (h.pow_left n).eq, Module.End.mul_apply, hv, map_zero]

/-- The powers of the variable act as powers of `U`. -/
theorem pow_smul_cycleClass (h : Commute U δ) (v : M) (hv : δ v = 0) (n : ℕ) :
    (X ^ n : R[X]) • cycleClass h v hv = cycleClass h ((U ^ n) v) (pow_apply_cycle h hv n) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval'.X_pow_smul_of _ _ n))

/-- Every class is the class of a cycle. -/
theorem exists_cycleClass_eq (h : Commute U δ) (c : polynomialHomology U δ) :
    ∃ (v : M) (hv : δ v = 0), cycleClass h v hv = c := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
  exact ⟨v, (mem_stableCycles h).1 ha, rfl⟩

/-- A functional `φ` that kills boundaries and turns `U` into the variable gives a functional on
the homology. -/
theorem exists_functional (h : Commute U δ) (φ : M →ₗ[R] R[X]) (hφ : φ ∘ₗ δ = 0)
    (hU : ∀ v, φ (U v) = X * φ v) :
    ∃ Φ : polynomialHomology U δ →ₗ[R[X]] R[X], ∀ v hv, Φ (cycleClass h v hv) = φ v := by
  refine ⟨Submodule.liftQ _
    ((LinearMap.ofAEval U φ fun v => hU v) ∘ₗ (stableCycles U δ).subtype) fun v hv => ?_,
    fun v hv => rfl⟩
  obtain ⟨u, hu⟩ := (Module.AEval'.of U).surjective (v : Module.AEval' U)
  have hb : Module.AEval'.of U u ∈
      Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M)) := hu ▸ hv
  obtain ⟨w, hw⟩ := (mem_span_range h).1 hb
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hu]
  change φ u = 0
  rw [← hw]
  exact LinearMap.congr_fun hφ w

/-- A cycle on which such a functional is not zero is killed by no power of the variable. -/
theorem pow_smul_cycleClass_ne_zero [_root_.IsDomain R] (h : Commute U δ) (φ : M →ₗ[R] R[X])
    (hφ : φ ∘ₗ δ = 0) (hU : ∀ v, φ (U v) = X * φ v) {v : M} {hv : δ v = 0} (hne : φ v ≠ 0)
    (n : ℕ) : (X ^ n : R[X]) • cycleClass h v hv ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_functional h φ hφ hU
  intro hz
  have := congrArg Φ hz
  rw [map_smul, map_zero, hΦ, smul_eq_mul] at this
  exact hne ((mul_eq_zero.1 this).resolve_left (pow_ne_zero n X_ne_zero))

variable {B : Type*} {U δ : Module.End R (B →₀ R)} {gr : B → ℤ} {k : ℤ}

/-- The class of a cycle supported in degree `k` has degree `k`. -/
theorem cycleClass_mem_piece (h : Commute U δ) {v : B →₀ R} {hv : δ v = 0}
    (hs : v ∈ Finsupp.supported R R {b | gr b = k}) :
    cycleClass h v hv ∈ homologyPiece U δ gr k :=
  AddSubgroup.subset_closure ⟨⟨_, (mem_stableCycles h).2 hv⟩, by simpa using hs, rfl⟩

/-- A class of degree `k` is the class of a cycle supported in degree `k`. -/
theorem exists_of_mem_piece (h : Commute U δ) {c : polynomialHomology U δ}
    (hc : c ∈ homologyPiece U δ gr k) :
    ∃ (v : B →₀ R) (hv : δ v = 0),
      v ∈ Finsupp.supported R R {b | gr b = k} ∧ cycleClass h v hv = c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨a, ha⟩, hs, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
    exact ⟨v, (mem_stableCycles h).1 ha, by simpa using hs, rfl⟩
  | zero => exact ⟨0, map_zero δ, zero_mem _, (cycleClass_eq_zero h).2 (zero_mem _)⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, hs, rfl⟩ := hx
    obtain ⟨w, hw, ht, rfl⟩ := hy
    exact ⟨v + w, by rw [map_add, hv, hw, add_zero], add_mem hs ht, rfl⟩
  | neg x _ hx =>
    obtain ⟨v, hv, hs, rfl⟩ := hx
    exact ⟨-v, by rw [map_neg, hv, neg_zero], neg_mem hs, rfl⟩

/-- In a degree without basis elements there is no class but zero. -/
theorem eq_zero_of_mem_piece (h : Commute U δ) (hk : ∀ b, gr b ≠ k) {c : polynomialHomology U δ}
    (hc : c ∈ homologyPiece U δ gr k) : c = 0 := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece h hc
  refine (cycleClass_eq_zero h).2 ?_
  suffices v = 0 by rw [this]; exact zero_mem _
  ext b
  exact (Finsupp.mem_supported' R v).1 hs b (hk b)

end HeegaardFloer.PolynomialHomology
