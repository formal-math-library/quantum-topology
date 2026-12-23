import Canon.Lemmas.FurtherTheory.RadicalQuotient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The C*-quotient of a positive trace

A positive trace on a finite-dimensional *-algebra has a C*-quotient: the algebra modulo the
radical is a Hilbert space for `⟨a, b⟩ = f (a* b)` and the algebra acts on it from the left.

## Main result

* `FurtherTheory.RadicalQuotient.exists_of_trace`.
-/

namespace FurtherTheory.RadicalQuotient

open ComplexConjugate

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The radical of a linear form as a subspace. -/
def radical (f : A →ₗ[ℂ] ℂ) : Submodule ℂ A where
  carrier := {a | ∀ b, f (a * b) = 0}
  add_mem' {a a'} ha ha' b := by simp [add_mul, ha b, ha' b]
  zero_mem' := by simp
  smul_mem' c a ha b := by simp [ha b]

/-- Membership in the radical. -/
theorem mem_radical {f : A →ₗ[ℂ] ℂ} {a : A} : a ∈ radical f ↔ ∀ b, f (a * b) = 0 := Iff.rfl

variable {f : A →ₗ[ℂ] ℂ} {st : A → A}

/-- The radical of a trace is a left ideal. -/
theorem mul_mem_radical (htr : ∀ a b, f (a * b) = f (b * a)) (c : A) {a : A}
    (ha : a ∈ radical f) : c * a ∈ radical f := fun b => by
  rw [mul_assoc, htr, mul_assoc]
  exact ha _

/-- For a positive trace the sesquilinear form vanishes against the radical on either side. -/
theorem form_radical (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b)
    (hpos : ∀ a, 0 ≤ (f (st a * a)).re ∧ (f (st a * a)).im = 0)
    (htr : ∀ a b, f (a * b) = f (b * a)) {a : A} (ha : a ∈ radical f) (b : A) :
    f (st b * a) = 0 ∧ f (st a * b) = 0 := by
  have h : f (st b * a) = 0 := by rw [htr]; exact ha _
  exact ⟨h, by rw [form_conj hst hpos b a, h, map_zero]⟩

/-- The form `(x, y) ↦ f (x* y)` on the quotient by the radical. -/
theorem exists_form (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b)
    (hpos : ∀ a, 0 ≤ (f (st a * a)).re ∧ (f (st a * a)).im = 0)
    (htr : ∀ a b, f (a * b) = f (b * a)) :
    ∃ B : A ⧸ radical f → A ⧸ radical f → ℂ,
      ∀ a b, B (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = f (st a * b) := by
  refine ⟨fun x y => Quotient.liftOn₂' x y (fun a b => f (st a * b)) ?_, fun a b => rfl⟩
  intro a b a' b' ha hb
  rw [Submodule.quotientRel_def] at ha hb
  have hsub : ∀ u v : A, st (u - v) = st u - st v := fun u v => by
    rw [eq_sub_iff_add_eq, ← st_add hst, sub_add_cancel]
  have h1 := (form_radical hst hpos htr ha b).2
  have h2 := (form_radical hst hpos htr hb a').1
  rw [hsub, sub_mul, map_sub, sub_eq_zero] at h1
  rw [mul_sub, map_sub, sub_eq_zero] at h2
  exact h1.trans h2

/-- **A positive trace on a finite-dimensional *-algebra has a C*-quotient.** -/
theorem exists_of_trace [FiniteDimensional ℂ A]
    (hst : ∀ (c : ℂ) a b, st (a + c • b) = st a + conj c • st b)
    (hmul : ∀ a b, st (a * b) = st b * st a) (hinv : ∀ a, st (st a) = a)
    (hpos : ∀ a, 0 ≤ (f (st a * a)).re ∧ (f (st a * a)).im = 0)
    (htr : ∀ a b, f (a * b) = f (b * a)) :
    ∃ (k : ℕ) (π : A →ₐ[ℂ] (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))),
      Subfactor.IsRadicalCStarQuotient f st π := by
  obtain ⟨B, hB⟩ := exists_form hst hpos htr
  let core : InnerProductSpace.Core ℂ (A ⧸ radical f) :=
    { inner := B
      conj_inner_symm := fun x y => by
        induction x using Submodule.Quotient.induction_on with
        | H a => induction y using Submodule.Quotient.induction_on with
          | H b => rw [hB, hB, form_conj hst hpos a b]
                   exact Complex.conj_conj _
      re_inner_nonneg := fun x => by
        induction x using Submodule.Quotient.induction_on with
        | H a => rw [hB]; exact (hpos a).1
      add_left := fun x y z => by
        induction x using Submodule.Quotient.induction_on with
        | H a => induction y using Submodule.Quotient.induction_on with
          | H b => induction z using Submodule.Quotient.induction_on with
            | H c => rw [← Submodule.Quotient.mk_add, hB, hB, hB, st_add hst, add_mul, map_add]
      smul_left := fun x y r => by
        induction x using Submodule.Quotient.induction_on with
        | H a => induction y using Submodule.Quotient.induction_on with
          | H b => rw [← Submodule.Quotient.mk_smul, hB, hB, st_smul hst, smul_mul_assoc,
                     map_smul, smul_eq_mul]
      definite := fun x => by
        induction x using Submodule.Quotient.induction_on with
        | H a =>
          intro ha
          rw [Submodule.Quotient.mk_eq_zero, mem_radical]
          intro b
          rw [hB] at ha
          rw [htr, ← hinv b]
          exact form_eq_zero_of_null hst hpos ha _ }
  let : NormedAddCommGroup (A ⧸ radical f) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (A ⧸ radical f) _ _ _ core
  let : InnerProductSpace ℂ (A ⧸ radical f) := InnerProductSpace.ofCore core.toCore
  have : CompleteSpace (A ⧸ radical f) := FiniteDimensional.complete ℂ _
  have hinner : ∀ a b : A, inner ℂ (Submodule.Quotient.mk a : A ⧸ radical f)
      (Submodule.Quotient.mk b : A ⧸ radical f) = f (st a * b) := hB
  let L : A →ₐ[ℂ] ((A ⧸ radical f) →L[ℂ] (A ⧸ radical f)) :=
    AlgHom.ofLinearMap
      { toFun := fun a => LinearMap.toContinuousLinearMap
          ((radical f).mapQ (radical f) (LinearMap.mulLeft ℂ a)
            fun x hx => mul_mem_radical htr a hx)
        map_add' := fun a b => by
          ext x
          induction x using Submodule.Quotient.induction_on with
          | H y => exact congrArg Submodule.Quotient.mk (add_mul a b y)
        map_smul' := fun c a => by
          ext x
          induction x using Submodule.Quotient.induction_on with
          | H y => exact congrArg Submodule.Quotient.mk (smul_mul_assoc c a y) }
      (by
        ext x
        induction x using Submodule.Quotient.induction_on with
        | H y => exact congrArg Submodule.Quotient.mk (one_mul y))
      (fun a b => by
        ext x
        induction x using Submodule.Quotient.induction_on with
        | H y => exact congrArg Submodule.Quotient.mk (mul_assoc a b y))
  have hL : ∀ a y : A, L a (Submodule.Quotient.mk y) = Submodule.Quotient.mk (a * y) :=
    fun a y => rfl
  let b := stdOrthonormalBasis ℂ (A ⧸ radical f)
  let e := b.repr.conjStarAlgEquiv
  refine ⟨_, e.toAlgEquiv.toAlgHom.comp L, hst, hmul, hinv, hpos, fun a => ?_, fun a => ?_,
    inferInstance⟩
  · refine (map_eq_zero_iff e (EquivLike.injective e)).trans ⟨fun ha => ?_, fun ha => ?_⟩
    · have h0 : L a = 0 := ha
      have h1 : L a (Submodule.Quotient.mk 1) = 0 := by rw [h0]; rfl
      rwa [hL, mul_one, Submodule.Quotient.mk_eq_zero, mem_radical] at h1
    · show L a = 0
      ext x
      induction x using Submodule.Quotient.induction_on with
      | H y =>
        rw [hL, zero_apply, Submodule.Quotient.mk_eq_zero]
        intro c
        rw [mul_assoc]
        exact ha _
  · show e (L (st a)) = star (e (L a))
    rw [← map_star]
    refine congrArg e ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | H u => induction y using Submodule.Quotient.induction_on with
      | H v => rw [hL, hL, hinner, hinner, hmul, hinv, mul_assoc]

end FurtherTheory.RadicalQuotient
