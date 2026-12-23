import Canon.Lemmas.Khovanov.Frobenius
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The quotient of the dual numbers by the span of `ε`

Khovanov's Frobenius algebra is `V = R[ε]`, free on `1` and `ε`.  This file collects facts about
the quotient `V ⧸ R ∙ ε` by the submodule spanned by `ε` and about the tensor product
`V ⊗ (V ⧸ R ∙ ε)`, the modules between which the reduced multiplication and comultiplication act:

* `KhovanovB.mem_span_eps_iff`: the span of `ε` consists of the dual numbers with first
  coordinate zero, and it is preserved by multiplication (`KhovanovB.mul_mem_span_eps`);
* `KhovanovB.quotEpsEquiv`: the quotient is free of rank one on the class of `1`, through
  `[a] ↦ a.fst`;
* `KhovanovB.tensorQuotEpsEquiv`: `V ⊗ (V ⧸ R ∙ ε)` is identified with `V` through
  `a ⊗ [b] ↦ b.fst • a`, so that it is free on `1 ⊗ [1]` and `ε ⊗ [1]`;
* extensionality for linear maps out of these two modules.
-/

open scoped TensorProduct DualNumber

namespace KhovanovB

variable {R : Type*} [CommRing R]

/-- The span of `ε` consists of the dual numbers whose first coordinate vanishes. -/
theorem mem_span_eps_iff {a : R[ε]} : a ∈ R ∙ (ε : R[ε]) ↔ a.fst = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h
    refine ⟨a.snd, ?_⟩
    ext <;> simp [h]

/-- The span of `ε` is preserved by multiplication with any dual number. -/
theorem mul_mem_span_eps (a : R[ε]) {b : R[ε]} (hb : b ∈ R ∙ (ε : R[ε])) :
    a * b ∈ R ∙ (ε : R[ε]) := by
  rw [mem_span_eps_iff] at hb ⊢
  simp [hb]

/-- The class of `ε` in the quotient by the span of `ε` is zero. -/
@[simp]
theorem mk_eps : (Submodule.Quotient.mk ε : R[ε] ⧸ R ∙ (ε : R[ε])) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)

/-- The quotient map kills `ε`. -/
theorem mkQ_eps : (R ∙ (ε : R[ε])).mkQ ε = 0 :=
  mk_eps

/-- The linear functional `[a] ↦ a.fst` on the quotient of the dual numbers by the span of `ε`. -/
noncomputable def quotEpsFst : (R[ε] ⧸ R ∙ (ε : R[ε])) →ₗ[R] R :=
  (R ∙ (ε : R[ε])).liftQ (TrivSqZeroExt.fstHom R R R).toLinearMap fun _ ha =>
    mem_span_eps_iff.1 ha

/-- The functional `quotEpsFst` sends the class of `a` to `a.fst`. -/
@[simp]
theorem quotEpsFst_mk (a : R[ε]) :
    quotEpsFst (Submodule.Quotient.mk a : R[ε] ⧸ R ∙ (ε : R[ε])) = a.fst :=
  rfl

/-- The functional `quotEpsFst` sends the image of `a` under the quotient map to `a.fst`. -/
theorem quotEpsFst_mkQ (a : R[ε]) : quotEpsFst ((R ∙ (ε : R[ε])).mkQ a) = a.fst :=
  rfl

/-- Every class of the quotient by the span of `ε` is a multiple of the class of `1`. -/
theorem mkQ_eq_fst_smul (a : R[ε]) :
    (R ∙ (ε : R[ε])).mkQ a = a.fst • (R ∙ (ε : R[ε])).mkQ 1 := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_span_eps_iff]
  simp

/-- A class of the quotient by the span of `ε` is its first coordinate times the class of
`1`. -/
theorem eq_quotEpsFst_smul (x : R[ε] ⧸ R ∙ (ε : R[ε])) :
    x = quotEpsFst x • (R ∙ (ε : R[ε])).mkQ 1 := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [quotEpsFst_mkQ, ← mkQ_eq_fst_smul]

/-- The quotient of the dual numbers by the span of `ε` is free of rank one on the class of `1`:
the linear equivalence `[a] ↦ a.fst` with the ground ring. -/
noncomputable def quotEpsEquiv : (R[ε] ⧸ R ∙ (ε : R[ε])) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap quotEpsFst
    (LinearMap.toSpanSingleton R _ ((R ∙ (ε : R[ε])).mkQ 1))
    (LinearMap.ext fun r => by simp)
    (LinearMap.ext fun x => by simpa using (eq_quotEpsFst_smul x).symm)

/-- The equivalence `quotEpsEquiv` sends the class of `a` to `a.fst`. -/
@[simp]
theorem quotEpsEquiv_mk (a : R[ε]) :
    quotEpsEquiv (Submodule.Quotient.mk a : R[ε] ⧸ R ∙ (ε : R[ε])) = a.fst :=
  rfl

/-- The equivalence `quotEpsEquiv` sends the image of `a` under the quotient map to `a.fst`. -/
theorem quotEpsEquiv_mkQ (a : R[ε]) : quotEpsEquiv ((R ∙ (ε : R[ε])).mkQ a) = a.fst :=
  rfl

/-- Over a nontrivial ring the class of `1` in the quotient by the span of `ε` is not zero. -/
theorem mkQ_one_ne_zero [Nontrivial R] : (R ∙ (ε : R[ε])).mkQ 1 ≠ 0 := by
  intro h
  have := congrArg quotEpsFst h
  simp at this

/-- Two linear maps out of the quotient by the span of `ε` agree as soon as they agree on the
class of `1`. -/
theorem quotEps_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (R[ε] ⧸ R ∙ (ε : R[ε])) →ₗ[R] M}
    (h : f ((R ∙ (ε : R[ε])).mkQ 1) = g ((R ∙ (ε : R[ε])).mkQ 1)) : f = g := by
  refine LinearMap.ext fun x => ?_
  rw [eq_quotEpsFst_smul x, map_smul, map_smul, h]

/-- The identification of `V ⊗ (V ⧸ R ∙ ε)` with `V = R[ε]`, `a ⊗ [b] ↦ b.fst • a`. -/
noncomputable def tensorQuotEpsEquiv : R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) ≃ₗ[R] R[ε] :=
  (TensorProduct.congr (LinearEquiv.refl R R[ε]) quotEpsEquiv).trans (TensorProduct.rid R R[ε])

/-- The identification `tensorQuotEpsEquiv` sends the tensor of `a` with the class of `b` to `b.fst
• a`. -/
@[simp]
theorem tensorQuotEpsEquiv_tmul_mk (a b : R[ε]) :
    tensorQuotEpsEquiv (a ⊗ₜ[R] (Submodule.Quotient.mk b : R[ε] ⧸ R ∙ (ε : R[ε]))) =
      b.fst • a := by
  simp [tensorQuotEpsEquiv]

/-- The identification `tensorQuotEpsEquiv` sends the tensor of `a` with the image of `b` under the
quotient map to `b.fst • a`. -/
theorem tensorQuotEpsEquiv_tmul (a b : R[ε]) :
    tensorQuotEpsEquiv (a ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ b) = b.fst • a :=
  tensorQuotEpsEquiv_tmul_mk a b

/-- Over a nontrivial ring `ε ⊗ [1]` is not zero in `V ⊗ (V ⧸ R ∙ ε)`. -/
theorem eps_tmul_mkQ_one_ne_zero [Nontrivial R] :
    (ε : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1 ≠ 0 := by
  intro h
  have := congrArg (fun x => (tensorQuotEpsEquiv x).snd) h
  simp at this

/-- Over a nontrivial ring `1 ⊗ [1]` is not zero in `V ⊗ (V ⧸ R ∙ ε)`. -/
theorem one_tmul_mkQ_one_ne_zero [Nontrivial R] :
    (1 : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1 ≠ 0 := by
  intro h
  have := congrArg (fun x => (tensorQuotEpsEquiv x).fst) h
  simp at this

/-- Two linear maps out of `V ⊗ (V ⧸ R ∙ ε)` agree as soon as they agree on `1 ⊗ [1]` and on
`ε ⊗ [1]`. -/
theorem tensorQuotEps_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : R[ε] ⊗[R] (R[ε] ⧸ R ∙ (ε : R[ε])) →ₗ[R] M}
    (h1 : f ((1 : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1) =
      g ((1 : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1))
    (hε : f ((ε : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1) =
      g ((ε : R[ε]) ⊗ₜ[R] (R ∙ (ε : R[ε])).mkQ 1)) : f = g := by
  apply TensorProduct.ext
  apply dualNumber_linearMap_ext
  · exact quotEps_linearMap_ext (by simpa using h1)
  · exact quotEps_linearMap_ext (by simpa using hε)

end KhovanovB
