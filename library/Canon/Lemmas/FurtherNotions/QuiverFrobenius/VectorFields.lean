/-
Vector fields on the line: an action of gl_2 on the polynomials in one variable.
-/
import Canon.QuantumGroup.ClassicalRep
import Canon.QuantumGroup.QuantumQuiver.Action
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.DerivationAction
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Mathlib.Algebra.Polynomial.Derivation

/-!
# The action of `𝔤𝔩₂` on `ℂ[x]` by vector fields

One of the root vectors of `𝔤𝔩₂` acts by `d/dx`, the other by `-x² d/dx`. Evaluation at `0` is
unchanged by the second and not by the first.

* `FurtherNotions.QuantumQuiver.VectorFields.action b`: the two actions.
* `FurtherNotions.QuantumQuiver.VectorFields.trivialQuantum`: the trivial action of the quantum groups.
-/

noncomputable section

namespace FurtherNotions.QuantumQuiver.VectorFields

open QuantumGroup SourceTargetQuiver ReductiveDatum Polynomial
open scoped TensorProduct

/-- The bracket of the vector fields `p d/dx` and `r d/dx`. -/
theorem lie_mkDerivation (p r : ℂ[X]) : ⁅mkDerivation ℂ p, mkDerivation ℂ r⁆ =
    mkDerivation ℂ (derivative r * p - derivative p * r) := by
  refine Polynomial.derivation_ext ?_
  rw [Derivation.commutator_apply, mkDerivation_X, mkDerivation_X, mkDerivation_X,
    mkDerivation_apply, mkDerivation_apply, smul_eq_mul, smul_eq_mul]

/-- The Lie algebra `𝔤𝔩₂` acts on the polynomials in `x` by vector fields, with `e = d/dx` and
`f = -x² d/dx` if `b` is true, the other way round if not. -/
def lie (b : Bool) : (gl 2).lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ ℂ[X] ℂ[X] :=
  lieAlgebra.lift (gl 2)
    (AddMonoidHom.mk' (fun μ => mkDerivation ℂ
      ((if b then -(μ ((gl 2).root 0) : ℂ[X]) else (μ ((gl 2).root 0) : ℂ[X])) * X))
      fun μ ν => Polynomial.derivation_ext (by cases b <;> simp <;> ring))
    (fun _ => mkDerivation ℂ (if b then 1 else -X ^ 2))
    (fun _ => mkDerivation ℂ (if b then -X ^ 2 else 1))
    (fun μ ν => by
      simp only [AddMonoidHom.mk'_apply, lie_mkDerivation]
      refine Polynomial.derivation_ext ?_
      cases b <;> simp <;> ring)
    (fun μ i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      simp only [AddMonoidHom.mk'_apply, lie_mkDerivation]
      refine Polynomial.derivation_ext ?_
      cases b <;> simp [Algebra.smul_def]; ring)
    (fun μ i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      simp only [AddMonoidHom.mk'_apply, lie_mkDerivation]
      refine Polynomial.derivation_ext ?_
      cases b <;> simp [Algebra.smul_def]; ring)
    (fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      simp only [AddMonoidHom.mk'_apply, lie_mkDerivation]
      refine Polynomial.derivation_ext ?_
      have h : (gl 2).coroot 0 ((gl 2).root 0) = 2 := by decide
      rw [h]
      cases b <;> simp <;> ring)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

/-- The action of `𝔤𝔩₂` by vector fields, at the vertex of the quiver with one loop. -/
def action (b : Bool) : GlModuleAlgebra (Q := oneLoop) (fun _ => 2) ℂ[X] where
  atVertex _ := derivationModuleAlgebra (gl 2) (lie b)
  commute v w h := absurd (Subsingleton.elim (α := Fin 1) v w) h

/-- Evaluation at `0`. -/
abbrev evalZero : ℂ[X] →ₐ[ℂ] ℂ := Polynomial.aeval 0

/-- The root vector that acts by `-x² d/dx`, and its divided powers, do not move the value at
`0`. -/
theorem evalZero_iterate (D : Module.End ℂ ℂ[X])
    (hD : ∀ p, D p = mkDerivation ℂ (-X ^ 2 : ℂ[X]) p) (n : ℕ) (p : ℂ[X]) :
    evalZero (((n.factorial : ℂ)⁻¹ • D ^ n) p) = if n = 0 then evalZero p else 0 := by
  rcases n with - | n
  · simp
  · rw [if_neg n.succ_ne_zero, LinearMap.smul_apply, map_smul, pow_succ', Module.End.mul_apply, hD,
      mkDerivation_apply]
    simp

theorem act_e (b : Bool) (p : ℂ[X]) : ((action b).atVertex (0 : Fin 1)).act
    (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl 2) ℂ 0)) p =
      mkDerivation ℂ (if b then 1 else -X ^ 2 : ℂ[X]) p := by
  refine (derivationAct_ι _ (lie b) _ p).trans ?_
  rw [lie, lieAlgebra.lift_e]

theorem act_f (b : Bool) (p : ℂ[X]) : ((action b).atVertex (0 : Fin 1)).act
    (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl 2) ℂ 0)) p =
      mkDerivation ℂ (if b then -X ^ 2 else 1 : ℂ[X]) p := by
  refine (derivationAct_ι _ (lie b) _ p).trans ?_
  rw [lie, lieAlgebra.lift_f]

theorem act_h (b : Bool) (μ : (Fin 2 → ℤ) →+ ℤ) (p : ℂ[X]) : ((action b).atVertex (0 : Fin 1)).act
    (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl 2) ℂ μ)) p =
      ((if b then -μ ((gl 2).root 0) else μ ((gl 2).root 0) : ℤ) : ℂ) • (X * derivative p) := by
  refine (derivationAct_ι _ (lie b) _ p).trans ?_
  rw [lie, lieAlgebra.lift_h, AddMonoidHom.mk'_apply, mkDerivation_apply]
  cases b <;> simp [Algebra.smul_def] <;> ring

/-- The monomials are weight vectors. -/
theorem iSup_weightSpace (b : Bool) : ⨆ y, envelopingAlgebra.weightSpace (gl 2) ℂ
    ((action b).atVertex (0 : Fin 1)).act y = ⊤ := by
  refine top_le_iff.1 fun p _ => ?_
  induction p using Polynomial.induction_on' with
  | add p r hp hr => exact add_mem (hp trivial) (hr trivial)
  | monomial n c =>
    refine Submodule.mem_iSup_of_mem ((if b then -n else n : ℤ) • (gl 2).root 0)
      (envelopingAlgebra.mem_weightSpace.2 fun μ => ?_)
    rw [act_h, derivative_monomial, map_zsmul]
    rcases n with - | n
    · simp
    · rw [Nat.add_sub_cancel, X_mul_monomial, smul_monomial, smul_monomial]
      exact congrArg _ (by cases b <;> simp <;> ring)

/-- A weight vector of nonzero weight vanishes at `0`. -/
theorem evalZero_eq_zero (b : Bool) {y : Fin 2 → ℤ} (hy : y ≠ 0) {p : ℂ[X]}
    (hp : p ∈ envelopingAlgebra.weightSpace (gl 2) ℂ ((action b).atVertex (0 : Fin 1)).act y) :
    evalZero p = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have h := congrArg evalZero
    (envelopingAlgebra.mem_weightSpace.1 hp (Pi.evalAddMonoidHom (fun _ => ℤ) i))
  rw [act_h, map_smul, map_mul, Polynomial.aeval_X, zero_mul, smul_zero, map_smul] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (Int.cast_ne_zero.2 hi)

/-- A Hopf algebra acts on any algebra by its counit. -/
def trivialAction (H : Type*) [Semiring H] [Bialgebra ℂ H] (A : Type*) [Ring A] [Algebra ℂ A] :
    Bialgebra.ModuleAlgebra ℂ H A where
  act := (Algebra.ofId ℂ (Module.End ℂ A)).comp (Bialgebra.counitAlgHom ℂ H)
  act_mul h a b := by
    have key : ∀ t : H ⊗[ℂ] H, LinearMap.mul' ℂ A (_root_.TensorProduct.map
        (_root_.TensorProduct.lift
          ((Algebra.ofId ℂ (Module.End ℂ A)).comp (Bialgebra.counitAlgHom ℂ H)).toLinearMap)
        (_root_.TensorProduct.lift
          ((Algebra.ofId ℂ (Module.End ℂ A)).comp (Bialgebra.counitAlgHom ℂ H)).toLinearMap)
        (_root_.TensorProduct.tensorTensorTensorComm ℂ H H A A (t ⊗ₜ (a ⊗ₜ b)))) =
        Coalgebra.counit (R := ℂ) ((_root_.TensorProduct.lid ℂ H)
          ((Coalgebra.counit (R := ℂ) (A := H)).rTensor H t)) • (a * b) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [Algebra.ofId_apply, Module.algebraMap_end_apply, smul_smul, mul_comm]
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy, add_smul]
    rw [key, Coalgebra.rTensor_counit_comul]
    simp [Algebra.ofId_apply, Module.algebraMap_end_apply]
  act_one h := by simp [Algebra.ofId_apply, Module.algebraMap_end_apply]

/-- The trivial action of the quantum groups of all vertices. -/
def trivialQuantum (q : ℂˣ) (Q : SourceTargetQuiver) (d : Q.I₀ → ℕ) (A : Type*) [Ring A]
    [Algebra ℂ A] : QuantumGlModuleAlgebra q d A where
  fullAtVertex _ := trivialAction _ A
  commute_full _ _ _ _ _ := LinearMap.ext fun a => by
    simp [trivialAction, Algebra.ofId_apply, Module.algebraMap_end_apply, smul_smul, mul_comm]

theorem trivialAction_act {H : Type*} [Semiring H] [Bialgebra ℂ H] {A : Type*} [Ring A]
    [Algebra ℂ A] (h : H) (a : A) :
    (trivialAction H A).act h a = Coalgebra.counit (R := ℂ) h • a := by
  simp [trivialAction, Algebra.ofId_apply, Module.algebraMap_end_apply]

theorem trivialQuantum_act {q : ℂˣ} {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ} {A : Type*} [Ring A]
    [Algebra ℂ A] {v : Q.I₀} (h : RestrictedUq (gl (d v)).latticeDatum ℂ q) (a : A) :
    ((trivialQuantum q Q d A).atVertex v).act h a = Coalgebra.counit (R := ℂ) h • a := by
  refine (trivialAction_act (LusztigUq.ofRestricted (gl (d v)).latticeDatum q h) a).trans ?_
  rw [CoalgHomClass.counit_comp_apply]

/-- An algebra is graded with everything in degree zero. -/
theorem exists_trivialGrading (ι A : Type*) [AddCommGroup ι] [DecidableEq ι] [Ring A]
    [Algebra ℂ A] :
    ∃ (𝒜 : ι → Submodule ℂ A) (_ : GradedAlgebra 𝒜), 𝒜 0 = ⊤ ∧ ∀ y ≠ 0, 𝒜 y = ⊥ := by
  let 𝒜 : ι → Submodule ℂ A := fun y => if y = 0 then ⊤ else ⊥
  have h0 : ∀ a, a ∈ 𝒜 0 := fun a => by simp [𝒜]
  have h1 : ∀ y ≠ 0, ∀ a ∈ 𝒜 y, a = 0 := fun y hy a ha => by simpa [𝒜, hy] using ha
  have hm : SetLike.GradedMonoid 𝒜 :=
    { one_mem := h0 1
      mul_mem := fun x y a b ha hb => by
        rcases eq_or_ne x 0 with rfl | hx
        · rcases eq_or_ne y 0 with rfl | hy
          · exact (add_zero (0 : ι)).symm ▸ h0 _
          · rw [h1 y hy b hb, mul_zero]
            exact Submodule.zero_mem _
        · rw [h1 x hx a ha, zero_mul]
          exact Submodule.zero_mem _ }
  refine ⟨𝒜, { hm with
    toDecomposition := DirectSum.Decomposition.ofLinearMap 𝒜
      (DirectSum.lof ℂ ι (fun y => 𝒜 y) 0 ∘ₗ LinearMap.codRestrict (𝒜 0) LinearMap.id h0)
      (LinearMap.ext fun a => by simp)
      (DirectSum.linearMap_ext _ fun y => LinearMap.ext fun a => ?_) },
    by simp [𝒜], fun y hy => by simp [𝒜, hy]⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      DirectSum.coeLinearMap_lof]
    rfl
  · rw [show a = 0 from Subtype.ext (h1 y hy a a.2), map_zero, map_zero]

/-- Evaluation at `0` multiplies weights by any number, as only the constants survive. -/
theorem exists_grading (b : Bool) (q : ℂˣ) : ∃ (𝒜 : (Fin 2 → ℤ) → Submodule ℂ ℂ)
    (_ : GradedAlgebra 𝒜),
    (∀ μ y, ∀ a ∈ 𝒜 y, ((trivialQuantum q oneLoop (fun _ => 2) ℂ).atVertex (0 : Fin 1)).act
      (RestrictedUq.K (gl 2).latticeDatum ℂ q μ) a = ((q ^ μ y : ℂˣ) : ℂ) • a) ∧
    ∀ y, ∀ p ∈ envelopingAlgebra.weightSpace (gl 2) ℂ ((action b).atVertex (0 : Fin 1)).act y,
      evalZero p ∈ 𝒜 (orderOf q • y) := by
  obtain ⟨𝒜, h𝒜, h0, h1⟩ := exists_trivialGrading (Fin 2 → ℤ) ℂ
  refine ⟨𝒜, h𝒜, fun μ y a ha => ?_, fun y p hp => ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy
    · refine (trivialQuantum_act _ a).trans ?_
      rw [RestrictedUq.counit_K, map_zero, zpow_zero, Units.val_one]
    · rw [h1 y hy, Submodule.mem_bot] at ha
      rw [ha, map_zero, smul_zero]
  · rcases eq_or_ne y 0 with rfl | hy
    · rw [smul_zero, h0]
      exact Submodule.mem_top
    · rw [evalZero_eq_zero b hy hp]
      exact Submodule.zero_mem _

/-- If `n` is no multiple of a number, or a nonzero one, only zero is left. -/
theorem ite_dvd_div {A : Type*} [Zero A] (ℓ n : ℕ) (a : A) :
    (if ℓ ∣ n then if n / ℓ = 0 then a else 0 else 0) = if n = 0 then a else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn]
    split_ifs with h h'
    · exact absurd (by rw [← Nat.div_mul_cancel h, h', zero_mul]) hn
    all_goals rfl

/-- If `f` acts by `-x² d/dx`, its divided powers obey the law of a Frobenius morphism. -/
theorem evalZero_act_F (q : ℂˣ) (p : Fin 1) (n : ℕ) (z : ℂ[X]) :
    ((trivialQuantum q oneLoop (fun _ => 2) ℂ).atVertex (0 : Fin 1)).act
      (RestrictedUq.F (gl 2).latticeDatum ℂ q p n) (evalZero z) =
    if orderOf q ∣ n then evalZero (((action true).atVertex (0 : Fin 1)).act
      (envelopingAlgebra.F (gl 2) ℂ p (n / orderOf q)) z) else 0 := by
  rw [Subsingleton.elim p 0, envelopingAlgebra.F, map_smul, map_pow,
    evalZero_iterate _ (act_f true), ite_dvd_div]
  refine (trivialQuantum_act _ _).trans ?_
  rw [RestrictedUq.counit_F, ite_smul, one_smul, zero_smul]

/-- If `e` acts by `-x² d/dx`, its divided powers obey the law of a Frobenius morphism. -/
theorem evalZero_act_E (q : ℂˣ) (p : Fin 1) (n : ℕ) (z : ℂ[X]) :
    ((trivialQuantum q oneLoop (fun _ => 2) ℂ).atVertex (0 : Fin 1)).act
      (RestrictedUq.E (gl 2).latticeDatum ℂ q p n) (evalZero z) =
    if orderOf q ∣ n then evalZero (((action false).atVertex (0 : Fin 1)).act
      (envelopingAlgebra.E (gl 2) ℂ p (n / orderOf q)) z) else 0 := by
  rw [Subsingleton.elim p 0, envelopingAlgebra.E, map_smul, map_pow,
    evalZero_iterate _ (act_e false), ite_dvd_div]
  refine (trivialQuantum_act _ _).trans ?_
  rw [RestrictedUq.counit_E, ite_smul, one_smul, zero_smul]

end FurtherNotions.QuantumQuiver.VectorFields

end
