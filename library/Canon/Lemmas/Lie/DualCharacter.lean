/-
An automorphism that carries the characters of a simple Lie algebra to those of the duals.
-/
import Canon.Lemmas.Lie.EnvelopingPowerSpan
import Canon.Lemmas.LieAlgebra.Classification.ChevalleyRestriction
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Mathlib.Algebra.Lie.Basis.Prod
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The automorphism that exchanges a representation with its dual

A simple Lie algebra over an algebraically closed field of characteristic zero has an automorphism
`θ` that negates a Cartan subalgebra: it exchanges the two halves of a system of Chevalley
generators.  For every finite-dimensional representation `ρ` the composite `ρ ∘ θ` has the
characters of the dual representation: the trace of a product `ρ (θ x₁) ⋯ ρ (θ xₙ)` is `(-1)ⁿ`
times the trace of `ρ xₙ ⋯ ρ x₁`.

On the Cartan subalgebra this is clear; the symmetrised difference of the two sides is an
invariant symmetric multilinear form, hence zero by the Chevalley restriction, so the two sides
agree on powers, and the powers span the enveloping algebra.

## Main results

* `LieAlgebra.IsSimple.exists_lieEquiv_apply_eq_neg`: the automorphism.
* `LieAlgebra.IsSimple.exists_lieEquiv_forall_trace_eq`: its action on traces of products.
-/

open Finset Function Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieHom

variable {K L A : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [Ring A] [Algebra K A]

/-- The commutator with the image of `z` acts on a product of images as a derivation. -/
theorem sum_prod_ofFn_update (π : L →ₗ⁅K⁆ A) (z : L) :
    ∀ {n : ℕ} (x : Fin n → L),
      ∑ i, (List.ofFn fun m => π (update x i ⁅z, x i⁆ m)).prod =
        π z * (List.ofFn fun m => π (x m)).prod - (List.ofFn fun m => π (x m)).prod * π z
  | 0, x => by simp
  | n + 1, x => by
    have hzero : ∀ v, (List.ofFn fun m => π (update x 0 v m)).prod =
        π v * (List.ofFn fun m => π (x m.succ)).prod := fun v => by
      rw [List.ofFn_succ, List.prod_cons, update_self]
      simp only [update_of_ne (Fin.succ_ne_zero _)]
    have hsucc : ∀ i v, (List.ofFn fun m => π (update x (Fin.succ i) v m)).prod =
        π (x 0) * (List.ofFn fun m => π (update (fun m => x m.succ) i v m)).prod := fun i v => by
      rw [List.ofFn_succ, List.prod_cons, update_of_ne (Fin.succ_ne_zero i).symm]
      congr 2
      refine congrArg _ (funext fun m => ?_)
      rcases eq_or_ne m i with rfl | h
      · rw [update_self, update_self]
      · rw [update_of_ne h, update_of_ne fun e => h (Fin.succ_injective _ e)]
    rw [Fin.sum_univ_succ, hzero, Finset.sum_congr rfl fun i _ => hsucc i _, ← Finset.mul_sum,
      sum_prod_ofFn_update π z fun m => x m.succ, LieHom.map_lie, Ring.lie_def, List.ofFn_succ,
      List.prod_cons]
    noncomm_ring

end LieHom

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {V : Type*} [AddCommGroup V]
  [Module K V]

/-- The symmetrised trace form of a representation in degree `n`. -/
noncomputable def symmTraceForm (π : L →ₗ⁅K⁆ Module.End K V) (n : ℕ) :
    MultilinearMap K (fun _ : Fin n => L) K :=
  ∑ σ : Equiv.Perm (Fin n), ((LinearMap.trace K V).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin K n (Module.End K V)).compLinearMap
      fun _ => (π : L →ₗ[K] Module.End K V))).domDomCongr σ

/-- The value of the symmetrised trace form. -/
theorem symmTraceForm_apply (π : L →ₗ⁅K⁆ Module.End K V) {n : ℕ} (x : Fin n → L) :
    symmTraceForm π n x =
      ∑ σ : Equiv.Perm (Fin n), LinearMap.trace K V (List.ofFn fun i => π (x (σ i))).prod := by
  simp [symmTraceForm]

/-- The symmetrised trace form is symmetric. -/
theorem symmTraceForm_comp (π : L →ₗ⁅K⁆ Module.End K V) {n : ℕ} (τ : Equiv.Perm (Fin n))
    (x : Fin n → L) : symmTraceForm π n (x ∘ τ) = symmTraceForm π n x := by
  rw [symmTraceForm_apply, symmTraceForm_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

/-- The symmetrised trace form is invariant. -/
theorem sum_symmTraceForm_update (π : L →ₗ⁅K⁆ Module.End K V) {n : ℕ} (z : L) (x : Fin n → L) :
    ∑ i, symmTraceForm π n (update x i ⁅z, x i⁆) = 0 := by
  simp only [symmTraceForm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have e : ∀ i m, update x (σ i) ⁅z, x (σ i)⁆ (σ m) = update (x ∘ σ) i ⁅z, (x ∘ σ) i⁆ m := by
    intro i m
    rcases eq_or_ne m i with rfl | h
    · rw [update_self, update_self]
      rfl
    · rw [update_of_ne h, update_of_ne (σ.injective.ne h)]
      rfl
  rw [← Equiv.sum_comp σ]
  simp only [e]
  rw [← map_sum, LieHom.sum_prod_ofFn_update, map_sub, LinearMap.trace_mul_comm, sub_self]

variable [CharZero K] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- An endomorphism that negates a splitting Cartan subalgebra gives the powers the traces of the
powers of the negatives. -/
theorem trace_pow_comp_eq {θ : L →ₗ⁅K⁆ L} (hθ : ∀ h ∈ H, θ h = -h)
    (ρ : L →ₗ⁅K⁆ Module.End K V) (x : L) (n : ℕ) :
    LinearMap.trace K V (ρ (θ x) ^ n) = (-1) ^ n * LinearMap.trace K V (ρ x ^ n) := by
  obtain ⟨F, hF⟩ : ∃ F, F = symmTraceForm (ρ.comp θ) n - (-1 : K) ^ n • symmTraceForm ρ n :=
    ⟨_, rfl⟩
  have hzero : F = 0 := by
    refine IsKilling.multilinearMap_eq_zero_of_forall_mem_cartan (H := H) F (fun σ y => ?_)
      (fun z y => ?_) fun y hy => ?_
    · simp only [hF, _root_.sub_apply, _root_.smul_apply, symmTraceForm_comp]
    · simp only [hF, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, sum_symmTraceForm_update, mul_zero, sub_zero]
    · have hneg : ∀ m : ℕ, ∀ a : Fin m → L, (∀ i, a i ∈ H) →
          (List.ofFn fun i => ρ.comp θ (a i)).prod =
            (-1 : K) ^ m • (List.ofFn fun i => ρ (a i)).prod := by
        intro m
        induction m with
        | zero => intro a _; simp
        | succ m ih =>
          intro a ha
          rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ (f := fun i => ρ (a i)),
            List.prod_cons, ih _ fun i => ha i.succ, LieHom.comp_apply, hθ _ (ha 0), map_neg,
            mul_smul_comm, neg_mul, smul_neg, ← neg_smul, pow_succ', neg_one_mul]
      simp only [hF, _root_.sub_apply, _root_.smul_apply, symmTraceForm_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [hneg n _ fun i => hy (σ i), map_smul, smul_eq_mul, sub_self]
  have h := congrFun (congrArg DFunLike.coe hzero) fun _ => x
  simp only [hF, _root_.sub_apply, _root_.smul_apply, symmTraceForm_apply,
    LieHom.comp_apply, List.ofFn_const, List.prod_replicate, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, _root_.zero_apply] at h
  rw [mul_left_comm, ← mul_sub, mul_eq_zero, Nat.cast_eq_zero, sub_eq_zero] at h
  exact h.resolve_left n.factorial_ne_zero

/-- The trace form of a representation composed with an endomorphism that negates a splitting
Cartan subalgebra is, on every product, the trace form of the dual representation. -/
theorem trace_map_comp_eq {θ : L →ₗ⁅K⁆ L} (hθ : ∀ h ∈ H, θ h = -h)
    (ρ : L →ₗ⁅K⁆ Module.End K V) (l : List L) :
    LinearMap.trace K V (l.map fun x => ρ (θ x)).prod =
      (-1) ^ l.length * LinearMap.trace K V (l.map ρ).reverse.prod := by
  let opp : L →ₗ⁅K⁆ (Module.End K V)ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (-ρ x)
      map_add' := fun x y => by simp [add_comm]
      map_smul' := fun r x => by simp
      map_lie' := fun {x y} => by
        apply MulOpposite.unop_injective
        simp [LieHom.map_lie, Ring.lie_def] }
  let A := UniversalEnvelopingAlgebra.lift K (ρ.comp θ)
  let B := UniversalEnvelopingAlgebra.lift K opp
  have hAB : ∀ u : UniversalEnvelopingAlgebra K L,
      LinearMap.trace K V (A u) = LinearMap.trace K V (B u).unop := by
    intro u
    have hu : u ∈ Submodule.span K
        (Set.range fun p : L × ℕ => UniversalEnvelopingAlgebra.ι K p.1 ^ p.2) := by
      rw [UniversalEnvelopingAlgebra.span_range_ι_pow]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨x, j⟩, rfl⟩ := hu
      simp only [A, B, opp, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
        LieHom.coe_mk, MulOpposite.unop_pow, MulOpposite.unop_op]
      rw [trace_pow_comp_eq hθ ρ x j, ← neg_one_smul K (ρ x), smul_pow, map_smul, smul_eq_mul]
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, MulOpposite.unop_add, hu, hv]
    | smul r u _ hu => simp only [map_smul, MulOpposite.unop_smul, hu]
  have key : ∀ l : List L, (B (l.map (UniversalEnvelopingAlgebra.ι K)).prod).unop =
      (-1 : K) ^ l.length • (l.map ρ).reverse.prod := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, MulOpposite.unop_mul, ih, List.map_cons,
        List.reverse_cons, List.prod_append, List.prod_singleton, List.length_cons]
      simp only [B, opp, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_mk,
        MulOpposite.unop_op]
      rw [smul_mul_assoc, mul_neg, smul_neg, ← neg_smul, pow_succ', neg_one_mul]
  have h := hAB (l.map (UniversalEnvelopingAlgebra.ι K)).prod
  rw [key, map_list_prod, List.map_map, map_smul, smul_eq_mul] at h
  simp only [A, comp_def, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply] at h
  exact h

namespace IsSimple

variable (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsSimple K L]

/-- A simple Lie algebra over an algebraically closed field of characteristic zero has an
automorphism that negates a Cartan subalgebra. -/
theorem exists_lieEquiv_apply_eq_neg :
    ∃ (H : LieSubalgebra K L) (_ : H.IsCartanSubalgebra) (θ : L ≃ₗ⁅K⁆ L), ∀ h ∈ H, θ h = -h := by
  obtain ⟨H, hH, b₀, b, -⟩ := IsKilling.exists_cartanSubalgebra_base_basis K L
  obtain ⟨θ, hθ⟩ : ∃ θ : L ≃ₗ⁅K⁆ L, ∀ i, θ (b.h i) = -b.h i := by
    refine ⟨Basis.equivOfReindex (Equiv.refl _) b b.symm (by simp), fun i => ?_⟩
    unfold Basis.equivOfReindex
    rw [LieEquiv.trans_apply]
    refine (congrArg _ ((LieEquiv.symm_apply_eq (y := ?y) _).2 ?_)).trans ?_
    case y =>
      exact ⟨(b.h i, b.symm.h i), LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩))⟩
    · rfl
    · rfl
  refine ⟨H, hH, θ, fun h hh => ?_⟩
  rw [← LieSubalgebra.mem_toSubmodule, b.coe_cartan_eq_span] at hh
  induction hh using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact hθ i
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, neg_add]
  | smul r u _ hu => rw [map_smul, hu, smul_neg]

universe v

/-- **The dual character.**  A simple Lie algebra over an algebraically closed field of
characteristic zero has an automorphism `θ` such that, for every representation, the trace of a
product of values of `ρ ∘ θ` is the trace of the product of the values of the dual representation:
`(-1) ^ n` times the trace of the product of the `n` values of `ρ` in the reversed order. -/
theorem exists_lieEquiv_forall_trace_eq :
    ∃ θ : L ≃ₗ⁅K⁆ L, ∀ (V : Type v) [AddCommGroup V] [Module K V]
      (ρ : L →ₗ⁅K⁆ Module.End K V) (l : List L),
        LinearMap.trace K V (l.map fun x => ρ (θ x)).prod =
          (-1) ^ l.length * LinearMap.trace K V (l.map ρ).reverse.prod := by
  obtain ⟨H, hH, θ, hθ⟩ := exists_lieEquiv_apply_eq_neg K L
  exact ⟨θ, fun V _ _ ρ l => trace_map_comp_eq (H := H) (θ := θ.toLieHom) hθ ρ l⟩

end IsSimple

end LieAlgebra
