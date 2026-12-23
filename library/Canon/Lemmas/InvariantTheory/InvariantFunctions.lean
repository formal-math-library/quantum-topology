import Canon.Lemmas.InvariantTheory.TraceRelations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Group.End
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Invariant regular functions on representations in `SL_n`

For an algebraically closed field `K` of characteristic zero, a group `G` and `n ≥ 1`, a function
on `Hom(G, SL_n(K))` that is polynomial in the matrix entries and constant along conjugation is a
polynomial in the trace functions `ρ ↦ tr ρ(g)`
(`InvariantTheory.mem_adjoin_trace_of_invariant_function`).
-/

namespace InvariantTheory

open Equiv Function Matrix
open scoped MatrixGroups

universe u v

variable {K : Type v} [Field K] {n : ℕ} {G : Type u} [Group G]

/-- The matrix of entry functions of the image of `g`. -/
def entryMatrix (K : Type v) [Field K] (n : ℕ) (g : G) :
    Matrix (Fin n) (Fin n) ((G →* SL(n, K)) → K) :=
  Matrix.of fun i j ρ => (ρ g : Matrix (Fin n) (Fin n) K) i j

/-- The entry matrices are multiplicative. -/
theorem entryMatrix_mul (g h : G) :
    entryMatrix K n (g * h) = entryMatrix K n g * entryMatrix K n h := by
  funext i j ρ
  simp [entryMatrix, mul_apply, Finset.sum_apply]

/-- The entry matrix of the identity element is the identity. -/
theorem entryMatrix_one : entryMatrix K n (1 : G) = 1 := by
  funext i j ρ
  simp [entryMatrix, one_apply]
  split_ifs <;> rfl

/-- The products of `d` entry functions span this space. -/
def entryProductSpan (K : Type v) [Field K] (n : ℕ) (G : Type u) [Group G] (d : ℕ) :
    Submodule K ((G →* SL(n, K)) → K) :=
  Submodule.span K (Set.range fun p : (Fin d → G) × (Fin d → Fin n) × (Fin d → Fin n) =>
    ∏ x, entryMatrix K n (p.1 x) (p.2.1 x) (p.2.2 x))

/-- Products of products of entries. -/
theorem mul_mem_entryProductSpan {a b : ℕ} {x y : (G →* SL(n, K)) → K}
    (hx : x ∈ entryProductSpan K n G a) (hy : y ∈ entryProductSpan K n G b) :
    x * y ∈ entryProductSpan K n G (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [entryProductSpan, entryProductSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
  refine Submodule.subset_span
    ⟨(Fin.append p.1 q.1, Fin.append p.2.1 q.2.1, Fin.append p.2.2 q.2.2), ?_⟩
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Longer products of entries give everything that shorter ones give. -/
theorem entryProductSpan_mono [NeZero n] {a b : ℕ} (hab : a ≤ b) :
    entryProductSpan K n G a ≤ entryProductSpan K n G b := by
  intro x hx
  have h1 : (1 : (G →* SL(n, K)) → K) ∈ entryProductSpan K n G (b - a) :=
    Submodule.subset_span ⟨(fun _ => 1, fun _ => 0, fun _ => 0), by simp [entryMatrix_one]⟩
  have := mul_mem_entryProductSpan hx h1
  rwa [mul_one, Nat.add_sub_cancel' hab] at this

/-- First fundamental theorem for `SL_n`-representations: a function on the representations that
is a polynomial in the matrix entries and is invariant under conjugation is a polynomial in the
trace functions. -/
theorem mem_adjoin_trace_of_invariant_function [CharZero K] [IsAlgClosed K] [NeZero n]
    {f : (G →* SL(n, K)) → K}
    (hf : f ∈ Algebra.adjoin K (Set.range fun (x : G × Fin n × Fin n) (ρ : G →* SL(n, K)) =>
      (ρ x.1 : Matrix (Fin n) (Fin n) K) x.2.1 x.2.2))
    (hinv : ∀ (A : SL(n, K)) ρ, f ((MulAut.conj A).toMonoidHom.comp ρ) = f ρ) :
    f ∈ Algebra.adjoin K (Set.range fun (g : G) (ρ : G →* SL(n, K)) =>
      (ρ g : Matrix (Fin n) (Fin n) K).trace) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, f ∈ entryProductSpan K n G d := by
    clear hinv
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨g, i, j⟩, rfl⟩ := hx
      exact ⟨1, Submodule.subset_span ⟨(fun _ => g, fun _ => i, fun _ => j), by simp; rfl⟩⟩
    | algebraMap r =>
      refine ⟨0, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(Fin.elim0, Fin.elim0, Fin.elim0), by simp⟩)
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨max a b, add_mem (entryProductSpan_mono (le_max_left _ _) ha)
        (entryProductSpan_mono (le_max_right _ _) hb)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, mul_mem_entryProductSpan ha hb⟩
  -- every invertible matrix conjugates as a matrix of determinant one
  have hA : ∀ g : GL (Fin n) K, ∃ A : SL(n, K), ∀ M : Matrix (Fin n) (Fin n) K,
      A.1 * M * (A⁻¹ : SL(n, K)).1 = g.1 * M * (g⁻¹).1 := by
    intro g
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((g.1.det)⁻¹) (NeZero.pos n)
    have hg : g.1.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero
    have hdet : (r • g.1).det = 1 := by
      rw [det_smul, Fintype.card_fin, hr, inv_mul_cancel₀ hg]
    refine ⟨⟨r • g.1, hdet⟩, fun M => ?_⟩
    have hr0 : r ≠ 0 := fun h => by
      rw [h, zero_pow (NeZero.ne n)] at hr
      exact inv_ne_zero hg hr.symm
    let B : SL(n, K) := ⟨r • g.1, hdet⟩
    have hinv' : (B⁻¹ : SL(n, K)).1 = r⁻¹ • (g⁻¹).1 := by
      have h1 : (r • g.1) * (r⁻¹ • (g⁻¹).1) = 1 := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hr0, one_smul, Units.mul_inv]
      rw [SpecialLinearGroup.coe_inv]
      change (r • g.1).adjugate = _
      calc (r • g.1).adjugate = (r • g.1).adjugate * ((r • g.1) * (r⁻¹ • (g⁻¹).1)) := by
            rw [h1, mul_one]
        _ = r⁻¹ • (g⁻¹).1 := by rw [← mul_assoc, adjugate_mul, hdet, one_smul, one_mul]
    change (r • g.1) * M * (B⁻¹ : SL(n, K)).1 = _
    rw [hinv']
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  choose A hA using hA
  let c : GL (Fin n) K → ((G →* SL(n, K)) → K) →ₐ[K] ((G →* SL(n, K)) → K) := fun g =>
    { toFun := fun φ ρ => φ ((MulAut.conj (A g)).toMonoidHom.comp ρ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hc : ∀ (g : GL (Fin n) K) (h : G), (entryMatrix K n h).map (c g) =
      g.1.map (algebraMap K _) * entryMatrix K n h * (g⁻¹).1.map (algebraMap K _) := by
    intro g h
    funext i j ρ
    change ((A g).1 * (ρ h).1 * ((A g)⁻¹ : SL(n, K)).1) i j = _
    rw [hA g (ρ h).1]
    simp [entryMatrix, mul_apply, Finset.sum_apply]
  have hmem := mem_span_permTrace_of_invariant
    (fun (s : Fin d → G) x => entryMatrix K n (s x)) c (fun g s x => hc g (s x)) (f := f)
    hd (fun g => funext fun ρ => hinv (A g) ρ)
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin K _))).2 ?_ hmem
  rintro _ ⟨⟨s, σ⟩, rfl⟩
  let W : G →* Matrix (Fin n) (Fin n) ((G →* SL(n, K)) → K) :=
    { toFun := entryMatrix K n, map_one' := entryMatrix_one, map_mul' := entryMatrix_mul }
  change permTrace Matrix.trace trace_mul_comm σ (W ∘ s) ∈ Algebra.adjoin K _
  rw [← permTrace_comp_hom]
  refine Subalgebra.prod_mem _ fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h c' =>
    refine Algebra.subset_adjoin ⟨orbitProd σ s (minimalPeriod σ c') c', ?_⟩
    funext ρ
    simp [cycleTrace, W, entryMatrix, Matrix.trace, Finset.sum_apply]

end InvariantTheory
