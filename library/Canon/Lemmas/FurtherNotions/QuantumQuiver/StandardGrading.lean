/-
The algebra of quantum differential operators on a quiver is graded by the weights of GL_d.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.Torus
import Canon.Lemmas.FurtherNotions.QuantumQuiver.WeightPieces
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FullVector
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionValues
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.PrimeCounting

/-!
# The weights of `D_q(Mat(Q, d))`

The entries of the matrices that generate `D_q(Mat(Q, d))` are weight vectors of the standard
action at a vertex `w`.  The torus of `GL_d` acts on the algebra, so for every `q` the spans of the
products of different weights are independent, and the weights of `GL_(d w)` grade the algebra.

* `FurtherNotions.QuantumQuiver.entryWeight w e`: the weight of an entry.
* `FurtherNotions.QuantumQuiver.isWeightGrading_of_isStandardAction`: the grading.
-/

open Matrix QuantumGroup SourceTargetQuiver
open scoped Kronecker

noncomputable section

namespace FurtherNotions.QuantumQuiver

open QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius

universe u v

/-- Products of powers of different primes are different. -/
theorem injective_prod_nth_prime (N : ℕ) : Function.Injective fun x : Fin N → ℤ =>
    ∏ i : Fin N, ((Nat.nth Nat.Prime i : ℕ) : ℂ) ^ x i := by
  intro x y h
  have h' : ∏ i : Fin N, ((Nat.nth Nat.Prime i : ℕ) : ℚ) ^ x i =
      ∏ i : Fin N, ((Nat.nth Nat.Prime i : ℕ) : ℚ) ^ y i := by
    refine Rat.cast_injective (α := ℂ) ?_
    push_cast
    exact h
  funext j
  have : Fact (Nat.nth Nat.Prime j).Prime := ⟨Nat.prime_nth_prime j⟩
  have key : ∀ z : Fin N → ℤ, Rat.padicValuation (Nat.nth Nat.Prime j)
      (∏ i : Fin N, ((Nat.nth Nat.Prime i : ℕ) : ℚ) ^ z i) = WithZero.exp (-z j) := fun z => by
    rw [map_prod, Finset.prod_eq_single j]
    · rw [map_zpow₀, Rat.padicValuation_self, ← WithZero.exp_zsmul]
      simp
    · intro i _ hij
      have : Fact (Nat.nth Nat.Prime i).Prime := ⟨Nat.prime_nth_prime i⟩
      have hne : Nat.nth Nat.Prime j ≠ Nat.nth Nat.Prime i := fun e =>
        hij (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime e).symm)
      have h1 : Rat.padicValuation (Nat.nth Nat.Prime j) ((Nat.nth Nat.Prime i : ℕ) : ℚ) = 1 := by
        simp [Rat.padicValuation, padicValNat_primes hne, this.out.ne_zero]
      rw [map_zpow₀, h1, _root_.one_zpow]
    · simp
  have := (key x).symm.trans ((congrArg _ h').trans (key y))
  simpa using WithZero.exp_injective this

variable (q : ℂˣ) {V : Type*} [DecidableEq V] (d : V → ℕ) (w r : V)

/-- The binomial elements at the vertex `w` on the space at `r`. -/
theorem vertexRep_kBinomial (p : Fin (d w - 1)) (t : ℕ) :
    vertexRep d q w r (RestrictedUq.kBinomial _ ℂ q p 0 t) =
      Matrix.diagonal fun i => qBinomialInt (q ^ (gl (d w)).cartan.d p)
        (if h : r = w then (gl (d w)).coroot p (Pi.single (Fin.cast (congrArg d h) i) 1) else 0)
        t := by
  by_cases h : r = w
  · subst h
    simp [vertexRep_self, vectorRep_kBinomial]
  · rw [vertexRep_ne d q h, scalarRep_apply, RestrictedUq.counit_kBinomial]
    simp [h, Matrix.smul_one_eq_diagonal]

/-- The binomial elements at the vertex `w` on the dual of the space at `r`. -/
theorem dualVertexRep_kBinomial (p : Fin (d w - 1)) (t : ℕ) :
    dualVertexRep d q w r (RestrictedUq.kBinomial _ ℂ q p 0 t) =
      Matrix.diagonal fun i => qBinomialInt (q ^ (gl (d w)).cartan.d p)
        (-if h : r = w then (gl (d w)).coroot p (Pi.single (Fin.cast (congrArg d h) i) 1) else 0)
        t := by
  by_cases h : r = w
  · subst h
    simp [dualVertexRep_self, dualVectorRep_kBinomial]
  · rw [dualVertexRep_ne d q h, scalarRep_apply, RestrictedUq.counit_kBinomial]
    simp [h, Matrix.smul_one_eq_diagonal]

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A]

/-- The weight at the vertex `w` of the `i`-th basis vector at the vertex `r`. -/
def vectorWeight (w r : Q.I₀) (i : Fin (d r)) : Fin (d w) → ℤ :=
  if h : r = w then Pi.single (Fin.cast (congrArg d h) i) 1 else 0

/-- `vertexWeight` is the value of a coweight on this weight. -/
theorem vertexWeight_eq (w r : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) (i : Fin (d r)) :
    vertexWeight w r μ i = μ (vectorWeight w r i) := by
  rw [vertexWeight, vectorWeight]
  split_ifs <;> simp

/-- The weights of neighbouring basis vectors differ by a root. -/
theorem vectorWeight_add_root {w r : Q.I₀} {p : Fin (d w - 1)} (h : r = w) (i j : Fin (d r))
    (hi : (i : ℕ) = p) (hj : (j : ℕ) = p + 1) :
    vectorWeight w r i = vectorWeight w r j + (gl (d w)).root p := by
  subst h
  obtain rfl : i = lowIdx p := Fin.ext hi
  obtain rfl : j = highIdx p := Fin.ext hj
  simp [vectorWeight, gl, lowIdx, highIdx]

/-- The weights of neighbouring basis vectors differ by a root. -/
theorem vectorWeight_sub_root {w r : Q.I₀} {p : Fin (d w - 1)} (h : r = w) (i j : Fin (d r))
    (hi : (i : ℕ) = p) (hj : (j : ℕ) = p + 1) :
    vectorWeight w r j = vectorWeight w r i - (gl (d w)).root p :=
  eq_sub_of_add_eq (vectorWeight_add_root h i j hi hj).symm

/-- The weight at the vertex `w` of an entry of a matrix of the doubled quiver. -/
def entryWeight (w : Q.I₀) (e : Q.Entry d) : Fin (d w) → ℤ :=
  vectorWeight w (Q.doubledSource e.1) e.2.1 - vectorWeight w (Q.doubledTarget e.1) e.2.2

/-- An entry of a matrix of the doubled quiver. -/
abbrev entry (G : Q.MatrixFamily d A) (e : Q.Entry d) : A := G e.1 e.2.1 e.2.2

variable {G : Q.MatrixFamily d A} {ρ : QuantumGlModuleAlgebra q d A}

/-- The binomial elements on the tensor product of a space and the dual of another. -/
theorem kronRep_kBinomial (w r c : Q.I₀) (p : Fin (d w - 1)) (t : ℕ) :
    kronRep (vertexRep d q w r) (dualVertexRep d q w c) (RestrictedUq.kBinomial _ ℂ q p 0 t) =
      Matrix.diagonal fun x => qBinomialInt (q ^ (gl (d w)).cartan.d p)
        ((gl (d w)).coroot p (vectorWeight w r x.1 - vectorWeight w c x.2)) t := by
  have hr : vertexRep d q w r (RestrictedUq.K _ ℂ q ((gl (d w)).latticeDatum.root p)) =
      Matrix.diagonal fun i => (((q ^ (gl (d w)).cartan.d p) ^
        (gl (d w)).coroot p (vectorWeight w r i) : ℂˣ) : ℂ) := by
    rw [vertexRep_K]
    congr 1
    ext i
    rw [vectorWeight]
    split_ifs <;> simp [cartan_d_gl]
  have hc : dualVertexRep d q w c (RestrictedUq.K _ ℂ q (-(gl (d w)).latticeDatum.root p)) =
      Matrix.diagonal fun j => ((((q ^ (gl (d w)).cartan.d p) ^
        (-(gl (d w)).coroot p (vectorWeight w c j)))⁻¹ : ℂˣ) : ℂ) := by
    rw [dualVertexRep_K]
    congr 1
    ext i
    rw [vectorWeight]
    split_ifs <;> simp [cartan_d_gl]
  rw [kronRep_of_comul _ _ _ _ _ (RestrictedUq.comul_kBinomial_zero _ ℂ q p t)]
  have hv : ∀ i, (if h : r = w then
      (gl (d w)).coroot p (Pi.single (Fin.cast (congrArg d h) i) 1) else 0) =
      (gl (d w)).coroot p (vectorWeight w r i) := fun i => by
    rw [vectorWeight]
    split_ifs <;> simp
  have hv' : ∀ i, (if h : c = w then
      (gl (d w)).coroot p (Pi.single (Fin.cast (congrArg d h) i) 1) else 0) =
      (gl (d w)).coroot p (vectorWeight w c i) := fun i => by
    rw [vectorWeight]
    split_ifs <;> simp
  simp only [map_mul, map_pow, hr, hc, vertexRep_kBinomial, dualVertexRep_kBinomial, hv, hv',
    Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_kronecker_diagonal]
  ext x y
  rw [Matrix.sum_apply]
  rcases eq_or_ne x y with rfl | h
  · simp only [Matrix.diagonal_apply_eq, Pi.pow_apply]
    rw [map_sub, sub_eq_add_neg, qBinomialInt_add]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- The binomial elements act on an entry by their value at its weight. -/
theorem act_kBinomial_entry (hρ : IsStandardAction G ρ) (w : Q.I₀) (p : Fin (d w - 1)) (t : ℕ)
    (e : Q.Entry d) :
    (ρ.atVertex w).act (RestrictedUq.kBinomial _ ℂ q p 0 t) (entry G e) =
      qBinomialInt (q ^ (gl (d w)).cartan.d p) ((gl (d w)).coroot p (entryWeight w e)) t •
        entry G e := by
  obtain ⟨x, i, j⟩ := e
  rw [act_gen_eq w hρ, actSum, kronRep_kBinomial, Fintype.sum_eq_single (i, j)]
  · rw [Matrix.diagonal_apply_eq]
    rfl
  · intro y hy
    rw [Matrix.diagonal_apply_ne _ hy, zero_smul]

/-- An entry lies in the piece of its weight. -/
theorem entry_mem_weightPiece {w : Q.I₀} {e : Q.Entry d} {x : Fin (d w) → ℤ}
    (h : entryWeight w e = x) : entry G e ∈ weightPiece (entry G) (entryWeight w) x :=
  h ▸ mem_weightPiece e

/-- The divided powers of `E_p` shift the weight of an entry by the root. -/
theorem act_E_entry_mem (hρ : IsStandardAction G ρ) (w : Q.I₀) (p : Fin (d w - 1)) (n : ℕ)
    (e : Q.Entry d) :
    (ρ.atVertex w).act (RestrictedUq.E _ ℂ q p n) (entry G e) ∈
      weightPiece (entry G) (entryWeight w) (entryWeight w e + n • (gl (d w)).root p) := by
  obtain ⟨x, i, j⟩ := e
  match n with
  | 0 =>
    rw [RestrictedUq.E_zero, map_one, zero_smul, add_zero]
    exact mem_weightPiece _
  | 1 =>
    rw [hρ.act_E, one_smul]
    refine add_mem ?_ ?_
    · split_ifs with h
      · refine Submodule.smul_mem _ _ (entry_mem_weightPiece (e := ⟨x, ⟨p, _⟩, j⟩) ?_)
        simp only [entryWeight, vectorWeight_add_root h.1 ⟨p, _⟩ i rfl h.2]
        abel
      · exact zero_mem _
    · split_ifs with h
      · refine Submodule.smul_mem _ _ (entry_mem_weightPiece (e := ⟨x, i, ⟨p + 1, _⟩⟩) ?_)
        simp only [entryWeight, vectorWeight_sub_root h.1 j ⟨p + 1, _⟩ h.2 rfl]
        abel
      · exact zero_mem _
  | 2 =>
    rw [hρ.act_E_two, two_smul]
    split_ifs with h
    · refine Submodule.smul_mem _ _ (entry_mem_weightPiece (e := ⟨x, ⟨p, _⟩, ⟨p + 1, _⟩⟩) ?_)
      simp only [entryWeight, vectorWeight_add_root h.1 ⟨p, _⟩ i rfl h.2.2.1,
        vectorWeight_sub_root h.2.1 j ⟨p + 1, _⟩ h.2.2.2 rfl]
      abel
    · exact zero_mem _
  | n + 3 =>
    rw [(hρ.act_high w x i j p (n + 3) (by omega)).1]
    exact zero_mem _

/-- The divided powers of `F_p` shift the weight of an entry by the opposite of the root. -/
theorem act_F_entry_mem (hρ : IsStandardAction G ρ) (w : Q.I₀) (p : Fin (d w - 1)) (n : ℕ)
    (e : Q.Entry d) :
    (ρ.atVertex w).act (RestrictedUq.F _ ℂ q p n) (entry G e) ∈
      weightPiece (entry G) (entryWeight w) (entryWeight w e - n • (gl (d w)).root p) := by
  obtain ⟨x, i, j⟩ := e
  match n with
  | 0 =>
    rw [RestrictedUq.F_zero, map_one, zero_smul, sub_zero]
    exact mem_weightPiece _
  | 1 =>
    rw [hρ.act_F, one_smul]
    refine add_mem ?_ ?_
    · split_ifs with h
      · refine entry_mem_weightPiece (e := ⟨x, ⟨p + 1, _⟩, j⟩) ?_
        simp only [entryWeight, vectorWeight_sub_root h.1 i ⟨p + 1, _⟩ h.2 rfl]
        abel
      · exact zero_mem _
    · split_ifs with h
      · refine Submodule.smul_mem _ _ (entry_mem_weightPiece (e := ⟨x, i, ⟨p, _⟩⟩) ?_)
        simp only [entryWeight, vectorWeight_add_root h.1 ⟨p, _⟩ j rfl h.2]
        abel
      · exact zero_mem _
  | 2 =>
    rw [hρ.act_F_two, two_smul]
    split_ifs with h
    · refine Submodule.smul_mem _ _ (entry_mem_weightPiece (e := ⟨x, ⟨p + 1, _⟩, ⟨p, _⟩⟩) ?_)
      simp only [entryWeight, vectorWeight_sub_root h.1 i ⟨p + 1, _⟩ h.2.2.1 rfl,
        vectorWeight_add_root h.2.1 ⟨p, _⟩ j rfl h.2.2.2]
      abel
    · exact zero_mem _
  | n + 3 =>
    rw [(hρ.act_high w x i j p (n + 3) (by omega)).2]
    exact zero_mem _

/-- The pieces of different weights are independent if the torus at `w` acts. -/
theorem iSupIndep_weightPiece (w : Q.I₀)
    (h : ∀ t : Fin (d w) → ℂˣ, ∃ θ : A →ₐ[ℂ] A, ∀ e : Q.Entry d,
      θ (entry G e) = ((∏ i, t i ^ entryWeight w e i : ℂˣ) : ℂ) • entry G e) :
    iSupIndep (weightPiece (entry G) (entryWeight w)) := by
  obtain ⟨θ, hθ⟩ := h (fun i => Units.mk0 ((Nat.nth Nat.Prime i : ℕ) : ℂ)
    (Nat.cast_ne_zero.2 (Nat.prime_nth_prime i).ne_zero))
  refine ((Module.End.eigenspaces_iSupIndep θ.toLinearMap).comp
    (injective_prod_nth_prime (d w))).mono fun x a ha => Module.End.mem_eigenspace_iff.2 ?_
  refine weightPiece_induction (p := fun x a => θ.toLinearMap a =
    (∏ i : Fin (d w), ((Nat.nth Nat.Prime i : ℕ) : ℂ) ^ x i) • a) (fun x => by simp)
    (fun x a b ha hb => by rw [map_add, ha, hb, smul_add])
    (fun x c a ha => by rw [map_smul, ha, smul_comm]) (by simp) (fun e x a _ ha => ?_) ha
  rw [AlgHom.toLinearMap_apply, map_mul, hθ]
  rw [AlgHom.toLinearMap_apply] at ha
  rw [ha, smul_mul_smul_comm]
  congr 1
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Pi.add_apply, zpow_add₀ (Nat.cast_ne_zero.2 (Nat.prime_nth_prime i).ne_zero)]
    rfl

/-- The entries of the matrices of generators generate `D_q(Mat(Q, d))`. -/
theorem adjoin_range_entry_gen [LinearOrder Q.I₁] :
    Algebra.adjoin ℂ (Set.range (entry (QuantumQuiverAlgebra.gen q Q d))) = ⊤ := by
  refine top_le_iff.1 fun a _ => ?_
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  induction b using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | grade1 e => exact Algebra.subset_adjoin ⟨e, rfl⟩
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem (ha trivial) (hb trivial)
  | add a b ha hb =>
    rw [map_add]
    exact add_mem (ha trivial) (hb trivial)

/-- **The weights of `D_q(Mat(Q, d))`** at a vertex are a grading for its standard action. -/
theorem isWeightGrading_of_isStandardAction [LinearOrder Q.I₁]
    {ρ : QuantumGlModuleAlgebra q d (QuantumQuiverAlgebra q Q d)}
    (hρ : IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ) (w : Q.I₀) :
    IsWeightGrading (ρ.atVertex w)
      (weightPiece (entry (QuantumQuiverAlgebra.gen q Q d)) (entryWeight w)) := by
  refine isWeightGrading_weightPiece adjoin_range_entry_gen
    (iSupIndep_weightPiece w fun t => ⟨torusHom q fun v i => ∏ l, t l ^ vectorWeight w v i l,
      fun e => (torusHom_gen q _ e.1 e.2.1 e.2.2).trans ?_⟩) (fun μ e => ?_)
    (fun p t e => act_kBinomial_entry hρ w p t e) (fun p n e => act_E_entry_mem hρ w p n e)
    fun p n e => act_F_entry_mem hρ w p n e
  · congr 2
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← _root_.zpow_sub]
    rfl
  · refine (hρ.act_K w e.1 e.2.1 e.2.2 μ).trans ?_
    rw [vertexWeight_eq, vertexWeight_eq, ← map_sub]
    rfl

end FurtherNotions.QuantumQuiver

end
