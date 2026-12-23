/-
Irreducible representations of the general linear Lie algebra of every dominant weight.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Irreducible representations of `gl_n` of given highest weight

Matrices act on the polynomials in the entries of a square matrix of variables by derivations.
The minors on the last rows and columns are killed by the units below the diagonal, so a product
of their powers is a highest vector; the module it generates has an irreducible quotient.

## Main definitions and results

* `SlTrace.polynomialAction`, `SlTrace.lastMinor`
* `SlTrace.exists_irreducible_highest_diagonal`: existence, highest vector killed below the
  diagonal.
* `SlTrace.exists_irreducible_highest_diagonal_upper`: the same, killed above the diagonal.
-/

noncomputable section

open Finset Matrix MvPolynomial

namespace SlTrace

variable {n : ℕ}

/-- The polynomials in a square matrix of variables. -/
abbrev EntryPolynomial (n : ℕ) : Type := MvPolynomial (Fin n × Fin n) ℂ

/-- A matrix as a derivation of the polynomials: it acts on each column of variables. -/
def polynomialAction :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Derivation ℂ (EntryPolynomial n) (EntryPolynomial n) where
  toFun A := mkDerivation ℂ fun q => ∑ r, C (A r q.1) * X (r, q.2)
  map_add' A B := derivation_ext fun q => by simp [add_mul, sum_add_distrib]
  map_smul' c A := derivation_ext fun q => by simp [smul_sum, smul_eq_C_mul, mul_assoc]

/-- The action on a variable. -/
theorem polynomialAction_X (A : Matrix (Fin n) (Fin n) ℂ) (q : Fin n × Fin n) :
    polynomialAction A (X q) = ∑ r, C (A r q.1) * X (r, q.2) := by
  simp [polynomialAction]

/-- The action preserves commutators. -/
theorem polynomialAction_commutator (A B : Matrix (Fin n) (Fin n) ℂ) :
    polynomialAction (A * B - B * A) = ⁅polynomialAction A, polynomialAction B⁆ := by
  refine derivation_ext fun q => ?_
  rw [Derivation.commutator_apply, polynomialAction_X, polynomialAction_X, polynomialAction_X]
  simp only [polynomialAction_X, map_sum, Derivation.leibniz,
    derivation_C, mul_zero, add_zero, smul_eq_mul, mul_sum, Matrix.sub_apply, Matrix.mul_apply,
    map_sub, sub_mul, sum_mul, sum_sub_distrib, map_mul]
  refine congrArg₂ (· - ·) ?_ ?_ <;>
    refine sum_comm.trans (sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_) <;>
    rw [mul_left_comm, mul_assoc]

/-- A derivation differentiates a determinant row by row. -/
theorem derivation_det {σ : Type*} (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) :
    D M.det = ∑ r, (M.updateRow r fun j => D (M r j)).det := by
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial σ ℂ),
      D (∏ i ∈ s, f i) = ∑ r ∈ s, D (f r) * ∏ i ∈ s.erase r, f i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul,
        smul_eq_mul, mul_sum, add_comm, mul_comm (∏ i ∈ s, f i)]
      refine congrArg _ (sum_congr rfl fun r hr => ?_)
      rw [erase_insert_of_ne fun e : a = r => ha (e ▸ hr),
        prod_insert fun h => ha (mem_of_mem_erase h)]
      ring
  simp only [← Matrix.det_transpose M, ← Matrix.det_transpose (Matrix.updateRow _ _ _),
    Matrix.det_apply', Matrix.transpose_apply, map_sum]
  rw [sum_comm (γ := Fin n)]
  refine sum_congr rfl fun τ _ => ?_
  rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero, hprod, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ r), Matrix.updateRow_self]
  refine congrArg _ (congrArg _ (prod_congr rfl fun i hi => ?_))
  rw [Matrix.updateRow_ne (ne_of_mem_erase hi)]

/-- The minor on the rows and columns from `i` on, as a determinant of full size. -/
def lastMinor (i : Fin n) : EntryPolynomial n :=
  (Matrix.of fun r j => if r < i then (if r = j then 1 else 0) else X (r, j)).det

/-- The minor is not zero. -/
theorem lastMinor_ne_zero (i : Fin n) : lastMinor i ≠ 0 := fun h => by
  have h1 := congrArg (eval fun q : Fin n × Fin n => if q.1 = q.2 then (1 : ℂ) else 0) h
  rw [lastMinor, RingHom.map_det, map_zero, show (RingHom.mapMatrix _) (Matrix.of _) =
    (1 : Matrix (Fin n) (Fin n) ℂ) from Matrix.ext fun r j => by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
      split_ifs <;> simp [*],
    Matrix.det_one] at h1
  exact one_ne_zero h1

/-- A vector of weight `w` killed by the units below the diagonal. -/
def IsHighest (p : EntryPolynomial n) (w : Fin n → ℂ) : Prop :=
  ∀ a b, b ≤ a → polynomialAction (Matrix.single a b 1) p = if a = b then w a • p else 0

/-- The constant one has weight zero. -/
theorem isHighest_one : IsHighest (1 : EntryPolynomial n) 0 := fun a b _ => by simp

/-- The weights of highest vectors add. -/
theorem IsHighest.mul {p q : EntryPolynomial n} {w u : Fin n → ℂ} (hp : IsHighest p w)
    (hq : IsHighest q u) : IsHighest (p * q) (w + u) := fun a b h => by
  rw [Derivation.leibniz, hp a b h, hq a b h]
  split_ifs
  · simp only [smul_eq_mul, Pi.add_apply, add_smul, mul_smul_comm, mul_comm q p]
    abel
  · simp

/-- The weight of a power. -/
theorem IsHighest.pow {p : EntryPolynomial n} {w : Fin n → ℂ} (hp : IsHighest p w) (m : ℕ) :
    IsHighest (p ^ m) (m • w) := by
  induction m with
  | zero => simpa using isHighest_one
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul hp

/-- The weight of a product. -/
theorem isHighest_prod {α : Type*} {s : Finset α} {p : α → EntryPolynomial n}
    {w : α → Fin n → ℂ} (h : ∀ a ∈ s, IsHighest (p a) (w a)) :
    IsHighest (∏ a ∈ s, p a) (∑ a ∈ s, w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHighest_one
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun b hb => h b (mem_insert_of_mem hb))

/-- The minors are highest vectors. -/
theorem isHighest_lastMinor (i : Fin n) :
    IsHighest (lastMinor i) fun a => if i ≤ a then 1 else 0 := fun a b hab => by
  rw [lastMinor, derivation_det]
  set M : Matrix (Fin n) (Fin n) (EntryPolynomial n) :=
    Matrix.of fun r j => if r < i then (if r = j then 1 else 0) else X (r, j) with hM
  have hrow : ∀ r, (fun j => polynomialAction (Matrix.single a b 1) (M r j)) =
      if r < i then 0 else fun j => if b = r then X (a, j) else 0 := fun r => by
    funext j
    split_ifs with h1 h2
    · simp only [hM, Matrix.of_apply, if_pos h1]
      split_ifs <;> simp
    · simp [hM, if_neg h1, polynomialAction_X, Matrix.single_apply, h2, apply_ite C, ite_mul]
    · simp [hM, if_neg h1, polynomialAction_X, h2]
  rw [Fintype.sum_eq_single b fun r hr => Matrix.det_eq_zero_of_row_eq_zero r fun j => by
    rw [Matrix.updateRow_self, congrFun (hrow r) j]
    split_ifs <;> simp_all [hr.symm]]
  rw [hrow b]
  rcases lt_or_ge b i with hb | hb
  · rw [if_pos hb, Matrix.det_eq_zero_of_row_eq_zero b fun j => by simp]
    rcases eq_or_ne a b with rfl | h <;> simp [*, hb.not_ge]
  · have ha : (fun j => if b = b then (X (a, j) : EntryPolynomial n) else 0) = M a := by
      funext j
      simp [hM, (hb.trans hab).not_gt]
    rw [if_neg hb.not_gt, ha]
    rcases eq_or_ne a b with rfl | h
    · rw [Matrix.updateRow_eq_self, if_pos rfl]
      simp [hb]
    · rw [if_neg h, Matrix.det_zero_of_row_eq h (by
        rw [Matrix.updateRow_self, Matrix.updateRow_ne h])]

/-- The action does not raise the total degree. -/
theorem polynomialAction_mem_restrictTotalDegree (A : Matrix (Fin n) (Fin n) ℂ) {N : ℕ}
    {p : EntryPolynomial n} (hp : p ∈ restrictTotalDegree (Fin n × Fin n) ℂ N) :
    polynomialAction A p ∈ restrictTotalDegree (Fin n × Fin n) ℂ N := by
  rw [mem_restrictTotalDegree] at hp
  rw [p.as_sum, map_sum]
  refine sum_mem fun s hs => ?_
  rw [polynomialAction]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, mkDerivation_monomial, smul_eq_mul, Finsupp.sum,
    smul_sum, mul_sum]
  refine sum_mem fun q hq => sum_mem fun r _ => ?_
  rw [mem_restrictTotalDegree]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
  have hX : (C (A r q.1) * X (r, q.2) : EntryPolynomial n).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have hsd := (le_totalDegree hs).trans hp
  have hsub : (s - Finsupp.single q 1).sum (fun _ k => k) + 1 = s.sum fun _ k => k := by
    have h : s - Finsupp.single q 1 + Finsupp.single q 1 = s :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hq)))
    conv_rhs => rw [← h]
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
  refine (add_le_add (totalDegree_monomial_le _ _) hX).trans ?_
  change (s - Finsupp.single q 1).sum (fun _ k => k) + 1 ≤ N
  omega

/-- **An irreducible representation of every dominant weight of `gl_n`**, with the highest vector
killed by the units below the diagonal. -/
theorem exists_irreducible_highest_diagonal (ν : Fin n → ℂ)
    (hdom : ∀ a b, a ≤ b → ∃ m : ℕ, ν b - ν a = m) :
    ∃ (k : ℕ) (π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ),
      v ≠ 0 ∧ (∀ x y, π (x * y - y * x) = π x * π y - π y * π x) ∧
      (∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, π x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ a b, b < a → π (Matrix.single a b 1) *ᵥ v = 0) ∧
      (∀ x, π (Matrix.diagonal x) *ᵥ v = (∑ i, ν i * x i) • v) ∧
      π 1 = (∑ i, ν i) • 1 := by
  classical
  obtain ⟨c, m, hm⟩ : ∃ (c : ℂ) (m : Fin n → ℕ), ∀ a, ν a = c + ∑ i with i ≤ a, (m i : ℂ) := by
    rcases n with - | l
    · exact ⟨0, 0, fun a => a.elim0⟩
    choose d hd using fun i : Fin l => hdom i.castSucc i.succ i.castSucc_lt_succ.le
    refine ⟨ν 0, Fin.cons 0 d, fun a => ?_⟩
    induction a using Fin.induction with
    | zero => simp [sum_filter]
    | succ i ih =>
      have he : univ.filter (fun j => j ≤ i.succ) =
          insert i.succ (univ.filter fun j => j ≤ i.castSucc) := by
        ext j
        simp [Fin.le_def, Fin.ext_iff]
        omega
      rw [he, sum_insert (by simp [Fin.le_def]), Fin.cons_succ]
      linear_combination hd i + ih
  set u₀ : EntryPolynomial n := ∏ i, lastMinor i ^ m i
  have hu₀ : u₀ ≠ 0 := prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (lastMinor_ne_zero i)
  have hhigh := isHighest_prod fun i (_ : i ∈ univ) => (isHighest_lastMinor i).pow (m i)
  let act : Matrix (Fin n) (Fin n) ℂ → EntryPolynomial n →ₗ[ℂ] EntryPolynomial n := fun A =>
    (polynomialAction A).toLinearMap + (c * A.trace) • LinearMap.id
  have hadd : ∀ A B, act (A + B) = act A + act B := fun A B => LinearMap.ext fun p => by
    simp [act, Matrix.trace_add, mul_add, add_smul]
    abel
  have hsmul : ∀ (r : ℂ) A, act (r • A) = r • act A := fun r A => LinearMap.ext fun p => by
    simp [act, Matrix.trace_smul, smul_add, smul_smul, mul_left_comm]
  have hact : ∀ A B p, act (A * B - B * A) p = act A (act B p) - act B (act A p) := fun A B p => by
    have ht : Matrix.trace (A * B - B * A) = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    simp [act, ht, polynomialAction_commutator, Ring.lie_def, Module.End.mul_apply]
    module
  set U := restrictTotalDegree (Fin n × Fin n) ℂ u₀.totalDegree
  set Inv : Submodule ℂ (EntryPolynomial n) → Prop := fun W => ∀ A, ∀ p ∈ W, act A p ∈ W
  set W₀ : Submodule ℂ (EntryPolynomial n) := sInf {W | Inv W ∧ u₀ ∈ W}
  have hW₀ : Inv W₀ := fun A p hp => Submodule.mem_sInf.2 fun W hW =>
    hW.1 A p (Submodule.mem_sInf.1 hp W hW)
  have hu₀W : u₀ ∈ W₀ := Submodule.mem_sInf.2 fun W hW => hW.2
  have hUinv : Inv U := fun A p hp => Submodule.add_mem _
    (polynomialAction_mem_restrictTotalDegree A hp) (Submodule.smul_mem _ _ hp)
  have hUu : u₀ ∈ U := (mem_restrictTotalDegree _ _ _).2 le_rfl
  have : FiniteDimensional ℂ W₀ :=
    Submodule.finiteDimensional_of_le (sInf_le ⟨hUinv, hUu⟩ : W₀ ≤ U)
  let ρ₀ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ W₀ :=
    { toFun := fun A => (act A).restrict (hW₀ A)
      map_add' := fun A B => LinearMap.ext fun p => Subtype.ext (by simp [hadd])
      map_smul' := fun r A => LinearMap.ext fun p => Subtype.ext (by simp [hsmul]) }
  have hρ₀ : ∀ A B p, ρ₀ (A * B - B * A) p = ρ₀ A (ρ₀ B p) - ρ₀ B (ρ₀ A p) :=
    fun A B p => Subtype.ext (hact A B p)
  have hcyc : ∀ W : Submodule ℂ W₀, (∀ A, ∀ p ∈ W, ρ₀ A p ∈ W) → ⟨u₀, hu₀W⟩ ∈ W → W = ⊤ := by
    intro W hW hu
    have hle : W₀ ≤ W.map W₀.subtype := sInf_le ⟨fun A p hp => by
      obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hp
      exact Submodule.mem_map.2 ⟨ρ₀ A q, hW A q hq, rfl⟩, Submodule.mem_map.2 ⟨_, hu, rfl⟩⟩
    refine Submodule.eq_top_iff'.2 fun p => ?_
    obtain ⟨q, hq, hqp⟩ := Submodule.mem_map.1 (hle p.2)
    rwa [← Subtype.ext hqp]
  obtain ⟨J, hJmax⟩ := wellFounded_gt.has_min
    {W : Submodule ℂ W₀ | (∀ A, ∀ p ∈ W, ρ₀ A p ∈ W) ∧ ⟨u₀, hu₀W⟩ ∉ W}
    ⟨⊥, fun A p hp => by simp [(Submodule.mem_bot ℂ).1 hp], fun h =>
      hu₀ (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h))⟩
  obtain ⟨⟨hJ, hJu⟩, hJmax⟩ := hJmax
  let ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (W₀ ⧸ J) :=
    { toFun := fun A => J.mapQ J (ρ₀ A) (hJ A)
      map_add' := fun A B => Submodule.linearMap_qext _ (LinearMap.ext fun p => by simp)
      map_smul' := fun r A => Submodule.linearMap_qext _ (LinearMap.ext fun p => by simp) }
  have hρmk : ∀ A p, ρ A (Submodule.Quotient.mk p) = Submodule.Quotient.mk (ρ₀ A p) :=
    fun A p => rfl
  set v₀ : W₀ ⧸ J := Submodule.Quotient.mk ⟨u₀, hu₀W⟩
  have hirr : ∀ W : Submodule ℂ (W₀ ⧸ J), (∀ A, ∀ p ∈ W, ρ A p ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    set W' := W.comap J.mkQ
    have hW' : ∀ A, ∀ p ∈ W', ρ₀ A p ∈ W' := fun A p hp => hW A _ hp
    by_cases hu : ⟨u₀, hu₀W⟩ ∈ W'
    · right
      rw [← Submodule.map_comap_eq_of_surjective J.mkQ_surjective W,
        show W.comap J.mkQ = ⊤ from hcyc W' hW' hu,
        Submodule.map_top, Submodule.range_mkQ]
    · left
      have hle : J ≤ W' := fun p hp => by simp [W', (Submodule.Quotient.mk_eq_zero J).2 hp]
      have hWJ : W' = J := ((hle.eq_or_lt).resolve_right fun h => hJmax W' ⟨hW', hu⟩ h).symm
      rw [← Submodule.map_comap_eq_of_surjective J.mkQ_surjective W,
        show W.comap J.mkQ = J from hWJ,
        Submodule.mkQ_map_self]
  have hv₀ : v₀ ≠ 0 := fun h => hJu ((Submodule.Quotient.mk_eq_zero J).1 h)
  have hunit : ∀ a b, b ≤ a →
      ρ (Matrix.single a b 1) v₀ = if a = b then ν a • v₀ else 0 := by
    intro a b hab
    have h := hhigh a b hab
    rw [hρmk]
    rcases eq_or_ne a b with rfl | hne
    · rw [if_pos rfl, ← Submodule.Quotient.mk_smul]
      refine congrArg _ (Subtype.ext ?_)
      change polynomialAction _ u₀ + (c * Matrix.trace _) • u₀ = ν a • u₀
      rw [h, if_pos rfl, Matrix.trace_single_eq_same, mul_one, ← add_smul, hm a]
      refine congrArg (· • u₀) ?_
      simp [sum_filter, add_comm]
    · rw [if_neg hne, ← Submodule.Quotient.mk_zero]
      refine congrArg _ (Subtype.ext ?_)
      change polynomialAction _ u₀ + (c * Matrix.trace _) • u₀ = 0
      rw [h, if_neg hne, Matrix.trace_single_eq_of_ne _ _ _ hne, mul_zero, zero_smul, add_zero]
  have hdiag : ∀ x, ρ (Matrix.diagonal x) v₀ = (∑ i, ν i * x i) • v₀ := fun x => by
    have e : Matrix.diagonal x = ∑ i, Matrix.single i i (x i) := Matrix.ext fun a b => by
      rw [Matrix.sum_apply]
      rcases eq_or_ne a b with rfl | h
      · simp [Matrix.single_apply]
      · rw [Matrix.diagonal_apply_ne _ h, sum_eq_zero fun i _ =>
          Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨h1, h2⟩ => h (h1.symm.trans h2)]
    rw [e, map_sum, LinearMap.sum_apply, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_one (x i), ← smul_eq_mul (α := ℂ), ← Matrix.smul_single, map_smul,
      LinearMap.smul_apply, hunit i i le_rfl, if_pos rfl, smul_smul, smul_eq_mul, mul_one,
      mul_comm]
  have hρ : ∀ A B, ρ (A * B - B * A) = ρ A * ρ B - ρ B * ρ A := fun A B =>
    Submodule.linearMap_qext _ (LinearMap.ext fun p =>
      (congrArg Submodule.Quotient.mk (hρ₀ A B p)).trans (Submodule.Quotient.mk_sub J))
  have hone : ρ 1 = (∑ i, ν i) • 1 := LinearMap.ext fun p => by
    set K := Module.End.eigenspace (ρ 1) (∑ i, ν i)
    have hK : ∀ A, ∀ p ∈ K, ρ A p ∈ K := fun A p hp => by
      rw [Module.End.mem_eigenspace_iff] at hp ⊢
      have h := congrArg (fun f : Module.End ℂ (W₀ ⧸ J) => f p) (hρ A 1)
      simp only [mul_one, one_mul, sub_self, map_zero, LinearMap.zero_apply, LinearMap.sub_apply,
        Module.End.mul_apply] at h
      rw [← sub_eq_zero.1 h.symm, hp, map_smul]
    have hvK : v₀ ∈ K := Module.End.mem_eigenspace_iff.2 (by
      simpa using hdiag fun _ => 1)
    have hp : p ∈ K := by
      rcases hirr K hK with h | h
      · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ hvK)) hv₀
      · exact h.symm ▸ Submodule.mem_top
    simpa using Module.End.mem_eigenspace_iff.1 hp
  let B := Module.finBasis ℂ (W₀ ⧸ J)
  let e := LinearMap.toMatrixAlgEquiv B
  refine ⟨_, e.toLinearMap ∘ₗ ρ, B.equivFun v₀, B.equivFun.map_ne_zero_iff.2 hv₀,
    fun x y => by simp [hρ], fun W hW => ?_, fun a b h => ?_, fun x => ?_, by simp [hone]⟩
  · have hmul : ∀ A p, e (ρ A) *ᵥ B.equivFun p = B.equivFun (ρ A p) := fun A p =>
      LinearMap.toMatrix_mulVec_repr B B (ρ A) p
    refine (hirr (W.comap B.equivFun.toLinearMap) fun A p hp => ?_).imp (fun h => ?_) fun h => ?_
    · change B.equivFun (ρ A p) ∈ W
      rw [← hmul]
      exact hW A _ hp
    all_goals rw [← Submodule.map_comap_eq_of_surjective
      (f := B.equivFun.toLinearMap) B.equivFun.surjective W, h]
    · exact Submodule.map_bot _
    · rw [Submodule.map_top, LinearEquiv.range]
  · rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    refine (LinearMap.toMatrix_mulVec_repr B B _ v₀).trans ?_
    rw [hunit a b h.le, if_neg h.ne']
    simp
  · rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    refine (LinearMap.toMatrix_mulVec_repr B B _ v₀).trans ?_
    rw [hdiag, ← map_smul]
    rfl

/-- **An irreducible representation of every dominant weight, upper triangular convention.** -/
theorem exists_irreducible_highest_diagonal_upper (ν : Fin n → ℂ)
    (hdom : ∀ a b, a ≤ b → ∃ m : ℕ, ν a - ν b = m) :
    ∃ (k : ℕ) (π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ),
      v ≠ 0 ∧ (∀ x y, π (x * y - y * x) = π x * π y - π y * π x) ∧
      (∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, π x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ a b, a < b → π (Matrix.single a b 1) *ᵥ v = 0) ∧
      (∀ x, π (Matrix.diagonal x) *ᵥ v = (∑ i, ν i * x i) • v) ∧
      π 1 = (∑ i, ν i) • 1 := by
  obtain ⟨k, π, v, hv, hπ, hirr, hup, hwt, hone⟩ := exists_irreducible_highest_diagonal
    (ν ∘ Fin.rev) fun a b h => hdom _ _ (Fin.rev_le_rev.2 h)
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm : Equiv.Perm (Fin n))
  refine ⟨k, π ∘ₗ e.toLinearMap, v, hv, fun x y => by simp [hπ],
    fun W hW => hirr W fun x w hw => ?_,
    fun a b h => ?_, fun x => ?_, ?_⟩
  · simpa using hW (e.symm x) w hw
  · have hs : e (Matrix.single a b 1) = Matrix.single (Fin.rev a) (Fin.rev b) 1 :=
      Matrix.ext fun i j => by
        simp [e, Matrix.single_apply, Fin.rev_eq_iff]
    simpa [hs] using hup _ _ (Fin.rev_lt_rev.2 h)
  · have hd : e (Matrix.diagonal x) = Matrix.diagonal (x ∘ Fin.rev) :=
      Matrix.submatrix_diagonal _ _ Fin.rev_injective
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hd, hwt]
    exact congrArg (· • v) (Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp)
  · rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one, hone]
    exact congrArg (· • 1) (Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp)

end SlTrace

end
