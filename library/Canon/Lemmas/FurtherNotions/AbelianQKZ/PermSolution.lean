/-
The canonical solutions of the abelian qKZ equations on several modules and their quotients.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.PairOperator
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Zones

/-!
# The canonical solutions on several modules

For a permutation `σ` of the factors of a tensor product of modules over a Yangian the canonical
solution of the abelian qKZ equations is the product over the pairs `i < j` of the right canonical
solutions on the factors `i` and `j`, if `σ⁻¹ i < σ⁻¹ j`, and of the left ones otherwise.

## Main definitions

* `AbelianQKZ.permSolution`: the canonical solution of a permutation.

## Main results

* `AbelianQKZ.ae_permSolution_add_single`: it solves the equations.
* `AbelianQKZ.tendsto_permSolution`: it is holomorphic and invertible in its zone, with the
  asymptotics that define it.
* `AbelianQKZ.ae_permSolution_mul_onFactors`: neighbouring solutions differ on two factors only.
-/

open Filter Finset Module PiTensorProduct Topology TensorProduct MeasureTheory
open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian
open scoped IsMulCommutative

noncomputable section

namespace FurtherNotions.AbelianQKZ

universe u v

section Products

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {V : ι → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module ℂ (V k)] {S : ∀ k, Set (End ℂ (V k))}

/-- **Products that differ in one pair.** -/
theorem productSolution_mul_pairSlot [IsMulCommutative (slotAlgebra S)]
    {f f' : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)} {a b : ι} (hab : a < b)
    (hf : ∀ z, f a b z ∈ pairAlgebra S a b) (hf' : ∀ z, f' a b z ∈ pairAlgebra S a b)
    (h : ∀ i j, i < j → (i, j) ≠ (a, b) → f i j = f' i j) {s : ι → ℂ}
    {T : End ℂ (V a ⊗[ℂ] V b)} (hT : f a b (s a - s b) * T = f' a b (s a - s b)) :
    (productSolution S f s : End ℂ (⨂[ℂ] k, V k)) * pairSlot hab.ne T =
      (productSolution S f' s : End ℂ (⨂[ℂ] k, V k)) := by
  classical
  have hmem : (a, b) ∈ pairs ι := by simpa [pairs] using hab
  rw [productSolution, productSolution, ← prod_erase_mul _ _ hmem, ← prod_erase_mul _ _ hmem,
    Subalgebra.coe_mul, Subalgebra.coe_mul, coe_pairElt hab.ne (hf _), coe_pairElt hab.ne (hf' _),
    mul_assoc, ← map_mul, hT]
  congr 2
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hne, hp⟩ := mem_erase.1 hp
  rw [h p.1 p.2 (by simpa [pairs] using hp) hne]

/-- Exchanging two neighbours changes the order of these two only. -/
theorem swap_mul_inv_lt_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hσ : (σ.symm j : ℕ) = σ.symm i + 1) {a b : Fin n} (h : ¬(a = i ∧ b = j))
    (h' : ¬(a = j ∧ b = i)) :
    (Equiv.swap i j * σ)⁻¹ a < (Equiv.swap i j * σ)⁻¹ b ↔ σ⁻¹ a < σ⁻¹ b := by
  obtain ⟨k, rfl⟩ := σ.surjective i
  obtain ⟨k', rfl⟩ := σ.surjective j
  obtain ⟨x, rfl⟩ := σ.surjective a
  obtain ⟨y, rfl⟩ := σ.surjective b
  simp only [EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply] at h h' hσ
  simp only [← Equiv.mul_swap_eq_swap_mul, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply, Equiv.symm_swap]
  simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at h h' ⊢
  split_ifs <;> omega

end Products

section Modules

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ) {n : ℕ} (V : Fin n → Type v)
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] [∀ k, Module (Yangian C ħ) (V k)]
  [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]

/-- The currents `ξ_{i,r}` on the factors. -/
def xiOps (k : Fin n) : Set (End ℂ (V k)) :=
  Set.range fun p : I × ℕ => xiOp C ħ (V k) p.1 p.2

variable {C ħ V} in
/-- They commute. -/
theorem commute_xiOps (k : Fin n) : ∀ A ∈ xiOps C ħ V k, ∀ B ∈ xiOps C ħ V k, Commute A B := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact xiSeq_commute (Algebra.lsmul ℂ ℂ (V k)) _ _ _ _

instance : IsMulCommutative (slotAlgebra (xiOps C ħ V)) :=
  isMulCommutative_slotAlgebra commute_xiOps

/-- Each factor is the sum of the common eigenspaces of the operators `ξ_{i,0}`. -/
theorem iSup_eigenspace_xiOp (k : Fin n) [FiniteDimensional ℂ (V k)] :
    ⨆ χ : I → ℂ, ⨅ i, (xiOp C ħ (V k) i 0).eigenspace (χ i) = ⊤ := by
  rw [eq_top_iff, ← iSup_weightSpace_eq_top C ħ (V k)]
  refine iSup_le fun μ => le_iSup_of_le (fun i => (C.d i : ℂ) * μ i) fun v hv => ?_
  exact Submodule.mem_iInf _ |>.2 fun i => End.mem_eigenspace_iff.2
    ((mem_weightSpace_iff C ħ).1 hv i)

variable [Fintype I] [∀ k, FiniteDimensional ℂ (V k)] (l : ℕ) (c : I → I → LaurentPolynomial ℤ)
  (ε : Bool) (σ : Equiv.Perm (Fin n))

/-- The canonical solution for the permutation `σ`: the product over the pairs `i < j` of the right
canonical solutions, if `σ⁻¹ i < σ⁻¹ j`, and the left ones otherwise. -/
def permSolution (s : Fin n → ℂ) : End ℂ (⨂[ℂ] k, V k) :=
  productSolution (xiOps C ħ V)
    (fun i j => pairSol C ħ (V i) (V j) l c ε (decide (σ⁻¹ i < σ⁻¹ j))) s

variable {C ħ V l c ε σ} [DecidableEq I]

/-- **The canonical solutions solve the system.** -/
theorem ae_permSolution_add_single (hc : C.IsTCartanInverse l c)
    (hω : (stepShift ħ l ε).im ≠ 0) (k : Fin n) : ∀ᵐ s,
      ((∏ j with j < k, pairElt (xiOps C ħ V) j k
        (rMatrixOp C ħ (V j) (V k) l c ε (s j - s k - 1)) : slotAlgebra (xiOps C ħ V)) :
          End ℂ (⨂[ℂ] k, V k)) * permSolution C ħ V l c ε σ (s + Pi.single k 1) =
      ((∏ j with k < j, pairElt (xiOps C ħ V) k j
        (rMatrixOp C ħ (V k) (V j) l c ε (s k - s j)) : slotAlgebra (xiOps C ħ V)) :
          End ℂ (⨂[ℂ] k, V k)) * permSolution C ħ V l c ε σ s := by
  filter_upwards [ae_productSolution_add_single (S := xiOps C ħ V)
    (f := fun i j => pairSol C ħ (V i) (V j) l c ε (decide (σ⁻¹ i < σ⁻¹ j)))
    (r := fun i j => rMatrixOp C ħ (V i) (V j) l c ε)
    (fun i j _ z => pairHom_mem_pairAlgebra i j _) (fun i j _ z => pairHom_mem_pairAlgebra i j _)
    (fun i j _ => eventually_pairSol_add_one hc hω _) k] with s hs
  exact congrArg Subtype.val hs

/-- **The canonical solutions in their zones.** -/
theorem tendsto_permSolution (hc : C.IsTCartanInverse l c) {F : Filter (Fin n → ℂ)}
    (hω : ∀ i j, i < j → ∀ t : ℝ, t ≤ 0 → sgn (decide (σ⁻¹ i < σ⁻¹ j)) * stepShift ħ l ε ≠ t)
    (hs : ∀ i j, i < j →
      Tendsto (fun s => (sgn (decide (σ⁻¹ i < σ⁻¹ j)) * (s i - s j)).re) F atTop)
    (hz : ∀ i j, i < j → 0 ≤ (sgn (decide (σ⁻¹ i < σ⁻¹ j)) * stepShift ħ l ε).re ∨
      ∃ ν : ℂ, (stepShift ħ l ε / ν).re = 0 ∧ 0 < (ν⁻¹).re ∧
        Tendsto (fun s => (sgn (decide (σ⁻¹ i < σ⁻¹ j)) * (s i - s j) / ν).re) F atTop) :
    (∀ᶠ s in F, (∀ (φ : Dual ℂ (⨂[ℂ] k, V k)) x,
      AnalyticAt ℂ (fun s => φ (permSolution C ħ V l c ε σ s x)) s) ∧
        IsUnit (permSolution C ħ V l c ε σ s)) ∧
    ∀ (μ : Fin n → I → ℂ) (v : ∀ k, V k), (∀ k i, xiOp C ħ (V k) i 0 (v k) = μ k i • v k) →
      ∀ φ : Dual ℂ (⨂[ℂ] k, V k),
        Tendsto (fun s => (∏ p ∈ pairs (Fin n), Complex.exp
          (-(Complex.log (sgn (decide (σ⁻¹ p.1 < σ⁻¹ p.2)) * (s p.1 - s p.2)) * (ħ * ∑ i, ∑ j,
            (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l * μ p.1 i * μ p.2 j)))) *
              φ (permSolution C ħ V l c ε σ s (tprod ℂ v))) F (𝓝 (φ (tprod ℂ v))) := by
  have key := fun i j hij =>
    tendsto_pairSol (V := V i) (W := V j) hc _ (hω i j hij) (hs i j hij) (hz i j hij)
  constructor
  · have h : ∀ᶠ s in F, ∀ i j, i < j → _ :=
      eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 fun hij => (key i j hij).1
    filter_upwards [h] with s h
    exact ⟨analyticAt_productSolution (S := xiOps C ħ V)
      (fun i j _ z => pairHom_mem_pairAlgebra i j _) fun i j hij => (h i j hij).1,
      isUnit_productSolution (S := xiOps C ħ V)
        (fun i j _ z => pairHom_mem_pairAlgebra i j _) fun i j hij => (h i j hij).2⟩
  · intro μ v hv φ
    exact tendsto_productSolution (S := xiOps C ħ V) commute_xiOps
      (h := fun k i => xiOp C ħ (V k) i 0) (fun k i => ⟨(i, 0), rfl⟩)
      (fun k => iSup_eigenspace_xiOp C ħ V k)
      (f := fun i j => pairSol C ħ (V i) (V j) l c ε (decide (σ⁻¹ i < σ⁻¹ j)))
      (fun i j _ z => pairHom_mem_pairAlgebra i j _)
      (c := fun i j s => Complex.exp (-(Complex.log (sgn (decide (σ⁻¹ i < σ⁻¹ j)) * (s i - s j)) *
        (ħ * ∑ a, ∑ b, (∑ r ∈ (c a b).coeff.support, ((c a b).coeff r : ℂ)) / l * μ i a * μ j b))))
      (fun i j hij x y hx hy φ => (key i j hij).2 (μ i) (μ j) x y hx hy φ) hv φ

omit [DecidableEq I] in
/-- The canonical solutions are invertible almost everywhere. -/
theorem ae_isUnit_permSolution (hω : (stepShift ħ l ε).im ≠ 0) :
    ∀ᵐ s, IsUnit (permSolution C ħ V l c ε σ s) := by
  have h : ∀ᵐ s : Fin n → ℂ, ∀ i j, i < j →
      IsUnit (pairSol C ħ (V i) (V j) l c ε (decide (σ⁻¹ i < σ⁻¹ j)) (s i - s j)) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      ae_sub_of_codiscrete (eventually_isUnit_pairSol hω _) hij.ne
  filter_upwards [h] with s hs
  exact isUnit_productSolution (S := xiOps C ħ V) (fun i j _ z => pairHom_mem_pairAlgebra i j _) hs

omit [DecidableEq I] in
/-- Products of canonical solutions that are right or left on the same pairs but one differ on the
two factors of this pair, by the quotient of the two solutions there. -/
theorem ae_productSolution_mul_onFactors {d d' : Fin n → Fin n → Bool} {i j : Fin n} (hij : i < j)
    (hd : d i j = true) (hd' : d' i j = false)
    (h : ∀ a b, a < b → (a, b) ≠ (i, j) → d a b = d' a b) {T : ℂ → End ℂ (V i ⊗[ℂ] V j)}
    (hT : ∀ᶠ z in codiscrete ℂ, pairSol C ħ (V i) (V j) l c ε true z * T z =
      pairSol C ħ (V i) (V j) l c ε false z) :
    ∀ᵐ s, (productSolution (xiOps C ħ V) (fun a b => pairSol C ħ (V a) (V b) l c ε (d a b)) s :
        End ℂ (⨂[ℂ] k, V k)) * onFactors hij.ne (T (s i - s j)) =
      productSolution (xiOps C ħ V) (fun a b => pairSol C ħ (V a) (V b) l c ε (d' a b)) s := by
  filter_upwards [ae_sub_of_codiscrete hT hij.ne] with s hs
  exact productSolution_mul_pairSlot (S := xiOps C ħ V) hij
    (f := fun a b => pairSol C ħ (V a) (V b) l c ε (d a b))
    (f' := fun a b => pairSol C ħ (V a) (V b) l c ε (d' a b))
    (fun z => pairHom_mem_pairAlgebra _ _ _) (fun z => pairHom_mem_pairAlgebra _ _ _)
    (fun a b hab hne => by rw [h a b hab hne]) (by simpa [hd, hd'] using hs)

omit [DecidableEq I] in
/-- **Neighbouring canonical solutions** differ on the two factors that are exchanged. -/
theorem ae_permSolution_mul_onFactors {i j : Fin n} (hij : i < j)
    (hσ : (σ.symm j : ℕ) = σ.symm i + 1) {T : ℂ → End ℂ (V i ⊗[ℂ] V j)}
    (hT : ∀ᶠ z in codiscrete ℂ, pairSol C ħ (V i) (V j) l c ε true z * T z =
      pairSol C ħ (V i) (V j) l c ε false z) :
    ∀ᵐ s, permSolution C ħ V l c ε σ s * onFactors hij.ne (T (s i - s j)) =
      permSolution C ħ V l c ε (Equiv.swap i j * σ) s := by
  have hlt : σ.symm i < σ.symm j := Fin.lt_def.2 (by omega)
  refine ae_productSolution_mul_onFactors hij (by simpa [Equiv.Perm.inv_def] using hlt)
    (by simpa [Equiv.Perm.inv_def] using hlt.le) (fun a b hab hne => ?_) hT
  have h : ¬(a = j ∧ b = i) := fun h => hab.asymm (by rwa [h.1, h.2])
  exact decide_eq_decide.2 (swap_mul_inv_lt_iff σ hσ (fun h => hne (Prod.ext h.1 h.2)) h).symm

end Modules

end FurtherNotions.AbelianQKZ
