/-
Weight bases of matrix coefficients and the matrices of loops on the slots of a window.
-/
import Canon.LanglandsStatement.Satake.LoopPoint
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Mathlib.Data.Matrix.Block

/-!
# Weight bases and slots

A torus diagonalises every representation. A slot `(a, s)` of a window stands for `t^(s - N) e_a`,
so a matrix times `t^s` gives a matrix on slots, acting on rows. In a weight basis a cocharacter
`μ` cuts the slots into those of the lattice of `t^μ`, with `μ χ_a ≤ s - N`, and the others; a
matrix of weight `α` times `t^s` with `s ≤ μ α` keeps the span of the others.

## Main definitions

* `FDComod.WeightFrame`: a change of basis diagonalising a torus.
* `LanglandsStatement.slotShift`: a matrix times `t^s` on slots.
* `LanglandsStatement.InLatticeSlot`: the slots of the lattice of `t^μ`.

## Main results

* `FDComod.exists_weightFrame`: weight frames exist.
* `LanglandsStatement.slotShift_mul_slotShift`: the product.
* `LanglandsStatement.slotShift_apply_eq_zero`: stability of the other slots.
-/

noncomputable section

universe u

open WithConv HopfAlgebra

namespace FDComod

variable {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] {n : ℕ}

/-- A change of basis making the coefficients of the torus diagonal. -/
structure WeightFrame (T : H →ₐc[k] AddMonoidAlgebra k X) (c : Fin n → Fin n → H) where
  /-- The new basis, as columns. -/
  basis : Matrix (Fin n) (Fin n) k
  /-- The inverse matrix. -/
  inv : Matrix (Fin n) (Fin n) k
  /-- The weights. -/
  weight : Fin n → X
  inv_mul : inv * basis = 1
  mul_inv : basis * inv = 1
  torus_apply : ∀ a b, T (∑ p, ∑ q, (inv a p * basis q b) • c p q) =
    if a = b then AddMonoidAlgebra.single (weight a) 1 else 0

/-- Weight frames exist. -/
theorem exists_weightFrame (T : H →ₐc[k] AddMonoidAlgebra k X) {c : Fin n → Fin n → H}
    (hc : IsComatrix (k := k) c) : Nonempty (WeightFrame T c) := by
  classical
  let M := FDComod.ofMatrix c hc
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (FDComod.iSupIndep_weightSpace T M) (FDComod.iSup_weightSpace T M)
  let b₀ := hint.collectedBasis fun χ => Module.finBasis k _
  have := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite (Σ χ, Fin (Module.finrank k (FDComod.weightSpace T M χ)))
  let e : (Σ χ, Fin (Module.finrank k (FDComod.weightSpace T M χ))) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis b₀, Module.finrank_pi, Fintype.card_fin])
  let b : Module.Basis (Fin n) k M := b₀.reindex e
  let E : Module.Basis (Fin n) k M := Pi.basisFun k (Fin n)
  have hcoeff : ∀ i j, FDComod.coeff M b i j =
      ∑ p, ∑ q, (b.toMatrix E i p * E.toMatrix b q j) • c p q := by
    intro i j
    have h := congrArg (FDComod.coordTensor b H i) (congrArg M.coact (E.sum_repr (b j)))
    rw [FDComod.coact_basis M b] at h
    simp only [map_sum, map_smul, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show M.coact (E q) = ∑ l, (E l) ⊗ₜ[k] c l q by
      have hE : ∀ l, E l = Pi.single l (1 : k) := fun l => Pi.basisFun_apply k (Fin n) l
      rw [hE q]
      refine (FDComod.ofMatrix_coact_single c hc q).trans ?_
      exact Finset.sum_congr rfl fun l _ => congrArg (fun v : Fin n → k => v ⊗ₜ[k] c l q) (hE l).symm]
    simp only [map_sum, FDComod.coordTensor_tmul, Module.Basis.toMatrix_apply, Finset.smul_sum,
      smul_smul]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  refine ⟨⟨E.toMatrix b, b.toMatrix E, fun i => (e.symm i).1,
    b.toMatrix_mul_toMatrix_flip E, E.toMatrix_mul_toMatrix_flip b, fun i j => ?_⟩⟩
  rw [← hcoeff]
  have hmem : b j ∈ FDComod.weightSpace T M (e.symm j).1 := by
    rw [Module.Basis.reindex_apply]
    exact hint.collectedBasis_mem _ (e.symm j)
  rw [FDComod.mem_weightSpace, FDComod.coact_basis M b] at hmem
  have h := congrArg (FDComod.coordTensor b (AddMonoidAlgebra k X) i) hmem
  simp only [map_sum, LinearMap.lTensor_tmul, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  change T.toCoalgHom (FDComod.coeff M b i j) = _
  split_ifs with hij
  · subst hij
    simpa using h
  · simpa [hij] using h

/-- The matrix of values of a linear form on coefficients. -/
def formMatrix (c : Fin n → Fin n → H) : WithConv (H →ₗ[k] k) →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun φ := Matrix.of fun p q => φ.ofConv (c p q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem formMatrix_apply (c : Fin n → Fin n → H) (φ : WithConv (H →ₗ[k] k)) (p q : Fin n) :
    formMatrix c φ p q = φ.ofConv (c p q) :=
  rfl

/-- It is multiplicative. -/
theorem formMatrix_mul {c : Fin n → Fin n → H} (hc : IsComatrix (k := k) c)
    (φ ψ : WithConv (H →ₗ[k] k)) :
    formMatrix c (φ * ψ) = formMatrix c φ * formMatrix c ψ := by
  ext i j
  simp [LinearMap.convMul_apply, hc.1, Matrix.mul_apply, formMatrix_apply]

namespace WeightFrame

variable {T : H →ₐc[k] AddMonoidAlgebra k X} {c : Fin n → Fin n → H} (F : WeightFrame T c)

/-- The matrix of a point derivation in the weight basis. -/
def lieMatrix : PointDerivation k H →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun ξ := F.inv * formMatrix c (toConv (PointDerivation.toForm k H ξ)) * F.basis
  map_add' ξ η := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r ξ := by simp

theorem lieMatrix_apply (ξ : PointDerivation k H) (a b : Fin n) :
    F.lieMatrix ξ a b =
      PointDerivation.toForm k H ξ (∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q) := by
  change (F.inv * formMatrix c (toConv (PointDerivation.toForm k H ξ)) * F.basis :
    Matrix (Fin n) (Fin n) k) a b = _
  simp only [Matrix.mul_apply, formMatrix_apply, map_sum, map_smul, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The matrix of a bracket is the commutator. -/
theorem lieMatrix_lie (hc : IsComatrix (k := k) c) (ξ η : PointDerivation k H) :
    F.lieMatrix ⁅ξ, η⁆ =
      F.lieMatrix ξ * F.lieMatrix η - F.lieMatrix η * F.lieMatrix ξ := by
  have h : formMatrix c (toConv (PointDerivation.toForm k H ⁅ξ, η⁆)) =
      formMatrix c (toConv (PointDerivation.toForm k H ξ)) *
          formMatrix c (toConv (PointDerivation.toForm k H η)) -
        formMatrix c (toConv (PointDerivation.toForm k H η)) *
          formMatrix c (toConv (PointDerivation.toForm k H ξ)) := by
    rw [← formMatrix_mul hc, ← formMatrix_mul hc, ← map_sub]
    exact congrArg (formMatrix c) (WithConv.ofConv_injective (LinearMap.ext fun a => by
      simp [PointDerivation.toForm_lie]))
  have e : ∀ A B : Matrix (Fin n) (Fin n) k,
      F.inv * A * F.basis * (F.inv * B * F.basis) = F.inv * (A * B) * F.basis := fun A B => by
    rw [show F.inv * A * F.basis * (F.inv * B * F.basis) =
      F.inv * (A * (F.basis * F.inv) * B) * F.basis by simp only [mul_assoc], F.mul_inv, mul_one]
  change F.inv * _ * F.basis = F.inv * _ * F.basis * (F.inv * _ * F.basis) -
    F.inv * _ * F.basis * (F.inv * _ * F.basis)
  rw [e, e, h, mul_sub, sub_mul]

/-- **A vector of weight `α` only has entries from a weight `χ` to `χ + α`.** -/
theorem lieMatrix_eq_zero_or (hc : IsComatrix (k := k) c) [CharZero k] [Module.Free ℤ X] {α : X}
    {ξ : PointDerivation k H} (hξ : ∀ l : X →+ k, ⁅torusLie T l, ξ⁆ = l α • ξ) (a b : Fin n) :
    F.lieMatrix ξ a b = 0 ∨ F.weight a = F.weight b + α := by
  by_contra! h
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h.2
  have hT : F.lieMatrix (torusLie T l) = Matrix.diagonal fun i => l (F.weight i) := by
    ext i j
    rw [lieMatrix_apply, toForm_torusLie, F.torus_apply]
    split_ifs with h
    · subst h; simp [characterForm_single]
    · simp [h]
  have e := congrFun (congrFun (congrArg F.lieMatrix (hξ l)) a) b
  rw [lieMatrix_lie F hc, map_smul, hT, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at e
  have : (l (F.weight a) - l (F.weight b + α)) * F.lieMatrix ξ a b = 0 := by
    rw [map_add]; linear_combination e
  exact h.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl))

end WeightFrame

end FDComod

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {n N : ℕ}

/-- The matrix `a` times `t^s` on slots, acting on rows. -/
def slotShift (N : ℕ) (a : Matrix (Fin n) (Fin n) k) (s : ℕ) :
    Matrix (ULift.{u} (Fin n × Fin (2 * N))) (ULift.{u} (Fin n × Fin (2 * N))) k :=
  Matrix.of fun p q => if (q.down.2 : ℕ) = p.down.2 + s then a q.down.1 p.down.1 else 0

theorem slotShift_one : slotShift N (1 : Matrix (Fin n) (Fin n) k) 0 = 1 := by
  ext ⟨b, s⟩ ⟨a, s'⟩
  simp only [slotShift, Matrix.of_apply, Matrix.one_apply, Nat.add_zero, ULift.up_inj,
    Prod.mk.injEq, Fin.val_inj]
  by_cases h : s' = s <;> by_cases h' : a = b <;> simp_all [eq_comm (a := s), eq_comm (a := b)]

/-- Products of matrices on slots. -/
theorem slotShift_mul_slotShift (a b : Matrix (Fin n) (Fin n) k) (s r : ℕ) :
    slotShift N a s * slotShift N b r = slotShift N (b * a) (s + r) := by
  ext ⟨x, m⟩ ⟨z, m'⟩
  simp only [Matrix.mul_apply, slotShift, Matrix.of_apply]
  rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.ulift_symm_apply]
  by_cases h : (m' : ℕ) = m + (s + r)
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single ⟨m + s, by omega⟩
      (fun q _ hq => by rw [if_neg fun e => hq (Fin.ext e), zero_mul])
      (fun hq => absurd (Finset.mem_univ _) hq), if_pos rfl, if_pos (by simp only; omega)]
    ring
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : (q : ℕ) = m + s
    · rw [if_pos hq, if_neg (by omega), mul_zero]
    · rw [if_neg hq, zero_mul]

theorem slotShift_sub (a b : Matrix (Fin n) (Fin n) k) (s : ℕ) :
    slotShift N (a - b) s = slotShift N a s - slotShift N b s := by
  ext p q
  by_cases h : (q.down.2 : ℕ) = p.down.2 + s <;> simp [slotShift, h]

theorem slotShift_smul (c : k) (a : Matrix (Fin n) (Fin n) k) (s : ℕ) :
    slotShift N (c • a) s = c • slotShift N a s := by
  ext p q
  by_cases h : (q.down.2 : ℕ) = p.down.2 + s <;> simp [slotShift, h]

variable {X : Type*} [AddCommGroup X]

/-- The slots of the lattice of `t^μ`, in a basis with weights `χ`. -/
def InLatticeSlot (μ : X →+ ℤ) (χ : Fin n → X) (N : ℕ) (p : ULift.{u} (Fin n × Fin (2 * N))) :
    Prop :=
  μ (χ p.down.1) + N ≤ (p.down.2 : ℕ)

instance (μ : X →+ ℤ) (χ : Fin n → X) (N : ℕ) : DecidablePred (InLatticeSlot.{u} μ χ N) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- **A matrix of weight `α` times `t^s`, `s ≤ μ α`, keeps the slots outside the lattice.** -/
theorem slotShift_apply_eq_zero {μ : X →+ ℤ} {χ : Fin n → X} {α : X} {a : Matrix (Fin n) (Fin n) k}
    {s : ℕ} (ha : ∀ i j, a i j = 0 ∨ χ i = χ j + α) (hs : (s : ℤ) ≤ μ α)
    {p q : ULift.{u} (Fin n × Fin (2 * N))} (hp : ¬InLatticeSlot μ χ N p)
    (hq : InLatticeSlot μ χ N q) : slotShift N a s p q = 0 := by
  simp only [slotShift, Matrix.of_apply, ite_eq_right_iff]
  intro h
  refine (ha _ _).resolve_right fun e => hp ?_
  simp only [InLatticeSlot] at hq ⊢
  rw [e, map_add] at hq
  omega

end LanglandsStatement
