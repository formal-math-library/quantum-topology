/-
The coefficients of the abelian qKZ equations, and uniqueness of their solutions.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Domain
import Canon.Lemmas.FurtherNotions.AbelianQKZ.PermSolution
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorStructure

/-!
# The coefficients of the abelian qKZ equations

The coefficients of the abelian qKZ equations are products of commuting R-matrices, whose order
does not matter.  So the product over all pairs of solutions on two modules solves the equations and
the coefficients are invertible almost everywhere.  In a zone a solution is determined by the
asymptotics of its inverse.

## Main results

* `AbelianQKZ.ae_qkzCoeff_eq`: the coefficients do not depend on the choice of the R-matrices.
* `AbelianQKZ.ae_permSolution_eq_qkzCoeff_mul`: the products over all pairs solve the equations.
* `AbelianQKZ.ae_isUnit_qkzCoeff`: the coefficients are invertible.
* `AbelianQKZ.ae_eq_of_tendsto_inverse`: a solution is determined by the asymptotics of its inverse.
-/

open Filter Finset Function Module Topology TensorProduct MeasureTheory
open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian
open scoped IsMulCommutative

noncomputable section

namespace FurtherNotions.AbelianQKZ

universe u v

/-- The action on two factors is the algebra homomorphism `pairSlot`. -/
theorem onFactors_eq_pairSlot {ι R : Type*} [DecidableEq ι] [CommSemiring R] {V : ι → Type*}
    [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)] {i j : ι} (hij : i ≠ j)
    (T : End R (V i ⊗[R] V j)) : onFactors hij T = pairSlot hij T :=
  rfl

section Lists

/-- The inverses of commuting units multiply to the inverse of the product, in any order. -/
theorem prod_map_inverse_mul {M α : Type*} [MonoidWithZero M] {f : α → M} (l : List α)
    (hu : ∀ a, IsUnit (f a)) (hc : ∀ a b, Commute (f a) (f b)) :
    (l.map fun a => Ring.inverse (f a)).prod * (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : Commute (l.map fun b => Ring.inverse (f b)).prod (f a) :=
      Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨u, hu⟩ := hu b
        rw [← hu, Ring.inverse_unit]
        exact ((hu ▸ hc b a : Commute (u : M) (f a))).units_inv_left
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
      ← mul_assoc _ (f a), h.eq, mul_assoc, ih, mul_one, Ring.inverse_mul_cancel _ (hu a)]

/-- A product in a commutative subalgebra as the product of a list in any order. -/
theorem coe_prod_filter {A : Type*} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)
    [IsMulCommutative S] {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (g : Fin n → S) :
    ((∏ j with p j, g j : S) : A) =
      ((List.finRange n).reverse.map fun j => if p j then (g j : A) else 1).prod := by
  rw [prod_filter, Fin.prod_univ_def, ← ((List.reverse_perm _).map _).prod_eq]
  refine (map_list_prod S.val _).trans ?_
  rw [List.map_map]
  congr 2
  funext j
  simp only [comp_apply]
  split_ifs <;> rfl

end Lists

/-- What holds outside a discrete set of complex numbers holds for almost every `s` at the numbers
`s i - s j - 1`. -/
theorem ae_sub_sub_one_of_codiscrete {ι : Type*} [Fintype ι] {P : ℂ → Prop}
    (hP : ∀ᶠ z in codiscrete ℂ, P z) {i j : ι} (hij : i ≠ j) :
    ∀ᵐ s : ι → ℂ, P (s i - s j - 1) := by
  classical
  filter_upwards [(measurePreserving_add_right volume
    (-(Pi.single i 1) : ι → ℂ)).quasiMeasurePreserving.ae (ae_sub_of_codiscrete hP hij)] with s hs
  have e : (s + -Pi.single i 1 : ι → ℂ) i - (s + -Pi.single i 1 : ι → ℂ) j = s i - s j - 1 := by
    simp [hij.symm]
    ring
  rwa [e] at hs

section Modules

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {n : ℕ}
  {V : Fin n → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {ε : Bool}

/-- **The coefficients do not depend on the choice of the R-matrices.** -/
theorem ae_qkzCoeff_eq {R R' : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)}
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l c ε (R i j))
    (hR' : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l c ε (R' i j)) (k : Fin n) :
    ∀ᵐ s, qkzCoeff R k s = qkzCoeff R' k s := by
  have h := fun i j hij => eventually_eq_of_isCommutativeRMatrix (hR i j hij) (hR' i j hij)
  have h₁ : ∀ᵐ s : Fin n → ℂ, ∀ i j, i < j → R i j (s i - s j) = R' i j (s i - s j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      ae_sub_of_codiscrete (h i j hij) hij.ne
  have h₂ : ∀ᵐ s : Fin n → ℂ, ∀ i j, i < j → R i j (s i - s j - 1) = R' i j (s i - s j - 1) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      ae_sub_sub_one_of_codiscrete (h i j hij) hij.ne
  filter_upwards [h₁, h₂] with s h₁ h₂
  rw [qkzCoeff, qkzCoeff]
  congr 3
  · funext j
    split_ifs with hj
    · rw [h₂ j k hj]
    · rfl
  · funext j
    split_ifs with hj
    · rw [h₁ k j hj]
    · rfl

variable [∀ k, FiniteDimensional ℂ (V k)]

omit [DecidableEq I] in
/-- In the algebra of the whole tensor product, the R-matrix of two modules acts on their two
factors. -/
theorem coe_pairElt_rMatrixOp {i j : Fin n} (hij : i ≠ j) (z : ℂ) :
    (pairElt (xiOps C ħ V) i j (rMatrixOp C ħ (V i) (V j) l c ε z) : End ℂ (⨂[ℂ] k, V k)) =
      pairSlot hij (rMatrixOp C ħ (V i) (V j) l c ε z) :=
  coe_pairElt hij (pairHom_mem_pairAlgebra i j _)

/-- For the R-matrices `rMatrixOp` the coefficients are invertible, and the products over all pairs
solve the equations. -/
theorem ae_qkzCoeff_rMatrixOp (hc : C.IsTCartanInverse l c) (hω : (stepShift ħ l ε).im ≠ 0)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∀ᵐ s, IsUnit (qkzCoeff (V := V) (fun i j => rMatrixOp C ħ (V i) (V j) l c ε) k s) ∧
      permSolution C ħ V l c ε σ (s + Pi.single k 1) =
        qkzCoeff (V := V) (fun i j => rMatrixOp C ħ (V i) (V j) l c ε) k s *
          permSolution C ħ V l c ε σ s := by
  have hr := fun i j => eventually_isUnit_rMatrixOp (C := C) (V := V i) (W := V j) (c := c)
    (ne_ofReal_of_im_ne_zero hω)
  have h₁ : ∀ᵐ s : Fin n → ℂ, ∀ j, k < j →
      IsUnit (rMatrixOp C ħ (V k) (V j) l c ε (s k - s j)) :=
    ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hj =>
      ae_sub_of_codiscrete (hr k j) hj.ne
  have h₂ : ∀ᵐ s : Fin n → ℂ, ∀ j, j < k →
      IsUnit (rMatrixOp C ħ (V j) (V k) l c ε (s j - s k - 1)) :=
    ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hj =>
      ae_sub_sub_one_of_codiscrete (hr j k) hj.ne
  filter_upwards [h₁, h₂, ae_permSolution_add_single (V := V) (σ := σ) hc hω k] with s h₁ h₂ hs
  rw [coe_prod_filter, coe_prod_filter] at hs
  set P : Fin n → End ℂ (⨂[ℂ] k, V k) := fun j =>
    if j < k then (pairElt (xiOps C ħ V) j k
      (rMatrixOp C ħ (V j) (V k) l c ε (s j - s k - 1)) : End ℂ (⨂[ℂ] k, V k)) else 1 with hP
  set Q : Fin n → End ℂ (⨂[ℂ] k, V k) := fun j =>
    if k < j then (pairElt (xiOps C ħ V) k j
      (rMatrixOp C ħ (V k) (V j) l c ε (s k - s j)) : End ℂ (⨂[ℂ] k, V k)) else 1 with hQ
  have hPu : ∀ j, IsUnit (P j) := fun j => by
    simp only [hP]
    split_ifs with h
    · rw [coe_pairElt_rMatrixOp h.ne]
      exact (h₂ j h).map (pairSlot h.ne)
    · exact isUnit_one
  have hQu : ∀ j, IsUnit (Q j) := fun j => by
    simp only [hQ]
    split_ifs with h
    · rw [coe_pairElt_rMatrixOp h.ne]
      exact (h₁ j h).map (pairSlot h.ne)
    · exact isUnit_one
  have hPm : ∀ j, P j ∈ slotAlgebra (xiOps C ħ V) := fun j => by
    simp only [hP]
    split_ifs
    · exact Subtype.property _
    · exact one_mem _
  have e : qkzCoeff (V := V) (fun i j => rMatrixOp C ħ (V i) (V j) l c ε) k s =
      ((List.finRange n).reverse.map fun j => Ring.inverse (P j)).prod *
        ((List.finRange n).reverse.map Q).prod := by
    rw [qkzCoeff]
    congr 3
    · funext j
      simp only [hP]
      split_ifs with h
      · rw [coe_pairElt_rMatrixOp h.ne, onFactors_eq_pairSlot]
      · rw [Ring.inverse_one]
    · funext j
      simp only [hQ]
      split_ifs with h
      · rw [coe_pairElt_rMatrixOp h.ne, onFactors_eq_pairSlot]
      · rfl
  have hinv := prod_map_inverse_mul (List.finRange n).reverse hPu fun i j =>
    commute_of_mem_slotAlgebra commute_xiOps (hPm i) (hPm j)
  rw [e]
  refine ⟨(List.prod_isUnit ?_).mul (List.prod_isUnit ?_), ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact (hPu j).ringInverse
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact hQu j
  · rw [mul_assoc, ← hs, ← mul_assoc, hinv, one_mul]

section Equations

variable {R : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)}

/-- **The coefficients are invertible.** -/
theorem ae_isUnit_qkzCoeff (hc : C.IsTCartanInverse l c) (hω : (stepShift ħ l ε).im ≠ 0)
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l c ε (R i j)) (k : Fin n) :
    ∀ᵐ s, IsUnit (qkzCoeff R k s) := by
  filter_upwards [ae_qkzCoeff_eq hR (fun i j _ => isCommutativeRMatrix_rMatrixOp hc
    (ne_ofReal_of_im_ne_zero hω)) k, ae_qkzCoeff_rMatrixOp (V := V) hc hω 1 k] with s hs hs'
  exact hs ▸ hs'.1

/-- **The products over all pairs solve the equations.** -/
theorem ae_permSolution_eq_qkzCoeff_mul (hc : C.IsTCartanInverse l c)
    (hω : (stepShift ħ l ε).im ≠ 0)
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l c ε (R i j))
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∀ᵐ s, permSolution C ħ V l c ε σ (s + Pi.single k 1) =
      qkzCoeff R k s * permSolution C ħ V l c ε σ s := by
  filter_upwards [ae_qkzCoeff_eq hR (fun i j _ => isCommutativeRMatrix_rMatrixOp hc
    (ne_ofReal_of_im_ne_zero hω)) k, ae_qkzCoeff_rMatrixOp (V := V) hc hω σ k] with s hs hs'
  rw [hs, hs'.2]

end Equations

end Modules

section Uniqueness

/-- The step is not real. -/
theorem stepShift_im_ne_zero {ħ : ℂ} {l : ℕ} (hl : 0 < l) (hħ : ħ.im ≠ 0) (ε : Bool) :
    (stepShift ħ l ε).im ≠ 0 := fun h => stepShift_ne_of_im hl hħ ε _ (Complex.ext rfl h)

/-- The inverse of the vector perpendicular to `ħ` has a positive real part. -/
theorem inv_perpendicular_re_pos {ħ : ℂ} (hħ : ħ.im ≠ 0) :
    0 < ((-Complex.I * ħ.im * ħ)⁻¹).re := by
  have h : (-Complex.I * ħ.im * ħ).re = ħ.im ^ 2 := by
    simp
    ring
  rw [Complex.inv_re, h]
  refine div_pos (by positivity) (Complex.normSq_pos.2 fun h0 => ?_)
  rw [h0, Complex.zero_re] at h
  exact hħ (pow_eq_zero_iff two_ne_zero |>.1 h.symm)

/-- Large translates of every point by a vector of natural numbers lie in the zone. -/
theorem tendsto_qkzZone {ħ : ℂ} (hħ : ħ.im ≠ 0) (ε : Bool) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Fin n → ℂ) :
    Tendsto (fun N : ℕ => s + fun i => ((N * (n - σ.symm i) : ℕ) : ℂ)) atTop (qkzZone ħ ε σ) := by
  refine tendsto_qkzZone_iff.2 fun i j hij => ?_
  have hm : n - (σ.symm j : ℕ) < n - σ.symm i := by
    have := (σ.symm j).isLt
    have := Fin.lt_def.1 hij
    omega
  exact ⟨tendsto_re_add_natCast (m := fun i => n - (σ.symm i : ℕ)) hm s, fun _ =>
    tendsto_re_div_add_natCast (m := fun i => n - (σ.symm i : ℕ)) hm (inv_perpendicular_re_pos hħ) s⟩

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {n : ℕ}
  {V : Fin n → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {ε : Bool}

/-- **Uniqueness from the asymptotics of the inverse.** Two solutions of the equations agree almost
everywhere if they are invertible in the zone and their inverses have the same asymptotics there,
given by a number `p μ s` on the tensors of vectors of integral weights `μ`. -/
theorem ae_eq_of_tendsto_inverse {σ : Equiv.Perm (Fin n)} {F G : (Fin n → ℂ) → End ℂ (⨂[ℂ] k, V k)}
    (hħ : ħ.im ≠ 0) (hF : IsAbelianQKZSolution C ħ l c ε F) (hG : IsAbelianQKZSolution C ħ l c ε G)
    (hFu : ∀ᶠ s in qkzZone ħ ε σ, IsUnit (F s)) (hGu : ∀ᶠ s in qkzZone ħ ε σ, IsUnit (G s))
    (p : (Fin n → I → ℤ) → (Fin n → ℂ) → ℂ)
    (hFp : ∀ μ (v : ∀ k, V k), (∀ k, v k ∈ Yangian.weightSpace C ħ (V k) fun i => μ k i) →
      ∀ φ : Dual ℂ (⨂[ℂ] k, V k), Tendsto (fun s =>
        p μ s * φ (Ring.inverse (F s) (PiTensorProduct.tprod ℂ v))) (qkzZone ħ ε σ)
          (𝓝 (φ (PiTensorProduct.tprod ℂ v))))
    (hGp : ∀ μ (v : ∀ k, V k), (∀ k, v k ∈ Yangian.weightSpace C ħ (V k) fun i => μ k i) →
      ∀ φ : Dual ℂ (⨂[ℂ] k, V k), Tendsto (fun s =>
        p μ s * φ (Ring.inverse (G s) (PiTensorProduct.tprod ℂ v))) (qkzZone ħ ε σ)
          (𝓝 (φ (PiTensorProduct.tprod ℂ v)))) :
    F =ᵐ[volume] G := by
  have hfin := hF.finiteDimensional
  obtain ⟨R, hR, hFe⟩ := hF.equation
  obtain ⟨R', hR', hGe⟩ := hG.equation
  let h : ∀ k, I → End ℂ (V k) := fun k i => xiOp C ħ (V k) i 0
  let w : (I → ℤ) → I → ℂ := fun μ i => C.d i * μ i
  refine ae_eq_of_isSolution (A := fun i s => qkzCoeff R i s) hFe (fun i => ?_)
    (fun i => n - σ.symm i) (tendsto_qkzZone hħ ε σ) hFu hGu
    (iSup_weightTensors (h := h) w fun k => ?_) p
    (fun μ x hx φ => tendsto_apply_of_mem_weightTensors (T := fun s => Ring.inverse (F s))
      (fun v hv => hFp μ v fun k => (mem_weightSpace_iff C ħ).2 (hv k)) hx φ)
    (fun μ x hx φ => tendsto_apply_of_mem_weightTensors (T := fun s => Ring.inverse (G s))
      (fun v hv => hGp μ v fun k => (mem_weightSpace_iff C ħ).2 (hv k)) hx φ)
  · filter_upwards [hGe i, ae_qkzCoeff_eq hR hR' i] with s h₁ h₂
    rw [h₁, h₂]
  · rw [eq_top_iff, ← iSup_weightSpace_eq_top C ħ (V k)]
    exact iSup_mono fun μ v hv => Submodule.mem_iInf _ |>.2 fun i =>
      End.mem_eigenspace_iff.2 ((mem_weightSpace_iff C ħ).1 hv i)

end Uniqueness

end FurtherNotions.AbelianQKZ

end
