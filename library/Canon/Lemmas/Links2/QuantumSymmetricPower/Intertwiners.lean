/-
Intertwiners of the quantum symmetric powers: the product, and the vector representation.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Links2.QuantumSymmetricPower.Product
import Canon.Lemmas.Links2.QuantumSymmetricPower.Values
import Canon.Lemmas.QuantumGroup.GlVectorRep
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.QuantumGroup.JimboRMatrix

/-!
# Intertwiners of the quantum symmetric powers

* `isRepHom_of_generators`: an intertwiner of the generators of `U_q(𝔤)` is an intertwiner.
* `isRepHom_product`: the product of polynomials in `q`-commuting variables is an intertwiner.
* `isRepHom_vectorEquiv`: the variables span a copy of the vector representation.
* `product_comp_jimboRMatrix`: the product of two variables is an eigenvector of Jimbo's R-matrix.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

/-- A linear map that intertwines the generators of `U_q(𝔤)` is a homomorphism of
representations. -/
theorem isRepHom_of_generators {k I Λ V W : Type*} [Field k] [AddCommGroup Λ] {q : kˣ}
    {C : CartanDatum I} {R : LatticeDatum C Λ} [AddCommMonoid V] [Module k V] [AddCommMonoid W]
    [Module k W] {ρ : Uq k q R →ₐ[k] Module.End k V} {σ : Uq k q R →ₐ[k] Module.End k W}
    {f : V →ₗ[k] W} (hE : ∀ i, f ∘ₗ ρ (Uq.E k q R i) = σ (Uq.E k q R i) ∘ₗ f)
    (hF : ∀ i, f ∘ₗ ρ (Uq.F k q R i) = σ (Uq.F k q R i) ∘ₗ f)
    (hK : ∀ μ, f ∘ₗ ρ (Uq.K k q R μ) = σ (Uq.K k q R μ) ∘ₗ f) : Hopf.IsRepHom ρ σ f := by
  intro a
  induction a using Uq.induction_on with
  | algebraMap r =>
    ext x
    simp [Module.algebraMap_end_apply]
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

variable {k : Type*} [Field k] (q : kˣ) {N : ℕ} (m n : ℕ) (hq : q ^ 2 ≠ 1)

/-- The product is a homomorphism of representations of `U_q(gl_N)`. -/
theorem isRepHom_product :
    Hopf.IsRepHom (Hopf.tensorRep (rep q N m hq) (rep q N n hq)) (rep q N (m + n) hq)
      (TensorProduct.lift (product (N := N) (m := m) (n := n) q)) := by
  refine isRepHom_of_generators (fun i => ?_) (fun i => ?_) fun μ => ?_
  · have h : Coalgebra.comul (R := k) (Uq.E k q (glLattice N) i) = _ :=
      (Uq.comul_apply _).trans (Uq.comul_E i)
    rw [Hopf.tensorRep_of_comul_eq _ _ h, rep_E, rep_E, rep_E, rep_K]
    exact TensorProduct.ext' fun x y => (exchange_product q rfl x y).symm
  · rw [Hopf.tensorRep_apply, Uq.comul_apply, Uq.comul_F, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
      Module.endTensorEndAlgHom_apply, map_one, rep_F, rep_F, rep_F, rep_K]
    exact TensorProduct.ext' fun x y => (exchange_product' q rfl x y).symm
  · rw [Hopf.tensorRep_apply, Uq.comul_apply, Uq.comul_K, Algebra.TensorProduct.map_tmul,
      Module.endTensorEndAlgHom_apply, rep_K, rep_K, rep_K]
    exact TensorProduct.ext' fun x y => (torus_product q μ x y).symm

/-- The variable `x_i`, as an exponent vector of degree `1`. -/
def var (i : Fin N) : Finset.finAntidiagonal N 1 :=
  ⟨Pi.single i 1, by simp⟩

/-- The monomials of degree `1` are the variables. -/
theorem var_bijective : Function.Bijective (var : Fin N → Finset.finAntidiagonal N 1) := by
  refine ⟨fun i j h => ?_, fun a => ?_⟩
  · have := congrFun (congrArg Subtype.val h) i
    simpa [var, Pi.single_apply] using this
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((Finset.mem_finAntidiagonal.1 a.2).trans_ne one_ne_zero)
    refine ⟨i, Subtype.ext (funext fun l => ?_)⟩
    have ha := Finset.mem_finAntidiagonal.1 a.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ha
    rcases eq_or_ne l i with rfl | hl
    · simp only [var, Pi.single_eq_same]
      omega
    · have := Finset.single_le_sum (f := a.1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
      simp only [var, Pi.single_eq_of_ne hl]
      omega

/-- The basis vectors of the vector representation as variables. -/
noncomputable def vectorEquiv : (Fin N → k) ≃ₗ[k] (Finset.finAntidiagonal N 1 →₀ k) :=
  (Finsupp.linearEquivFunOnFinite k k (Fin N)).symm ≪≫ₗ
    Finsupp.domLCongr (Equiv.ofBijective var var_bijective)

/-- A multiple of a basis vector as a multiple of a variable. -/
theorem vectorEquiv_single (i : Fin N) (c : k) :
    vectorEquiv (Pi.single i c) = Finsupp.single (var i) c := by
  simp [vectorEquiv, Finsupp.domLCongr_apply]

/-- An exchange on a variable. -/
theorem exchange_var {i j : Fin N} (l : Fin N) (c : k) :
    exchange q i j (Finsupp.single (var l) c) =
      if l = j then Finsupp.single (var i) c else 0 := by
  split_ifs with h
  · subst h
    have hl : (var l).1 l ≠ 0 := by simp [var]
    have e : replace i l (var l) hl = var i := Subtype.ext (funext fun x => by simp [replace, var])
    rw [exchange_single q i l hl, e]
    simp [var]
  · exact exchange_single_of_eq_zero q i j (by simp [var, Ne.symm h]) c

/-- Degree `1` is the vector representation. -/
theorem isRepHom_vectorEquiv :
    Hopf.IsRepHom (glVectorRep q N hq) (rep q N 1 hq) (vectorEquiv : (Fin N → k) ≃ₗ[k] _) := by
  refine isRepHom_of_generators (fun i => ?_) (fun i => ?_) fun μ => ?_
  · refine LinearMap.pi_ext fun l c => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, GlVectorRep.vector_E, vectorEquiv_single,
      rep_E, exchange_var, Pi.single_apply, eq_comm (a := l)]
    split_ifs <;> simp
  · refine LinearMap.pi_ext fun l c => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, GlVectorRep.vector_F, vectorEquiv_single,
      rep_F, exchange_var, Pi.single_apply, eq_comm (a := l)]
    split_ifs <;> simp
  · refine LinearMap.pi_ext fun l c => ?_
    have h : glVectorRep q N hq (Uq.K k q (glLattice N) μ) (Pi.single l c) =
        Pi.single l (((q ^ μ l : kˣ) : k) * c) := by
      ext b
      rcases eq_or_ne b l with rfl | hb
      · simp [glVectorRep, Matrix.mulVec_diagonal]
      · simp [glVectorRep, Matrix.mulVec_diagonal, hb]
    rw [LinearMap.comp_apply, h]
    simp [vectorEquiv_single, rep_K, torus_single, var, Pi.single_apply, mul_comm]

/-- The monomial of two variables. -/
def pair (i j : Fin N) : Finset.finAntidiagonal N (1 + 1) :=
  ⟨(var i).1 + (var j).1, by simp [var, Finset.sum_add_distrib]⟩

/-- The product of two variables: in the order of the indices the monomial, otherwise `q` times
it. -/
theorem product_var (i j : Fin N) (c d : k) :
    product q (Finsupp.single (var i) c) (Finsupp.single (var j) d) =
      Finsupp.single (pair i j) (c * d * if j < i then (q : k) else 1) := by
  have h : order (fun l => ((var i).1 l : ℤ)) (fun l => ((var j).1 l : ℤ)) =
      if j < i then 1 else 0 := by
    simp [order, var, Pi.single_apply, Finset.sum_ite]
  rw [product, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, h]
  split_ifs <;> simp [pair, mul_assoc]

/-- On the product of two basis vectors, as variables, Jimbo's R-matrix is the scalar `q`. -/
theorem product_comp_jimboRMatrix :
    TensorProduct.lift (product (N := N) (m := 1) (n := 1) q) ∘ₗ
        TensorProduct.map vectorEquiv.toLinearMap vectorEquiv.toLinearMap ∘ₗ jimboRMatrix q N =
      (q : k) • TensorProduct.lift (product (N := N) (m := 1) (n := 1) q) ∘ₗ
        TensorProduct.map vectorEquiv.toLinearMap vectorEquiv.toLinearMap := by
  refine ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  have hab : pair a b = pair b a := Subtype.ext (add_comm _ _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, jimboRMatrix, Module.Basis.constr_basis]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.ne, h.not_gt, Module.Basis.tensorProduct_apply, vectorEquiv_single, product_var, h, hab]
  · simp [Module.Basis.tensorProduct_apply, vectorEquiv_single, product_var]
  · simp only [h.ne', if_false, h, if_true, Module.Basis.tensorProduct_apply, map_add, map_smul,
      TensorProduct.map_tmul, Pi.basisFun_apply, LinearEquiv.coe_coe, vectorEquiv_single,
      TensorProduct.lift.tmul, product_var, h.not_gt, LinearMap.smul_apply, LinearMap.comp_apply,
      ← hab, one_mul, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
    congr 1
    have e : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := by simp
    linear_combination -e

end Published2.QuantumSymmetricPower
