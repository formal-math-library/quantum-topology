import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The matrix of a braid word: two versions that agree

A proof in the library attaches to a family of weights of the two kinds of crossings a matrix for
each letter of a braid word on `n` strands, indexed by the labellings of the strands, and to a word
the product of the matrices of its letters. When the weights are the coefficients of an R-matrix
`c` and of its inverse in a basis, these are the matrices of the letter and of the word in the braid
group representation of `c` on the `n`-th tensor power.

## Main results

In the namespace `Published3.Links.WordMatrix`:

* `toMatrix_braidGroupRepresentation_letter`: the matrix of a letter.
* `toMatrix_braidGroupRepresentation_word`: the matrix of a word.
* `exists_isCoefficients_iff`: the weights that come from a linear automorphism `c`.
-/

noncomputable section

open TensorProduct TuraevBraid

namespace Published3.Links.WordMatrix

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] (b : Module.Basis ι F V)
  (c : V ⊗[F] V ≃ₗ[F] V ⊗[F] V) {n : ℕ}

/-- The weights of the crossings are the coefficients of the operator `c`, at a positive crossing,
and of its inverse, at a negative one, in the basis of the pure tensors `b i ⊗ b j`. A weight lists
the labels above the crossing and then those below it, that of the upper strand first. -/
structure IsCoefficients (W : Bool → ι → ι → ι → ι → F) : Prop where
  /-- A positive crossing carries the coefficients of `c`. -/
  pos (i j k l : ι) : W true j i k l = (b.tensorProduct b).repr (c (b k ⊗ₜ b l)) (i, j)
  /-- A negative crossing carries the coefficients of the inverse of `c`. -/
  neg (i j k l : ι) : W false i j l k = (b.tensorProduct b).repr (c.symm (b k ⊗ₜ b l)) (i, j)

/-- The inverse of the operator of a generator is the operator of the generator for the inverse of
`c`. -/
theorem braidGeneratorAction_inv (i : Fin (n - 1)) :
    (QuantumGroup.braidGeneratorAction c n i)⁻¹ = QuantumGroup.braidGeneratorAction c.symm n i :=
  rfl

/-- A generator acts in the braid group representation of `c` by its operator. -/
theorem braidGroupRepresentation_sigma
    (hc : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet, QuantumGroup.braidWordHom c n r = 1)
    (i : Fin (n - 1)) :
    QuantumGroup.braidGroupRepresentation c n hc (BraidGroup.sigma i) =
      QuantumGroup.braidGeneratorAction c n i :=
  (PresentedGroup.toGroup.of hc).trans rfl

variable [DecidableEq ι]

/-- The coefficients of a tensor of which the factors `i` and `i + 1` come from an element `u` of
the tensor square and the others from a labelling. -/
theorem repr_insertPair (i : Fin (n - 1)) (s t : Fin n → ι) (u : V ⊗[F] V) :
    (Basis.piTensorProduct fun _ : Fin n => b).repr (insertPair n i (fun p => b (t p)) u) s =
      if ∀ p, p ≠ lo i → p ≠ hi i → t p = s p then
        (b.tensorProduct b).repr u (s (lo i), s (hi i)) else 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply]
    split_ifs <;> simp
  | tmul x y =>
    rw [insertPair_tmul, Basis.piTensorProduct_repr_tprod_apply,
      Module.Basis.tensorProduct_repr_tmul_apply]
    have hne := lo_ne_hi i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (hi i)), ← Finset.mul_prod_erase _ _
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ (lo i)⟩), Function.update_self,
      Function.update_of_ne hne, Function.update_self]
    have h : ∀ p ∈ ((Finset.univ : Finset (Fin n)).erase (hi i)).erase (lo i),
        b.repr (Function.update (Function.update (fun p => b (t p)) (lo i) x) (hi i) y p) (s p) =
          if t p = s p then 1 else 0 := fun p hp => by
      rw [Finset.mem_erase, Finset.mem_erase] at hp
      rw [Function.update_of_ne hp.2.1, Function.update_of_ne hp.1, b.repr_self,
        Finsupp.single_apply]
    rw [Finset.prod_congr rfl h, Finset.prod_ite_zero, Finset.prod_const_one]
    have hiff : (∀ p ∈ ((Finset.univ : Finset (Fin n)).erase (hi i)).erase (lo i), t p = s p) ↔
        ∀ p, p ≠ lo i → p ≠ hi i → t p = s p :=
      ⟨fun h p h₁ h₂ => h p (by simp [h₁, h₂]), fun h p hp => h p (by simp_all) (by simp_all)⟩
    simp only [hiff]
    split_ifs
    · simp [mul_comm]
    · simp

variable [Fintype ι]

/-- **Matrix of a letter.** The matrix of a letter of a braid word, for the weights of an R-matrix
`c`, is the matrix of the operator of the corresponding generator or inverse of a generator in the
braid group representation of `c`. -/
theorem toMatrix_braidGroupRepresentation_letter {W : Bool → ι → ι → ι → ι → F}
    (hW : IsCoefficients b c W)
    (hc : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet, QuantumGroup.braidWordHom c n r = 1)
    (a : Fin (n - 1) × Bool) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => b)
        (Basis.piTensorProduct fun _ : Fin n => b)
        (QuantumGroup.braidGroupRepresentation c n hc
          (if a.2 then BraidGroup.sigma a.1 else (BraidGroup.sigma a.1)⁻¹)).toLinearMap =
      Canon.MelvinMorton.letterMatrix W a := by
  obtain ⟨i, e⟩ := a
  ext s t
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, LinearEquiv.coe_toLinearMap]
  cases e
  · rw [if_neg Bool.false_ne_true, map_inv, braidGroupRepresentation_sigma,
      braidGeneratorAction_inv, braidGeneratorAction_tprod, repr_insertPair, ← hW.neg]
    rfl
  · rw [if_pos rfl, braidGroupRepresentation_sigma, braidGeneratorAction_tprod, repr_insertPair,
      ← hW.pos]
    rfl

/-- **Matrix of a word.** The matrix of a braid word, for the weights of an R-matrix `c`, is the
matrix of the braid of the word in the braid group representation of `c`. -/
theorem toMatrix_braidGroupRepresentation_word {W : Bool → ι → ι → ι → ι → F}
    (hW : IsCoefficients b c W)
    (hc : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet, QuantumGroup.braidWordHom c n r = 1)
    (w : List (Fin (n - 1) × Bool)) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => b)
        (Basis.piTensorProduct fun _ : Fin n => b)
        (QuantumGroup.braidGroupRepresentation c n hc (w.map fun a =>
          if a.2 then BraidGroup.sigma a.1 else (BraidGroup.sigma a.1)⁻¹).prod).toLinearMap =
      Canon.MelvinMorton.wordMatrix w W := by
  induction w with
  | nil => exact LinearMap.toMatrix_one _
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Canon.MelvinMorton.wordMatrix, List.map_cons,
      List.prod_cons, ← toMatrix_braidGroupRepresentation_letter b c hW hc a]
    exact (LinearMap.toMatrix_mul _ _ _).trans (congrArg _ ih)

/-- The weights come from a linear automorphism `c` of the tensor square exactly when the matrices
of the weights of the positive and of the negative crossing are inverse to each other. -/
theorem exists_isCoefficients_iff (W : Bool → ι → ι → ι → ι → F) :
    (∃ c : V ⊗[F] V ≃ₗ[F] V ⊗[F] V, IsCoefficients b c W) ↔
      (Matrix.of fun s t : ι × ι => W true s.2 s.1 t.1 t.2) *
        (Matrix.of fun s t : ι × ι => W false s.1 s.2 t.2 t.1) = 1 := by
  set P : Matrix (ι × ι) (ι × ι) F := Matrix.of fun s t => W true s.2 s.1 t.1 t.2
  set N : Matrix (ι × ι) (ι × ι) F := Matrix.of fun s t => W false s.1 s.2 t.2 t.1
  set B := b.tensorProduct b
  constructor
  · rintro ⟨c, hc⟩
    have hP : LinearMap.toMatrix B B c.toLinearMap = P := by
      ext s t
      rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply']
      exact (hc.pos _ _ _ _).symm
    have hN : LinearMap.toMatrix B B c.symm.toLinearMap = N := by
      ext s t
      rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply']
      exact (hc.neg _ _ _ _).symm
    rw [← hP, ← hN, ← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id]
  · intro h
    have h' : N * P = 1 := mul_eq_one_comm.1 h
    refine ⟨LinearEquiv.ofLinearMap (Matrix.toLin B B P) (Matrix.toLin B B N)
      (by rw [← Matrix.toLin_mul, h, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, h', Matrix.toLin_one]), fun i j k l => ?_, fun i j k l => ?_⟩
    · have := congrFun (congrFun (LinearMap.toMatrix_toLin B B P) (i, j)) (k, l)
      rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply] at this
      exact this.symm
    · have := congrFun (congrFun (LinearMap.toMatrix_toLin B B N) (i, j)) (k, l)
      rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply] at this
      exact this.symm

end Published3.Links.WordMatrix
