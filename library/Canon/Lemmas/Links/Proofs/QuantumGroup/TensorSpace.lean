import Canon.Lemmas.QuantumSchurWeyl.Transport

/-!
# The two actions on the quantum tensor space

In quantum Schur–Weyl duality the tensor power `V^{⊗n}` of the vector representation of `U_q(gl_N)`
carries the action `Hopf.tensorPowerRep` of the quantum group, made of `QuantumGroup.glVectorRep`,
and the operators `QuantumGroup.jimboRMatrix` on pairs of factors. The operators
`QuantumSchurWeyl.exchange`, `QuantumSchurWeyl.cartan`, `QuantumSchurWeyl.raise` and
`QuantumSchurWeyl.lower` are given by formulas on the words of length `n` in `N` letters, which form
a basis of the tensor power. They are the same operators, in the coordinates
`QuantumSchurWeyl.toWords`.

## Main results

* `Published.Links.TensorSpace.exchange_eq`: Jimbo's R-matrix, on any two factors.
* `Published.Links.TensorSpace.cartan_eq`: the generators `K_a`.
* `Published.Links.TensorSpace.raise_eq`, `Published.Links.TensorSpace.lower_eq`: the generators
  `E_i` and `F_i`, which move between the neighbouring letters `i` and `i + 1`.
* `Published.Links.TensorSpace.raise_relabel`, `Published.Links.TensorSpace.lower_relabel`: for any
  other two letters the operators are those of `E_i` and `F_i` after a permutation of the basis of
  `V`.
-/

open scoped TensorProduct

namespace Published.Links.TensorSpace

open HeckeAlgebraB.TensorRep QuantumGroup QuantumSchurWeyl

variable {K : Type*} [Field K] {N n : ℕ} (q : Kˣ)

/-- An operator on the factors `u` and `v` of a tensor power, on a pure tensor. -/
theorem conj_pairSplit_tprod {W : Type*} [AddCommGroup W] [Module K W] {u v : Fin n} (h : u ≠ v)
    (X : Module.End K (W ⊗[K] W)) (f : Fin n → W) :
    (PiTensorProduct.pairSplit K W u v h).symm.conj (TensorProduct.map X LinearMap.id)
      (PiTensorProduct.tprod K f) = TensorPower.insertTwo h f (X (f u ⊗ₜ[K] f v)) := by
  have hsplit (g : Fin n → W) : PiTensorProduct.pairSplit K W u v h (PiTensorProduct.tprod K g) =
      (g u ⊗ₜ[K] g v) ⊗ₜ[K] PiTensorProduct.tprod K fun j : {j // j ≠ u ∧ j ≠ v} => g j := by
    unfold PiTensorProduct.pairSplit
    simp only [LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
      PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.congr_tmul,
      PiTensorProduct.subsingletonEquiv_apply_tprod, LinearEquiv.refl_apply, Equiv.symm_symm]
    rfl
  have hins (z : W ⊗[K] W) : PiTensorProduct.pairSplit K W u v h (TensorPower.insertTwo h f z) =
      z ⊗ₜ[K] PiTensorProduct.tprod K fun j : {j // j ≠ u ∧ j ≠ v} => f j := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, TensorProduct.add_tmul]
    | tmul x y =>
      rw [TensorPower.insertTwo_tmul, hsplit]
      congr 1
      · simp [h]
      · congr 1
        funext j
        simp [Function.update_of_ne j.2.1, Function.update_of_ne j.2.2]
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_eq, LinearEquiv.symm_symm, hsplit,
    TensorProduct.map_tmul, LinearMap.id_apply, hins]

/-- **Jimbo's R-matrix.** In the basis of words, `QuantumSchurWeyl.exchange q u v` is the operator
`QuantumGroup.jimboRMatrix q N` on the factors `u` and `v` of the tensor power, for any two
different positions `u` and `v`. -/
theorem exchange_eq {u v : Fin n} (h : u ≠ v) :
    exchange (q : K) u v = toWords K N n ((PiTensorProduct.pairSplit K (Fin N → K) u v h).symm.conj
      (TensorProduct.map (jimboRMatrix q N) LinearMap.id)) := by
  refine hom_ext_bas fun f => ?_
  have hput (x y : Fin N) : wordEquiv K N n (TensorPower.insertTwo h
      (fun j => Pi.basisFun K (Fin N) (f j))
      (Pi.basisFun K (Fin N) x ⊗ₜ[K] Pi.basisFun K (Fin N) y)) = bas (put₂ f u v x y) := by
    rw [TensorPower.insertTwo_tmul, ← wordEquiv_tprod]
    congr 2
    funext j
    rw [put₂, ← Function.comp_def (Pi.basisFun K (Fin N)) f, ← Function.comp_update,
      ← Function.comp_update, Function.comp_apply]
  have hs := put₂_swap f h (f u) (f v)
  rw [put₂_self] at hs
  rw [toWords_bas, conj_pairSplit_tprod, jimboRMatrix_basis]
  rcases lt_trichotomy (f u) (f v) with hf | hf | hf
  · rw [exchange_bas_of_lt q.ne_zero hf, if_neg hf.ne, if_neg hf.not_gt, add_zero, hput, hs]
  · rw [exchange_bas_of_eq q.ne_zero hf, if_pos hf, map_smul, map_smul, hput, put₂_self]
  · rw [exchange_bas_of_gt q.ne_zero hf, if_neg hf.ne', if_pos hf, map_add, map_smul, map_add,
      map_smul, hput, hput, put₂_self, hs, Units.val_inv_eq_inv_val, add_comm]

section Generators

variable (hq : q ^ 2 ≠ 1)

/-- **The Cartan generators.** In the basis of words, `QuantumSchurWeyl.cartan q a` is the action of
the generator `K_a` of `U_q(gl_N)` on the tensor power of the vector representation
`QuantumGroup.glVectorRep`, for every letter `a`. -/
theorem cartan_eq (a : Fin N) :
    cartan (q : K) a = toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n
      (Uq.K K q (glLattice N) (Pi.single a 1))) :=
  (conj_tensorPowerRep_K q hq a).symm

/-- **The raising generators.** In the basis of words, `QuantumSchurWeyl.raise q a b` for the
letters `a = i` and `b = i + 1` is the action of the generator `E_i` of `U_q(gl_N)` on the tensor
power of the vector representation `QuantumGroup.glVectorRep`. -/
theorem raise_eq (i : Fin (N - 1)) :
    raise (q : K) (rootLeft i) (rootRight i) =
      toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n (Uq.E K q (glLattice N) i)) :=
  (conj_tensorPowerRep_E q hq i).symm

/-- **The lowering generators.** In the basis of words, `QuantumSchurWeyl.lower q a b` for the
letters `a = i` and `b = i + 1` is the action of the generator `F_i` of `U_q(gl_N)` on the tensor
power of the vector representation `QuantumGroup.glVectorRep`. -/
theorem lower_eq (i : Fin (N - 1)) :
    lower (q : K) (rootLeft i) (rootRight i) =
      toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n (Uq.F K q (glLattice N) i)) :=
  (conj_tensorPowerRep_F q hq i).symm

/-! ### Other pairs of letters -/

variable (K n) in
/-- A permutation of the letters, applied to the words. -/
noncomputable def relabel (σ : Equiv.Perm (Fin N)) :
    ((Fin n → Fin N) →₀ K) ≃ₗ[K] ((Fin n → Fin N) →₀ K) :=
  Finsupp.domLCongr ((Equiv.refl (Fin n)).arrowCongr σ)

/-- A permutation of the letters, applied to a word. -/
theorem relabel_bas (σ : Equiv.Perm (Fin N)) (f : Fin n → Fin N) :
    relabel K n σ (bas f) = bas (σ ∘ f) := by
  simp [relabel, bas, Equiv.arrowCongr]

/-- A permutation of the letters keeps the excess of one letter over another. -/
theorem excess_relabel (σ : Equiv.Perm (Fin N)) (a b : Fin N) (s : Finset (Fin n))
    (f : Fin n → Fin N) : excess (σ a) (σ b) s (σ ∘ f) = excess a b s f :=
  Finset.sum_congr rfl fun p _ => by simp

/-- Two different letters are the images of two neighbouring ones under a permutation. -/
theorem exists_perm {a b : Fin N} (h : a ≠ b) (i : Fin (N - 1)) :
    ∃ σ : Equiv.Perm (Fin N), σ (rootLeft i) = a ∧ σ (rootRight i) = b := by
  have hi : rootLeft i ≠ rootRight i := Fin.ne_of_val_ne (by simp [rootLeft, rootRight])
  refine ⟨Equiv.swap (Equiv.swap (rootLeft i) a (rootRight i)) b * Equiv.swap (rootLeft i) a,
    ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ h]
    exact fun ha => hi
      ((Equiv.swap (rootLeft i) a).injective ((Equiv.swap_apply_left _ _).trans ha))
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- For the images of two neighbouring letters under a permutation `σ`, and so for any two different
letters, `QuantumSchurWeyl.raise` is the action of the generator `E_i` on the tensor power of the
vector representation after the permutation `σ` of its basis. -/
theorem raise_relabel (i : Fin (N - 1)) (σ : Equiv.Perm (Fin N)) :
    raise (q : K) (σ (rootLeft i)) (σ (rootRight i)) = (relabel K n σ).conj
      (toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n (Uq.E K q (glLattice N) i))) := by
  rw [← raise_eq]
  refine hom_ext_bas fun f => ?_
  obtain ⟨f, rfl⟩ : ∃ g, σ ∘ g = f := ⟨σ.symm ∘ f, by ext; simp⟩
  rw [LinearEquiv.conj_apply_apply, ← relabel_bas, LinearEquiv.symm_apply_apply, relabel_bas,
    raise_bas, raise_bas, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [excess_relabel, Function.comp_apply, σ.injective.eq_iff, ← Function.comp_update]
  split_ifs <;> simp [relabel_bas]

/-- For the images of two neighbouring letters under a permutation `σ`, and so for any two different
letters, `QuantumSchurWeyl.lower` is the action of the generator `F_i` on the tensor power of the
vector representation after the permutation `σ` of its basis. -/
theorem lower_relabel (i : Fin (N - 1)) (σ : Equiv.Perm (Fin N)) :
    lower (q : K) (σ (rootLeft i)) (σ (rootRight i)) = (relabel K n σ).conj
      (toWords K N n (Hopf.tensorPowerRep (glVectorRep q N hq) n (Uq.F K q (glLattice N) i))) := by
  rw [← lower_eq]
  refine hom_ext_bas fun f => ?_
  obtain ⟨f, rfl⟩ : ∃ g, σ ∘ g = f := ⟨σ.symm ∘ f, by ext; simp⟩
  rw [LinearEquiv.conj_apply_apply, ← relabel_bas, LinearEquiv.symm_apply_apply, relabel_bas,
    lower_bas, lower_bas, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [excess_relabel, Function.comp_apply, σ.injective.eq_iff, ← Function.comp_update]
  split_ifs <;> simp [relabel_bas]

end Generators

end Published.Links.TensorSpace
