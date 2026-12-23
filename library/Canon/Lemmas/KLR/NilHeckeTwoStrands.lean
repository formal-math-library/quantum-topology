import Canon.Lemmas.KLR.RestrictionTwoStrands
import Canon.Lemmas.KLR.NilIdempotent
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The algebra `R(2i)` is free of rank two over the polynomials in the dots

For a vertex `i`, the algebra `R(i)` is the polynomial ring in the dot
(`KLRAlgebra.dotHom_bijective`), and placing diagrams side by side is a homomorphism of algebras
with unit `R(i) ⊗ R(i) → R(2i)` (`KLRAlgebra.juxtAlg`), because `1_{i,i} = 1`. The resulting
homomorphism `k[x₁, x₂] → R(2i)` sends the variables to the dots on the two strands
(`KLRAlgebra.dotPairHom`), and `R(2i)`, the nilHecke ring of two strands, is a free module over
`k[x₁, x₂]` with the basis `1`, `τ`, where `τ` is the crossing
(`KLRAlgebra.dotPairHom_basis_bijective`): the elements `f + g τ` are closed under
multiplication by the generators, and the representation on `k[x₁, x₂]` as a free module of
rank two over the symmetric polynomials (`KLRAlgebra.symRep`) shows that `f` and `g` are
determined.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

section SameColour

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- The two strands of `i + i` have the same colour. -/
theorem forall_eq_pairSum :
    ∀ x ∈ ({i} : Multiset I) + {i}, ∀ y ∈ ({i} : Multiset I) + {i}, x = y := by
  intro x hx y hy
  simp only [Multiset.mem_add, Multiset.mem_singleton, or_self] at hx hy
  rw [hx, hy]

/-- The idempotent `1_{i,i}` is the unit of `R(2i)`. -/
theorem splitIdem_single_single : splitIdem Q {i} {i} = 1 := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  rw [splitIdem_pair Q s s, idem_eq_one_of_forall_eq Q (forall_eq_pairSum i)]

/-- The only strand of `i`. -/
def singlePos : Fin (Multiset.card ({i} : Multiset I)) := ⟨0, by simp⟩

/-- The only pair of neighbouring strands of `i + i`. -/
def pairCross : Fin (Multiset.card (({i} : Multiset I) + {i}) - 1) :=
  ⟨0, by rw [card_pairSum]; omega⟩

variable {i}

/-- In `R(i)` a dot is the sum of the dots over all sequences. -/
theorem dot_single_eq_dotSum (a : Fin (Multiset.card ({i} : Multiset I)))
    (s : Seq ({i} : Multiset I)) : dot Q a s = dotSum Q a := by
  rw [← dotSum_mul_idem Q a s, idem_eq_one_of_forall_eq Q (forall_eq_singleton i), mul_one]

/-- In `R(2i)` a dot is the sum of the dots over all sequences. -/
theorem dot_pair_eq_dotSum (b : Fin (Multiset.card (({i} : Multiset I) + {i})))
    (s : Seq (({i} : Multiset I) + {i})) : dot Q b s = dotSum Q b := by
  rw [← dotSum_mul_idem Q b s, idem_eq_one_of_forall_eq Q (forall_eq_pairSum i), mul_one]

/-- In `R(2i)` a crossing is the sum of the crossings over all sequences. -/
theorem cross_pair_eq_crossSum (a : Fin (Multiset.card (({i} : Multiset I) + {i}) - 1))
    (s : Seq (({i} : Multiset I) + {i})) : cross Q a s = crossSum Q (pairCross i) := by
  have ha : a = pairCross i := Fin.ext (by
    have h := a.2
    have hc := card_pairSum i i
    simp only [pairCross]
    omega)
  rw [ha, ← crossSum_mul_idem Q (pairCross i) s,
    idem_eq_one_of_forall_eq Q (forall_eq_pairSum i), mul_one]

variable (i)

/-- `τ² = 0` in `R(2i)`. -/
theorem crossSum_pair_sq : crossSum Q (pairCross i) * crossSum Q (pairCross i) = 0 :=
  crossSum_sq_of_forall_eq Q (forall_eq_pairSum i) _

/-- `τ x₁ = x₂ τ + 1` in `R(2i)`. -/
theorem crossSum_mul_dotSum_pairFst :
    crossSum Q (pairCross i) * dotSum Q (pairFst i i) =
      dotSum Q (pairSnd i i) * crossSum Q (pairCross i) + 1 := by
  have h := crossSum_mul_dotSum_lo_of_forall_eq Q (forall_eq_pairSum i) (pairCross i)
  rwa [lo_pair, hi_pair] at h

/-- `τ x₂ = x₁ τ - 1` in `R(2i)`. -/
theorem crossSum_mul_dotSum_pairSnd :
    crossSum Q (pairCross i) * dotSum Q (pairSnd i i) =
      dotSum Q (pairFst i i) * crossSum Q (pairCross i) - 1 := by
  have h := dotSum_mul_crossSum_lo_of_forall_eq Q (forall_eq_pairSum i) (pairCross i)
  rw [lo_pair, hi_pair] at h
  rw [h, add_sub_cancel_right]

/-- Placing two diagrams of `R(i)` side by side, as a homomorphism of algebras with unit
`R(i) ⊗ R(i) → R(2i)`. -/
noncomputable def juxtAlg : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({i} : Multiset I)
    →ₐ[k] KLRAlgebra Q (({i} : Multiset I) + {i}) where
  toFun := juxt Q {i} {i}
  map_one' := (juxt_one Q {i} {i}).trans (splitIdem_single_single Q i)
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, juxt_one, splitIdem_single_single,
      Algebra.algebraMap_eq_smul_one]

theorem juxtAlg_apply (z : KLRAlgebra Q ({i} : Multiset I) ⊗[k] KLRAlgebra Q ({i} : Multiset I)) :
    juxtAlg Q i z = juxt Q {i} {i} z := rfl

/-- The homomorphism `k[x] → R(i)` that sends the variable to the dot. -/
noncomputable def dotHom : MvPolynomial Unit k →ₐ[k] KLRAlgebra Q ({i} : Multiset I) :=
  (Polynomial.aeval (dotSum Q (singlePos i))).comp (MvPolynomial.uniqueAlgEquiv k Unit).toAlgHom

theorem dotHom_X (s : Unit) : dotHom Q i (MvPolynomial.X s) = dotSum Q (singlePos i) := by
  simp [dotHom]

/-- `R(i) = k[x]`: the homomorphism that sends the variable to the dot is bijective. -/
theorem dotHom_bijective : Function.Bijective (dotHom Q i) := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  have h := aeval_dot_bijective Q i (singlePos i) s
  rw [dot_single_eq_dotSum] at h
  exact h.comp (MvPolynomial.uniqueAlgEquiv k Unit).bijective

/-- The homomorphism `k[x₁, x₂] → R(2i)` that sends the variables to the dots on the two
strands. -/
noncomputable def dotPairHom :
    MvPolynomial (Unit ⊕ Unit) k →ₐ[k] KLRAlgebra Q (({i} : Multiset I) + {i}) :=
  ((juxtAlg Q i).comp (Algebra.TensorProduct.map (dotHom Q i) (dotHom Q i))).comp
    (MvPolynomial.tensorEquivSum k Unit Unit k).symm.toAlgHom

/-- The homomorphism `k[x₁, x₂] → R(2i)` on a product of polynomials in one variable. -/
theorem dotPairHom_tensorEquivSum (p q : MvPolynomial Unit k) :
    dotPairHom Q i (MvPolynomial.tensorEquivSum k Unit Unit k (p ⊗ₜ[k] q)) =
      juxt Q {i} {i} (dotHom Q i p ⊗ₜ[k] dotHom Q i q) := by
  change juxtAlg Q i (Algebra.TensorProduct.map (dotHom Q i) (dotHom Q i)
    ((MvPolynomial.tensorEquivSum k Unit Unit k).symm
      (MvPolynomial.tensorEquivSum k Unit Unit k (p ⊗ₜ[k] q)))) = _
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
  rfl

theorem dotPairHom_X_inl (s : Unit) :
    dotPairHom Q i (MvPolynomial.X (Sum.inl s)) = dotSum Q (pairFst i i) := by
  obtain ⟨t⟩ := Seq.nonempty ({i} : Multiset I)
  rw [← MvPolynomial.tensorEquivSum_X_tmul_one (R := k) (ι := Unit) (S := k),
    dotPairHom_tensorEquivSum, dotHom_X, map_one,
    ← dot_single_eq_dotSum Q (singlePos i) t,
    ← idem_eq_one_of_forall_eq Q (forall_eq_singleton i) t, juxt_dot_tmul_idem,
    dot_pair_eq_dotSum]
  rfl

theorem dotPairHom_X_inr (s : Unit) :
    dotPairHom Q i (MvPolynomial.X (Sum.inr s)) = dotSum Q (pairSnd i i) := by
  obtain ⟨t⟩ := Seq.nonempty ({i} : Multiset I)
  rw [← MvPolynomial.tensorEquivSum_one_tmul_X (R := k) (σ := Unit) (S := k),
    dotPairHom_tensorEquivSum, dotHom_X, map_one,
    ← dot_single_eq_dotSum Q (singlePos i) t,
    ← idem_eq_one_of_forall_eq Q (forall_eq_singleton i) t, juxt_idem_tmul_dot,
    dot_pair_eq_dotSum]
  exact congrArg (dotSum Q) (Fin.ext (by simp [posRight, pairSnd, singlePos]))

/-- The elements `y` of `R(2i)` for which `(f + g τ) y` is again of the form `f' + g' τ` with
polynomials `f'`, `g'` in the dots, for all polynomials `f`, `g`. -/
noncomputable def pairSpanAlg : Subalgebra k (KLRAlgebra Q (({i} : Multiset I) + {i})) where
  carrier := {y | ∀ f g : MvPolynomial (Unit ⊕ Unit) k, ∃ f' g' : MvPolynomial (Unit ⊕ Unit) k,
    (dotPairHom Q i f + dotPairHom Q i g * crossSum Q (pairCross i)) * y =
      dotPairHom Q i f' + dotPairHom Q i g' * crossSum Q (pairCross i)}
  mul_mem' {y y'} hy hy' f g := by
    obtain ⟨f₁, g₁, h₁⟩ := hy f g
    obtain ⟨f₂, g₂, h₂⟩ := hy' f₁ g₁
    exact ⟨f₂, g₂, by rw [← mul_assoc, h₁, h₂]⟩
  add_mem' {y y'} hy hy' f g := by
    obtain ⟨f₁, g₁, h₁⟩ := hy f g
    obtain ⟨f₂, g₂, h₂⟩ := hy' f g
    exact ⟨f₁ + f₂, g₁ + g₂, by rw [mul_add, h₁, h₂, map_add, map_add, add_mul]; abel⟩
  algebraMap_mem' r f g :=
    ⟨r • f, r • g, by
      rw [← Algebra.commutes, ← Algebra.smul_def, smul_add, map_smul, map_smul, smul_mul_assoc]⟩

/-- Every element of `R(2i)` is `f + g τ` for polynomials `f`, `g` in the dots. -/
theorem exists_dotPairHom_add_mul_crossSum (y : KLRAlgebra Q (({i} : Multiset I) + {i})) :
    ∃ f g : MvPolynomial (Unit ⊕ Unit) k,
      y = dotPairHom Q i f + dotPairHom Q i g * crossSum Q (pairCross i) := by
  have hy : y ∈ pairSpanAlg Q i := by
    refine mem_of_generators Q _ (fun s => ?_) (fun b s => ?_) (fun a s => ?_) y
    · rw [idem_eq_one_of_forall_eq Q (forall_eq_pairSum i)]
      exact Subalgebra.one_mem _
    · rw [dot_pair_eq_dotSum]
      intro f g
      rcases pair_pos_cases b with rfl | rfl
      · refine ⟨f * MvPolynomial.X (Sum.inl ()) + g, g * MvPolynomial.X (Sum.inr ()), ?_⟩
        rw [add_mul, mul_assoc, crossSum_mul_dotSum_pairFst, map_add, map_mul, map_mul,
          dotPairHom_X_inl, dotPairHom_X_inr]
        noncomm_ring
      · refine ⟨f * MvPolynomial.X (Sum.inr ()) - g, g * MvPolynomial.X (Sum.inl ()), ?_⟩
        rw [add_mul, mul_assoc, crossSum_mul_dotSum_pairSnd, map_sub, map_mul, map_mul,
          dotPairHom_X_inl, dotPairHom_X_inr]
        noncomm_ring
    · rw [cross_pair_eq_crossSum]
      intro f g
      refine ⟨0, f, ?_⟩
      rw [add_mul, mul_assoc, crossSum_pair_sq, mul_zero, add_zero, map_zero, zero_add]
  obtain ⟨f, g, h⟩ := hy 1 0
  exact ⟨f, g, by rw [← h, map_one, map_zero, zero_mul, add_zero, one_mul]⟩

section Rep

open scoped Matrix

variable (k)

/-- The matrix of multiplication by `x₁` on `k[x₁, x₂]` over the symmetric polynomials, in the
basis `1`, `x₁`. -/
noncomputable def symX₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Unit ⊕ Unit) k) :=
  !![0, -(MvPolynomial.X (Sum.inl ()) * MvPolynomial.X (Sum.inr ()));
    1, MvPolynomial.X (Sum.inl ()) + MvPolynomial.X (Sum.inr ())]

/-- The matrix of multiplication by `x₂` on `k[x₁, x₂]` over the symmetric polynomials, in the
basis `1`, `x₁`. -/
noncomputable def symX₂ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Unit ⊕ Unit) k) :=
  !![MvPolynomial.X (Sum.inl ()) + MvPolynomial.X (Sum.inr ()),
    MvPolynomial.X (Sum.inl ()) * MvPolynomial.X (Sum.inr ()); -1, 0]

/-- The matrix of the divided difference operator on `k[x₁, x₂]` over the symmetric polynomials,
in the basis `1`, `x₁`. -/
noncomputable def symT : Matrix (Fin 2) (Fin 2) (MvPolynomial (Unit ⊕ Unit) k) :=
  !![0, 1; 0, 0]

theorem symX₁_mul_symX₂ : symX₁ k * symX₂ k = symX₂ k * symX₁ k := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [symX₁, symX₂, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem symT_mul_symT : symT k * symT k = 0 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [symT, Matrix.mul_apply, Fin.sum_univ_two]

theorem symT_mul_symX₁ : symT k * symX₁ k = symX₂ k * symT k + 1 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [symT, symX₁, symX₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem symT_mul_symX₂ : symT k * symX₂ k + 1 = symX₁ k * symT k := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [symT, symX₁, symX₂, Matrix.mul_apply, Fin.sum_univ_two]

/-- The common eigenvector of the two multiplications for the eigenvalues `x₁` and `x₂`. -/
noncomputable def symV : Fin 2 → MvPolynomial (Unit ⊕ Unit) k :=
  ![-MvPolynomial.X (Sum.inr ()), 1]

/-- The common eigenvector of the two multiplications for the eigenvalues `x₂` and `x₁`. -/
noncomputable def symV' : Fin 2 → MvPolynomial (Unit ⊕ Unit) k :=
  ![-MvPolynomial.X (Sum.inl ()), 1]

theorem symX₁_mulVec_symV : symX₁ k *ᵥ symV k =
    (MvPolynomial.X (Sum.inl ()) : MvPolynomial (Unit ⊕ Unit) k) • symV k := by
  funext a
  fin_cases a <;> simp [symX₁, symV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem symX₂_mulVec_symV : symX₂ k *ᵥ symV k =
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (Unit ⊕ Unit) k) • symV k := by
  funext a
  fin_cases a <;> simp [symX₂, symV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem symX₁_mulVec_symV' : symX₁ k *ᵥ symV' k =
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (Unit ⊕ Unit) k) • symV' k := by
  funext a
  fin_cases a <;> simp [symX₁, symV', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem symX₂_mulVec_symV' : symX₂ k *ᵥ symV' k =
    (MvPolynomial.X (Sum.inl ()) : MvPolynomial (Unit ⊕ Unit) k) • symV' k := by
  funext a
  fin_cases a <;> simp [symX₂, symV', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

variable {k}

/-- The representation of `R(2i)` on `k[x₁, x₂]` as a free module of rank two over the
symmetric polynomials, with the basis `1`, `x₁`. -/
noncomputable def symRep : KLRAlgebra Q (({i} : Multiset I) + {i}) →ₐ[k]
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Unit ⊕ Unit) k) :=
  liftNil Q (forall_eq_pairSum i) (fun b => if b.1 = 0 then symX₁ k else symX₂ k)
    (fun _ => symT k)
    (fun a b => by split_ifs <;> simp [symX₁_mul_symX₂])
    (fun _ => symT_mul_symT k)
    (fun a b h => by
      exfalso; have ha := a.2; have hb := b.2; have hc := card_pairSum i i; omega)
    (fun a b h1 h2 => by
      exfalso
      rcases pair_pos_cases b with rfl | rfl
      · exact h1 (lo_pair a).symm
      · exact h2 (hi_pair a).symm)
    (fun a => by
      rw [lo_pair, hi_pair, if_pos (show (pairFst i i).1 = 0 from rfl),
        if_neg (show ¬(pairSnd i i).1 = 0 by simp [pairSnd])]
      exact symT_mul_symX₁ k)
    (fun a => by
      rw [lo_pair, hi_pair, if_pos (show (pairFst i i).1 = 0 from rfl),
        if_neg (show ¬(pairSnd i i).1 = 0 by simp [pairSnd])]
      exact symT_mul_symX₂ k)
    (fun a b h => by
      exfalso; have ha := a.2; have hb := b.2; have hc := card_pairSum i i; omega)

theorem symRep_dotSum_pairFst : symRep Q i (dotSum Q (pairFst i i)) = symX₁ k := by
  obtain ⟨s⟩ := Seq.nonempty (({i} : Multiset I) + {i})
  rw [← dot_pair_eq_dotSum Q _ s, symRep, liftNil_dot,
    if_pos (show (pairFst i i).1 = 0 from rfl)]

theorem symRep_dotSum_pairSnd : symRep Q i (dotSum Q (pairSnd i i)) = symX₂ k := by
  obtain ⟨s⟩ := Seq.nonempty (({i} : Multiset I) + {i})
  rw [← dot_pair_eq_dotSum Q _ s, symRep, liftNil_dot,
    if_neg (show ¬(pairSnd i i).1 = 0 by simp [pairSnd])]

theorem symRep_crossSum : symRep Q i (crossSum Q (pairCross i)) = symT k := by
  obtain ⟨s⟩ := Seq.nonempty (({i} : Multiset I) + {i})
  rw [← cross_pair_eq_crossSum Q (pairCross i) s, symRep, liftNil_cross]

/-- A polynomial in the dots acts on the first eigenvector through itself. -/
theorem symRep_dotPairHom_mulVec_symV (f : MvPolynomial (Unit ⊕ Unit) k) :
    symRep Q i (dotPairHom Q i f) *ᵥ symV k = f • symV k := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, algebraMap_smul]
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
  | mul_X p s hp =>
    rcases s with s | s
    · rw [map_mul, map_mul, dotPairHom_X_inl, symRep_dotSum_pairFst, ← Matrix.mulVec_mulVec,
        symX₁_mulVec_symV, Matrix.mulVec_smul, hp, smul_smul, mul_comm]
    · rw [map_mul, map_mul, dotPairHom_X_inr, symRep_dotSum_pairSnd, ← Matrix.mulVec_mulVec,
        symX₂_mulVec_symV, Matrix.mulVec_smul, hp, smul_smul, mul_comm]

/-- A polynomial in the dots acts on the second eigenvector through the polynomial with the
variables exchanged. -/
theorem symRep_dotPairHom_mulVec_symV' (f : MvPolynomial (Unit ⊕ Unit) k) :
    symRep Q i (dotPairHom Q i f) *ᵥ symV' k = MvPolynomial.rename Sum.swap f • symV' k := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, algebraMap_smul]
  | add p q hp hq => rw [map_add, map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
  | mul_X p s hp =>
    rcases s with s | s
    · rw [map_mul, map_mul, map_mul, dotPairHom_X_inl, symRep_dotSum_pairFst,
        ← Matrix.mulVec_mulVec, symX₁_mulVec_symV', Matrix.mulVec_smul, hp, smul_smul,
        MvPolynomial.rename_X, mul_comm]
      rfl
    · rw [map_mul, map_mul, map_mul, dotPairHom_X_inr, symRep_dotSum_pairSnd,
        ← Matrix.mulVec_mulVec, symX₂_mulVec_symV', Matrix.mulVec_smul, hp, smul_smul,
        MvPolynomial.rename_X, mul_comm]
      rfl

/-- A polynomial `f` in the dots with `f τ = 0` vanishes. -/
theorem eq_zero_of_dotPairHom_mul_crossSum [IsDomain k] (f : MvPolynomial (Unit ⊕ Unit) k)
    (hf : dotPairHom Q i f * crossSum Q (pairCross i) = 0) : f = 0 := by
  have h1 : symRep Q i (dotPairHom Q i f) * symT k = 0 := by
    rw [← symRep_crossSum Q i, ← map_mul, hf, map_zero]
  have h2 : symRep Q i (dotPairHom Q i f) *ᵥ ![1, 0] = 0 := by
    have h : symT k *ᵥ ![0, 1] = ![1, 0] := by
      funext a
      fin_cases a <;> simp [symT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← h, Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
  have h3 : ((MvPolynomial.X (Sum.inl ()) - MvPolynomial.X (Sum.inr ()) :
      MvPolynomial (Unit ⊕ Unit) k)) • (![1, 0] : Fin 2 → MvPolynomial (Unit ⊕ Unit) k) =
      symV k - symV' k := by
    funext a
    fin_cases a <;> simp [symV, symV']
    ring
  have h4 : f • symV k - MvPolynomial.rename Sum.swap f • symV' k = 0 := by
    rw [← symRep_dotPairHom_mulVec_symV Q i, ← symRep_dotPairHom_mulVec_symV' Q i,
      ← Matrix.mulVec_sub, ← h3, Matrix.mulVec_smul, h2, smul_zero]
  have h5 : f - MvPolynomial.rename Sum.swap f = 0 := by
    have h := congrFun h4 1
    simpa [symV, symV'] using h
  have h6 : f * (MvPolynomial.X (Sum.inl ()) - MvPolynomial.X (Sum.inr ())) = 0 := by
    have h := congrFun h4 0
    rw [← sub_eq_zero.1 h5] at h
    simp only [symV, symV', Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      Pi.zero_apply] at h
    rw [← h]
    ring
  rcases mul_eq_zero.1 h6 with h | h
  · exact h
  · exact absurd (MvPolynomial.X_injective (sub_eq_zero.1 h)) (by simp)

/-- `R(2i)` is free of rank two over the polynomials in the dots, with the basis `1`, `τ`. -/
theorem dotPairHom_basis_bijective [IsDomain k] :
    Function.Bijective (fun z : Fin 2 → MvPolynomial (Unit ⊕ Unit) k =>
      ∑ l, dotPairHom Q i (z l) * ![1, crossSum Q (pairCross i)] l) := by
  have hval : ∀ z : Fin 2 → MvPolynomial (Unit ⊕ Unit) k,
      ∑ l, dotPairHom Q i (z l) * ![1, crossSum Q (pairCross i)] l =
        dotPairHom Q i (z 0) + dotPairHom Q i (z 1) * crossSum Q (pairCross i) := fun z => by
    rw [Fin.sum_univ_two]
    exact congrArg (· + _) (mul_one _)
  refine ⟨fun z z' h => ?_, fun y => ?_⟩
  · simp only [hval] at h
    have h1 : dotPairHom Q i (z 0 - z' 0) +
        dotPairHom Q i (z 1 - z' 1) * crossSum Q (pairCross i) = 0 := by
      rw [map_sub, map_sub, sub_mul, sub_add_sub_comm, h, sub_self]
    have h2 : z 0 - z' 0 = 0 := by
      refine eq_zero_of_dotPairHom_mul_crossSum Q i _ ?_
      have h := congrArg (· * crossSum Q (pairCross i)) h1
      simp only [add_mul, mul_assoc, crossSum_pair_sq, mul_zero, add_zero, zero_mul] at h
      exact h
    have h3 : z 1 - z' 1 = 0 := by
      refine eq_zero_of_dotPairHom_mul_crossSum Q i _ ?_
      rwa [h2, map_zero, zero_add] at h1
    funext l
    fin_cases l
    · exact sub_eq_zero.1 h2
    · exact sub_eq_zero.1 h3
  · obtain ⟨f, g, rfl⟩ := exists_dotPairHom_add_mul_crossSum Q i y
    exact ⟨![f, g], hval _⟩

end Rep

end SameColour

end KLRAlgebra
