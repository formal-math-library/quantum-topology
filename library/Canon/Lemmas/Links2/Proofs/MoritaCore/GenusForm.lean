import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TensorWedge
import Canon.Published2.TripleForm

/-!
# The invariant form on triple tensors

The invariant form `FiniteTypeFoundations.MoritaCore.genusForm` of the proofs is defined on triple
tensors, and the official form `Published2.tripleForm` on the third exterior power.  A triple tensor
has a class there, and the two forms agree, up to the factor `4 / 3`, when one of the tensors is
antisymmetric in the last two indices.  This holds for the tensors of the automorphisms
(`FiniteTypeFoundations.MoritaCore.tensor_swap`); in general it is false.

## Main results

* `Published2.Links.MoritaCore.three_mul_tripleForm`: the comparison.
* `Published2.Links.MoritaCore.exists_genusForm_ne_zero`: the condition is needed.
-/

open Matrix FiniteTypeFoundations.MoritaCore

namespace Published2.Links.MoritaCore

/-- A tensor that changes sign when the last two indices are exchanged, summed against the
alternated tensor of another one. -/
private theorem sum_alternate {I : Type*} [Fintype I] (T W : I → I → I → ℤ)
    (hT : ∀ r p q, T r q p = -T r p q) :
    ∑ c, ∑ a, ∑ b, T c a b *
        (W c a b - W c b a - W a c b + W a b c + W b c a - W b a c) =
      2 * ∑ c, ∑ a, ∑ b, (T c a b + T a b c + T b c a) * W c a b := by
  have sw (f : I → I → I → ℤ) : ∑ c, ∑ a, ∑ b, T c a b * f c b a =
      -∑ c, ∑ a, ∑ b, T c a b * f c a b := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT]; ring
  have cy (f : I → I → I → ℤ) : ∑ c, ∑ a, ∑ b, f a b c = ∑ c, ∑ a, ∑ b, f c a b :=
    Finset.sum_comm_cycle.symm
  have h₁ := sw W
  have h₂ := sw fun c a b => W b c a
  have h₃ := sw fun c a b => W a b c
  have h₄ := cy fun c a b => T c a b * W b c a
  have h₅ := cy fun c a b => T b c a * W c a b
  simp only [mul_add, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h₁, h₂, h₃,
    h₄, ← h₅]
  ring

variable {g : ℕ}

/-- The pairing of two triple products is a determinant. -/
private theorem pairing_ιMulti {M : Type*} [AddCommGroup M] (Q : LinearMap.BilinForm ℤ M)
    (u v : Fin 3 → M) :
    exteriorPower.pairingDual ℤ M 3 (exteriorPower.map 3 Q (exteriorPower.ιMulti ℤ 3 u))
      (exteriorPower.ιMulti ℤ 3 v) = Matrix.det (.of fun i j => Q (u i) (v j)) := by
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    ← Matrix.det_transpose]
  rfl

/-- The pairing of tensors in coordinates. -/
private theorem tensDot_apply (T X : Tens g) :
    tensDot T X = ∑ r, ∑ p, ∑ q, T r p q * X r p q := by
  change ∑ r, ((T r)ᵀ * X r).trace = _
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The form on triple products, for tensors that are antisymmetric in the last two indices. -/
private theorem pairing_tensorWedge (T : Tens g) {T' : Tens g}
    (hT' : ∀ r p q, T' r q p = -T' r p q) :
    exteriorPower.pairingDual ℤ (Vec g) 3
        (exteriorPower.map 3 omega (tensorWedge (fun a => Pi.single a 1) T))
        (tensorWedge (fun a => Pi.single a 1) T') =
      2 * FiniteTypeFoundations.MoritaCore.tripleForm T (alternate T') := by
  have key (r p q : Fin g ⊕ Fin g) : ∑ c, ∑ a, ∑ b, T' c a b * Matrix.det (.of fun i j =>
      omega (![Pi.single r 1, Pi.single p 1, Pi.single q 1] i)
        (![Pi.single c 1, Pi.single a 1, Pi.single b 1] j)) =
      2 * act (omegaMatrix g) (alternate T') r p q := by
    refine Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => congrArg (T' c a b * ·) ?_)
        ((sum_alternate T' (fun c a b => omegaMatrix g r c * omegaMatrix g p a * omegaMatrix g q b)
          hT').trans (congrArg (2 * ·) ?_))
    · have e (a b : Fin g ⊕ Fin g) : omega (Pi.single a 1) (Pi.single b 1) = omegaMatrix g a b := by
        simp [omega_eq_dotProduct]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, e]
    · rw [act_apply]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => mul_comm _ _
  let E := fun r p q : Fin g ⊕ Fin g => exteriorPower.ιMulti ℤ 3
    ![(Pi.single r 1 : Vec g), Pi.single p 1, Pi.single q 1]
  let B := exteriorPower.pairingDual ℤ (Vec g) 3 ∘ₗ exteriorPower.map 3 omega
  have h₁ (η : ⋀[ℤ]^3 (Vec g)) : B (tensorWedge (fun a => Pi.single a 1) T) η =
      ∑ r, ∑ p, ∑ q, T r p q * B (E r p q) η := by
    simp only [tensorWedge, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, E]
  have h₂ (ξ : ⋀[ℤ]^3 (Vec g)) : B ξ (tensorWedge (fun a => Pi.single a 1) T') =
      ∑ c, ∑ a, ∑ b, T' c a b * B ξ (E c a b) := by
    simp only [tensorWedge, map_sum, map_zsmul, smul_eq_mul, E]
  refine (h₁ _).trans ?_
  rw [FiniteTypeFoundations.MoritaCore.tripleForm, LinearMap.compl₂_apply, tensDot_apply]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [mul_left_comm, ← key, h₂]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => congrArg _ (pairing_ιMulti omega _ _))

private theorem sum_ite_fst {I : Type*} [Fintype I] [DecidableEq I] (s : I) (f : I → I → I → ℤ) :
    ∑ x, ∑ y, ∑ z, (if s = x then f x y z else 0) = ∑ y, ∑ z, f s y z := by
  rw [Finset.sum_eq_single s (fun x _ hx => by simp [hx.symm]) (by simp)]
  simp

private theorem sum_ite_snd {I : Type*} [Fintype I] [DecidableEq I] (s : I) (f : I → I → I → ℤ) :
    ∑ x, ∑ y, ∑ z, (if s = y then f x y z else 0) = ∑ z, ∑ x, f x s z := by
  rw [Finset.sum_comm (f := fun z x => f x s z)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single s (fun y _ hy => by simp [hy.symm]) (by simp)]
  simp

/-- The contraction of the class of a tensor. -/
private theorem tripleContraction_tensorWedge (T : Tens g) :
    exteriorPower.tripleContraction omega (tensorWedge (fun a => (Pi.single a 1 : Vec g)) T) =
      (2 : ℤ) • contractFirst (alternate T) := by
  have e (a b : Fin g ⊕ Fin g) : omega (Pi.single a 1) (Pi.single b 1) = omegaMatrix g a b := by
    simp [omega_eq_dotProduct]
  have key (r p q : Fin g ⊕ Fin g) : exteriorPower.tripleContraction omega
      (exteriorPower.ιMulti ℤ 3 ![(Pi.single r 1 : Vec g), Pi.single p 1, Pi.single q 1]) =
      (2 : ℤ) • (omegaMatrix g r p • Pi.single q 1 + omegaMatrix g p q • Pi.single r 1 +
        omegaMatrix g q r • Pi.single p 1) := by
    rw [exteriorPower.tripleContraction, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change (omega (Pi.single r 1) (Pi.single p 1) - omega (Pi.single p 1) (Pi.single r 1)) •
          (Pi.single q 1 : Vec g) +
        (omega (Pi.single p 1) (Pi.single q 1) - omega (Pi.single q 1) (Pi.single p 1)) •
          (Pi.single r 1 : Vec g) +
        (omega (Pi.single q 1) (Pi.single r 1) - omega (Pi.single r 1) (Pi.single q 1)) •
          (Pi.single p 1 : Vec g) = _
    rw [omega_swap (Pi.single r 1) (Pi.single p 1), omega_swap (Pi.single p 1) (Pi.single q 1),
      omega_swap (Pi.single q 1) (Pi.single r 1), e, e, e]
    module
  funext s
  simp only [tensorWedge, map_sum, map_zsmul, key, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
    Pi.single_apply, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    sum_ite_fst, sum_ite_snd, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change _ = 2 * ∑ p, ∑ q, omegaMatrix g p q * (T s p q + T p q s + T q s p)
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm (∑ x, ∑ y, T x y s * _)]
  simp only [mul_left_comm _ (2 : ℤ), mul_comm (omegaMatrix g _ _)]

/-- The alternated tensor of one factor is enough. -/
private theorem tripleForm_alternate_alternate (T T' : Tens g) :
    FiniteTypeFoundations.MoritaCore.tripleForm (alternate T) (alternate T') =
      3 * FiniteTypeFoundations.MoritaCore.tripleForm T (alternate T') := by
  rw [FiniteTypeFoundations.MoritaCore.tripleForm, LinearMap.compl₂_apply, LinearMap.compl₂_apply,
    ← alternate_act, tensDot_apply, tensDot_apply]
  generalize act (omegaMatrix g) T' = Y
  have hZ (r p q : Fin g ⊕ Fin g) : alternate Y p q r = alternate Y r p q := by
    rw [alternate_apply, alternate_apply]
    ring
  have cy (f : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ) :
      ∑ r, ∑ p, ∑ q, f p q r = ∑ r, ∑ p, ∑ q, f r p q := Finset.sum_comm_cycle.symm
  have h₁ := cy fun r p q => T r p q * alternate Y r p q
  have h₂ := cy fun r p q => T q r p * alternate Y q r p
  simp only [hZ] at h₁ h₂
  simp only [alternate_apply T, add_mul, Finset.sum_add_distrib, h₁, ← h₂]
  ring

/-- **The invariant form.** On the class of a tensor in the third exterior power, the official form
is `4 / 3` times that of the proofs, if one of the tensors is antisymmetric in the last two
indices. -/
theorem three_mul_tripleForm (T : Tens g) {T' : Tens g} (hT' : ∀ r p q, T' r q p = -T' r p q) :
    3 * Published2.tripleForm omega g (tensorWedge (fun a => (Pi.single a 1 : Vec g)) T)
      (tensorWedge (fun a => Pi.single a 1) T') = 4 * genusForm T T' := by
  have h := pairing_tensorWedge T hT'
  rw [genusForm_apply, tripleForm_alternate_alternate]
  change 3 * (4 * ((g : ℤ) - 1) * exteriorPower.pairingDual ℤ (Vec g) 3 _ _ -
    omega (exteriorPower.tripleContraction omega _) (exteriorPower.tripleContraction omega _)) = _
  rw [h, tripleContraction_tensorWedge, tripleContraction_tensorWedge]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The antisymmetry is needed: in genus two the form of the proofs takes a nonzero value on two
tensors of which one has the class zero. -/
theorem exists_genusForm_ne_zero : ∃ T T' : Tens 2,
    tensorWedge (fun a => (Pi.single a 1 : Vec 2)) T' = 0 ∧ genusForm T T' ≠ 0 := by
  refine ⟨fun r p q => if r = .inl 0 ∧ p = .inl 0 ∧ q = .inl 0 then 1 else 0,
    fun r p q => if r = .inr 0 ∧ p = .inr 0 ∧ q = .inr 0 then 1 else 0, ?_, by decide +kernel⟩
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun p _ =>
    Finset.sum_eq_zero fun q _ => ?_
  dsimp only
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [(exteriorPower.ιMulti ℤ 3).map_eq_zero_of_eq (i := 0) (j := 1) _ rfl (by decide), smul_zero]
  · exact zero_smul _ _

end Published2.Links.MoritaCore
