import Canon.Hopf.FRT.Classical.Quotient
import Canon.Lemmas.Hopf.FRT.TypeAExterior
import Canon.Lemmas.QuantumMatrix.SignFunctional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The top quantum exterior power and the quantum determinant in type `A`

In type `A` the quantum exterior power of degree `n` of the `n`-dimensional vector representation
is a line, spanned by the class of the word `1, …, n`, the class of any other word being its
multiple by the sign coefficient for `t⁻¹`. The only quantum determinant is `qdet t⁻¹` of the
generators.

## Main results

* `ClassicalSeries.rMatrix_A_apply`.
* `QuantumGroup.FRT.eq_signCoeff_mul`.
* `ClassicalSeries.exteriorWord_A_eq`, `ClassicalSeries.finrank_exteriorPower_A`.
* `ClassicalSeries.isQuantumDeterminant_A_iff`.
-/

open scoped TensorProduct

open QuantumGroup Bialgebra.FRT
open HeckeAlgebraB.TensorRep (bas op)

universe u

noncomputable section

namespace ClassicalSeries

variable {k : Type u} [Field k] {n : ℕ} (t : kˣ)

/-- The entries of the standard matrix of type `A`. -/
theorem rMatrix_A_apply (i j a b : Fin (ClassicalSeries.A.dim n)) :
    ClassicalSeries.A.rMatrix n t (i, j) (a, b) =
      (if a = i ∧ b = j then (if i = j then (t : k) else 1) else 0) +
        (if a = j ∧ b = i then (if j < i then (t : k) - ↑t⁻¹ else 0) else 0) := by
  simp only [rMatrix, scale, pow_one, Matrix.of_apply, ne_eq, not_true, false_and, if_false,
    sub_zero]
  split_ifs <;> grind

variable {t}

/-- The action of a braiding matrix on a function of words, read on the two letters it moves. -/
theorem toLin'_braidingAt (S : ClassicalSeries) {m : ℕ} (p : Fin m) (hp : (p : ℕ) + 1 < m)
    (x : (Fin m → Fin (S.dim n)) → k) (I : Fin m → Fin (S.dim n)) :
    Matrix.toLin' (S.braidingAt n t m p hp) x I =
      ∑ c : Fin (S.dim n) × Fin (S.dim n), S.rMatrix n t (I ⟨p + 1, hp⟩, I p) c *
        x (Function.update (Function.update I p c.1) ⟨p + 1, hp⟩ c.2) := by
  have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine (Fintype.sum_of_injective
    (fun c : Fin (S.dim n) × Fin (S.dim n) =>
      Function.update (Function.update I p c.1) ⟨p + 1, hp⟩ c.2) ?_ _ _ ?_ fun c => ?_).symm
  · intro c d h
    refine Prod.ext ?_ ?_
    · simpa [hne] using congrFun h p
    · simpa using congrFun h ⟨p + 1, hp⟩
  · intro J hJ
    rw [braidingAt, Matrix.of_apply, if_neg, zero_mul]
    refine fun h => hJ ⟨(J p, J ⟨p + 1, hp⟩), funext fun r => ?_⟩
    rcases eq_or_ne r ⟨p + 1, hp⟩ with rfl | hrq
    · simp
    rcases eq_or_ne r p with rfl | hrp
    · simp [hne]
    · simp only [Function.update_of_ne hrq, Function.update_of_ne hrp]
      exact ((h r).resolve_left hrp).resolve_left fun e => hrq (Fin.ext e)
  · rw [braidingAt, Matrix.of_apply, if_pos]
    · simp [hne]
    · intro r
      rcases eq_or_ne r ⟨p + 1, hp⟩ with rfl | hrq
      · exact Or.inr (Or.inl rfl)
      rcases eq_or_ne r p with rfl | hrp
      · exact Or.inl rfl
      · simp [hrq, hrp]

/-- An exchange of two neighbouring letters is a double update. -/
theorem comp_swap_eq_update {m : ℕ} {β : Type*} (w : Fin m → β) {p r : Fin m} (hne : p ≠ r) :
    w ∘ Equiv.swap p r = Function.update (Function.update w p (w r)) r (w p) := by
  funext s
  rcases eq_or_ne s r with rfl | hr
  · simp
  rcases eq_or_ne s p with rfl | hp
  · simp [hne]
  · simp [Equiv.swap_apply_of_ne_of_ne hp hr, hr, hp]

/-- An eigenvector of a braiding for an eigenvalue other than `-t⁻¹`, or for `t`, is a quantum
symmetric tensor in the two letters. -/
theorem eigen_braidingAt_A {m : ℕ} (p : Fin m) (hp : (p : ℕ) + 1 < m) {μ : k}
    (hμ : μ ≠ -↑t⁻¹ ∨ μ = ↑t) {x : (Fin m → Fin (ClassicalSeries.A.dim n)) → k}
    (hx : Matrix.toLin' (ClassicalSeries.A.braidingAt n t m p hp) x = μ • x)
    {w : Fin m → Fin (ClassicalSeries.A.dim n)} (hw : w p < w ⟨p + 1, hp⟩) :
    x w = t * x (w ∘ Equiv.swap p ⟨p + 1, hp⟩) := by
  have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
  let y : Fin (ClassicalSeries.A.dim n) × Fin (ClassicalSeries.A.dim n) → k :=
    fun c => x (Function.update (Function.update w p c.1) ⟨p + 1, hp⟩ c.2)
  have hy : ∀ i j, ∑ c, ClassicalSeries.A.rMatrix n t (j, i) c * y c = μ * y (i, j) := by
    intro i j
    have h := congrFun hx (Function.update (Function.update w p i) ⟨p + 1, hp⟩ j)
    rw [toLin'_braidingAt] at h
    simpa [y, hne, Function.update_comm hne, Function.update_idem] using h
  have key : y (w p, w ⟨p + 1, hp⟩) = t * y (w ⟨p + 1, hp⟩, w p) := by
    rcases hμ with hμ | rfl
    · exact eigen_typeA (rMatrix_A_apply t) hμ hy hw
    · have h := hy (w ⟨p + 1, hp⟩) (w p)
      rw [hat_apply_typeA (rMatrix_A_apply t)] at h
      simp only [hw.ne', hw.not_gt, if_false] at h
      linear_combination h
  rw [comp_swap_eq_update w hne]
  simpa [y, Function.update_eq_self] using key

/-- A quantum symmetric tensor in two neighbouring letters is a relation of the quantum exterior
power. -/
theorem mem_exteriorRelations_A {m : ℕ} (p : Fin m) (hp : (p : ℕ) + 1 < m)
    {x : (Fin m → Fin (ClassicalSeries.A.dim n)) → k}
    (hx : ∀ w : Fin m → Fin (ClassicalSeries.A.dim n), w p < w ⟨p + 1, hp⟩ →
      x w = t * x (w ∘ Equiv.swap p ⟨p + 1, hp⟩)) :
    x ∈ ClassicalSeries.A.exteriorRelations n t m := by
  have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
  refine Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp
    (Submodule.mem_iSup_of_mem (t : k) (Submodule.mem_iSup_of_mem (Or.inr (by simp [scale])) ?_)))
  rw [Module.End.mem_eigenspace_iff]
  funext I
  rw [toLin'_braidingAt, Pi.smul_apply, smul_eq_mul]
  have key := hat_eigen_typeA (rMatrix_A_apply t)
    (x := fun c => x (Function.update (Function.update I p c.1) ⟨p + 1, hp⟩ c.2))
    (fun a b hab => by
      have h := hx (Function.update (Function.update I p a) ⟨p + 1, hp⟩ b) (by simpa [hne])
      rw [comp_swap_eq_update _ hne] at h
      simpa [hne, Function.update_comm hne, Function.update_idem] using h)
    (I p) (I ⟨p + 1, hp⟩)
  simpa [Function.update_eq_self] using key

/-- The linear form of the sign coefficients kills the relations of the top quantum exterior
power. -/
theorem exteriorRelations_A_le_ker :
    ClassicalSeries.A.exteriorRelations n t (ClassicalSeries.A.dim n) ≤
      LinearMap.ker (Fintype.linearCombination k
        (QuantumGroup.FRT.signCoeff t⁻¹ : (Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n)) → k)) := by
  refine iSup_le fun p => iSup_le fun hp => iSup_le fun μ => iSup_le fun hμ => ?_
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  simp only [scale, pow_one] at hμ
  replace hμ : μ ≠ -↑t⁻¹ ∨ μ = t := hμ.imp_left And.right
  rw [LinearMap.mem_ker]
  change Fintype.linearCombination k (QuantumGroup.FRT.signCoeff t⁻¹) x = 0
  rw [Fintype.linearCombination_apply]
  set r : Fin (ClassicalSeries.A.dim n) := ⟨p + 1, hp⟩
  have hne : p ≠ r := fun h => by simpa [r] using congrArg Fin.val h
  refine Finset.sum_involution (fun w _ => w ∘ Equiv.swap p r) (fun w _ => ?_) (fun w _ h e => ?_)
    (fun _ _ => Finset.mem_univ _) fun w _ => HeckeAlgebraB.TensorRep.comp_swap_swap w p r
  · rcases lt_trichotomy (w p) (w r) with h | h | h
    · rw [eigen_braidingAt_A p hp hμ hx h,
        QuantumGroup.FRT.signCoeff_comp_swap_of_lt t⁻¹ w (u := p) (v := r) rfl h]
      simp
      ring
    · have hw : w ∘ Equiv.swap p r = w := by
        rw [comp_swap_eq_update w hne, ← h, Function.update_eq_self]
        simp [h, Function.update_eq_self]
      rw [hw, QuantumGroup.FRT.signCoeff_of_not_injective t⁻¹ fun hinj => hne (hinj h)]
      simp
    · have h' : (w ∘ Equiv.swap p r) p < (w ∘ Equiv.swap p r) r := by simpa using h
      rw [eigen_braidingAt_A p hp hμ hx h', HeckeAlgebraB.TensorRep.comp_swap_swap]
      have e := QuantumGroup.FRT.signCoeff_comp_swap_of_lt t⁻¹ _ (u := p) (v := r) rfl h'
      rw [HeckeAlgebraB.TensorRep.comp_swap_swap] at e
      rw [e]
      simp
      ring
  · refine h ?_
    have hw : w p = w r := by simpa using congrFun e r
    rw [QuantumGroup.FRT.signCoeff_of_not_injective t⁻¹ fun hinj => hne (hinj hw), smul_zero]

/-- A function of words of length `n` in `n` letters that vanishes on the words with two equal
neighbouring letters and is multiplied by `-q⁻¹` when two increasing neighbouring letters are
exchanged is a multiple of the sign coefficient, for every unit `q`. -/
theorem _root_.QuantumGroup.FRT.eq_signCoeff_mul {R : Type*} [CommRing R] {m : ℕ} (q : Rˣ) {g : (Fin m → Fin m) → R}
    (h₀ : ∀ (w : Fin m → Fin m) (a b : Fin m), b.val = a.val + 1 → w a = w b → g w = 0)
    (h₁ : ∀ (w : Fin m → Fin m) (a b : Fin m), b.val = a.val + 1 → w a < w b →
      g (w ∘ Equiv.swap a b) = -(↑q⁻¹ : R) * g w)
    (w : Fin m → Fin m) : g w = QuantumGroup.FRT.signCoeff q w * g id := by
  induction hN : inversions w using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    by_cases hdesc : ∃ a b : Fin m, b.val = a.val + 1 ∧ w b < w a
    · obtain ⟨a, b, hab, hlt⟩ := hdesc
      have hw : (w ∘ Equiv.swap a b) a < (w ∘ Equiv.swap a b) b := by simpa using hlt
      have hinv := inversions_comp_swap_of_lt _ hab hw
      have e₁ := h₁ _ a b hab hw
      have e₂ := QuantumGroup.FRT.signCoeff_comp_swap_of_lt q _ hab hw
      rw [HeckeAlgebraB.TensorRep.comp_swap_swap] at hinv e₁ e₂
      rw [e₁, e₂, ih _ (by omega) _ rfl, mul_assoc]
    · push Not at hdesc
      by_cases heq : ∃ a b : Fin m, b.val = a.val + 1 ∧ w a = w b
      · obtain ⟨a, b, hab, he⟩ := heq
        have hw : ¬Function.Injective w := fun hinj => by
          have := congrArg Fin.val (hinj he)
          omega
        rw [h₀ w a b hab he, QuantumGroup.FRT.signCoeff_of_not_injective q hw, zero_mul]
      · push Not at heq
        have hmono : StrictMono w := by
          cases m with
          | zero => exact fun a => a.elim0
          | succ m =>
            exact Fin.strictMono_iff_lt_succ.2 fun i =>
              lt_of_le_of_ne (hdesc _ _ (by simp)) (heq _ _ (by simp))
        have hid : w = id := funext fun x => le_antisymm hmono.apply_le hmono.le_apply
        rw [hid, QuantumGroup.FRT.signCoeff_id, one_mul]

/-- Every class of a word in the top quantum exterior power is the sign coefficient times the
class of the identity word. -/
theorem exteriorWord_A_eq (I : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n)) :
    ClassicalSeries.A.exteriorWord n t I =
      QuantumGroup.FRT.signCoeff t⁻¹ I • ClassicalSeries.A.exteriorWord n t (id : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n))
    := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  let g : (Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n)) → k := fun w => f (ClassicalSeries.A.exteriorWord n t w)
  have hrel : ∀ (p : Fin (ClassicalSeries.A.dim n)) (hp : (p : ℕ) + 1 < ClassicalSeries.A.dim n) (w : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n)),
      (w p = w ⟨p + 1, hp⟩ → g w = 0) ∧ (w p < w ⟨p + 1, hp⟩ →
        g (w ∘ Equiv.swap p ⟨p + 1, hp⟩) = -(t : k) * g w) := by
    intro p hp w
    have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
    constructor
    · intro h
      have hm : (Pi.single w 1 : (Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n)) → k) ∈
          ClassicalSeries.A.exteriorRelations n t (ClassicalSeries.A.dim n) :=
        mem_exteriorRelations_A p hp fun v hv => by
          have h₁ : v ≠ w := fun e => hv.ne (by rw [e, h])
          have h₂ : v ∘ Equiv.swap p ⟨p + 1, hp⟩ ≠ w := fun e => hv.ne (by
            have := congrFun e p
            have := congrFun e ⟨p + 1, hp⟩
            simp_all)
          simp [h₁, h₂]
      change f (Submodule.Quotient.mk (Pi.single w 1)) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).2 hm, map_zero]
    · intro h
      have hm : ((t : k) • Pi.single w 1 + Pi.single (w ∘ Equiv.swap p ⟨p + 1, hp⟩) 1 :
            (Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n)) → k) ∈ ClassicalSeries.A.exteriorRelations n t (ClassicalSeries.A.dim n) :=
        mem_exteriorRelations_A p hp fun v hv => by
          have h₁ : v ≠ w ∘ Equiv.swap p ⟨p + 1, hp⟩ := fun e => lt_asymm h (by
            simpa [e] using hv)
          have h₂ : v ∘ Equiv.swap p ⟨p + 1, hp⟩ ≠ w := fun e => h₁ (by
            rw [← e, HeckeAlgebraB.TensorRep.comp_swap_swap])
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, h₁, h₂]
          by_cases e : v = w
          · subst e; simp
          · have : v ∘ Equiv.swap p ⟨p + 1, hp⟩ ≠ w ∘ Equiv.swap p ⟨p + 1, hp⟩ := fun e' =>
              e ((Equiv.swap p ⟨p + 1, hp⟩).surjective.injective_comp_right e')
            simp [e, this]
      have h0 := congrArg f ((Submodule.Quotient.mk_eq_zero _).2 hm)
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, map_add, map_smul, map_zero,
        smul_eq_mul] at h0
      change f (Submodule.Quotient.mk (Pi.single _ 1)) = -(t : k) * f (Submodule.Quotient.mk _)
      linear_combination h0
  have e := QuantumGroup.FRT.eq_signCoeff_mul t⁻¹ (g := g) (fun w a b hab h => ?_) (fun w a b hab h => ?_) I
  · rw [map_sub, map_smul, smul_eq_mul]
    exact sub_eq_zero.2 e
  · have hp : (a : ℕ) + 1 < ClassicalSeries.A.dim n := hab ▸ b.isLt
    obtain rfl : b = ⟨a + 1, hp⟩ := Fin.ext hab
    exact (hrel a hp w).1 h
  · have hp : (a : ℕ) + 1 < ClassicalSeries.A.dim n := hab ▸ b.isLt
    obtain rfl : b = ⟨a + 1, hp⟩ := Fin.ext hab
    simpa using (hrel a hp w).2 h

/-- The linear form of the sign coefficients on the top quantum exterior power. -/
theorem exists_topForm_A :
    ∃ φ : ClassicalSeries.A.ExteriorPower n t (ClassicalSeries.A.dim n) →ₗ[k] k, ∀ I : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n),
      φ (ClassicalSeries.A.exteriorWord n t I) = QuantumGroup.FRT.signCoeff t⁻¹ I :=
  ⟨Submodule.liftQ _ _ exteriorRelations_A_le_ker, fun I => by
    change Fintype.linearCombination k (QuantumGroup.FRT.signCoeff t⁻¹) (Pi.single I 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]⟩

/-- The top quantum exterior power of type `A` is a line. -/
theorem finrank_exteriorPower_A :
    Module.finrank k (ClassicalSeries.A.ExteriorPower n t (ClassicalSeries.A.dim n)) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_topForm_A (t := t) (n := n)
  refine finrank_eq_one (ClassicalSeries.A.exteriorWord n t (id : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n))) (fun h => ?_)
    fun v => ?_
  · have := hφ id
    rw [h, map_zero, QuantumGroup.FRT.signCoeff_id] at this
    exact zero_ne_one this
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨∑ I, x I * QuantumGroup.FRT.signCoeff t⁻¹ I, ?_⟩
    conv_rhs => rw [pi_eq_sum_univ x]
    rw [Finset.sum_smul, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, mul_smul, ← exteriorWord_A_eq I]
    congr 1
    refine congrArg (Submodule.Quotient.mk ·) (funext fun J => ?_)
    simp [Pi.single_apply, eq_comm]

/-- In type `A` the quantum determinant is `qdet t⁻¹` of the generators, and nothing else is. -/
theorem isQuantumDeterminant_A_iff
    (D : FRTBialgebra (ClassicalSeries.A.rMatrix n t)) :
    ClassicalSeries.A.IsQuantumDeterminant n t D ↔
      D = qdet t⁻¹ fun i j : Fin (ClassicalSeries.A.dim n) => FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j := by
  have hX := (isRTT_iff_isQMatrix (rMatrix_A_apply (n := n) t) _).1
    (FRTBialgebra.isRTT_gen (ClassicalSeries.A.rMatrix n t))
  have key : ∀ I : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n),
      ∑ J : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n),
          wordMatrix (FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t))
            (ClassicalSeries.A.dim n) I J ⊗ₜ[k]
            ClassicalSeries.A.exteriorWord n t J =
        (qdet t⁻¹ fun i j : Fin (ClassicalSeries.A.dim n) => FRTBialgebra.gen (ClassicalSeries.A.rMatrix n t) i j) ⊗ₜ[k]
          ClassicalSeries.A.exteriorWord n t I := by
    intro I
    rw [Finset.sum_congr rfl fun J _ => by
      rw [exteriorWord_A_eq J, TensorProduct.tmul_smul, TensorProduct.smul_tmul'],
      ← TensorProduct.sum_tmul, exteriorWord_A_eq I, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    congr 1
    rw [← sum_perm_eq_sum_fun _ fun r hr => by
      rw [QuantumGroup.FRT.signCoeff_of_not_injective _ hr, zero_smul]]
    simp only [QuantumGroup.FRT.signCoeff_perm, wordMatrix_apply]
    refine (hX.transpose.sum_perm_prod_col I).trans ?_
    rw [qdet_transpose hX]
    split_ifs with hI
    · rw [QuantumGroup.FRT.signCoeff_of_injective _ hI]
    · rw [QuantumGroup.FRT.signCoeff_of_not_injective _ hI, zero_smul]
  refine ⟨fun hD => ?_, fun hD => hD ▸ ⟨finrank_exteriorPower_A, key⟩⟩
  obtain ⟨φ, hφ⟩ := exists_topForm_A (t := t) (n := n)
  have h := congrArg (fun z => TensorProduct.rid k _ (φ.lTensor _ z))
    ((hD.2 (id : Fin (ClassicalSeries.A.dim n) → Fin (ClassicalSeries.A.dim n))).symm.trans (key id))
  simpa [hφ, QuantumGroup.FRT.signCoeff_id] using h

end ClassicalSeries
