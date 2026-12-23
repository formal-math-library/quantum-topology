/-
The coloured Burau matrix of a closed braid at a component of colour one.
-/
import Canon.Lemmas.Burau.ColouredTrivialStrand
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.KilledGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.Burau.MultiFoxColoured

/-!
# The coloured Burau matrix at a component of colour one

Let the colour of all strands of one cycle of the permutation of a braid word be one.  The
matrix `1 - B`, for the coloured Burau matrix `B`, is then block triangular: on the cycle it is
one minus a monomial matrix of a single cycle.  Hence a principal cofactor outside the cycle is
`1 - ∏ m`, for the monomials `m` of the cycle, times the same cofactor of the block of the other
strands (`Burau.adjugate_one_sub_foxMatrix_of_trivial`), and this block is the matrix of the free
differentials of the Artin relators with the generators of the cycle set to one
(`Burau.multiRel_keepGen_artinRelator`).
-/

open AddMonoidAlgebra

namespace FurtherProofs.RationalSurgery.Matrix

open _root_.Matrix

/-- The determinant of one minus a monomial matrix of a permutation with a single cycle: in its
expansion only the identity and the permutation itself have no factor zero. -/
theorem det_one_sub_monomial_of_forall_sameCycle {α R : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [CommRing R] (σ : Equiv.Perm α) (hσ : ∀ x y, σ.SameCycle x y) (m : α → R) :
    det (Matrix.of fun a c => (1 : Matrix α α R) a c - if c = σ a then m a else
        0) = 1 - ∏ a, m a := by
  by_cases hfix : ∃ a, σ a = a
  · obtain ⟨a, ha⟩ := hfix
    have : Subsingleton α :=
      subsingleton_of_forall_eq a fun b => (((hσ a b).eq_of_left ha).symm)
    rw [det_eq_elem_of_subsingleton _ a, Fintype.prod_subsingleton _ a, Matrix.of_apply,
        one_apply_eq,
      if_pos ha.symm]
  · rw [not_exists] at hfix
    have hσ1 : (1 : Equiv.Perm α) ≠ σ := fun h =>
      hfix (Classical.arbitrary α) (congrArg (· (Classical.arbitrary α)) h).symm
    rw [← det_transpose, det_apply', ← Finset.sum_subset (Finset.subset_univ {1, σ}),
      Finset.sum_pair hσ1]
    · have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = -(-1) ^ Fintype.card α := by
        have hcyc : σ.IsCycle := ⟨Classical.arbitrary α, hfix _, fun y _ => hσ _ y⟩
        rw [hcyc.sign, Finset.eq_univ_iff_forall.2 (fun y => Equiv.Perm.mem_support.2 (hfix y))]
        simp
      have h1 : ∀ a, (1 : Matrix α α R) a (σ a) = 0 := fun a => one_apply_ne (Ne.symm (hfix a))
      simp [hsign, h1, fun a => Ne.symm (hfix a), Finset.prod_neg, ← mul_assoc, ← mul_pow,
        sub_eq_add_neg]
    · intro τ _ hτ
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
      refine mul_eq_zero_of_right _ ?_
      by_contra h
      have hval : ∀ a, τ a = a ∨ τ a = σ a := fun a => by
        by_contra! h'
        refine h (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
        rw [transpose_apply, Matrix.of_apply, one_apply_ne h'.1.symm, if_neg h'.2, sub_zero]
      by_cases h0 : ∀ a, τ a = a
      · exact hτ.1 (Equiv.ext h0)
      · obtain ⟨a, ha⟩ := not_forall.1 h0
        refine hτ.2 (Equiv.ext fun b => ?_)
        obtain ⟨i, rfl⟩ := (hσ a b).exists_nat_pow_eq
        induction i with
        | zero => exact (hval a).resolve_left ha
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (hval _).resolve_left fun h' => hfix _ (τ.injective (h'.trans ih.symm))

/-- A principal cofactor of a matrix which, at the rows of one cycle of a permutation `σ`, is one
minus a monomial matrix of `σ`: the product of the cycle splits off. -/
theorem adjugate_apply_of_monomial_cycle {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing R] (M : Matrix α α R) {e : β → α} (he : Function.Injective e)
    (σ : Equiv.Perm α) {a₀ : α} (hcyc : ∀ a, a ∉ Set.range e ↔ σ.SameCycle a₀ a) (m : α → R)
    (hrow : ∀ a ∉ Set.range e, ∀ c,
      M a c = (1 : Matrix α α R) a c - if c = σ a then m a else 0) (b : β) :
    M.adjugate (e b) (e b) =
      (1 - ∏ a with a ∉ Set.range e, m a) * (M.submatrix e e).adjugate b b := by
  classical
  rw [adjugate_apply, adjugate_apply]
  set M' : Matrix α α R := M.updateRow (e b) (Pi.single (e b) 1) with hM'
  have hrow' : ∀ a ∉ Set.range e, ∀ c,
      M' a c = (1 : Matrix α α R) a c - if c = σ a then m a else 0 := by
    intro a ha c
    rw [hM', updateRow_ne (fun h => ha ⟨b, h.symm⟩)]
    exact hrow a ha c
  have hstable : ∀ a, σ a ∉ Set.range e ↔ a ∉ Set.range e := fun a => by
    rw [hcyc, hcyc, Equiv.Perm.sameCycle_apply_right]
  rw [twoBlockTriangular_det M' (fun a => a ∈ Set.range e) fun a ha c hc => by
    rw [hrow' a ha c, one_apply_ne (fun h => ha (by rw [h]; exact hc)),
      if_neg (fun h => (hstable a).2 ha (by rw [← h]; exact hc)), sub_zero], mul_comm]
  congr 1
  · let τ : Equiv.Perm {a // a ∉ Set.range e} := σ.subtypePerm hstable
    have : Nonempty {a // a ∉ Set.range e} := ⟨⟨a₀, (hcyc a₀).2 (Equiv.Perm.SameCycle.refl _ _)⟩⟩
    have h := det_one_sub_monomial_of_forall_sameCycle τ
      (fun x y => Equiv.Perm.sameCycle_subtypePerm.2
        (((hcyc _).1 x.2).symm.trans ((hcyc _).1 y.2))) fun a => m a.1
    rw [Finset.prod_subtype _ (p := (· ∉ Set.range e)) (fun a => by simp)]
    refine (congrArg det (Matrix.ext fun p q => ?_)).trans h
    change M' p.1 q.1 = _
    rw [hrow' p.1 p.2, Matrix.of_apply]
    simp [Matrix.one_apply, Subtype.ext_iff, τ]
  · let E : β ≃ {a // a ∈ Set.range e} := Equiv.ofInjective e he
    have h := det_submatrix_equiv_self E (M'.toSquareBlockProp fun a => a ∈ Set.range e)
    convert h.symm using 2
    refine Matrix.ext fun p q => ?_
    change _ = M' (e p) (e q)
    rw [hM']
    symm
    by_cases hp : p = b
    · subst hp
      rw [updateRow_self, updateRow_self, Pi.single_apply, Pi.single_apply]
      simp [he.eq_iff]
    · rw [updateRow_ne (he.ne hp), updateRow_ne hp]
      rfl

end FurtherProofs.RationalSurgery.Matrix

namespace FurtherProofs.RationalSurgery.Burau

open _root_.Burau
open _root_.Alexander FurtherProofs.RationalSurgery.Alexander

variable {n o : ℕ} {A : Type*} [AddCommGroup A] (w : List (Fin (n - 1) × Bool))
  (χ : FreeGroup (Fin n) →* Multiplicative A) {e : Fin o → Fin n}

/-- The row of `1 - foxMatrix w χ` at a strand of colour one. -/
theorem one_sub_foxMatrix_apply_of_eq_one (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) {k : Fin n}
    (hk : χ (FreeGroup.of k) = 1) (c : Fin n) :
    (1 - foxMatrix w χ) k c = (1 : Matrix (Fin n) (Fin n) (AddMonoidAlgebra ℤ A)) k c -
      if c = Braid.strandPerm w k then
        single (passProd w (fun j => χ (FreeGroup.of j)) k).toAdd (1 : ℤ) else 0 := by
  have hcol : (fun j : Fin n => monomialUnit (χ (Braid.artinWordEquiv w (FreeGroup.of j)))) =
      fun j => monomialUnit (χ (FreeGroup.of j)) := by
    funext j
    exact congrArg monomialUnit
      (DFunLike.congr_fun (comp_artinWordEquiv_eq_self w χ hχ) (FreeGroup.of j))
  let μ : Multiplicative A →* (AddMonoidAlgebra ℤ A)ˣ :=
    { toFun := monomialUnit
      map_one' := Units.ext (by rw [monomialUnit_val, toAdd_one, Units.val_one, one_def])
      map_mul' := fun x y => Units.ext (by
        rw [Units.val_mul, monomialUnit_val, monomialUnit_val, monomialUnit_val, toAdd_mul,
          single_mul_single, mul_one]) }
  rw [Matrix.sub_apply, foxMatrix_eq_colBurau, hcol,
    colBurau_apply_of_eq_one w _ (show μ (χ (FreeGroup.of k)) = 1 by rw [hk, map_one])]
  congr 1
  refine if_congr Iff.rfl ?_ rfl
  have h := map_passProd μ w (fun j => χ (FreeGroup.of j)) k
  rw [← monomialUnit_val]
  exact congrArg Units.val h.symm

/-- **The principal cofactor at a component of colour one.**  If `χ` is one on the strands of a
cycle of the permutation of `w`, a principal cofactor of `1 - foxMatrix w χ` outside the cycle is
`1 - t ^ s`, for the sum `s` of the exponents of the cycle, times the cofactor of the block of the
other strands. -/
theorem adjugate_one_sub_foxMatrix_of_trivial (hχ : ∀ k, χ (Braid.artinRelator w k) = 1)
    (he : Function.Injective e) {k₀ : Fin n}
    (hcyc : ∀ k, k ∉ Set.range e ↔ (Braid.strandPerm w).SameCycle k₀ k)
    (htriv : ∀ k ∉ Set.range e, χ (FreeGroup.of k) = 1) (b : Fin o) :
    (1 - foxMatrix w χ).adjugate (e b) (e b) =
      (1 - single (∑ k with k ∉ Set.range e,
          (passProd w (fun j => χ (FreeGroup.of j)) k).toAdd) (1 : ℤ)) *
        ((1 - foxMatrix w χ).submatrix e e).adjugate b b := by
  rw [Matrix.adjugate_apply_of_monomial_cycle _ he (Braid.strandPerm w) hcyc
    (fun k => single (passProd w (fun j => χ (FreeGroup.of j)) k).toAdd (1 : ℤ))
    fun k hk => one_sub_foxMatrix_apply_of_eq_one w χ hχ (htriv k hk)]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]

/-- **The block of the other strands is a matrix of free differentials**: the differentials, read
along `χ'`, of the Artin relators with the generators outside the range of `e` set to one span the
rows of that block of `1 - foxMatrix w χ`, for `χ` the composite of `χ'` with this map. -/
theorem multiRel_keepGen_artinRelator (χ' : FreeGroup (Fin o) →* Multiplicative A)
    (hcomp : χ'.comp (keepGen e) = χ) (hχ : ∀ k, χ (Braid.artinRelator w k) = 1)
    (he : Function.Injective e)
    (hstable : ∀ k ∉ Set.range e, Braid.strandPerm w k ∉ Set.range e) :
    multiRel (fun k => keepGen e (Braid.artinRelator w k)) χ' =
      Submodule.span (AddMonoidAlgebra ℤ A)
        (Set.range ((1 - foxMatrix w χ).submatrix e e)) := by
  have hrow : ∀ k, multiRow χ' (keepGen e (Braid.artinRelator w k)) =
      (-single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ A) •
        fun b => (1 - foxMatrix w χ) k (e b) := by
    intro k
    funext b
    rw [multiRow_keepGen he, hcomp, Pi.smul_apply, smul_eq_mul]
    have h := congrFun (congrFun (multiMatrix_artinRelator w χ) k) (e b)
    rw [Matrix.diagonal_mul] at h
    exact h
  have hzero : ∀ k ∉ Set.range e, ∀ b, (1 - foxMatrix w χ) k (e b) = 0 := by
    intro k hk b
    have htriv : χ (FreeGroup.of k) = 1 := by
      rw [← hcomp, MonoidHom.comp_apply, keepGen_of_notMem hk, map_one]
    rw [one_sub_foxMatrix_apply_of_eq_one w χ hχ htriv,
      Matrix.one_apply_ne (fun h => hk ⟨b, h.symm⟩),
      if_neg (fun h => hstable k hk ⟨b, h⟩), sub_zero]
  unfold multiRel
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, rfl⟩
    change multiRow χ' (keepGen e (Braid.artinRelator w k)) ∈ _
    rw [hrow k]
    refine Submodule.smul_mem _ _ ?_
    by_cases hk : k ∈ Set.range e
    · obtain ⟨c, rfl⟩ := hk
      exact Submodule.subset_span ⟨c, rfl⟩
    · have h0 : (fun b => (1 - foxMatrix w χ) k (e b)) = 0 := funext (hzero k hk)
      rw [h0]
      exact Submodule.zero_mem _
  · rintro _ ⟨c, rfl⟩
    have h : (1 - foxMatrix w χ).submatrix e e c =
        (-single (χ (FreeGroup.of (e c))).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) •
          multiRow χ' (keepGen e (Braid.artinRelator w (e c))) := by
      rw [hrow, smul_smul, neg_mul_neg, single_mul_single, add_neg_cancel, mul_one, ← one_def,
        one_smul]
      rfl
    rw [SetLike.mem_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e c, rfl⟩)

/-- The block of the other strands is killed from the left by the free differential of the
product of all generators. -/
theorem vecMul_submatrix_one_sub_foxMatrix (hχ : ∀ k, χ (Braid.artinRelator w k) = 1)
    (he : Function.Injective e)
    (htriv : ∀ k ∉ Set.range e, χ (FreeGroup.of k) = 1)
    (hstable : ∀ k ∉ Set.range e, Braid.strandPerm w k ∉ Set.range e) :
    Matrix.vecMul (fun b => multiRow χ (Braid.initialProd n n) (e b))
      ((1 - foxMatrix w χ).submatrix e e) = 0 := by
  funext c
  have h := congrFun (multiRow_initialProd_vecMul_one_sub_foxMatrix w χ hχ) (e c)
  refine Eq.trans ?_ h
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
  refine Finset.sum_bij_ne_zero (fun b _ _ => e b) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ a' _ _ h => he h) (fun k _ hk => ?_) (fun _ _ _ => rfl)
  by_cases hr : k ∈ Set.range e
  · obtain ⟨b, rfl⟩ := hr
    exact ⟨b, Finset.mem_univ _, hk, rfl⟩
  · exfalso
    apply hk
    rw [one_sub_foxMatrix_apply_of_eq_one w χ hχ (htriv k hr),
      Matrix.one_apply_ne (fun h' => hr ⟨c, h'.symm⟩),
      if_neg (fun h' => hstable k hr ⟨c, h'⟩), sub_zero, mul_zero]

end FurtherProofs.RationalSurgery.Burau
