import Canon.Lemmas.Algebra.SimpleFamily
import Canon.Lemmas.Hecke.Bead.LabelsBlocks
import Canon.Lemmas.MatrixRep.Module

/-!
# The simple modules of the quotient by the kernel of the path representation

A quotient `A` of the Hecke algebra by the kernel of the path representation is the product of
the blocks of the alcove diagrams. Its simple modules are the spaces of the blocks, one for each
alcove diagram, and restricted to one strand fewer the module of a diagram is the sum of the
modules of its predecessors.

## Main results

* `HeckeAlgebraB.Bead.action_bijective`: the Wedderburn decomposition of the quotient.
* `HeckeAlgebraB.Bead.exists_branch`: the branching rule for the modules.
-/

open scoped Matrix

namespace HeckeAlgebraB

namespace Bead

open KazhdanWenzl

variable {k K n : ℕ} [NeZero (k + K)] {hl : 3 ≤ k + K} {A : Type*} [Ring A] [Algebra ℂ A]
  {π : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n →ₐ[ℂ] A}

/-- The block of a diagram by matrices indexed by numbers. -/
noncomputable def finRep (hl : 3 ≤ k + K) (μ : Alc k (k + K) n) :
    HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n →ₐ[ℂ]
      Matrix (Fin (Fintype.card (Fiber μ))) (Fin (Fintype.card (Fiber μ))) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Fiber μ))).toAlgHom.comp (blockRep hl μ)

/-- The entries of a block indexed by numbers. -/
theorem finRep_apply (μ : Alc k (k + K) n)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) (g f : Fiber μ) :
    finRep hl μ x (Fintype.equivFin _ g) (Fintype.equivFin _ f) = blockRep hl μ x g f := by
  simp [finRep]

/-- Elements with the same image in the quotient have the same blocks. -/
theorem finRep_congr (hk : 2 ≤ k) (hker : ∀ x, π x = 0 ↔ rep hl k n x = 0)
    (μ : Alc k (k + K) n) {x y : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n}
    (h : π x = π y) : finRep hl μ x = finRep hl μ y := by
  have h0 := (rep_eq_zero_iff hl hk _).1 ((hker (x - y)).1 (by rw [map_sub, h, sub_self])) μ
  rw [map_sub, sub_eq_zero] at h0
  simp [finRep, h0]

/-- The block of a diagram as a representation of the quotient by the kernel of the path
representation. -/
noncomputable def quotRep (hk : 2 ≤ k) (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ rep hl k n x = 0) (μ : Alc k (k + K) n) :
    A →ₐ[ℂ] Matrix (Fin (Fintype.card (Fiber μ))) (Fin (Fintype.card (Fiber μ))) ℂ where
  toFun a := finRep hl μ (Function.surjInv hπ a)
  map_one' := (finRep_congr hk hker μ
    (by rw [Function.surjInv_eq hπ, map_one])).trans (map_one _)
  map_mul' a b := by
    rw [← map_mul]
    exact finRep_congr hk hker μ (by simp [Function.surjInv_eq hπ])
  map_zero' := (finRep_congr hk hker μ
    (by rw [Function.surjInv_eq hπ, map_zero])).trans (map_zero _)
  map_add' a b := by
    rw [← map_add]
    exact finRep_congr hk hker μ (by simp [Function.surjInv_eq hπ])
  commutes' r := by
    rw [← AlgHom.commutes (finRep hl μ)]
    exact finRep_congr hk hker μ (by rw [Function.surjInv_eq hπ, AlgHom.commutes])

variable (hk : 2 ≤ k) (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ rep hl k n x = 0)

/-- The quotient acts by the blocks of the path representation. -/
theorem quotRep_apply (μ : Alc k (k + K) n)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    quotRep hk hπ hker μ (π x) = finRep hl μ x :=
  finRep_congr hk hker μ (Function.surjInv_eq hπ _)

/-- The module of an alcove diagram over the quotient. -/
abbrev LabelModule (μ : Alc k (k + K) n) : Type :=
  MatrixRep.asModule (quotRep hk hπ hker μ)

/-- An element of the quotient acts on the module of a diagram by its block. -/
theorem smul_eq_mulVec (μ : Alc k (k + K) n)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n)
    (v : LabelModule hk hπ hker μ) : π x • v = finRep hl μ x *ᵥ v := by
  rw [MatrixRep.asModule.smul_def, quotRep_apply]

/-- **The Wedderburn decomposition of the quotient.** It acts faithfully on the modules of the
alcove diagrams, through all families of linear maps. -/
theorem action_bijective (hK : 0 < K) :
    Function.Bijective (SimpleFamily.action ℂ A (LabelModule hk hπ hker)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun g => ?_⟩
  · obtain ⟨x, rfl⟩ := hπ a
    rw [hker, rep_eq_zero_iff hl hk]
    intro μ
    have h1 : ∀ v : LabelModule hk hπ hker μ, finRep hl μ x *ᵥ v =
        (0 : Fin (Fintype.card (Fiber μ)) → ℂ) := fun v =>
      (smul_eq_mulVec hk hπ hker μ x v).symm.trans
        (congrArg (fun F : Π μ, Module.End ℂ (LabelModule hk hπ hker μ) => F μ v) ha)
    have h : finRep hl μ x = 0 := Matrix.ext_of_mulVec_single fun j =>
      (h1 (Pi.single j 1)).trans (Matrix.zero_mulVec _).symm
    ext g f
    rw [← finRep_apply, h]
    rfl
  · obtain ⟨x, hx⟩ := blocks_surjective hl hk hK fun μ =>
      (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Fiber μ))).symm
        (LinearMap.toMatrix' (g μ : (Fin (Fintype.card (Fiber μ)) → ℂ) →ₗ[ℂ] _))
    refine ⟨π x, ?_⟩
    funext μ
    refine LinearMap.ext fun v => ?_
    rw [SimpleFamily.action_apply, smul_eq_mulVec, finRep, AlgHom.comp_apply, hx]
    refine (congrArg (fun M : Matrix _ _ ℂ => M *ᵥ _) (AlgEquiv.apply_symm_apply _ _)).trans ?_
    exact LinearMap.congr_fun (Matrix.toLin'_toMatrix'
      (g μ : (Fin (Fintype.card (Fiber μ)) → ℂ) →ₗ[ℂ] _)) v

/-- Every simple module of the quotient is that of a diagram. -/
theorem exists_labelModule_equiv (hK : 0 < K) (W : Type*) [AddCommGroup W] [Module A W]
    [IsSimpleModule A W] : ∃ μ, Nonempty (LabelModule hk hπ hker μ ≃ₗ[A] W) :=
  SimpleFamily.exists_linearEquiv_of_bijective (action_bijective hk hπ hker hK) W

omit hπ hker in
include hk in
/-- The block of a row by matrices indexed by numbers. -/
theorem finRep_T_of_row (μ : Alc k (k + K) n) (hμ : μ.1.1.colLen 0 ≤ 1) (i : Fin (n - 1)) :
    finRep hl μ (T _ _ i) = root (k + K) • 1 := by
  rw [finRep, AlgHom.comp_apply, blockRep_T_of_row hl hk μ hμ, map_smul, map_one]

variable {A' : Type*} [Ring A'] [Algebra ℂ A']
  {π' : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) (n + 1) →ₐ[ℂ] A'}

/-- **The branching rule.** On one strand fewer the module of a diagram is the sum of the
modules of its predecessors among the alcove diagrams, each once. -/
theorem exists_branch (hπ' : Function.Surjective π')
    (hker' : ∀ x, π' x = 0 ↔ rep hl k (n + 1) x = 0) (ν : Alc k (k + K) (n + 1)) :
    ∃ e : (Π μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν},
        LabelModule hk hπ hker μ.1) ≃ₗ[ℂ] LabelModule hk hπ' hker' ν,
      ∀ x v, e (π x • v) = π' (incl _ _ (Nat.le_succ n) x) • e v := by
  classical
  let E := (Equiv.sigmaCongrRight fun μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν} =>
    (Fintype.equivFin (Fiber μ.1)).symm).trans
      ((branchEquiv hk ν).trans (Fintype.equivFin (Fiber ν)))
  let e₀ := (LinearEquiv.piCurry ℂ fun (μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν})
    (_ : Fin (Fintype.card (Fiber μ.1))) => ℂ).symm.trans (LinearEquiv.funCongrLeft ℂ ℂ E.symm)
  refine ⟨e₀, fun x v => ?_⟩
  have he : ∀ (w : Π μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν},
      Fin (Fintype.card (Fiber μ.1)) → ℂ) μ a, e₀ w (E ⟨μ, a⟩) = w μ a := fun w μ a => by
    change Sigma.uncurry w (E.symm (E ⟨μ, a⟩)) = w μ a
    rw [E.symm_apply_apply]
    rfl
  have hM : ∀ s t, finRep hl ν (incl _ _ (Nat.le_succ n) x) (E s) (E t) =
      Matrix.blockDiagonal' (fun μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν} =>
        finRep hl μ.1 x) s t := by
    rintro ⟨μ, a⟩ ⟨μ', b⟩
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective a
    obtain ⟨q', rfl⟩ := (Fintype.equivFin _).surjective b
    have hE : ∀ μ q, E ⟨μ, Fintype.equivFin _ q⟩ =
        Fintype.equivFin _ (branchEquiv hk ν ⟨μ, q⟩) := fun μ q => by simp [E]
    rw [hE, hE, finRep_apply, ← Matrix.submatrix_apply (blockRep hl ν _) (branchEquiv hk ν)
      (branchEquiv hk ν), blockRep_incl hl hk]
    by_cases hμ : μ = μ'
    · subst hμ
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, finRep_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hμ, Matrix.blockDiagonal'_apply_ne _ _ _ hμ]
  rw [smul_eq_mulVec hk hπ' hker']
  funext j
  obtain ⟨⟨μ, a⟩, rfl⟩ := E.surjective j
  refine (he _ μ a).trans ?_
  rw [Pi.smul_apply, smul_eq_mulVec]
  change (∑ b, finRep hl μ.1 x a b * v μ b) = ∑ j,
    finRep hl ν (incl _ _ (Nat.le_succ n) x) (E ⟨μ, a⟩) j * e₀ v j
  rw [← E.sum_comp, Fintype.sum_sigma]
  refine (Finset.sum_eq_single_of_mem μ (Finset.mem_univ _) fun μ' _ hne => ?_).trans ?_ |>.symm
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [hM, Matrix.blockDiagonal'_apply_ne _ _ _ hne.symm, zero_mul]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [hM, Matrix.blockDiagonal'_apply_eq]
    exact congrArg _ (he v μ b)

end Bead

end HeckeAlgebraB
