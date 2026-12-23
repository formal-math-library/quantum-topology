import Canon.Lemmas.Hecke.Bead.LabelsModules

/-!
# Simple modules killed by the kernel of the path representation

The blocks of the alcove diagrams give a surjection of the Hecke algebra onto a product of matrix
algebras with the kernel of the path representation. A simple module killed by this kernel is
therefore the space of exactly one block, and restriction to one strand fewer of the space of a
diagram is the product of those of its predecessors.

## Main results

* `HeckeAlgebraB.Bead.blockHom_surjective`, `HeckeAlgebraB.Bead.blockHom_eq_zero_iff`.
* `HeckeAlgebraB.Bead.existsUnique_label`: a simple module has exactly one label.
* `HeckeAlgebraB.Bead.exists_restriction`: restriction to one strand fewer.
-/

open scoped Matrix

namespace HeckeAlgebraB

namespace Bead

open KazhdanWenzl

variable {k K n : ℕ} [NeZero (k + K)]

/-- All blocks of a level, as one map. -/
noncomputable def blockHom (hl : 3 ≤ k + K) (n : ℕ) :
    HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n →ₐ[ℂ]
      ∀ μ : Alc k (k + K) n,
        Matrix (Fin (Fintype.card (Fiber μ))) (Fin (Fintype.card (Fiber μ))) ℂ :=
  AlgHom.pi fun μ => finRep hl μ

/-- The blocks of a level are jointly surjective. -/
theorem blockHom_surjective (hl : 3 ≤ k + K) (hk : 2 ≤ k) (hK : 0 < K) :
    Function.Surjective (blockHom (k := k) (K := K) hl n) := fun M => by
  obtain ⟨x, hx⟩ := blocks_surjective hl hk hK fun μ : Alc k (k + K) n =>
    (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Fiber μ))).symm (M μ)
  refine ⟨x, funext fun μ => ?_⟩
  change Matrix.reindexAlgEquiv ℂ ℂ _ (blockRep hl μ x) = M μ
  rw [hx, AlgEquiv.apply_symm_apply]

/-- The common kernel of the blocks is that of the path representation. -/
theorem blockHom_eq_zero_iff (hl : 3 ≤ k + K) (hk : 2 ≤ k)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    blockHom hl n x = 0 ↔ rep hl k n x = 0 := by
  rw [rep_eq_zero_iff hl hk, funext_iff]
  refine forall_congr' fun μ => ?_
  exact map_eq_zero_iff (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Fiber μ)))
    (AlgEquiv.injective _) (x := blockRep hl μ x)

/-- **A simple module killed by the kernel of the path representation has exactly one label**:
it is the space of exactly one block. -/
theorem existsUnique_label (hl : 3 ≤ k + K) (hk : 2 ≤ k) (hK : 0 < K) (V : Type*)
    [AddCommGroup V] [Module ℂ V] [Module (HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) V]
    [IsScalarTower ℂ (HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) V]
    (hV : IsSimpleModule (HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) V)
    (hann : ∀ x, rep hl k n x = 0 → ∀ v : V, x • v = 0) :
    ∃! μ : Alc k (k + K) n, ∃ e : (Fin (Fintype.card (Fiber μ)) → ℂ) ≃ₗ[ℂ] V,
      ∀ x v, e (finRep hl μ x *ᵥ v) = x • e v := by
  classical
  have hπ := blockHom_surjective (n := n) hl hk hK
  have hker := blockHom_eq_zero_iff (n := n) hl hk
  have hdiff : ∀ x y, blockHom hl n x = blockHom hl n y → ∀ v : V, x • v = y • v :=
    fun x y h v => by
    rw [← sub_eq_zero, ← sub_smul]
    exact hann _ ((hker _).1 (by rw [map_sub, h, sub_self])) v
  let : SMul (∀ μ : Alc k (k + K) n, Matrix (Fin (Fintype.card (Fiber μ)))
      (Fin (Fintype.card (Fiber μ))) ℂ) V := ⟨fun a v => Function.surjInv hπ a • v⟩
  have hsmul : ∀ x (v : V), blockHom hl n x • v = x • v := fun x v =>
    hdiff _ x (Function.surjInv_eq hπ _) v
  let := Function.Surjective.moduleLeft (blockHom hl n).toRingHom hπ hsmul
  have : IsSimpleModule (∀ μ : Alc k (k + K) n, Matrix (Fin (Fintype.card (Fiber μ)))
      (Fin (Fintype.card (Fiber μ))) ℂ) V := by
    obtain ⟨hnt, hsurj⟩ := isSimpleModule_iff_toSpanSingleton_surjective.1 hV
    refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨hnt, fun v hv w => ?_⟩
    obtain ⟨x, hx⟩ := hsurj v hv w
    exact ⟨blockHom hl n x, (hsmul x v).trans hx⟩
  obtain ⟨μ, ⟨e⟩⟩ := exists_labelModule_equiv hk hπ hker hK V
  have he : ∀ x v, e (blockHom hl n x • v) = x • e v := fun x v =>
    (map_smul e _ v).trans (hsmul x _)
  have hlin : ∀ (c : ℂ) (v : LabelModule hk hπ hker μ), e (c • v) = c • e v := fun c v => by
    have h := he (algebraMap ℂ _ c) v
    rwa [AlgHom.commutes, algebraMap_smul, algebraMap_smul] at h
  let e' : (Fin (Fintype.card (Fiber μ)) → ℂ) ≃ₗ[ℂ] V := { e.toAddEquiv with map_smul' := hlin }
  have he' : ∀ x v, e' (finRep hl μ x *ᵥ v) = x • e' v := fun x v => by
    rw [← smul_eq_mulVec hk hπ hker μ x v]
    exact he x v
  refine ⟨μ, ⟨e', he'⟩, fun ν hν => ?_⟩
  obtain ⟨e₂, he₂⟩ := hν
  by_contra hne
  obtain ⟨x, hx⟩ := hπ (Pi.single ν 1)
  have hν1 : finRep hl ν x = 1 := (congrFun hx _).trans (Pi.single_eq_same _ _)
  have hμ0 : finRep hl μ x = 0 := (congrFun hx _).trans (Pi.single_eq_of_ne (Ne.symm hne) _)
  have := nonempty_fiber hk hK ν
  let v : Fin (Fintype.card (Fiber ν)) → ℂ := fun _ => 1
  have h := he₂ x v
  rw [hν1, Matrix.one_mulVec, ← e'.apply_symm_apply (e₂ v), ← he', hμ0, Matrix.zero_mulVec,
    map_zero, e'.apply_symm_apply] at h
  exact one_ne_zero (congrFun (e₂.map_eq_zero_iff.1 h) ⟨0, Fintype.card_pos⟩)

/-- **Restriction to one strand fewer**: the space of the block of a diagram is the product of
those of its predecessors. -/
theorem exists_restriction (hl : 3 ≤ k + K) (hk : 2 ≤ k) (hK : 0 < K)
    (ν : Alc k (k + K) (n + 1)) :
    ∃ e : (Fin (Fintype.card (Fiber ν)) → ℂ) ≃ₗ[ℂ]
        (Π μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν},
          Fin (Fintype.card (Fiber μ.1)) → ℂ),
      ∀ x v μ, e (finRep hl ν (incl _ _ (Nat.le_succ n) x) *ᵥ v) μ =
        finRep hl μ.1 x *ᵥ e v μ := by
  have hπ := blockHom_surjective (n := n) hl hk hK
  have hπ' := blockHom_surjective (n := n + 1) hl hk hK
  have hker := blockHom_eq_zero_iff (n := n) hl hk
  have hker' := blockHom_eq_zero_iff (n := n + 1) hl hk
  obtain ⟨e₀, he₀⟩ := exists_branch hk hπ hker hπ' hker' ν
  refine ⟨e₀.symm, fun x v μ => ?_⟩
  have h : ∀ w : LabelModule hk hπ' hker' ν,
      e₀.symm (blockHom hl (n + 1) (incl _ _ (Nat.le_succ n) x) • w) =
        blockHom hl n x • e₀.symm w := fun w => by
    rw [LinearEquiv.symm_apply_eq, he₀, e₀.apply_symm_apply]
  exact (congrFun ((congrArg e₀.symm (smul_eq_mulVec hk hπ' hker' ν _ v).symm).trans (h v)) μ).trans
    (smul_eq_mulVec hk hπ hker μ.1 x _)

end Bead

end HeckeAlgebraB
