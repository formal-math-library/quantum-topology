/-
The Fock spaces of the ghosts at points with new labels.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Fock

/-!
# New labels of the points

A bijection of the labels of the points carries the Fock spaces of the ghosts to one another, with
the actions of functions and one-forms.

## Main definitions

* `FurtherNotions.Ghost.reindex`: the isomorphism of the Fock spaces.
-/

noncomputable section

open FarTopology.ConformalBlocks.Connection (monomialAt)

namespace FurtherNotions.Ghost

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A map of the Fock spaces over a bijection of the labels. -/
theorem exists_reindexMap (σ : ι ≃ κ) : ∃ Ψ : Fock ι →ₗ[ℂ] Fock κ, Ψ (vacuum ι) = vacuum κ ∧
    (∀ f v, Ψ (functionMode f v) = functionMode (f ∘ σ.symm) (Ψ v)) ∧
      ∀ w v, Ψ (formMode w v) = formMode (w ∘ σ.symm) (Ψ v) := by
  classical
  exact exists_fockMap (F := functionModes ∘ₗ LinearMap.funLeft ℂ _ σ.symm)
    (G := formModes ∘ₗ LinearMap.funLeft ℂ _ σ.symm)
    (fun f g => functionMode_mul_functionMode_add _ _) (fun f g => formMode_mul_formMode_add _ _)
    (fun f w => (functionMode_mul_formMode_add _ _).trans
      (congrArg (· • 1) (σ.symm.sum_comp fun i => (f i * w i).coeff (-1))))
    (fun f hf => functionMode_vacuum fun i => hf (σ.symm i))
    fun w hw => formMode_vacuum fun i => hw (σ.symm i)

/-- The map of the Fock spaces over a bijection of the labels. -/
def reindexMap (σ : ι ≃ κ) : Fock ι →ₗ[ℂ] Fock κ :=
  (exists_reindexMap σ).choose

/-- The maps over a bijection and its inverse are inverse to one another. -/
theorem reindexMap_symm_apply (σ : ι ≃ κ) (v : Fock ι) :
    reindexMap σ.symm (reindexMap σ v) = v := by
  classical
  obtain ⟨h₀, hb, hc⟩ := (exists_reindexMap σ).choose_spec
  obtain ⟨h₀', hb', hc'⟩ := (exists_reindexMap σ.symm).choose_spec
  have hσ : ∀ f : ι → LaurentSeries ℂ, (f ∘ σ.symm) ∘ σ = f := fun f =>
    funext fun i => congrArg f (σ.symm_apply_apply i)
  have h : LinearMap.eqLocus (reindexMap σ.symm ∘ₗ reindexMap σ) LinearMap.id = ⊤ := by
    refine eq_top_of_modes ((congrArg _ h₀).trans h₀') (fun i n v hv => ?_) fun i n v hv => ?_
    · rw [← functionMode_monomialAt]
      exact ((congrArg _ (hb _ v)).trans (hb' _ _)).trans (congrArg₂ (functionMode · ·) (hσ _) hv)
    · rw [← sub_add_cancel n 1, ← formMode_monomialAt]
      exact ((congrArg _ (hc _ v)).trans (hc' _ _)).trans (congrArg₂ (formMode · ·) (hσ _) hv)
  exact LinearMap.mem_eqLocus.1 (h.ge Submodule.mem_top)

/-- **The isomorphism of the Fock spaces** over a bijection of the labels of the points. -/
def reindex (σ : ι ≃ κ) : Fock ι ≃ₗ[ℂ] Fock κ :=
  .ofLinearMap (reindexMap σ) (reindexMap σ.symm)
    (LinearMap.ext fun v => reindexMap_symm_apply σ.symm v)
    (LinearMap.ext fun v => reindexMap_symm_apply σ v)

theorem reindex_vacuum (σ : ι ≃ κ) : reindex σ (vacuum ι) = vacuum κ :=
  (exists_reindexMap σ).choose_spec.1

theorem reindex_functionMode (σ : ι ≃ κ) (f : ι → LaurentSeries ℂ) (v : Fock ι) :
    reindex σ (functionMode f v) = functionMode (f ∘ σ.symm) (reindex σ v) :=
  (exists_reindexMap σ).choose_spec.2.1 f v

theorem reindex_formMode (σ : ι ≃ κ) (w : ι → LaurentSeries ℂ) (v : Fock ι) :
    reindex σ (formMode w v) = formMode (w ∘ σ.symm) (reindex σ v) :=
  (exists_reindexMap σ).choose_spec.2.2 w v

theorem reindex_cMode (σ : ι ≃ κ) (i : ι) (n : ℤ) (v : Fock ι) :
    reindex σ (cMode i n v) = cMode (σ i) n (reindex σ v) := by
  classical
  have h : (monomialAt i (n - 1) : ι → LaurentSeries ℂ) ∘ σ.symm = monomialAt (σ i) (n - 1) := by
    funext j
    simp only [Function.comp_apply, monomialAt, Pi.single_apply, Equiv.symm_apply_eq]
  rw [← sub_add_cancel n 1, ← formMode_monomialAt, reindex_formMode, h, formMode_monomialAt]

/-- The image of a product of operators on a vector. -/
theorem reindex_prod_ofFn (σ : ι ≃ κ) {n : ℕ} {A : Fin n → Module.End ℂ (Fock ι)}
    {B : Fin n → Module.End ℂ (Fock κ)} (h : ∀ i v, reindex σ (A i v) = B i (reindex σ v))
    (v : Fock ι) : reindex σ ((List.ofFn A).prod v) = (List.ofFn B).prod (reindex σ v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, h, ih fun i => h _]

end FurtherNotions.Ghost
