/-
The Verlinde numbers of a Cartan datum with its index set relabelled.
-/
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.Relabel
import Canon.Lemmas.Verlinde.Numbers

/-!
# Verlinde numbers and relabelling

The highest root, the weights of a level and the Verlinde numbers of a Cartan datum do not depend on
the names of the indices.

## Main results

* `QuantumGroup.CartanDatum.IsRelabelled.verlindeNumber_eq`
-/

namespace QuantumGroup.CartanDatum

variable {I J : Type*} {C : CartanDatum I} {C' : CartanDatum J} {e : J ≃ I}

/-- The greatest element of a set with renamed coordinates. -/
theorem greatestRoot_image_comp (e : J ≃ I) (S : Set (I → ℤ)) :
    greatestRoot ((fun β : I → ℤ ↦ β ∘ e) '' S) = greatestRoot S ∘ e := by
  have hle (β γ : I → ℤ) : β ∘ e ≤ γ ∘ e ↔ β ≤ γ :=
    (e.surjective.forall (p := fun i ↦ β i ≤ γ i)).symm
  by_cases h : ∃ θ, IsGreatest S θ
  · obtain ⟨θ, hθ⟩ := h
    rw [greatestRoot_eq_of_isGreatest hθ]
    refine greatestRoot_eq_of_isGreatest ⟨⟨θ, hθ.1, rfl⟩, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    exact (hle β θ).2 (hθ.2 hβ)
  · rw [greatestRoot_eq_zero h, greatestRoot_eq_zero, Pi.zero_comp]
    rintro ⟨_, ⟨θ, hθ, rfl⟩, hmax⟩
    exact h ⟨θ, hθ, fun β hβ ↦ (hle β θ).1 (hmax ⟨β, hβ, rfl⟩)⟩

namespace IsRelabelled

variable [Fintype I] [Fintype J] (h : IsRelabelled C C' e)
include h

/-- The pairings of roots and weights agree. -/
theorem form_comp (β x : I → ℤ) : C'.form (β ∘ e) (x ∘ e) = C.form β x := by
  simp only [form, Function.comp_apply, h.d_eq]
  exact Equiv.sum_comp e fun i ↦ β i * (C.d i * x i)

/-- The highest root of the renamed datum. -/
theorem highestRoot_eq : C'.highestRoot = C.highestRoot ∘ e := by
  rw [highestRoot, h.roots_eq, greatestRoot_image_comp, highestRoot]

/-- The pairings with the highest coroot agree. -/
theorem corootPairing_highestRoot (x : I → ℤ) :
    C'.corootPairing C'.highestRoot (x ∘ e) = C.corootPairing C.highestRoot x := by
  rw [corootPairing, corootPairing, h.highestRoot_eq, h.form_comp, h.rootNorm_comp]

/-- The dual Coxeter numbers agree. -/
theorem dualCoxeterNumber_eq : C'.dualCoxeterNumber = C.dualCoxeterNumber :=
  congrArg (fun z : ℤ ↦ z.toNat + 1) (h.corootPairing_highestRoot C.rho)

/-- The positive roots correspond. -/
theorem comp_mem_positiveRoots {β : I → ℤ} : β ∘ e ∈ C'.positiveRoots ↔ β ∈ C.positiveRoots := by
  rw [positiveRoots, h.roots_eq]
  exact and_congr (e.surjective.injective_comp_right.mem_set_image)
    (e.surjective.forall (p := fun i ↦ 0 ≤ β i)).symm

/-- The weights of a level correspond. -/
theorem comp_mem_levelWeights {k : ℕ} {x : I → ℤ} :
    x ∘ e ∈ C'.levelWeights k ↔ x ∈ C.levelWeights k := by
  refine and_congr ⟨h.symm.isFiniteType, h.isFiniteType⟩
    (and_congr ⟨h.symm.isIndecomposable, h.isIndecomposable⟩ (and_congr ?_ ?_))
  · exact (e.surjective.forall (p := fun i ↦ 0 ≤ x i)).symm
  · rw [h.corootPairing_highestRoot]

variable [DecidableEq I] [DecidableEq J]

/-- The traces of the projectors agree. -/
theorem projectorTrace_comp (k : ℕ) (σ : I → ℤ) :
    Verlinde.projectorTrace C' k (σ ∘ e) = Verlinde.projectorTrace C k σ := by
  have hθ : C'.rootNorm C'.highestRoot = C.rootNorm C.highestRoot := by
    rw [h.highestRoot_eq, h.rootNorm_comp]
  have hρ (β : I → ℤ) : C'.form (β ∘ e) (σ ∘ e + C'.rho) = C.form β (σ + C.rho) :=
    h.form_comp β (σ + C.rho)
  unfold Verlinde.projectorTrace
  rw [hθ, h.dualCoxeterNumber_eq, Fintype.card_congr e, h.cartan_eq_submatrix,
    Matrix.det_submatrix_equiv_self]
  congr 1
  · rw [← finprod_comp_equiv (e.symm.arrowCongr (.refl ℤ))]
    exact finprod_congr fun β ↦ finprod_congr_Prop (propext h.comp_mem_positiveRoots) fun _ ↦
      by rw [← hρ]; rfl
  · simp only [h.d_eq]
    rw [Equiv.prod_comp e fun i ↦ (C.rootNorm C.highestRoot : ℝ) / (2 * C.d i)]

/-- **Renaming the indices does not change the Verlinde numbers.** -/
theorem verlindeNumber_eq (k g : ℕ) : Verlinde.number C' k g = Verlinde.number C k g := by
  have hE (σ : I → ℤ) : σ ∈ Verlinde.levelWeights C k ↔
      e.symm.arrowCongr (.refl ℤ) σ ∈ Verlinde.levelWeights C' k := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, Verlinde.LevelWeights.coe_eq,
      Verlinde.LevelWeights.coe_eq]
    exact h.comp_mem_levelWeights.symm
  rw [Verlinde.LevelWeights.number_eq_sum, Verlinde.LevelWeights.number_eq_sum]
  refine (Fintype.sum_equiv ((e.symm.arrowCongr (.refl ℤ)).subtypeEquiv hE) _ _ fun σ ↦ ?_).symm
  rw [← h.projectorTrace_comp]
  rfl

end IsRelabelled

end QuantumGroup.CartanDatum
