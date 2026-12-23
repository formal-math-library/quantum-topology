import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.QuantumGroup.CompactMatrix
import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup

/-!
# Compact matrix quantum groups are compact quantum groups

The comultiplication of a compact matrix quantum group is coassociative and has the two
cancellation properties.
-/

noncomputable section

open scoped CStarAlgebra
open CStarMinTensor QuantumHaar CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {n : ℕ} (G : CompactMatrixQuantumGroup.{u} n)

/-- The fundamental matrix is a unitary corepresentation. -/
theorem isUnitaryCorepMatrix_fund : IsUnitaryCorepMatrix G.comul G.fund :=
  ⟨G.fund_mem_unitary, G.comul_fund⟩

/-- The comultiplication of a compact matrix quantum group is coassociative. -/
theorem coassoc_comul (a : G.carrier) :
    assoc _ _ _ (mapLeft G.comul _ (G.comul a)) = mapRight _ G.comul (G.comul a) := by
  let f : G.carrier →⋆ₐ[ℂ] CStarMinTensor G.carrier (CStarMinTensor G.carrier G.carrier) :=
    (assocHom _ _ _).comp ((mapLeft G.comul _).comp G.comul)
  let g := (mapRight G.carrier G.comul).comp G.comul
  refine congrFun (Continuous.ext_on G.dense_adjoin (map_continuous f) (map_continuous g)
    (StarAlgHom.adjoin_le_equalizer f g ?_)) a
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change assocHom _ _ _ (mapLeft G.comul _ (G.comul (G.fund i j))) =
    mapRight _ G.comul (G.comul (G.fund i j))
  simp only [G.comul_fund, map_sum, mapLeft_tmul, mapRight_tmul]
  simp only [tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => assocHom_tmul _ _ _

/-- The change of side in a cancellation property. -/
theorem dense_span_comul_mul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (f g : A →⋆ₐ[ℂ] B)
    (h : Dense (Submodule.span ℂ (Set.range fun p : A × A => g p.1 * f p.2) : Set B)) :
    Dense (Submodule.span ℂ (Set.range fun p : A × A => f p.1 * g p.2) : Set B) := by
  refine (h.preimage (starₗᵢ ℂ : B ≃ₗᵢ⋆[ℂ] B).toHomeomorph.isOpenMap).mono fun x hx => ?_
  rw [← star_star x]
  refine Submodule.span_induction (p := fun y _ => star y ∈
    Submodule.span ℂ (Set.range fun p : A × A => f p.1 * g p.2)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.subset_span ⟨(star b, star a), by
      simp only [star_mul, StarHomClass.map_star f, StarHomClass.map_star g]⟩
  · simp
  · intro y z _ _ hy hz
    rw [star_add]
    exact add_mem hy hz
  · intro c y _ hy
    rw [star_smul]
    exact Submodule.smul_mem _ _ hy

/-- The underlying compact quantum group of a compact matrix quantum group. -/
theorem isCompactQuantumGroup_comul : IsCompactQuantumGroup G.comul :=
  have hu : IsUnit G.fund := Unitary.isUnit_coe (U := ⟨_, G.fund_mem_unitary⟩)
  have hbar := isUnit_map_star_of_transpose G.isUnit_transpose
  ⟨G.nontrivial, coassoc_comul G,
    dense_span_comul_mul G.comul (inl _ _)
      (dense_span_inl_mul_comul G.comul_fund hu hbar G.dense_adjoin),
    dense_span_comul_mul G.comul (inr _ _)
      (dense_span_inr_mul_comul G.comul_fund hu hbar G.dense_adjoin)⟩

end Published.CompactQuantumGroup

end
