import Canon.Lemmas.Checks.CompactQuantumGroup.MultiplierExtension
import Canon.Lemmas.Links.CompactQuantumGroup.RegularCoefficient

/-!
# The right regular corepresentation is a corepresentation

Let `V` be the right regular corepresentation of a compact quantum group `(A, Δ)`, so that
`V (Λ a ⊗ 1) = (Λ ⊗ id) (Δ a)`. By coassociativity `(id ⊗ Δ) V` and `V₁₂ V₁₃` agree on the columns
at the vectors `Λ a`, so they are equal.

## Main results

* `Published.CompactQuantumGroup.IsHaarGNSMap.isUnitaryCorepresentation`: `V` is a corepresentation.
-/

noncomputable section

open CompactMatrixQuantumGroup CStarMinTensor InnerProductSpace MultiplierAlgebra QuantumCorep
open StandardForms.CompactQuantumGroup Checks.MultiplierExtension Published.Links.RegularUnitary

universe u

namespace Published

open CompactQuantumGroup

variable {A B C H : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Links.RegularUnitary

/-- The map `a ⊗ b ↦ |π a Ω⟩⟨x| ⊗ b` is natural in the second leg. -/
theorem mapCompactHom_ket (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω x : H) (φ : B →⋆ₐ[ℂ] C)
    (z : CStarMinTensor A B) :
    mapCompactHom H φ (ket π Ω x z) = ket π Ω x (mapRight A φ z) := by
  let P : CStarMinTensor (H →L[ℂ] H) B →L[ℂ] CStarMinTensor (H →L[ℂ] H) C := homCLM (mapRight _ φ)
  refine Subtype.ext (DFunLike.congr_fun (CStarMinTensor.clm_ext
    (S := P.comp ((compactSubmodule H B).subtypeL.comp (ket π Ω x)))
    (T := ((compactSubmodule H C).subtypeL.comp (ket π Ω x)).comp (homCLM (mapRight A φ)))
    fun a b => ?_) z)
  change mapRight _ φ (ket π Ω x (tmul a b) : CStarMinTensor (H →L[ℂ] H) B) =
    (ket π Ω x (mapRight A φ (tmul a b)) : CStarMinTensor (H →L[ℂ] H) C)
  rw [mapRight_tmul, ket_tmul, ket_tmul, coe_rankOneTmul, coe_rankOneTmul, mapRight_tmul]

/-- The tensor `w ⊗ b` of three legs, as a product. -/
theorem assoc_tmul_eq (w : CStarMinTensor A A) (b : A) :
    assoc A A A (tmul w b) = mapRight A (inl A A) w * tmul 1 (inr A A b) := by
  have h : (assocHom A A A).comp (inl (CStarMinTensor A A) A) = mapRight A (inl A A) :=
    starAlgHom_ext_tmul fun x y => by
      rw [StarAlgHom.comp_apply, inl_apply, assocHom_tmul, mapRight_tmul, inl_apply]
  have h1 : assocHom A A A (tmul w 1) = mapRight A (inl A A) w := DFunLike.congr_fun h w
  have h2 : assocHom A A A (tmul 1 b) = tmul 1 (inr A A b) := by
    rw [← tmul_one_one (A := A) (B := A), assocHom_tmul, inr_apply]
  rw [← h1, ← h2, ← map_mul, tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- A multiplier `v` with `v (π a Ω ⊗ 1) = (π · Ω ⊗ id) (Δ a)` for a cyclic unit vector `Ω`
satisfies `(id ⊗ Δ) v = v₁₂ v₁₃`. -/
theorem extend_eq_mul {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hd : DenseRange fun a => π a Ω) {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    (hΔ : ∀ a, assoc A A A (mapLeft Δ A (Δ a)) = mapRight A Δ (Δ a))
    {v : 𝓜(ℂ, compactTensor H A)}
    (hv : ∀ a, v.fst (rankOneTmul (π a Ω) Ω 1) = ket π Ω Ω (Δ a)) :
    extend H Δ v = extend H (inl A A) v * extend H (inr A A) v := by
  have hx : ∀ (φ : A →⋆ₐ[ℂ] CStarMinTensor A A) x,
      mapCompactHom H φ (rankOneTmul x Ω 1) = rankOneTmul x Ω 1 := fun φ x =>
    Subtype.ext ((mapRight_tmul _ φ _ _).trans (by rw [map_one]; rfl))
  have he : ∀ (φ : A →⋆ₐ[ℂ] CStarMinTensor A A) a,
      (extend H φ v).fst (rankOneTmul (π a Ω) Ω 1) = ket π Ω Ω (mapRight A φ (Δ a)) := fun φ a => by
    rw [← hx φ, ← mapCompactHom_ket, ← hv]
    exact (isMultiplierExtension_iff.2 rfl _).1
  have key : ∀ z, (extend H (inl A A) v).fst (ket π Ω Ω (mapRight A (inr A A) z)) =
      ket π Ω Ω (assoc A A A (mapLeft Δ A z)) := fun z => by
    refine DFunLike.congr_fun (CStarMinTensor.clm_ext
      (S := (extend H (inl A A) v).fst.comp ((ket π Ω Ω).comp (homCLM (mapRight A (inr A A)))))
      (T := (ket π Ω Ω).comp ((homCLM (assocHom A A A)).comp (homCLM (mapLeft Δ A))))
      fun a b => ?_) z
    change (extend H (inl A A) v).fst (ket π Ω Ω (mapRight A (inr A A) (tmul a b))) =
      ket π Ω Ω (assoc A A A (mapLeft Δ A (tmul a b)))
    rw [mapRight_tmul, ket_tmul, rankOneTmul_eq_mul hΩ, DoubleCentralizer.fst_mul_right, he,
      ket_mul π Ω hΩ, mapLeft_tmul, assoc_tmul_eq]
  refine ext_of_denseRange hd hΩ fun a => ?_
  rw [he, DoubleCentralizer.mul_fst, mul_apply_eq_comp, he, key, hΔ]

end Links.RegularUnitary

namespace CompactQuantumGroup.IsHaarGNSMap

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}

/-- The right regular corepresentation is a unitary corepresentation. -/
theorem isUnitaryCorepresentation (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ) :
    IsUnitaryCorepresentation Δ (regularCorepresentation hΔ hΛ) := by
  obtain ⟨hh, π, Ω, hπ, h⟩ := id hΛ
  obtain ⟨hu, hk⟩ := (Links.RegularUnitary.existsUnique_isMatrixCoefficient hΔ hh hπ h).2 _
    (CompactQuantumGroup.existsUnique_isMatrixCoefficient hΔ hΛ).choose_spec.1
  have hΩ : ‖Ω‖ = 1 := by
    rw [← hΛ.norm_map_one, h, map_one, one_apply_eq_self]
  exact isUnitaryCorepresentation_iff.2 ⟨hu, extend_eq_mul hΩ hπ.denseRange hΔ.coassoc hk⟩

end CompactQuantumGroup.IsHaarGNSMap

end Published

end
