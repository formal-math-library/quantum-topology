import Canon.Lemmas.InfinityCat.Filtered.LeftLifting

/-!
# Triangles lift along left fibrations

A family of triangles lifts along a left fibration from lifts of the two edges at its middle
vertex.

## Main results

* `SSet.leftFibrations.exists_triangle_lift_one`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace SSet

variable {K Y B : SSet.{u}} {q : Y ⟶ B}

/-- A left fibration lifts a family of triangles from lifts of the edges at its middle vertex. -/
theorem leftFibrations.exists_triangle_lift_one (hq : leftFibrations q) (G : K ⊗ Δ[2] ⟶ B)
    (H₂ H₀ : K ⊗ Δ[1] ⟶ Y) (h₂ : H₂ ≫ q = (K ◁ stdSimplex.δ 2) ≫ G)
    (h₀ : H₀ ≫ q = (K ◁ stdSimplex.δ 0) ≫ G) (h : ι₁ ≫ H₂ = ι₀ ≫ H₀) :
    ∃ L : K ⊗ Δ[2] ⟶ Y, L ≫ q = G ∧ (K ◁ stdSimplex.δ 2) ≫ L = H₂ ∧
      (K ◁ stdSimplex.δ 0) ≫ L = H₀ := by
  have sqB := horn₂₁.isPushout.{u}.map (tensorLeft K)
  have sqA := horn₂₁.isPushout.{u}.map (tensorLeft ((⊥ : K.Subcomplex) : SSet.{u}))
  have hδ₀ : (K ◁ stdSimplex.δ (0 : Fin 2)) = fst K Δ[0] ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, stdSimplex.δ_zero_eq_const,
      comp_const]
  have hδ₁ : (K ◁ stdSimplex.δ (1 : Fin 2)) = fst K Δ[0] ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const, stdSimplex.δ_one_eq_const,
      comp_const]
  let v : K ⊗ (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ Y := sqB.desc H₂ H₀ (by
    change (K ◁ _) ≫ H₂ = (K ◁ _) ≫ H₀
    rw [hδ₀, hδ₁, Category.assoc, Category.assoc, h])
  have hv₂ : (K ◁ horn₂₁.ι₀₁) ≫ v = H₂ := sqB.inl_desc _ _ _
  have hv₀ : (K ◁ horn₂₁.ι₁₂) ≫ v = H₀ := sqB.inr_desc _ _ _
  obtain ⟨L, hL, -, hLv⟩ := hq.exists_lift_pushoutProduct (⊥ : K.Subcomplex).ι Λ[2, (1 : Fin 3)].ι
    (leftAnodyne_pushoutObjObjι _
      (leftHornInclusions_le_leftAnodyne _ (leftHornInclusions.intro (1 : Fin 3) (by decide))))
    G ((⊥ : K.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ ι₀ ≫ H₂) v
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim)
    (by
      apply sqB.hom_ext
      · change (K ◁ horn₂₁.ι₀₁) ≫ v ≫ q = (K ◁ horn₂₁.ι₀₁) ≫ (K ◁ Λ[2, 1].ι) ≫ G
        rw [reassoc_of% hv₂, h₂, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]
      · change (K ◁ horn₂₁.ι₁₂) ≫ v ≫ q = (K ◁ horn₂₁.ι₁₂) ≫ (K ◁ Λ[2, 1].ι) ≫ G
        rw [reassoc_of% hv₀, h₀, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι])
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim)
  refine ⟨L, hL, ?_, ?_⟩
  · conv_rhs => rw [← hv₂, ← hLv, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]
  · conv_rhs => rw [← hv₀, ← hLv, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]

end SSet
