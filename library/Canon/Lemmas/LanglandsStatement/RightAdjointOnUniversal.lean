import Canon.Lemmas.InfinityCat.UniversalArrowTranspose
import Canon.Lemmas.LanglandsTheory.RightAdjointUnique

/-!
# Left adjoints of values of a right adjoint

Let `Γ` give the values of a right adjoint of `h` at the values of `r`, so that maps `V ⟶ Γ y` are
maps `h V ⟶ r y`.  A functor `T` is left adjoint to `Γ` exactly when `T V` is the universal object
with a map `h V ⟶ r (T V)`, naturally in `V`.

## Main results

* `LanglandsStatement.isLeftAdjoint_iff_exists_universal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsStatement

/-- **Left adjoints of values of a right adjoint.**  Let `Γ` give the values of a right adjoint of
`h` at the values of `r`.  A functor `T` is left adjoint to `Γ` exactly when there is a natural map
`h V ⟶ r (T V)` that is universal for every `V`. -/
theorem isLeftAdjoint_iff_exists_universal {X C E : SSet.{u}} [Quasicategory X] [Quasicategory C]
    [Quasicategory E] {h : X ⟶ E} {r : C ⟶ E} {Γ : C ⟶ X} (hΓ : IsRightAdjointOn h r Γ)
    (T : X ⟶ C) :
    IsLeftAdjoint T Γ ↔ ∃ θ : X ⊗ Δ[1] ⟶ E, ι₀ ≫ θ = h ∧ ι₁ ≫ θ = T ≫ r ∧
      ∀ V, ∃ e : Edge (h.app _ V) (r.app _ (T.app _ V)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const V) (𝟙 Δ[1]) ≫ θ) ∧ IsUniversalArrow r e := by
  obtain ⟨s, rfl, rfl, hs⟩ := LanglandsTheory.exists_isFinalOver_of_isRightAdjointOn hΓ
  let ε := arrowsFrom.homotopy s
  have ε₀ : ι₀ ≫ ε = (s ≫ arrowsFrom.base h) ≫ h := arrowsFrom.ι₀_homotopy s
  have ε₁ : ι₁ ≫ ε = s ≫ arrowsFrom.π h := arrowsFrom.ι₁_homotopy s
  have b₀ : ι₀ ≫ (T ▷ Δ[1]) ≫ ε = (T ≫ s ≫ arrowsFrom.base h) ≫ h := by
    rw [ι₀_comp_assoc, ε₀]
    simp only [Category.assoc]
  have b₁ : ι₁ ≫ (T ▷ Δ[1]) ≫ ε = T ≫ s ≫ arrowsFrom.π h := by rw [ι₁_comp_assoc, ε₁]
  have comp : ∀ {u : X ⊗ Δ[1] ⟶ X} {θ : X ⊗ Δ[1] ⟶ E} (u₀ : ι₀ ≫ u = 𝟙 X)
      (u₁ : ι₁ ≫ u = T ≫ s ≫ arrowsFrom.base h) (a₀ : ι₀ ≫ u ≫ h = h)
      (a₁ : ι₁ ≫ u ≫ h = (T ≫ s ≫ arrowsFrom.base h) ≫ h) (θ₀ : ι₀ ≫ θ = h)
      (θ₁ : ι₁ ≫ θ = T ≫ s ≫ arrowsFrom.π h),
      MapEdge.cls (u ≫ h) a₀ a₁ ≫ MapEdge.cls ((T ▷ Δ[1]) ≫ ε) b₀ b₁ = MapEdge.cls θ θ₀ θ₁ →
      ∀ V, IsUniversalArrow (s ≫ arrowsFrom.base h) (d := T.app _ V) (MapEdge.component u u₀ u₁ V) ↔
        IsUniversalArrow (s ≫ arrowsFrom.π h) (d := T.app _ V) (MapEdge.component θ θ₀ θ₁ V) := by
    intro u θ u₀ u₁ a₀ a₁ θ₀ θ₁ hθ V
    obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hθ
    obtain ⟨st⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀)
      (b₁ := b₁) (c₀ := θ₀) (c₁ := θ₁) σ₂ σ₀ σ₁ V
    refine isUniversalArrow_iff_transpose hs rfl rfl rfl ε₀ ε₁ (st.ofEq ?_ ?_ rfl)
    · exact SSet.yonedaEquiv_comp (lift (SSet.const V) (𝟙 Δ[1]) ≫ u) h
    · change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [lift_whiskerRight_assoc, const_comp]
  refine ⟨fun ⟨u, u₀, u₁, hu⟩ => ?_, fun ⟨θ, θ₀, θ₁, hθ⟩ => ?_⟩
  · have a₀ : ι₀ ≫ u ≫ h = h := by rw [← Category.assoc, u₀, Category.id_comp]
    have a₁ : ι₁ ≫ u ≫ h = (T ≫ s ≫ arrowsFrom.base h) ≫ h := by rw [← Category.assoc, u₁]
    obtain ⟨θ, θ₀, θ₁, hθ⟩ := MapEdge.exists_cls_eq
      (MapEdge.cls (u ≫ h) a₀ a₁ ≫ MapEdge.cls ((T ▷ Δ[1]) ≫ ε) b₀ b₁)
    refine ⟨θ, θ₀, θ₁, fun V => ⟨MapEdge.component θ θ₀ θ₁ V, rfl, ?_⟩⟩
    obtain ⟨e, he, hu⟩ := hu V
    obtain rfl : e = MapEdge.component u u₀ u₁ V := Edge.ext he
    exact (comp u₀ u₁ a₀ a₁ θ₀ θ₁ hθ.symm V).1 hu
  · obtain ⟨u, u₀, u₁, a₀, a₁, hu⟩ := arrowsFrom.exists_cls_comp_eq (s := T ≫ s)
      (fun V => hs (T.app _ V)) (Category.id_comp h) (Category.assoc _ _ _) rfl
      (Category.assoc _ _ _) (arrowsFrom.homotopy_comp T s) b₀ b₁ θ₀ θ₁
    refine ⟨u, u₀, u₁, fun V => ⟨MapEdge.component u u₀ u₁ V, rfl, ?_⟩⟩
    obtain ⟨e, he, hθ⟩ := hθ V
    obtain rfl : e = MapEdge.component θ θ₀ θ₁ V := Edge.ext he
    exact (comp u₀ u₁ a₀ a₁ θ₀ θ₁ hu V).2 hθ

end LanglandsStatement

end
