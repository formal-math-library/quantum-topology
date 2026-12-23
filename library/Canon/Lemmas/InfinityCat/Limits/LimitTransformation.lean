import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder

/-!
# Transformations at the apex of a limit

A transformation is invertible at the apex of a cone whose images under its two ends are final
cones as soon as it is invertible at the vertices of the diagram.  So a transformation between
functors of stable infinity-categories that preserve pushouts is invertible at the first corner
of a pullback square when it is invertible at the other three.

## Main results

* `InfinityCat.IsFinalCone.isInvertibleEdge_component`: the criterion at a final cone.
* `InfinityCat.isInvertibleEdge_component_of_isPullbackSquare`: the case of pullback squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (cls)

variable {K C D : SSet.{u}}

/-- A transformation is invertible at the apex of a cone with final images if it is invertible
at the diagram. -/
theorem IsFinalCone.isInvertibleEdge_component [Quasicategory D] {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (H : C ⊗ Δ[1] ⟶ D) (hx : ι₀ ≫ h = SSet.const x)
    (h₀ : IsFinalCone (h ≫ ι₀ ≫ H) ((ι₀ ≫ H).app _ x))
    (h₁ : IsFinalCone (h ≫ ι₁ ≫ H) ((ι₁ ≫ H).app _ x))
    (hH : ∀ k : K _⦋0⦌, IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const ((ι₁ ≫ h).app _ k)) (𝟙 Δ[1]) ≫ H)))) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) := by
  let F := ι₀ ≫ H
  let G := ι₁ ≫ H
  let α : Edge (F.app _ x) (G.app _ x) := MapEdge.component H rfl rfl x
  let W : K ⊗ Δ[1] ⟶ D := ((ι₁ ≫ h) ▷ Δ[1]) ≫ H
  have hF₀ : ι₀ ≫ h ≫ F = SSet.const (F.app _ x) := by rw [← Category.assoc, hx, const_comp]
  have hG₀ : ι₀ ≫ h ≫ G = SSet.const (G.app _ x) := by rw [← Category.assoc, hx, const_comp]
  have hα : (ι₀ ▷ Δ[1]) ≫ (h ▷ Δ[1]) ≫ H = constEdge K α := by
    have e : (SSet.const x : K ⟶ C) ▷ Δ[1] =
        snd K Δ[1] ≫ lift (SSet.const x) (𝟙 Δ[1]) := by
      ext : 1 <;> simp
    rw [← comp_whiskerRight_assoc, hx, e, Category.assoc]
    refine congrArg (snd K Δ[1] ≫ ·) ?_
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hW : IsInvertibleTransformation W := fun k => by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_) (hH k)
    rw [← Category.assoc, lift_whiskerRight, const_comp]
  have sq := MapEdge.cls_square ((h ▷ Δ[1]) ≫ H) (f := SSet.const (F.app _ x))
    (g := ι₁ ≫ h ≫ F) (g' := SSet.const (G.app _ x)) (k := ι₁ ≫ h ≫ G)
    (h ≫ F) W (constEdge K α) (h ≫ G) hF₀ rfl
    (by rw [ι₀_comp_assoc, Category.assoc]) (by rw [ι₁_comp_assoc, Category.assoc])
    (ι₀_constEdge α) (ι₁_constEdge α) hG₀ rfl
    (ι₀_comp_assoc _ _) (by rw [← comp_whiskerRight_assoc]) hα (ι₁_comp_assoc _ _)
  have := MapEdge.isIso_cls W
    (f := ι₁ ≫ h ≫ F) (g := ι₁ ≫ h ≫ G) (by rw [ι₀_comp_assoc, Category.assoc])
    (by rw [ι₁_comp_assoc, Category.assoc]) hW
  obtain ⟨γ, hγ⟩ := h₀.exists_constCls_comp_cls_eq hF₀ rfl (cls (h ≫ G) hG₀ rfl ≫ inv (cls W
    (f := ι₁ ≫ h ≫ F) (g := ι₁ ≫ h ≫ G) _ _))
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk α.toTruncated ≫
    Truncated.HomotopyCategory.homMk γ.toTruncated)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk γ.toTruncated ≫
    Truncated.HomotopyCategory.homMk α.toTruncated)
  obtain ⟨sa⟩ := (TwoCells.nonempty_compStruct_iff α γ a).2 ha.symm
  obtain ⟨sb⟩ := (TwoCells.nonempty_compStruct_iff γ α b).2 hb.symm
  have ea := h₀.homMk_eq_of_constCls_comp_eq hF₀ rfl a (Edge.id _)
    ((congrArg (· ≫ cls (h ≫ F) hF₀ rfl) (constCls_comp sa).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (constCls K α ≫ ·) hγ).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv _) sq.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.hom_inv_id _)).trans
            ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
              (congrArg (· ≫ _) (constCls_id K _).symm))))))))))
  have eb := h₁.homMk_eq_of_constCls_comp_eq hG₀ rfl b (Edge.id _)
    ((congrArg (· ≫ cls (h ≫ G) hG₀ rfl) (constCls_comp sb).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (constCls K γ ≫ ·) sq.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hγ).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
            ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
              (congrArg (· ≫ _) (constCls_id K _).symm))))))))))
  refine (MapEdge.isInvertibleTransformation_iff_at H rfl rfl x).2
    ⟨Truncated.HomotopyCategory.homMk γ.toTruncated, ?_, ?_⟩
  · exact ha.symm.trans (ea.trans (Truncated.HomotopyCategory.homMk_id _))
  · exact hb.symm.trans (eb.trans (Truncated.HomotopyCategory.homMk_id _))

variable {X : SSet.{u}}

/-- A vertex of the source of the collapse of a square lies at one of the last three corners. -/
theorem cospanCollapse_vertex_ne (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    ∃ a b : Fin 2, (a, b) ≠ (0, 0) ∧
      (ι₁ ≫ cospanCollapse).app _ k = (unitSquareVertex a b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) := by
  obtain h | h | h : k.1 0 = (0 : Fin 3) ∨ k.1 0 = 1 ∨ k.1 0 = 2 :=
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) _
  · refine ⟨1, 0, by decide, ?_⟩
    obtain rfl : k = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0) :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
    refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      ι₀₂_cospanCollapse).trans ?_
    exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · refine ⟨0, 1, by decide, ?_⟩
    obtain rfl : k = horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0) :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
    refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      ι₁₂_cospanCollapse).trans ?_
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl
  · refine ⟨1, 1, by decide, ?_⟩
    obtain rfl : k = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1) :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
    refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1))
      ι₀₂_cospanCollapse).trans ?_
    exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- **A transformation between functors preserving pushouts is invertible at the first corner of a
pullback square** if it is invertible at the other three. -/
theorem isInvertibleEdge_component_of_isPullbackSquare [Quasicategory C] [Quasicategory X]
    (hC : IsStableCategory C) (hX : IsStableCategory X) (H : C ⊗ Δ[1] ⟶ X)
    (h₀ : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (ι₀ ≫ H))
    (h₁ : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (ι₁ ≫ H))
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hinv : ∀ a b : Fin 2, (a, b) ≠ (0, 0) → IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (z.app _ (unitSquareVertex a b))) (𝟙 Δ[1]) ≫ H)))) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (z.app _ (unitSquareVertex 0 0))) (𝟙 Δ[1]) ≫ H))) := by
  have hp := (isPullbackSquare_iff_isPushoutSquare_of_stable hC z).1 hz
  have himage : ∀ F : C ⟶ X, PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F →
      IsFinalCone ((cospanCollapse ≫ z) ≫ F) (F.app _ (z.app _ (unitSquareVertex 0 0))) :=
    fun F hF => by
      rw [Category.assoc]
      exact (isPullbackSquare_iff_isFinalCone (z := z ≫ F)).1
        ((isPullbackSquare_iff_isPushoutSquare_of_stable hX _).2
          (isPushoutSquare_comp_of_preserves hF hp))
  refine IsFinalCone.isInvertibleEdge_component H (h := cospanCollapse ≫ z) ?_ (himage _ h₀)
    (himage _ h₁) fun k => ?_
  · rw [← Category.assoc]
    exact ι₀_cospanCollapse_comp z
  · obtain ⟨a, b, hab, hk⟩ := cospanCollapse_vertex_ne k
    have e : (ι₁ ≫ cospanCollapse ≫ z).app _ k = z.app _ (unitSquareVertex a b) :=
      congrArg (z.app _) hk
    rw [e]
    exact hinv a b hab

end InfinityCat
