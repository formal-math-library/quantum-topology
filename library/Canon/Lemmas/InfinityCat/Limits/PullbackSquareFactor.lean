import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Exact sequences of morphisms from a pullback square

In the homotopy category of a quasicategory a pullback square is a weak pullback: two morphisms
into the upper right and lower left corners whose composites to the lower right corner agree come
from one morphism into the upper left corner.  When the lower left corner is a zero object this
says that for every object `x` the sequence of morphisms out of `x` into the upper left, upper
right and lower right corners is exact in the middle.

## Main results

* `InfinityCat.IsFinalCone.exists_edge_comp_legs_eq`: a cone factors through a final one, legwise
  in the homotopy category.
* `InfinityCat.exists_comp_top_eq_and_comp_left_eq`: the weak pullback property.
* `InfinityCat.exists_comp_top_eq_iff`: exactness at the upper right corner.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (cls component)
open Truncated.HomotopyCategory (homMk)

variable {K C : SSet.{u}} [Quasicategory C] {p : K ⟶ C}

/-- A cone over the diagram of a final cone factors through it in the homotopy category, leg by
leg. -/
theorem IsFinalCone.exists_edge_comp_legs_eq {h d : K ⊗ Δ[1] ⟶ C} {x z : C _⦋0⦌}
    (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = p)
    (d₀ : ι₀ ≫ d = SSet.const z) (d₁ : ι₁ ≫ d = p) :
    ∃ u : Edge z x, ∀ (k : K _⦋0⦌) (w : C _⦋0⦌) (a : Edge x w) (b : Edge z w),
      a.edge = (component h h₀ h₁ k).edge → b.edge = (component d d₀ d₁ k).edge →
      homMk u.toTruncated ≫ homMk a.toTruncated = homMk b.toTruncated := by
  obtain ⟨u, hu⟩ := hh.exists_constCls_comp_cls_eq h₀ h₁ (cls d d₀ d₁)
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu
  refine ⟨u, fun k w a b ha hb => ?_⟩
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := ι₀_constEdge u)
    (a₁ := ι₁_constEdge u) (b₀ := h₀) (b₁ := h₁) (c₀ := d₀) (c₁ := d₁) s₂ s₀ s₁ k
  refine (TwoCells.nonempty_compStruct_iff u a b).1 ⟨t.ofEq ?_ ha.symm hb.symm⟩
  change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ constEdge K u) = u.edge
  rw [constEdge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

variable {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

omit [Quasicategory C] in
/-- The leg of the collapsed cone of a square at the source of the right edge is the upper edge. -/
theorem component_cospanCollapse_top (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.yonedaEquiv (lift (SSet.const (horn₂₂.ι₀₂.{u}.app _ (stdSimplex.obj₀Equiv.symm 0)))
      (𝟙 Δ[1]) ≫ cospanCollapse ≫ z) = ((unitSquareEdge 0 0 1 0).map z).edge := by
  have e : lift (SSet.const (horn₂₂.ι₀₂.{u}.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ horn₂₂.ι₀₂ ▷ Δ[1] := by
    rw [lift_whiskerRight, SSet.const_comp]
  rw [e, Category.assoc, ← Category.assoc (horn₂₂.ι₀₂ ▷ _), ι₀₂_cospanCollapse,
    ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

omit [Quasicategory C] in
/-- The leg of the collapsed cone of a square at the source of the lower edge is the left edge. -/
theorem component_cospanCollapse_left (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.yonedaEquiv (lift (SSet.const (horn₂₂.ι₁₂.{u}.app _ (stdSimplex.obj₀Equiv.symm 0)))
      (𝟙 Δ[1]) ≫ cospanCollapse ≫ z) = ((unitSquareEdge 0 0 0 1).map z).edge := by
  have e : lift (SSet.const (horn₂₂.ι₁₂.{u}.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ horn₂₂.ι₁₂ ▷ Δ[1] := by
    rw [lift_whiskerRight, SSet.const_comp]
  rw [e, Category.assoc, ← Category.assoc (horn₂₂.ι₁₂ ▷ _), ι₁₂_cospanCollapse,
    ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- **A pullback square is a weak pullback in the homotopy category.** -/
theorem exists_comp_top_eq_and_comp_left_eq
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x : C _⦋0⦌} (a : hoObj x ⟶ hoObj (z.app _ (unitSquareVertex 1 0)))
    (b : hoObj x ⟶ hoObj (z.app _ (unitSquareVertex 0 1)))
    (hab : a ≫ homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated =
      b ≫ homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated) :
    ∃ h : hoObj x ⟶ hoObj (z.app _ (unitSquareVertex 0 0)),
      h ≫ homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated = a ∧
        h ≫ homMk ((unitSquareEdge 0 0 0 1).map z).toTruncated = b := by
  obtain ⟨ea, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨eb, rfl⟩ := TwoCells.exists_homMk_eq b
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (homMk ea.toTruncated ≫ homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated)
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff ea _ c).2 hc.symm
  obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff eb _ c).2 (hab.symm.trans hc.symm)
  obtain ⟨z', h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have etop : ((unitSquareEdge 0 0 1 0).map z').edge = ea.edge :=
    ((unitSquareTriangle 1 0).map z').d₂.symm.trans ((congrArg (C.δ 2) h₂).trans τ₂.d₂)
  have eleft : ((unitSquareEdge 0 0 0 1).map z').edge = eb.edge :=
    ((unitSquareTriangle 0 1).map z').d₂.symm.trans ((congrArg (C.δ 2) h₁).trans τ₁.d₂)
  have eright : ((unitSquareEdge 1 0 1 1).map z').edge = ((unitSquareEdge 1 0 1 1).map z).edge :=
    ((unitSquareTriangle 1 0).map z').d₀.symm.trans ((congrArg (C.δ 0) h₂).trans τ₂.d₀)
  have ebot : ((unitSquareEdge 0 1 1 1).map z').edge = ((unitSquareEdge 0 1 1 1).map z).edge :=
    ((unitSquareTriangle 0 1).map z').d₀.symm.trans ((congrArg (C.δ 0) h₁).trans τ₁.d₀)
  have hx : z'.app _ (unitSquareVertex 0 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z').src_eq.symm.trans ((congrArg (C.δ 1) etop).trans ea.src_eq)
  have hp : ι₁ ≫ cospanCollapse ≫ z' = ι₁ ≫ cospanCollapse ≫ z := by
    rw [ι₁_cospanCollapse_comp, ι₁_cospanCollapse_comp]
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [hornCospan, hornCospan, horn₂₂.isPushout.inl_desc, horn₂₂.isPushout.inl_desc, eright]
    · rw [hornCospan, hornCospan, horn₂₂.isPushout.inr_desc, horn₂₂.isPushout.inr_desc, ebot]
  obtain ⟨u, hu⟩ := ((isPullbackSquare_iff_isFinalCone z).1 hz).exists_edge_comp_legs_eq
    (ι₀_cospanCollapse_comp z) rfl (d := cospanCollapse ≫ z')
    ((ι₀_cospanCollapse_comp z').trans (congrArg SSet.const hx)) hp
  exact ⟨homMk u.toTruncated,
    hu _ _ _ ea (component_cospanCollapse_top z).symm
      (etop.symm.trans (component_cospanCollapse_top z').symm),
    hu _ _ _ eb (component_cospanCollapse_left z).symm
      (eleft.symm.trans (component_cospanCollapse_left z').symm)⟩

omit [Quasicategory C] in
/-- The two ways around a square agree in the homotopy category. -/
theorem homMk_top_comp_right (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated ≫
        homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated =
      homMk ((unitSquareEdge 0 0 0 1).map z).toTruncated ≫
        homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated :=
  (Truncated.HomotopyCategory.homMk_comp_homMk
      ((unitSquareTriangle 1 0).map z).toTruncated).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk
      ((unitSquareTriangle 0 1).map z).toTruncated).symm

/-- **Exactness at the upper right corner of a pullback square**: a morphism into it factors
through the upper left corner exactly when its composite to the lower right corner factors
through the lower left one, which for a zero lower left corner says that the composite is zero. -/
theorem exists_comp_top_eq_iff
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x : C _⦋0⦌} (a : hoObj x ⟶ hoObj (z.app _ (unitSquareVertex 1 0))) :
    (∃ h : hoObj x ⟶ hoObj (z.app _ (unitSquareVertex 0 0)),
        h ≫ homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated = a) ↔
      ∃ b : hoObj x ⟶ hoObj (z.app _ (unitSquareVertex 0 1)),
        a ≫ homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated =
          b ≫ homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h ≫ homMk ((unitSquareEdge 0 0 0 1).map z).toTruncated,
      (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (homMk_top_comp_right z)).trans
        (Category.assoc _ _ _).symm)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨h, hh, -⟩ := exists_comp_top_eq_and_comp_left_eq hz a b hb
    exact ⟨h, hh⟩

end InfinityCat
