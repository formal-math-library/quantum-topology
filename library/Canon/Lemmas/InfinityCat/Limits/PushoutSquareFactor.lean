import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.Limits.PullbackSquareFactor
import Canon.Lemmas.InfinityCat.WeakPushout

/-!
# Weak pushouts from pushout squares and weak kernels

In the homotopy category of a quasicategory a pushout square is a weak pushout.  In a stable
∞-category every morphism is, in the homotopy category, a weak cokernel of a morphism into its
source: the fibre square is a pushout square.

## Main results

* `InfinityCat.exists_right_comp_eq_and_bottom_comp_eq`: the weak pushout property.
* `InfinityCat.exists_weakKernel_of_stable`: weak kernels with the morphism as weak
  cokernel.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (cls component)
open Truncated.HomotopyCategory (homMk)

variable {C : SSet.{u}} [Quasicategory C] {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

omit [Quasicategory C] in
/-- The leg of the collapsed cocone of a square at the target of the upper edge is the right
edge. -/
theorem component_spanCollapse_right (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.yonedaEquiv (lift (SSet.const (horn₂₀.ι₀₁.{u}.app _ (stdSimplex.obj₀Equiv.symm 1)))
      (𝟙 Δ[1]) ≫ spanCollapse ≫ z) = ((unitSquareEdge 1 0 1 1).map z).edge := by
  have e : lift (SSet.const (horn₂₀.ι₀₁.{u}.app _ (stdSimplex.obj₀Equiv.symm 1))) (𝟙 Δ[1]) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ horn₂₀.ι₀₁ ▷ Δ[1] := by
    rw [lift_whiskerRight, SSet.const_comp]
  rw [e, Category.assoc, ← Category.assoc (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse,
    ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

omit [Quasicategory C] in
/-- The leg of the collapsed cocone of a square at the target of the left edge is the lower
edge. -/
theorem component_spanCollapse_bottom (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.yonedaEquiv (lift (SSet.const (horn₂₀.ι₀₂.{u}.app _ (stdSimplex.obj₀Equiv.symm 1)))
      (𝟙 Δ[1]) ≫ spanCollapse ≫ z) = ((unitSquareEdge 0 1 1 1).map z).edge := by
  have e : lift (SSet.const (horn₂₀.ι₀₂.{u}.app _ (stdSimplex.obj₀Equiv.symm 1))) (𝟙 Δ[1]) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ horn₂₀.ι₀₂ ▷ Δ[1] := by
    rw [lift_whiskerRight, SSet.const_comp]
  rw [e, Category.assoc, ← Category.assoc (horn₂₀.ι₀₂ ▷ _), ι₀₂_spanCollapse,
    ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- **A pushout square is a weak pushout in the homotopy category.** -/
theorem exists_right_comp_eq_and_bottom_comp_eq
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x : C _⦋0⦌} (a : LeftClass.hoObj (z.app _ (unitSquareVertex 1 0)) ⟶ LeftClass.hoObj x)
    (b : LeftClass.hoObj (z.app _ (unitSquareVertex 0 1)) ⟶ LeftClass.hoObj x)
    (hab : homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated ≫ a =
      homMk ((unitSquareEdge 0 0 0 1).map z).toTruncated ≫ b) :
    ∃ t : LeftClass.hoObj (z.app _ (unitSquareVertex 1 1)) ⟶ LeftClass.hoObj x,
      homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated ≫ t = a ∧
        homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated ≫ t = b := by
  obtain ⟨ea, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨eb, rfl⟩ := TwoCells.exists_homMk_eq b
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated ≫ homMk ea.toTruncated)
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff _ ea c).2 hc.symm
  obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff _ eb c).2 (hab.symm.trans hc.symm)
  obtain ⟨z', h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have eright : ((unitSquareEdge 1 0 1 1).map z').edge = ea.edge :=
    ((unitSquareTriangle 1 0).map z').d₀.symm.trans ((congrArg (C.δ 0) h₂).trans τ₂.d₀)
  have ebot : ((unitSquareEdge 0 1 1 1).map z').edge = eb.edge :=
    ((unitSquareTriangle 0 1).map z').d₀.symm.trans ((congrArg (C.δ 0) h₁).trans τ₁.d₀)
  have etop : ((unitSquareEdge 0 0 1 0).map z').edge = ((unitSquareEdge 0 0 1 0).map z).edge :=
    ((unitSquareTriangle 1 0).map z').d₂.symm.trans ((congrArg (C.δ 2) h₂).trans τ₂.d₂)
  have eleft : ((unitSquareEdge 0 0 0 1).map z').edge = ((unitSquareEdge 0 0 0 1).map z).edge :=
    ((unitSquareTriangle 0 1).map z').d₂.symm.trans ((congrArg (C.δ 2) h₁).trans τ₁.d₂)
  have hx : z'.app _ (unitSquareVertex 1 1) = x :=
    ((unitSquareEdge 1 0 1 1).map z').tgt_eq.symm.trans
      ((congrArg (C.δ 0) eright).trans ea.tgt_eq)
  have hp : ι₀ ≫ spanCollapse ≫ z' = ι₀ ≫ spanCollapse ≫ z := by
    rw [ι₀_spanCollapse_comp, ι₀_spanCollapse_comp]
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [hornSpan, hornSpan, horn₂₀.isPushout.inl_desc, horn₂₀.isPushout.inl_desc, etop]
    · rw [hornSpan, hornSpan, horn₂₀.isPushout.inr_desc, horn₂₀.isPushout.inr_desc, eleft]
  have hd₁ : ι₁ ≫ spanCollapse ≫ z' = SSet.const x :=
    (ι₁_spanCollapse_comp z').trans (congrArg SSet.const hx)
  obtain ⟨t, ht⟩ := ((isPushoutSquare_iff_isColimitCocone z).1 hz).exists_cls_comp_constCls_eq
    rfl (ι₁_spanCollapse_comp z) (cls (spanCollapse ≫ z') hp hd₁)
  have key : ∀ (v : (Λ[2, 0] : SSet.{u}) _⦋0⦌) {v' : C _⦋0⦌}
      (r : Edge v' (z.app _ (unitSquareVertex 1 1))) (P : Edge v' x)
      (hv : (ι₀ ≫ spanCollapse ≫ z).app _ v = v'),
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ spanCollapse ≫ z) = r.edge →
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ spanCollapse ≫ z') = P.edge →
      homMk r.toTruncated ≫ homMk t.toTruncated = homMk P.toTruncated := by
    intro v v' r P hv hr hP
    subst hv
    obtain rfl : (component (spanCollapse ≫ z) rfl (ι₁_spanCollapse_comp z) v).ofEq rfl
        (const_app_vertex _ v) = r := Edge.ext hr
    exact homMk_leg_comp (spanCollapse ≫ z) rfl (ι₁_spanCollapse_comp z) (spanCollapse ≫ z') hp
      hd₁ ht v P hP
  exact ⟨homMk t.toTruncated,
    key _ _ ea ((congrArg (fun φ : _ ⟶ C => φ.app _
      (horn₂₀.ι₀₁.{u}.app _ (stdSimplex.obj₀Equiv.symm 1))) (ι₀_spanCollapse_comp z)).trans
      (((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm 1))
        (horn₂₀.isPushout.inl_desc _ _ _)).trans (yonedaEquiv_symm_app_one _)).trans
          ((unitSquareEdge 0 0 1 0).map z).tgt_eq))
      (component_spanCollapse_right z) ((component_spanCollapse_right z').trans eright),
    key _ _ eb ((congrArg (fun φ : _ ⟶ C => φ.app _
      (horn₂₀.ι₀₂.{u}.app _ (stdSimplex.obj₀Equiv.symm 1))) (ι₀_spanCollapse_comp z)).trans
      (((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm 1))
        (horn₂₀.isPushout.inr_desc _ _ _)).trans (yonedaEquiv_symm_app_one _)).trans
          ((unitSquareEdge 0 0 0 1).map z).tgt_eq))
      (component_spanCollapse_bottom z) ((component_spanCollapse_bottom z').trans ebot)⟩

/-- **Weak kernels.**  In a stable ∞-category with zero morphisms in its homotopy category every
morphism `u` has a morphism `v` into its source such that the morphisms killed by `v` are those
that factor through `u`. -/
theorem exists_weakKernel_of_stable
    [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] (hC : IsStableCategory C)
    (hzero : ∀ o : C _⦋0⦌, IsZeroVertex C o → IsZero (LeftClass.hoObj o))
    {B N : ((truncation 2).obj C).HomotopyCategory} (u : B ⟶ N) :
    ∃ (F : ((truncation 2).obj C).HomotopyCategory) (v : F ⟶ B),
      ∀ (Z : ((truncation 2).obj C).HomotopyCategory) (w : B ⟶ Z),
        v ≫ w = 0 ↔ ∃ t : N ⟶ Z, u ≫ t = w := by
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective B
  obtain ⟨n, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq u
  obtain ⟨x'', y'', f'', g, g'', h, τ₁, τ₂, hy, hpb⟩ := hC.exists_fiber f
  have hpo := (hC.pullback_iff_pushout τ₁ τ₂ hy).1 hpb
  refine ⟨LeftClass.hoObj x'', homMk g''.toTruncated, fun Z w => ?_⟩
  obtain ⟨s, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  refine ⟨fun hw => ?_, ?_⟩
  · have h₁₀ : z.app _ (unitSquareVertex 1 0) = b :=
      ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
        ((congrArg (C.δ 0) (((unitSquareTriangle 1 0).map z).d₂.symm.trans
          ((congrArg (C.δ 2) h₂).trans τ₂.d₂))).trans g''.tgt_eq)
    have h₁₁ : z.app _ (unitSquareVertex 1 1) = n :=
      ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans
        ((congrArg (C.δ 0) (((unitSquareTriangle 1 0).map z).d₀.symm.trans
          ((congrArg (C.δ 0) h₂).trans τ₂.d₀))).trans f.tgt_eq)
    have h₀₁ : z.app _ (unitSquareVertex 0 1) = y'' :=
      ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans
        ((congrArg (C.δ 0) (((unitSquareTriangle 0 1).map z).d₂.symm.trans
          ((congrArg (C.δ 2) h₁).trans τ₁.d₂))).trans f''.tgt_eq)
    have h₀₀ : z.app _ (unitSquareVertex 0 0) = x'' :=
      ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
        ((congrArg (C.δ 1) (((unitSquareTriangle 1 0).map z).d₂.symm.trans
          ((congrArg (C.δ 2) h₂).trans τ₂.d₂))).trans g''.src_eq)
    subst h₁₀ h₁₁ h₀₁ h₀₀
    have eg : g'' = (unitSquareEdge 0 0 1 0).map z := Edge.ext (τ₂.d₂.symm.trans
      ((congrArg (C.δ 2) h₂).symm.trans ((unitSquareTriangle 1 0).map z).d₂))
    have ef : f = (unitSquareEdge 1 0 1 1).map z := Edge.ext (τ₂.d₀.symm.trans
      ((congrArg (C.δ 0) h₂).symm.trans ((unitSquareTriangle 1 0).map z).d₀))
    subst eg ef
    have ef'' : f'' = (unitSquareEdge 0 0 0 1).map z := Edge.ext (τ₁.d₂.symm.trans
      ((congrArg (C.δ 2) h₁).symm.trans ((unitSquareTriangle 0 1).map z).d₂))
    have eg' : g = (unitSquareEdge 0 1 1 1).map z := Edge.ext (τ₁.d₀.symm.trans
      ((congrArg (C.δ 0) h₁).symm.trans ((unitSquareTriangle 0 1).map z).d₀))
    have eh : h = (unitSquareEdge 0 0 1 1).map z := Edge.ext (τ₁.d₁.symm.trans
      ((congrArg (C.δ 1) h₁).symm.trans ((unitSquareTriangle 0 1).map z).d₁))
    subst ef'' eg' eh
    obtain rfl : τ₁ = (unitSquareTriangle 0 1).map z := Edge.CompStruct.ext h₁.symm
    obtain rfl : τ₂ = (unitSquareTriangle 1 0).map z := Edge.CompStruct.ext h₂.symm
    obtain ⟨t, ht, -⟩ := exists_right_comp_eq_and_bottom_comp_eq hpo w 0
      (hw.trans comp_zero.symm)
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    rw [← Category.assoc,
      show homMk g''.toTruncated ≫ homMk f.toTruncated = 0 from
        (Truncated.HomotopyCategory.homMk_comp_homMk τ₂.toTruncated).trans
          ((Truncated.HomotopyCategory.homMk_comp_homMk τ₁.toTruncated).symm.trans
            ((congrArg (· ≫ homMk g.toTruncated) ((hzero y'' hy).eq_of_tgt (homMk f''.toTruncated)
              (0 : LeftClass.hoObj x'' ⟶ LeftClass.hoObj y''))).trans zero_comp)),
      zero_comp]

end InfinityCat
