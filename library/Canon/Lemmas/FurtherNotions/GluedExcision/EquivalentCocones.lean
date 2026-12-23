import Canon.Lemmas.DerivedGeometry.SmoothDescent.EquivalentPointsDescent
import Canon.Lemmas.InfinityCat.ColimitTransformation
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Natural equivalences of cocones

Natural equivalences extend along monomorphisms, so a natural equivalence from the end of a family
of cocones to a constant diagram gives an equivalent family that ends there.  If constant diagrams
of a shape have constant colimits, a cocone naturally equivalent to a colimit cocone is one.

## Main results

* `FurtherNotions.GluedExcision.exists_comp_eq_of_areNaturallyEquivalent`
* `FurtherNotions.GluedExcision.isColimitCocone_of_areNaturallyEquivalent`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.invertibleArrows
open MapEdge (cls)

namespace FurtherNotions.GluedExcision

variable {K E : SSet.{u}} [Quasicategory E]

/-- Natural equivalences extend along monomorphisms. -/
theorem exists_comp_eq_of_areNaturallyEquivalent {A B : SSet.{u}} (i : A ⟶ B) [Mono i] {f : B ⟶ E}
    {a : A ⟶ E} (h : AreNaturallyEquivalent (i ≫ f) a) :
    ∃ f' : B ⟶ E, i ≫ f' = a ∧ AreNaturallyEquivalent f f' := by
  obtain ⟨H, h₀, rfl, hH⟩ := h
  have := trivialFibrations_ev (C := E) 0 i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (ofCylinder H hH) i (ev E 0) f := ⟨(ofCylinder_ev_zero H hH).trans h₀⟩
  refine ⟨sq.lift ≫ ev E 1, by rw [← Category.assoc, sq.fac_left, ofCylinder_ev_one],
    cylinder sq.lift, (cylinder_ev _ 0).trans sq.fac_right, cylinder_ev _ 1,
    isInvertibleTransformation_cylinder _⟩

/-- **Cocones equivalent to colimit cocones**, for shapes whose constant diagrams have constant
colimits. -/
theorem isColimitCocone_of_areNaturallyEquivalent
    (hK : ∀ x : E _⦋0⦌, IsColimitCocone (SSet.const x : K ⊗ Δ[1] ⟶ E) x) {c c' : K ⊗ Δ[1] ⟶ E}
    {x x' : E _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) (hc' : IsColimitCocone c' x')
    (h : AreNaturallyEquivalent c c') : IsColimitCocone c x := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  have hx' := hc'.1
  have hend : ∀ j : K ⟶ K ⊗ Δ[1], IsInvertibleTransformation (j ▷ Δ[1] ≫ H) := fun j k => by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
      (hH (j.app _ k))
    rw [lift_whiskerRight_assoc, const_comp]
  obtain ⟨G, G₀, G₁, hG, hcol⟩ :=
    IsColimitCocone.exists_of_isInvertibleTransformation (hend ι₀) hc' (by rw [ι₁_comp_assoc])
  have c₀ : ∀ y : E _⦋0⦌, ι₀ ≫ (SSet.const y : K ⊗ Δ[1] ⟶ E) = SSet.const y := comp_const _
  have c₁ : ∀ y : E _⦋0⦌, ι₁ ≫ (SSet.const y : K ⊗ Δ[1] ⟶ E) = SSet.const y := comp_const _
  have hid : ∀ y : E _⦋0⦌, cls (SSet.const y) (c₀ y) (c₁ y) = 𝟙 _ := fun y =>
    MapEdge.cls_fst (SSet.const y) (comp_const _ _) (comp_const _ _)
  have N₀ : ι₀ ≫ ι₁ ▷ Δ[1] ≫ H = SSet.const x := by rw [ι₀_comp_assoc, hx]
  have N₁ : ι₁ ≫ ι₁ ▷ Δ[1] ≫ H = SSet.const x' := by rw [ι₁_comp_assoc, hx']
  have W₀ : ι₀ ≫ ι₀ ▷ Δ[1] ≫ H = ι₀ ≫ ι₀ ≫ H := by rw [ι₀_comp_assoc]
  have W₁ : ι₁ ≫ ι₀ ▷ Δ[1] ≫ H = ι₀ ≫ ι₁ ≫ H := by rw [ι₁_comp_assoc]
  have := MapEdge.isIso_cls _ N₀ N₁ (hend ι₁)
  have sq := MapEdge.cls_square H _ _ _ _ rfl hx N₀ N₁ W₀ W₁ rfl hx' rfl rfl rfl rfl
  have d₀ : ι₀ ≫ ι₀ ▷ Δ[1] ≫ G = ι₀ ≫ ι₀ ≫ H := by rw [ι₀_comp_assoc, G₀, W₀]
  have sq' := MapEdge.cls_square G _ _ _ _ W₀ W₁ rfl hx' d₀ hcol.1 (c₀ x') (c₁ x') G₀ hG rfl G₁
  rw [hid, Category.comp_id, ← sq] at sq'
  have key : ∀ {a b : E _⦋0⦌} (v : Edge a b) (w : Edge b a), constCls K v ≫ constCls K w = 𝟙 _ →
      Truncated.HomotopyCategory.homMk v.toTruncated ≫
        Truncated.HomotopyCategory.homMk w.toTruncated = 𝟙 _ := fun {a b} v w h => by
    obtain ⟨z, hz, hz'⟩ := exists_constCls_comp_eq K v w
    refine hz.trans (((hK a).homMk_eq_of_cls_comp_eq (c₀ a) (c₁ a) z (Edge.id a) ?_).trans
      (Truncated.HomotopyCategory.homMk_id _))
    rw [← hz', h, constCls_id]
  obtain ⟨v, hv⟩ := (hK x).exists_cls_comp_constCls_eq (c₀ x) (c₁ x) (cls _ N₀ N₁)
  obtain ⟨w, hw⟩ := (hK x').exists_cls_comp_constCls_eq (c₀ x') (c₁ x') (inv (cls _ N₀ N₁))
  rw [hid, Category.id_comp] at hv hw
  have hiso : IsIso (Truncated.HomotopyCategory.homMk w.toTruncated) :=
    ⟨_, key w v (by rw [hv, hw, IsIso.inv_hom_id]), key v w (by rw [hv, hw, IsIso.hom_inv_id])⟩
  refine hcol.of_cls_comp_constCls_eq d₀ hcol.1 rfl hx w
    ((isInvertibleEdge_iff_isIso_class w).2 hiso) ?_
  rw [← sq', hw, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end FurtherNotions.GluedExcision
