import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Colimits of maps that invert given edges

If the two ends of a cylinder of cocones are colimit cocones and the cylinder is invertible on the
diagrams, then the edge that joins the apices is invertible.  So the maps that send given edges to
invertible edges are closed under small colimits in a quasicategory of functors with cocomplete
target.

## Main results

* `InfinityCat.isIso_of_isColimitCocone_ends`: the edge between the apices.
* `InfinityCat.isClosedUnderSmallColimits_invertsEdges`: maps inverting given edges.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls mapVertex)
open LocalizationExistence (InvertsEdges)
open CobordismGeneral.Localisation (isInvertibleEdge_mk')

variable {K Z D : SSet.{u}} [Quasicategory D]

/-- An edge between the apices of two colimit cocones is invertible when it comes with an
invertible transformation of the diagrams. -/
theorem isIso_of_isColimitCocone_ends (H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D) {x y : D _⦋0⦌}
    (hx : IsColimitCocone (ι₀ ≫ H) x) (hy : IsColimitCocone (ι₁ ≫ H) y)
    (hW : IsInvertibleTransformation (ι₀ ▷ Δ[1] ≫ H)) (a : Edge x y)
    (ha : ι₁ ▷ Δ[1] ≫ H = constEdge K a) :
    IsIso (Truncated.HomotopyCategory.homMk a.toTruncated) := by
  have sq := MapEdge.cls_square H (ι₀ ≫ H) (constEdge K a) (ι₀ ▷ Δ[1] ≫ H) (ι₁ ≫ H)
    (f := ι₀ ≫ ι₀ ≫ H) (g := SSet.const x) (g' := ι₀ ≫ ι₁ ≫ H) (k := SSet.const y)
    rfl hx.choose (ι₀_constEdge a) (ι₁_constEdge a) (by rw [ι₀_comp_assoc])
    (by rw [ι₁_comp_assoc]) rfl hy.choose rfl ha rfl rfl
  have := MapEdge.isIso_cls (ι₀ ▷ Δ[1] ≫ H) (f := ι₀ ≫ ι₀ ≫ H) (g := ι₀ ≫ ι₁ ≫ H)
    (by rw [ι₀_comp_assoc]) (by rw [ι₁_comp_assoc]) hW
  let cx := cls (ι₀ ≫ H) (f := ι₀ ≫ ι₀ ≫ H) rfl hx.choose
  let cy := cls (ι₁ ≫ H) (f := ι₀ ≫ ι₁ ≫ H) rfl hy.choose
  obtain ⟨b, hb⟩ := hy.exists_cls_comp_constCls_eq rfl hy.choose
    (inv (cls (ι₀ ▷ Δ[1] ≫ H) (f := ι₀ ≫ ι₀ ≫ H) (g := ι₀ ≫ ι₁ ≫ H) _ _) ≫ cx)
  obtain ⟨c, hc, hc'⟩ := exists_constCls_comp_eq K a b
  obtain ⟨d, hd, hd'⟩ := exists_constCls_comp_eq K b a
  refine ⟨Truncated.HomotopyCategory.homMk b.toTruncated, hc.trans ?_, hd.trans ?_⟩
  · refine (hx.homMk_eq_of_cls_comp_eq rfl hx.choose c (Edge.id x) ?_).trans
      (Truncated.HomotopyCategory.homMk_id _)
    rw [← hc', constCls_id, Category.comp_id]
    calc cx ≫ constCls K a ≫ constCls K b = (cx ≫ constCls K a) ≫ constCls K b :=
          (Category.assoc _ _ _).symm
      _ = (cls (ι₀ ▷ Δ[1] ≫ H) _ _ ≫ cy) ≫ constCls K b := congrArg (· ≫ _) sq
      _ = cx := by rw [Category.assoc, hb, IsIso.hom_inv_id_assoc]
  · refine (hy.homMk_eq_of_cls_comp_eq rfl hy.choose d (Edge.id y) ?_).trans
      (Truncated.HomotopyCategory.homMk_id _)
    rw [← hd', constCls_id, Category.comp_id]
    calc cy ≫ constCls K b ≫ constCls K a = (cy ≫ constCls K b) ≫ constCls K a :=
          (Category.assoc _ _ _).symm
      _ = inv (cls (ι₀ ▷ Δ[1] ≫ H) _ _) ≫ cx ≫ constCls K a :=
          (congrArg (· ≫ _) hb).trans (Category.assoc _ _ _)
      _ = inv (cls (ι₀ ▷ Δ[1] ≫ H) _ _) ≫ cls (ι₀ ▷ Δ[1] ≫ H) _ _ ≫ cy := congrArg (_ ≫ ·) sq
      _ = cy := IsIso.inv_hom_id_assoc _ _

/-- **The maps that invert given edges are closed under small colimits.** -/
theorem isClosedUnderSmallColimits_invertsEdges (hD : SSet.IsCocomplete.{w} D)
    (S : Z _⦋1⦌ → Prop) :
    IsClosedUnderSmallColimits.{w} ((ihom Z).obj D) {v | InvertsEdges S (homOfVertex v)} := by
  intro K hK p c hp hc e he
  have hh := isColimitCocone_of_sset hc
  have hev := fun k => hh.evalAt (fun _ => hasColimitsOfShape_of_isCocomplete hD hK _) k
  have h₀ := ι₀_evalAtEdge D (Edge.mk' e)
  have h₁ := ι₁_evalAtEdge D (Edge.mk' e)
  let h := coconeCylinder c
  let x := coconeApex c
  have hx : ι₁ ≫ h = SSet.const x := ι₁_coconeCylinder c
  let α := MapEdge.component (evalAtEdge D (Edge.mk' e)) h₀ h₁ x
  have hW : IsInvertibleTransformation (ι₀ ▷ Δ[1] ≫ h ▷ Δ[1] ≫ evalAtEdge D (Edge.mk' e)) := fun k => by
    have hk := isInvertibleEdge_mk' (hp k e he)
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ hk
    change (homOfVertex (p.app _ k)).app _ e = SSet.yonedaEquiv
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ h ▷ Δ[1] ≫ evalAtEdge D (Edge.mk' e))
    rw [← comp_whiskerRight_assoc, ι₀_coconeCylinder, lift_whiskerRight_assoc, const_comp,
      component_evalAtEdge, Edge.mk'_edge]
  have key := isIso_of_isColimitCocone_ends (h ▷ Δ[1] ≫ evalAtEdge D (Edge.mk' e))
    (by rw [ι₀_comp_assoc, h₀]; exact hev _) (by rw [ι₁_comp_assoc, h₁]; exact hev _) hW α
    (by
      rw [← comp_whiskerRight_assoc, hx]
      exact (congrArg (· ≫ evalAtEdge D (Edge.mk' e)) (show SSet.const x ▷ Δ[1] =
        snd K Δ[1] ≫ lift (SSet.const x) (𝟙 Δ[1]) by ext : 1 <;> simp)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _).symm)))
  have h' := (SSet.isInvertibleEdge_iff_isIso_homMk α).2 key
  rw [← Edge.mk'_edge e, ← component_evalAtEdge]
  exact h'

end InfinityCat
