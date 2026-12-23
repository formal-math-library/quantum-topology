import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.IntegralTransform.BaseChange.Descent

/-!
# Pushforwards that preserve colimits

A map of quasicategories preserves colimits of a shape as soon as its composites with a jointly
conservative family of colimit-preserving maps do, and preservation of colimits is invariant
under invertible transformations.  With base change this reduces the cocontinuity of a
pushforward to its restrictions to a cover of the target.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

open MapEdge (cls mapVertex)

variable {K C D : SSet.{u}}

/-- In a quasicategory a composite in the homotopy category is the class of an edge, and the
homotopies of the three edges compose accordingly. -/
theorem exists_constCls_comp_eq [Quasicategory C] (K : SSet.{u}) {x y z : C _⦋0⦌} (a : Edge x y)
    (b : Edge y z) : ∃ c : Edge x z, Truncated.HomotopyCategory.homMk a.toTruncated ≫
      Truncated.HomotopyCategory.homMk b.toTruncated =
        Truncated.HomotopyCategory.homMk c.toTruncated ∧
      constCls K a ≫ constCls K b = constCls K c := by
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk a.toTruncated ≫
    Truncated.HomotopyCategory.homMk b.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 hc.symm
  exact ⟨c, hc.symm, constCls_comp s⟩

/-- A cocone that factors through a colimit cocone by an invertible edge is a colimit cocone. -/
theorem IsColimitCocone.of_cls_comp_constCls_eq [Quasicategory C] {p : K ⟶ C}
    {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} (hh : IsColimitCocone h a) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const a) (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = SSet.const b) (u : Edge a b)
    (hu : IsInvertibleEdge u) (e : cls h h₀ h₁ ≫ constCls K u = cls c c₀ c₁) :
    IsColimitCocone c b := by
  subst h₀
  obtain ⟨v, hv⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl h₁ c₀ c₁ u e
  have hv' : altSlice.coconeVertexOf h a rfl h₁ = altSlice.coconeVertex h a h₁ := rfl
  rw [hh.iff_isInvertibleEdge h₁ c₀ c₁ (Edge.mk v.edge (v.src_eq.trans hv') v.tgt_eq)]
  exact isInvertibleEdge_of_edge_eq (f := u) hv.symm hu

/-- **Colimit cocones along invertible transformations.**  If a colimit cocone goes to a colimit
cocone under one of two maps joined by an invertible transformation, it does so under the other,
provided that the second diagram has a colimit. -/
theorem IsColimitCocone.of_invertibleTransformation [Quasicategory D] {c : K ⊗ Δ[1] ⟶ C}
    {x : C _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) (W : C ⊗ Δ[1] ⟶ D)
    (hW : IsInvertibleTransformation W)
    (hf : IsColimitCocone (c ≫ ι₀ ≫ W) ((ι₀ ≫ W).app _ x))
    {h : K ⊗ Δ[1] ⟶ D} {z : D _⦋0⦌} (hh : IsColimitCocone h z)
    (hp : ι₀ ≫ h = ι₀ ≫ c ≫ ι₁ ≫ W) :
    IsColimitCocone (c ≫ ι₁ ≫ W) ((ι₁ ≫ W).app _ x) := by
  let F := ι₀ ≫ W
  let G := ι₁ ≫ W
  let α : Edge (F.app _ x) (G.app _ x) := MapEdge.component W rfl rfl x
  let Wp : K ⊗ Δ[1] ⟶ D := ((ι₀ ≫ c) ▷ Δ[1]) ≫ W
  have hF₁ : ι₁ ≫ c ≫ F = SSet.const (F.app _ x) := by rw [← Category.assoc, hx, const_comp]
  have hG₁ : ι₁ ≫ c ≫ G = SSet.const (G.app _ x) := by rw [← Category.assoc, hx, const_comp]
  have hα : (ι₁ ▷ Δ[1]) ≫ (c ▷ Δ[1]) ≫ W = constEdge K α := by
    have e : (SSet.const x : K ⟶ C) ▷ Δ[1] =
        snd K Δ[1] ≫ lift (SSet.const x) (𝟙 Δ[1]) := by
      ext : 1 <;> simp
    rw [← comp_whiskerRight_assoc, hx, e, Category.assoc]
    exact congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hWp : IsInvertibleTransformation Wp := fun k => by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
      (hW ((ι₀ ≫ c).app _ k))
    rw [← Category.assoc, lift_whiskerRight, const_comp]
  have sq := MapEdge.cls_square ((c ▷ Δ[1]) ≫ W) (f := ι₀ ≫ c ≫ F)
    (g := SSet.const (F.app _ x)) (g' := ι₀ ≫ c ≫ G) (k := SSet.const (G.app _ x))
    (c ≫ F) (constEdge K α) Wp (c ≫ G) rfl hF₁ (ι₀_constEdge α) (ι₁_constEdge α)
    (by rw [ι₀_comp_assoc, Category.assoc]) (by rw [ι₁_comp_assoc, Category.assoc]) rfl hG₁
    (ι₀_comp_assoc _ _) hα (by rw [← comp_whiskerRight_assoc]) (ι₁_comp_assoc _ _)
  have := MapEdge.isIso_cls Wp
    (f := ι₀ ≫ c ≫ F) (g := ι₀ ≫ c ≫ G) (by rw [ι₀_comp_assoc, Category.assoc])
    (by rw [ι₁_comp_assoc, Category.assoc]) hWp
  obtain ⟨hh₁, -⟩ := id hh
  obtain ⟨u, hu⟩ := hh.exists_cls_comp_constCls_eq (p := ι₀ ≫ c ≫ G) hp hh₁
    (cls (c ≫ G) rfl hG₁)
  obtain ⟨γ, hγ⟩ := hf.exists_cls_comp_constCls_eq (p := ι₀ ≫ c ≫ F) rfl hF₁
    (cls Wp (f := ι₀ ≫ c ≫ F) (g := ι₀ ≫ c ≫ G) (by rw [ι₀_comp_assoc, Category.assoc])
      (by rw [ι₁_comp_assoc, Category.assoc]) ≫ cls h hp hh₁)
  obtain ⟨a, ha, ha'⟩ := exists_constCls_comp_eq K γ u
  have eα : Truncated.HomotopyCategory.homMk a.toTruncated =
      Truncated.HomotopyCategory.homMk α.toTruncated :=
    hf.homMk_eq_of_cls_comp_eq rfl hF₁ a α
      ((congrArg (cls (c ≫ F) rfl hF₁ ≫ ·) ha'.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constCls K u) hγ).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hu).trans sq.symm)))))
  have hαi : IsIso (Truncated.HomotopyCategory.homMk α.toTruncated) :=
    (MapEdge.isInvertibleTransformation_iff W rfl rfl).1 hW x
  obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq (inv (Truncated.HomotopyCategory.homMk α.toTruncated))
  obtain ⟨v, hv, hv'⟩ := exists_constCls_comp_eq K β γ
  obtain ⟨w, hw, hw'⟩ := exists_constCls_comp_eq K u v
  obtain ⟨i, hi, hi'⟩ := exists_constCls_comp_eq K α β
  have hi0 : Truncated.HomotopyCategory.homMk i.toTruncated = 𝟙 _ := by
    rw [← hi, hβ, IsIso.hom_inv_id]
  have hiK : constCls K α ≫ constCls K β = 𝟙 _ := by
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff α β (Edge.id _)).2
      (hi.trans (hi0.trans (Truncated.HomotopyCategory.homMk_id _).symm))
    rw [constCls_comp s, constCls_id]
  have key : inv (cls Wp (f := ι₀ ≫ c ≫ F) (g := ι₀ ≫ c ≫ G) _ _) ≫ cls (c ≫ F) rfl hF₁ =
      cls (c ≫ G) rfl hG₁ ≫ constCls K β := by
    rw [IsIso.inv_comp_eq]
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hiK.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constCls K β) sq).trans
        (Category.assoc _ _ _))))
  have ew : Truncated.HomotopyCategory.homMk w.toTruncated =
      Truncated.HomotopyCategory.homMk (Edge.id z).toTruncated :=
    hh.homMk_eq_of_cls_comp_eq hp hh₁ w (Edge.id z)
      ((congrArg (cls h hp hh₁ ≫ ·) hw'.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ constCls K v) hu).trans ((congrArg (_ ≫ ·) hv'.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constCls K γ) key.symm).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hγ).trans
              ((IsIso.inv_hom_id_assoc _ _).trans ((Category.comp_id _).symm.trans
                (congrArg (_ ≫ ·) (constCls_id K _).symm)))))))))))
  have hu₁ : IsIso (Truncated.HomotopyCategory.homMk u.toTruncated) := by
    refine ⟨Truncated.HomotopyCategory.homMk v.toTruncated,
      hw.trans (ew.trans (Truncated.HomotopyCategory.homMk_id _)), ?_⟩
    rw [← hv, Category.assoc, ha, eα, hβ, IsIso.inv_hom_id]
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hu₁
  exact hh.of_cls_comp_constCls_eq hp hh₁ rfl hG₁ u
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ hu

namespace TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatColimits (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Functors joined by an invertible 2-cell preserve the same colimits, if these exist in the
target. -/
theorem preservesColimitsOfShape_of_iso {C D : SSet.QCat.{u}} {K : SSet.{u}} {f g : C ⟶ D}
    (e : f ≅ g) (hK : HasColimitsOfShape K D.obj) (hf : PreservesColimitsOfShape K f.hom) :
    PreservesColimitsOfShape K g.hom := by
  intro c x hc
  have := D.property
  obtain ⟨W, W₀, W₁, hW⟩ := exists_twoCell_eq e.hom
  have : IsIso (twoCell W W₀ W₁) := hW ▸ inferInstanceAs (IsIso e.hom)
  obtain ⟨h, z, hp, hh⟩ := hK (ι₀ ≫ c ≫ ι₁ ≫ W)
  rw [← W₁]
  exact IsColimitCocone.of_invertibleTransformation hc.1 W
    (@isInvertibleTransformation_of_isIso_twoCell _ _ _ _ W W₀ W₁ this)
    (by rw [W₀]; exact hf c x hc) hh hp

/-- A map preserves colimits when its composites with a jointly conservative family of
colimit-preserving maps do. -/
theorem preservesColimitsOfShape_of_jointlyConservative {C D : SSet.QCat.{u}} {K : SSet.{u}}
    {ι : Type w} {E : ι → SSet.QCat.{u}} {f : C ⟶ D} (u : ∀ i, D ⟶ E i)
    (hu : ∀ ⦃x y : D.obj _⦋0⦌⦄ (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map (u i).hom)) → IsInvertibleEdge e)
    (hK : HasColimitsOfShape K D.obj) (huK : ∀ i, PreservesColimitsOfShape K (u i).hom)
    (hfu : ∀ i, PreservesColimitsOfShape K (f ≫ u i).hom) :
    PreservesColimitsOfShape K f.hom := by
  intro c x hc
  have := D.property
  obtain ⟨h, z, hp, hh⟩ := hK (ι₀ ≫ c ≫ f.hom)
  have hb : ι₁ ≫ c ≫ f.hom = SSet.const (f.hom.app _ x) := by
    rw [← Category.assoc, hc.1, const_comp]
  obtain ⟨hh₁, -⟩ := id hh
  obtain ⟨ha, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf hp.symm hb
  rw [hh.iff_isInvertibleEdge ha hp.symm hb e]
  refine hu _ fun i => ?_
  have := (E i).property
  have ha' : ι₁ ≫ h ≫ (u i).hom = SSet.const ((u i).hom.app _ z) :=
    ι₁_comp_comp_eq_const (u i).hom ha
  have hb' : ι₁ ≫ (c ≫ f.hom) ≫ (u i).hom = SSet.const ((u i).hom.app _ (f.hom.app _ x)) :=
    ι₁_comp_comp_eq_const (u i).hom hb
  have hp' : ι₀ ≫ (c ≫ f.hom) ≫ (u i).hom = ι₀ ≫ h ≫ (u i).hom := by
    rw [← Category.assoc, ← hp, Category.assoc]
  let e' : Edge (altSlice.coconeVertex (h ≫ (u i).hom) ((u i).hom.app _ z) ha')
      (altSlice.coconeVertexOf ((c ≫ f.hom) ≫ (u i).hom) ((u i).hom.app _ (f.hom.app _ x))
        hp' hb') :=
    Edge.mk (e.map (altSlice.postcomp (u i).hom (Category.assoc ι₀ h (u i).hom))).edge
      (((e.map _).src_eq).trans (altSlice.postcomp_app_coconeVertex (u i).hom h z ha ha'))
      (((e.map _).tgt_eq).trans (Subtype.ext (Prod.ext (Category.assoc _ _ _) (const_comp _ _))))
  refine isInvertibleEdge_of_edge_eq (f := e'.map (altSlice.forget _))
    (yonedaEquiv_comp e.edge.1.2 (u i).hom) ?_
  exact ((huK i h z hh).iff_isInvertibleEdge ha' hp' hb' e').1 (hfu i c x hc)

/-- **Cocontinuity of pushforwards is local on the target.**  In squares with invertible
base-change maps over jointly conservative colimit-preserving restrictions, a pushforward
preserves colimits when the restricted pushforwards do. -/
theorem preservesColimitsOfShape_rightAdjoint_of_family {K : SSet.{u}} {ι : Type w}
    {c d : SSet.QCat.{u}} {e f : ι → SSet.QCat.{u}} {g : ∀ i, c ⟶ e i} {h : ∀ i, d ⟶ f i}
    {l : c ⟶ d} {r : d ⟶ c} {l' : ∀ i, e i ⟶ f i} {r' : ∀ i, f i ⟶ e i}
    (adj : Bicategory.Adjunction l r) (adj' : ∀ i, Bicategory.Adjunction (l' i) (r' i))
    (β : ∀ i, g i ≫ l' i ⟶ l ≫ h i) (hβ : ∀ i, IsIso (Bicategory.mateEquiv adj (adj' i) (β i)))
    (hcons : ∀ ⦃x y : c.obj _⦋0⦌⦄ (s : Edge x y),
      (∀ i, IsInvertibleEdge (s.map (g i).hom)) → IsInvertibleEdge s)
    (hc : HasColimitsOfShape K c.obj) (he : ∀ i, HasColimitsOfShape K (e i).obj)
    (hg : ∀ i, PreservesColimitsOfShape K (g i).hom)
    (hh : ∀ i, PreservesColimitsOfShape K (h i).hom)
    (hr : ∀ i, PreservesColimitsOfShape K (r' i).hom) :
    PreservesColimitsOfShape K r.hom :=
  preservesColimitsOfShape_of_jointlyConservative g hcons hc hg fun i =>
    have := hβ i
    preservesColimitsOfShape_of_iso (asIso (Bicategory.mateEquiv adj (adj' i) (β i))).symm (he i)
      (preservesColimitsOfShape_comp (hh i) (hr i))

end TwoCells

end InfinityCat
