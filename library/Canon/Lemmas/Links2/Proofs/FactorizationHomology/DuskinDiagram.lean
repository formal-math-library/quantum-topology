import Canon.Bridge.Proofs.FactorizationHomology.Products.Diagonal
import Canon.Published2.DuskinNerve

/-!
# Data of categories and functors are diagrams in the bicategory of categories

`FactorizationHomology.Bridge.LinData k K` has a locally presentable linear category at every vertex
of a simplicial set `K`, a cocontinuous linear functor at every edge and a natural isomorphism at
every triangle. These are the maps from `K` to the Duskin nerve of the bicategory
`CategoryTheory.Pr k`.

## Main definitions

* `Published2.Links.FactorizationHomology.linDataEquiv`: the equivalence.
-/

universe w

open CategoryTheory Simplicial FactorizationHomology.Bridge

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k]

/-- An invertible 2-cell is an identity followed by a 2-cell whose components are identities exactly
if the components of its inverse are identities. -/
theorem hom_eq_eqToHom_comp_iff {C D : Pr.{w, w, w + 1} k} {F G H : C ⟶ D} (h : F = G)
    (α : F ≅ H) (β : G ⟶ H) (e : ∀ y, G.functor.obj y = H.functor.obj y)
    (hβ : ∀ y, NatTrans.app β y = eqToHom (e y)) :
    α.hom = eqToHom h ≫ β ↔ ∀ y, NatTrans.app α.inv y = eqToHom (by rw [h, e]) := by
  subst h
  rw [eqToHom_refl, Category.id_comp, eq_comm, ← Iso.inv_comp_eq_id, NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun y => ?_
  change NatTrans.app α.inv y ≫ NatTrans.app β y = 𝟙 _ ↔ _
  rw [hβ, comp_eqToHom_iff, Category.id_comp]

/-- The natural isomorphism of functors that an invertible 2-cell of `CategoryTheory.Pr k` is. -/
def functorIso {C D : Pr.{w, w, w + 1} k} {F G : C ⟶ D} (α : F ≅ G) : F.functor ≅ G.functor :=
  ⟨α.hom, α.inv, α.hom_inv_id, α.inv_hom_id⟩

variable {K : SSet.{w + 2}}

/-- The data of categories, functors and natural isomorphisms on a simplicial set are the maps from
it to the Duskin nerve of the bicategory of locally presentable linear categories, with the same
categories and functors and with the inverse isomorphisms on the triangles. -/
noncomputable def linDataEquiv : LinData k K ≃ DuskinNerve.Diagram K (Pr.{w, w, w + 1} k) where
  toFun Q :=
    { obj := Q.obj
      map e :=
        { functor := Q.map e
          additive := (Q.isCocontinuousLinear_map e).additive
          linear := (Q.isCocontinuousLinear_map e).linear
          preservesColimits := (Q.isCocontinuousLinear_map e).preservesColimits }
      comp t := Pr.Hom.mkIso (Q.cell t).symm
      map_id x := by
        congr 1
        exact Q.map_id x
      comp_idComp e := (hom_eq_eqToHom_comp_iff _ _ _ (fun _ => rfl) fun _ => rfl).2
        (Q.cell_idComp e)
      comp_compId e := (hom_eq_eqToHom_comp_iff _ _ _ (fun _ => rfl) fun _ => rfl).2
        (Q.cell_compId e)
      comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := NatTrans.ext (funext fun y =>
        (congrArg Iso.inv (Iso.ext (Q.cocycle t₃ t₀ t₁ t₂ s h₀ h₁ h₂ h₃ y) :
          (Q.cell t₁).app y ≪≫ (Q.map _).mapIso ((Q.cell t₃).app y) =
            (Q.cell t₂).app y ≪≫ (Q.cell t₀).app _)).trans (Category.id_comp _).symm) }
  invFun X :=
    { obj := X.obj
      map e := (X.map e).functor
      isCocontinuousLinear_map e :=
        ⟨(X.map e).additive, (X.map e).linear, (X.map e).preservesColimits⟩
      cell t := (functorIso (X.comp t)).symm
      map_id x := congrArg Pr.Hom.functor (X.map_id x)
      cell_idComp e := (hom_eq_eqToHom_comp_iff _ _ _ (fun _ => rfl) fun _ => rfl).1
        (X.comp_idComp e)
      cell_compId e := (hom_eq_eqToHom_comp_iff _ _ _ (fun _ => rfl) fun _ => rfl).1
        (X.comp_compId e)
      cocycle t₃ t₀ t₁ t₂ s h₀ h₁ h₂ h₃ y := by
        have h := congrArg (fun η => NatTrans.app η y) (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)
        exact congrArg Iso.inv (Iso.ext (h.trans (Category.id_comp _)) :
          (X.map _).functor.mapIso ((functorIso (X.comp t₃)).app y) ≪≫
            (functorIso (X.comp t₁)).app y =
          (functorIso (X.comp t₀)).app _ ≪≫ (functorIso (X.comp t₂)).app y) }
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.FactorizationHomology
