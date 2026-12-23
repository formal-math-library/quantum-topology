import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Transformations
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.UniversalDiscCocone
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Pointwise

/-!
# Two universal properties of cocones on the discs of a surface

The proofs state in two ways that a cocone on the discs of an oriented surface is universal: as the
factorization homology of the surface, with isomorphisms of cocones as morphisms, and with all
transformations of cocones.  A transformation of cocones is a cocone of arrows, so the second
property follows from the first one, applied to the categories of arrows.  So the second one, too,
characterises the official factorization homology of a connected surface.

## Main results

* `Published2.Links.FactorizationHomology.existsUnique_natTrans`: transformations of functors out of
  a factorization homology.
* `Published2.Links.FactorizationHomology.isUniversal_iff_isFactorizationHomology`: the two
  universal properties agree.
* `Published2.Links.FactorizationHomology.exists_isUniversal_iff`: a category has a disc cocone that
  is universal for transformations exactly when it is equivalent to the official factorization
  homology.
-/

open CategoryTheory Limits MonoidalCategory InfinityCat PrTensor
open FactorizationHomology FactorizationHomology.Bridge

universe w u uM

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {A : Type u} [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A] [Canon.BalancedBraided A] [Preadditive A] [Linear k A]
  {M : Type uM} [TopologicalSpace M] {o : Canon.SurfaceOrientation M}
  {D E : Canon.PresentableLinearCategory.{w, w, w + 1} k} {σ : Canon.DiscCocone k A D o}

/-- For a factorization homology in the sense of the proofs, an isomorphism of the cocones given by
two functors comes from exactly one isomorphism of the functors. -/
theorem existsUnique_iso (hσ : σ.IsFactorizationHomology) {Φ Ψ : D ⟶ E}
    (f : ((σ.postcompFunctor E).obj Φ).Hom ((σ.postcompFunctor E).obj Ψ)) :
    ∃! η : Φ.functor ≅ Ψ.functor, ∀ r e X,
      η.hom.app (((σ.value r).obj e).obj X) = ((f.iso r).hom.app e).app X := by
  have := hσ E
  refine ⟨((σ.postcompFunctor E).preimage f).iso, fun r e X => ?_, fun η hη => ?_⟩
  · exact congrArg (fun g : ((σ.postcompFunctor E).obj Φ).Hom ((σ.postcompFunctor E).obj Ψ) =>
      ((g.iso r).hom.app e).app X) ((σ.postcompFunctor E).map_preimage f)
  · have h : (⟨η⟩ : Φ ⟶ Ψ) = (σ.postcompFunctor E).preimage f :=
      (σ.postcompFunctor E).map_injective <| ((σ.postcompFunctor E).map_preimage f).symm ▸
        Canon.DiscCocone.Hom.ext (funext fun r => Iso.ext (by ext e X; exact hη r e X))
    exact congrArg CoreHom.iso h

/-- An isomorphism with a cocone of arrows, at one end of the arrows. -/
private noncomputable def component {K : ComposableArrows (Canon.DiscCoconeCat k A E o) 1}
    {Θ : D ⟶ arrowTarget E}
    (i : ((σ.postcompFunctor (arrowTarget E)).obj Θ).Hom (Canon.DiscCocone.ofDiagram K))
    (n : Fin 2) : ((σ.postcompFunctor E).obj (Θ ≫ arrowEnd E n)).Hom (K.obj n).cocone where
  iso r := Functor.isoWhiskerRight (i.iso r)
    ((Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj n))
  relabel_comm τ := by
    ext e X
    exact congrArg (fun u => ((u.app e).app X).app n) (i.relabel_comm τ)
  fuse_comm r := by
    ext e X
    exact congrArg (fun u => ((u.app e).app X).app n) (i.fuse_comm r)
  unit_comm r := by
    ext e X
    exact congrArg (fun u => ((u.app e).app X).app n) (i.unit_comm r)

/-- For a factorization homology in the sense of the proofs, a transformation of the cocones given
by two functors comes from exactly one transformation of the functors. -/
theorem existsUnique_natTrans (hσ : σ.IsFactorizationHomology) {Φ Ψ : D ⟶ E}
    (θ : ((σ.postcompFunctor E).obj Φ).Transformation ((σ.postcompFunctor E).obj Ψ)) :
    ∃! η : Φ.functor ⟶ Ψ.functor, ∀ r e X,
      η.app (((σ.value r).obj e).obj X) = ((θ.app r).app e).app X := by
  refine existsUnique_of_exists_of_unique ?_ fun η η' hη hη' => ?_
  · let K : ComposableArrows (Canon.DiscCoconeCat k A E o) 1 :=
      ComposableArrows.mk₁ (show (⟨_⟩ : Canon.DiscCoconeCat k A E o) ⟶ ⟨_⟩ from θ)
    have := hσ (arrowTarget E)
    let i := (σ.postcompFunctor (arrowTarget E)).objObjPreimageIso (Canon.DiscCocone.ofDiagram K)
    obtain ⟨a, ha, -⟩ := existsUnique_iso hσ (Ψ := Φ) (component i.hom 0)
    obtain ⟨b, hb, -⟩ := existsUnique_iso hσ (Ψ := Ψ) (component i.hom 1)
    refine ⟨a.inv ≫ Functor.whiskerLeft _
      ((evaluation _ _).map (homOfLE (Fin.zero_le (1 : Fin 2)))) ≫ b.hom, fun r e X => ?_⟩
    refine (cancel_epi (a.hom.app _)).1 ((Iso.hom_inv_id_app_assoc a _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (hb r e X)).trans (Eq.trans ?_ (congrArg (· ≫ _) (ha r e X)).symm)
    exact (((i.hom.iso r).hom.app e).app X).naturality (homOfLE (Fin.zero_le (1 : Fin 2)))
  · let f : ((σ.postcompFunctor (arrowTarget E)).obj (arrowHom η)).Hom
        ((σ.postcompFunctor (arrowTarget E)).obj (arrowHom η')) :=
      { iso := fun r => NatIso.ofComponents (fun e => NatIso.ofComponents (fun X =>
          ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans
            ((hη r e X).trans ((hη' r e X).symm.trans (Category.id_comp _).symm))))
          fun g => ComposableArrows.hom_ext₁ ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))
          fun p => NatTrans.ext (funext fun X => ComposableArrows.hom_ext₁
            ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))
        relabel_comm := fun τ => NatTrans.ext (funext fun e => NatTrans.ext (funext fun X =>
          ComposableArrows.hom_ext₁ ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm)))
        fuse_comm := fun r => NatTrans.ext (funext fun e => NatTrans.ext (funext fun X =>
          ComposableArrows.hom_ext₁ ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm)))
        unit_comm := fun r => NatTrans.ext (funext fun e => NatTrans.ext (funext fun X =>
          ComposableArrows.hom_ext₁ ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))) }
    obtain ⟨a, ha, -⟩ := existsUnique_iso hσ f
    have h₀ : Functor.isoWhiskerRight a ((evaluation _ _).obj (0 : Fin 2)) = Iso.refl Φ.functor :=
      (existsUnique_iso hσ (𝟙 ((σ.postcompFunctor E).obj Φ))).unique
        (fun r e X => congrArg (fun u => u.app (0 : Fin 2)) (ha r e X)) fun r e X => rfl
    have h₁ : Functor.isoWhiskerRight a ((evaluation _ _).obj (1 : Fin 2)) = Iso.refl Ψ.functor :=
      (existsUnique_iso hσ (𝟙 ((σ.postcompFunctor E).obj Ψ))).unique
        (fun r e X => congrArg (fun u => u.app (1 : Fin 2)) (ha r e X)) fun r e X => rfl
    ext X
    have e₀ : (a.hom.app X).app (0 : Fin 2) = 𝟙 _ := congrArg (fun u => u.hom.app X) h₀
    have e₁ : (a.hom.app X).app (1 : Fin 2) = 𝟙 _ := congrArg (fun u => u.hom.app X) h₁
    have h := (a.hom.app X).naturality (homOfLE (Fin.zero_le (1 : Fin 2)))
    rw [e₀, e₁] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

/-- **The two universal properties agree**, for every cocone on the discs of an oriented surface
with values in a presentable linear category. -/
theorem isUniversal_iff_isFactorizationHomology (σ : Canon.DiscCocone k A D o) :
    σ.IsUniversal ↔ σ.IsFactorizationHomology := by
  refine ⟨Canon.DiscCocone.IsUniversal.isFactorizationHomology, fun hσ E => ?_⟩
  let hom (Φ : ObjectProperty.FullSubcategory fun F : D.carrier ⥤ E.carrier =>
      ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) : D ⟶ E :=
    { functor := Φ.1, additive := Φ.2.1, linear := Φ.2.2.1, preservesColimits := Φ.2.2.2 }
  refine { faithful := ⟨fun {Φ Ψ η η'} h => ?_⟩, full := ⟨fun {Φ Ψ} θ => ?_⟩,
           essSurj := ⟨fun τ => ?_⟩ }
  · refine ObjectProperty.hom_ext _ ((existsUnique_natTrans hσ (Φ := hom Φ) (Ψ := hom Ψ)
      ((σ.postcompTransformations E).map η')).unique (fun r e X => ?_) fun _ _ _ => rfl)
    exact congrArg (fun t : Canon.DiscCocone.Transformation _ _ => ((t.app r).app e).app X) h
  · obtain ⟨η, hη, -⟩ := existsUnique_natTrans hσ (Φ := hom Φ) (Ψ := hom Ψ) θ
    exact ⟨⟨η⟩, Canon.DiscCocone.Transformation.ext (funext fun r => by ext e X; exact hη r e X)⟩
  · have := hσ E
    exact ⟨((σ.postcompFunctor E).objPreimage τ.cocone).toCocontinuous,
      ⟨Canon.DiscCocone.Hom.toIso ((σ.postcompFunctor E).objObjPreimageIso τ.cocone).hom⟩⟩

/-- **Cocones that are universal for transformations compute factorization homology.**  A category
is the category of values of such a cocone on a connected surface exactly when it is equivalent to
the official factorization homology of the surface. -/
theorem exists_isUniversal_iff {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (hθ : TensorCat.IsTwist θ) {S : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
    [ConnectedSpace S] [Small.{w} S] {M : Type uM} [TopologicalSpace M]
    {o : Canon.SurfaceOrientation M} (h : S ≃ₜ M)
    (ho : ∀ (κ : ℂ → S) (p : ℂ),
      (surfaceOrientation S).IsPositiveAt κ p ↔ o.IsPositiveAt (h ∘ κ) p)
    {D : Pr.{w, w, w + 1} k} {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebraOf 𝔸 A θ)
    {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    (hF : IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) 𝔸 F)
    (hD : (F.app _ (Mfld2Op.vertex S)).1 = PrOp.pt D)
    (E : Canon.PresentableLinearCategory.{w, w, w + 1} k) :
    letI := balancedBraided hθ
    (∃ σ : Canon.DiscCocone k A.carrier E.carrier o, σ.IsUniversal) ↔
      ∃ Φ : ofPr D ⟶ E, Φ.functor.IsEquivalence := by
  let := balancedBraided hθ
  simp only [isUniversal_iff_isFactorizationHomology]
  exact exists_isFactorizationHomology_iff hθ h ho hA hF hD E

end Published2.Links.FactorizationHomology
