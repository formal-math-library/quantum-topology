/-
Ind-completion of the relative products of central algebras in finitely cocomplete categories.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Embed
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndBalanced
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.RelativeIndCompletion

/-!
# Ind-completion of relative products of central algebras

* `HigherFusion.CentralAlgC.isRelativeDeligneKellyProduct_indBalanced`: the balanced functor of a
  composite of central algebras stays universal on filtered diagrams.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

namespace HigherFusion.CentralAlgC

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensorCatC k} {C : CentralAlgC A₁ A₂}
  {D : CentralAlgC A₂ A₃} {E : CentralAlgC A₁ A₃}

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
attribute [local instance] CentralAlgC.leftAction CentralAlgC.rightAction CentralAlg.leftAction
  CentralAlg.rightAction

theorem rep_δ_embed (a a' : A₂.carrier) : Rep (X := embed.obj (a ⊗ a'))
    (Y := embed.obj a ⊗ embed.obj a') (j := ⟨⟨⟩⟩) (k := (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (δ embed a a') (𝟙 (a ⊗ a')) :=
  rfl

theorem rep_η_embed : Rep (X := embed.obj (𝟙_ A₂.carrier)) (Y := 𝟙_ (IndDiagram A₂.carrier))
    (j := ⟨⟨⟩⟩) (k := ⟨⟨⟩⟩) (η (embed (M := A₂.carrier))) (𝟙 (𝟙_ A₂.carrier)) :=
  rfl

theorem whiskerLeft_right_id (m : C.carrier) (a : A₂.carrier) :
    m ◁ (C.right.map (𝟙 a)).f = 𝟙 (m ⊗ (C.right.obj a).1) := by
  rw [C.right.map_id, Center.id_f, whiskerLeft_id]

/-- An object acted on from the right, as a diagram. -/
noncomputable def embedRightIso (m : C.carrier) (a : A₂.carrier) :
    embed.obj (m ⊙ᵣ a) ≅ embed.obj m ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) (embed.obj a) :=
  (embedTensor m (C.right.obj a).1).symm ≪≫ whiskerLeftIso (embed.obj m)
    (((compEmbedIso (centralCurry C.functor)).app (𝟙_ A₁.carrier)).app a)

theorem rep_embedRightIso (m : C.carrier) (a : A₂.carrier) :
    Rep (X := embed.obj (m ⊙ᵣ a))
      (Y := embed.obj m ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) (embed.obj a)) (j := ⟨⟨⟩⟩)
      (k := (⟨⟨⟩⟩, (⟨⟨⟩⟩, ⟨⟨⟩⟩))) (embedRightIso m a).hom (𝟙 (m ⊗ (C.right.obj a).1)) :=
  congrArg Point.mk (show 𝟙 (m ⊗ (C.right.obj a).1) ≫ m ◁ 𝟙 (C.right.obj a).1 = 𝟙 _ by simp)

variable (C) in
/-- The right action on a central algebra, for diagrams. -/
@[instance_reducible]
noncomputable def indRightAction :
    MonoidalRightAction (IndDiagram A₂.carrier) (IndDiagram C.carrier) :=
  CentralAlg.rightAction C.ind

attribute [local instance] indRightAction

/-- The embedding of a central algebra in its diagrams commutes with the right actions. -/
noncomputable def embedRightLinearOver :
    RightLinearOver (embed (M := A₂.carrier)) (embed (M := C.carrier)) where
  iso m a := embedRightIso m a
  naturality_left {m m'} g a := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embed_map (g ⊵ᵣ a)) (rep_embedRightIso m' a))
      (Rep.comp (rep_embedRightIso m a) (rep_whiskerRight (rep_embed_map g) _ _))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right m {a a'} f := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embed_map (m ⊴ᵣ f)) (rep_embedRightIso m a'))
      (Rep.comp (rep_embedRightIso m a) (rep_whiskerLeft (embed.obj m) ⟨⟨⟩⟩
        (rep_uncurry_centralCurry_map C.functor
          (s := Prod.mkHom (𝟙 (𝟙_ (IndDiagram A₁.carrier))) (embed.map f))
          (Rep.id (𝟙_ (IndDiagram A₁.carrier)) ⟨⟨⟩⟩) (rep_embed_map f))))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity m a a' := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embedRightIso m (a ⊗ a')) (Rep.comp (rep_whiskerLeft (embed.obj m) ⟨⟨⟩⟩
        (rep_uncurry_centralCurry_map C.functor
          (s := Prod.mkHom (𝟙 (𝟙_ (IndDiagram A₁.carrier))) (δ embed a a'))
          (Rep.id (𝟙_ (IndDiagram A₁.carrier)) ⟨⟨⟩⟩) (rep_δ_embed a a')))
        (rep_rightAction_associator (embed.obj m) (embed.obj a) (embed.obj a') ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩)))
      (Rep.comp (rep_embed_map (αᵣ m a a').hom) (Rep.comp (rep_embedRightIso (m ⊙ᵣ a) a')
        (rep_whiskerRight (rep_embedRightIso m a)
          (mapObj₂ (centralCurry C.functor) (𝟙_ _) (embed.obj a')) _)))
      ((Category.id_comp _).trans ((congrArg (· ≫ (αᵣ m a a').hom) (whiskerLeft_right_id m _)).trans
        ((Category.id_comp _).trans ((congrArg ((αᵣ m a a').hom ≫ ·)
          ((Category.id_comp _).trans (id_whiskerRight _ _))).trans (Category.comp_id _)).symm)))
  unitality m := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embedRightIso m (𝟙_ A₂.carrier)) (Rep.comp
        (rep_whiskerLeft (embed.obj m) ⟨⟨⟩⟩ (rep_uncurry_centralCurry_map C.functor
          (s := Prod.mkHom (𝟙 (𝟙_ (IndDiagram A₁.carrier))) (η (embed (M := A₂.carrier))))
          (Rep.id (𝟙_ (IndDiagram A₁.carrier)) ⟨⟨⟩⟩) rep_η_embed))
        (rep_rightAction_unitor (embed.obj m) ⟨⟨⟩⟩)))
      (rep_embed_map (ρᵣ m : m ⊙ᵣ 𝟙_ A₂.carrier ≅ m).hom)
      ((Category.id_comp _).trans ((congrArg (· ≫ (ρᵣ m : m ⊙ᵣ 𝟙_ A₂.carrier ≅ m).hom)
        (whiskerLeft_right_id m (𝟙_ A₂.carrier))).trans (Category.id_comp _)))

variable (D) in
/-- The left action on a central algebra, for diagrams. -/
@[instance_reducible]
noncomputable def indLeftAction :
    MonoidalLeftAction (IndDiagram A₂.carrier) (IndDiagram D.carrier) :=
  CentralAlg.leftAction D.ind

attribute [local instance] indLeftAction

theorem left_id_whiskerRight (a : A₂.carrier) (n : D.carrier) :
    (D.left.map (𝟙 a)).f ▷ n = 𝟙 ((D.left.obj a).1 ⊗ n) := by
  rw [D.left.map_id, Center.id_f, id_whiskerRight]

/-- An object acted on from the left, as a diagram. -/
noncomputable def embedLeftIso (a : A₂.carrier) (n : D.carrier) :
    embed.obj (a ⊙ₗ n) ≅ mapObj₂ (centralCurry D.functor) (embed.obj a) (𝟙_ _) ⊗ embed.obj n :=
  (embedTensor (D.left.obj a).1 n).symm ≪≫ whiskerRightIso
    (((compEmbedIso (centralCurry D.functor)).app a).app (𝟙_ A₃.carrier)) (embed.obj n)

theorem rep_embedLeftIso (a : A₂.carrier) (n : D.carrier) :
    Rep (X := embed.obj (a ⊙ₗ n))
      (Y := mapObj₂ (centralCurry D.functor) (embed.obj a) (𝟙_ _) ⊗ embed.obj n) (j := ⟨⟨⟩⟩)
      (k := ((⟨⟨⟩⟩, ⟨⟨⟩⟩), ⟨⟨⟩⟩)) (embedLeftIso a n).hom (𝟙 ((D.left.obj a).1 ⊗ n)) :=
  congrArg Point.mk (show 𝟙 ((D.left.obj a).1 ⊗ n) ≫ 𝟙 (D.left.obj a).1 ▷ n = 𝟙 _ by simp)

theorem rep_embedLeftIso_inv (a : A₂.carrier) (n : D.carrier) :
    Rep (Y := embed.obj (a ⊙ₗ n))
      (X := mapObj₂ (centralCurry D.functor) (embed.obj a) (𝟙_ _) ⊗ embed.obj n) (k := ⟨⟨⟩⟩)
      (j := ((⟨⟨⟩⟩, ⟨⟨⟩⟩), ⟨⟨⟩⟩)) (embedLeftIso a n).inv (𝟙 ((D.left.obj a).1 ⊗ n)) :=
  congrArg Point.mk (show 𝟙 (D.left.obj a).1 ▷ n ≫ 𝟙 ((D.left.obj a).1 ⊗ n) = 𝟙 _ by simp)

/-- The embedding of a central algebra in its diagrams commutes with the left actions. -/
noncomputable def embedLeftLinearOver :
    LeftLinearOver (embed (M := A₂.carrier)) (embed (M := D.carrier)) where
  iso a n := embedLeftIso a n
  naturality_left {a a'} f n := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embed_map (f ⊵ₗ n)) (rep_embedLeftIso a' n))
      (Rep.comp (rep_embedLeftIso a n) (rep_whiskerRight
        (rep_uncurry_centralCurry_map D.functor
          (s := Prod.mkHom (embed.map f) (𝟙 (𝟙_ (IndDiagram A₃.carrier))))
          (rep_embed_map f) (Rep.id (𝟙_ (IndDiagram A₃.carrier)) ⟨⟨⟩⟩)) (embed.obj n) ⟨⟨⟩⟩))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right a {n n'} g := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embed_map (a ⊴ₗ g)) (rep_embedLeftIso a n'))
      (Rep.comp (rep_embedLeftIso a n) (rep_whiskerLeft
        (mapObj₂ (centralCurry D.functor) (embed.obj a) (𝟙_ _)) _ (rep_embed_map g)))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity a a' n := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embedLeftIso (a ⊗ a') n) (Rep.comp (rep_whiskerRight
        (rep_uncurry_centralCurry_map D.functor
          (s := Prod.mkHom (δ embed a a') (𝟙 (𝟙_ (IndDiagram A₃.carrier))))
          (rep_δ_embed a a') (Rep.id (𝟙_ (IndDiagram A₃.carrier)) ⟨⟨⟩⟩)) (embed.obj n) ⟨⟨⟩⟩)
        (rep_leftAction_associator (embed.obj a) (embed.obj a') (embed.obj n) ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩)))
      (Rep.comp (rep_embed_map (αₗ a a' n).hom) (Rep.comp (rep_embedLeftIso a (a' ⊙ₗ n))
        (rep_whiskerLeft (mapObj₂ (centralCurry D.functor) (embed.obj a) (𝟙_ _)) _
          (rep_embedLeftIso a' n))))
      ((Category.id_comp _).trans ((congrArg (· ≫ (αₗ a a' n).hom) (left_id_whiskerRight _ n)).trans
        ((Category.id_comp _).trans ((congrArg ((αₗ a a' n).hom ≫ ·)
          ((Category.id_comp _).trans (whiskerLeft_id _ _))).trans (Category.comp_id _)).symm)))
  unitality n := hom_ext fun _ =>
    Rep.eq (Rep.comp (rep_embedLeftIso (𝟙_ A₂.carrier) n) (Rep.comp
        (rep_whiskerRight (rep_uncurry_centralCurry_map D.functor
          (s := Prod.mkHom (η (embed (M := A₂.carrier))) (𝟙 (𝟙_ (IndDiagram A₃.carrier))))
          rep_η_embed (Rep.id (𝟙_ (IndDiagram A₃.carrier)) ⟨⟨⟩⟩)) (embed.obj n) ⟨⟨⟩⟩)
        (rep_leftAction_unitor (embed.obj n) ⟨⟨⟩⟩)))
      (rep_embed_map (λₗ n : 𝟙_ A₂.carrier ⊙ₗ n ≅ n).hom)
      ((Category.id_comp _).trans ((congrArg (· ≫ (λₗ n : 𝟙_ A₂.carrier ⊙ₗ n ≅ n).hom)
        (left_id_whiskerRight (𝟙_ A₂.carrier) n)).trans (Category.id_comp _)))

/-- The ind-completion of a relative product of central algebras is one. -/
theorem isRelativeDeligneKellyProduct_indBalanced
    (T : BalancedFunctor k A₂.carrier C.carrier D.carrier E.carrier)
    (h : TensorCat.IsRelativeDeligneKellyProduct k T) :
    PrTensor.IsRelativeDeligneKellyProduct k (indBalanced T) := by
  have hC := CentralAlg.rightAction_isCocontinuousBilinear C.ind
  have h₁ (a : IndDiagram A₂.carrier) : PreservesColimitsOfSize.{u, u}
      (MonoidalRightAction.actionRight (IndDiagram C.carrier) a) := (hC.1 a).2.2
  have h₂ (X : IndDiagram C.carrier) : PreservesColimitsOfSize.{u, u}
      (MonoidalRightAction.actionLeft (IndDiagram A₂.carrier) X) := (hC.2 X).2.2
  exact PrTensorLemmas.isRelativeDeligneKellyProduct_of_isIndCompletion isIndCompletion_embed
    isIndCompletion_embed isIndCompletion_embed isIndCompletion_embed
    (isRightExactLinear_embed k C.carrier) (isRightExactLinear_embed k D.carrier)
    (isRightExactLinear_embed k E.carrier) embedRightLinearOver embedLeftLinearOver
    (isCocontinuousBilinear_map₂ T.isRightExactBilinear)
    (fun m n => (((compEmbedIso T.functor).app m).app n).symm)
    (fun {m m' n n'} f g => hom_ext fun _ => Rep.eq
      (Rep.comp (rep_mapHomLeft T.functor (rep_embed_map f) (embed.obj n) ⟨⟨⟩⟩)
        (Rep.comp (rep_mapHomRight T.functor (embed.obj m') ⟨⟨⟩⟩ (rep_embed_map g))
          (rep_compEmbedIso_inv T.functor m' n')))
      (Rep.comp (rep_compEmbedIso_inv T.functor m n)
        (rep_embed_map ((T.functor.map f).app n ≫ (T.functor.obj m').map g)))
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.id_comp _).symm))
    (fun m a n => hom_ext fun _ => Rep.eq
      (Rep.comp (rep_mapHomLeft T.functor (rep_embedRightIso m a) (embed.obj n) ⟨⟨⟩⟩)
        (Rep.comp (rep_indBalancing T (embed.obj m) (embed.obj a) (embed.obj n) ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩)
          (Rep.comp (rep_mapHomRight T.functor (embed.obj m) ⟨⟨⟩⟩ (rep_embedLeftIso_inv a n))
            (rep_compEmbedIso_inv T.functor m (a ⊙ₗ n)))))
      (Rep.comp (rep_compEmbedIso_inv T.functor (m ⊙ᵣ a) n)
        (rep_embed_map (T.balancing m a n).hom))
      (show (T.functor.map (𝟙 (m ⊙ᵣ a))).app n ≫ (T.balancing m a n).hom ≫
        (T.functor.obj m).map (𝟙 (a ⊙ₗ n)) ≫ 𝟙 _ = 𝟙 _ ≫ (T.balancing m a n).hom by simp)) h

end HigherFusion.CentralAlgC
