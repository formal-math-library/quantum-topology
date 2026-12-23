import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence
import Canon.Lemmas.Links3.HigherCat.GammaFold

/-!
# Special Γ-categories and their tensor products

The special Γ-categories `Canon.GammaCategory` of the proofs are diagrams of categories over their
own form of Segal's category.  Along the isomorphism of the two forms they are the official special
Γ-categories, with the same underlying category and the same Segal functors.  The tensor product
depends on the choice of lifts to `⟨2⟩`, and the two tensor products are naturally isomorphic,
compatibly with the associators.

## Main results

* `exists_diagram_eq_iff`, `underlying_eq`, `segalFunctor_eq`, `map_foldMap`
* `tensorIso`, `tensorMap_comp_tensorIso`: the tensor product.
* `unitIso`: the unit object.
* `isAssociator_iff`: the associator.
-/

open CategoryTheory HigherCat HigherCat.Bridge
open scoped CategoryTheory.Prod

namespace Published3.Links.GammaCategory

open Published3.GammaCategory

section Transport

variable {C : Type*} [Category C] {T T' : C × C ⥤ C} (θ : T ≅ T')

/-- Two associativity isomorphisms of isomorphic tensor products correspond to each other at three
objects when both are compatible with comparisons of the tensor products with other objects. -/
theorem associator_iff {x y z xy yz xyz : C}
    (a : T.obj (T.obj (x, y), z) ⟶ T.obj (x, T.obj (y, z)))
    (b : T'.obj (T'.obj (x, y), z) ⟶ T'.obj (x, T'.obj (y, z)))
    {s₁ : T.obj (x, y) ⟶ xy} {s₂ : T.obj (y, z) ⟶ yz} {s₃ : T.obj (xy, z) ⟶ xyz}
    {s₄ : T.obj (x, yz) ⟶ xyz} {t₁ : T'.obj (x, y) ⟶ xy} {t₂ : T'.obj (y, z) ⟶ yz}
    {t₃ : T'.obj (xy, z) ⟶ xyz} {t₄ : T'.obj (x, yz) ⟶ xyz} (_ : IsIso t₂) (_ : IsIso t₄)
    (h₁ : θ.hom.app (x, y) ≫ t₁ = s₁) (h₂ : θ.hom.app (y, z) ≫ t₂ = s₂)
    (h₃ : θ.hom.app (xy, z) ≫ t₃ = s₃) (h₄ : θ.hom.app (x, yz) ≫ t₄ = s₄)
    (e : a ≫ T.map (𝟙 x ×ₘ s₂) ≫ s₄ = T.map (s₁ ×ₘ 𝟙 z) ≫ s₃) :
    b ≫ T'.map (𝟙 x ×ₘ t₂) ≫ t₄ = T'.map (t₁ ×ₘ 𝟙 z) ≫ t₃ ↔
      a ≫ θ.hom.app (x, T.obj (y, z)) ≫ T'.map (𝟙 x ×ₘ θ.hom.app (y, z)) =
        θ.hom.app (T.obj (x, y), z) ≫ T'.map (θ.hom.app (x, y) ×ₘ 𝟙 z) ≫ b := by
  have m₁ : T'.map (𝟙 x ×ₘ θ.hom.app (y, z)) ≫ T'.map (𝟙 x ×ₘ t₂) = T'.map (𝟙 x ×ₘ s₂) := by
    rw [← Functor.map_comp, ← h₂]
    exact congrArg T'.map (Prod.ext (Category.id_comp _) rfl)
  have m₂ : T'.map (θ.hom.app (x, y) ×ₘ 𝟙 z) ≫ T'.map (t₁ ×ₘ 𝟙 z) = T'.map (s₁ ×ₘ 𝟙 z) := by
    rw [← Functor.map_comp, ← h₁]
    exact congrArg T'.map (Prod.ext rfl (Category.id_comp _))
  have : IsIso (𝟙 x ×ₘ t₂) := ((Iso.refl x).prod (asIso t₂)).isIso_hom
  have : IsIso (θ.hom.app (x, y) ×ₘ 𝟙 z) := ((θ.app (x, y)).prod (Iso.refl z)).isIso_hom
  have l : (a ≫ θ.hom.app (x, T.obj (y, z)) ≫ T'.map (𝟙 x ×ₘ θ.hom.app (y, z))) ≫
      T'.map (𝟙 x ×ₘ t₂) ≫ t₄ = T.map (s₁ ×ₘ 𝟙 z) ≫ s₃ := by
    rw [← e, ← h₄, Category.assoc, Category.assoc, reassoc_of% m₁, ← θ.hom.naturality_assoc]
  have r : T.map (s₁ ×ₘ 𝟙 z) ≫ s₃ = (θ.hom.app (T.obj (x, y), z) ≫
      T'.map (θ.hom.app (x, y) ×ₘ 𝟙 z)) ≫ T'.map (t₁ ×ₘ 𝟙 z) ≫ t₃ := by
    rw [← h₃, Category.assoc, reassoc_of% m₂, ← θ.hom.naturality_assoc]
  rw [← cancel_mono (T'.map (𝟙 x ×ₘ t₂) ≫ t₄), l, r]
  simp only [Category.assoc, cancel_epi]
  exact eq_comm

/-- The correspondence of two natural associativity isomorphisms at three objects only depends on
the objects up to isomorphism. -/
theorem associator_of_iso {x x' y y' z z' : C} (f : x ≅ x') (g : y ≅ y') (h : z ≅ z')
    {a : T.obj (T.obj (x, y), z) ⟶ T.obj (x, T.obj (y, z))}
    {a' : T.obj (T.obj (x', y'), z') ⟶ T.obj (x', T.obj (y', z'))}
    {b : T'.obj (T'.obj (x, y), z) ⟶ T'.obj (x, T'.obj (y, z))}
    {b' : T'.obj (T'.obj (x', y'), z') ⟶ T'.obj (x', T'.obj (y', z'))}
    (ha : T.map (T.map (f.hom ×ₘ g.hom) ×ₘ h.hom) ≫ a' =
      a ≫ T.map (f.hom ×ₘ T.map (g.hom ×ₘ h.hom)))
    (hb : T'.map (T'.map (f.hom ×ₘ g.hom) ×ₘ h.hom) ≫ b' =
      b ≫ T'.map (f.hom ×ₘ T'.map (g.hom ×ₘ h.hom)))
    (e : a ≫ θ.hom.app (x, T.obj (y, z)) ≫ T'.map (𝟙 x ×ₘ θ.hom.app (y, z)) =
      θ.hom.app (T.obj (x, y), z) ≫ T'.map (θ.hom.app (x, y) ×ₘ 𝟙 z) ≫ b) :
    a' ≫ θ.hom.app (x', T.obj (y', z')) ≫ T'.map (𝟙 x' ×ₘ θ.hom.app (y', z')) =
      θ.hom.app (T.obj (x', y'), z') ≫ T'.map (θ.hom.app (x', y') ×ₘ 𝟙 z') ≫ b' := by
  have m₁ : T'.map (f.hom ×ₘ T.map (g.hom ×ₘ h.hom)) ≫ T'.map (𝟙 x' ×ₘ θ.hom.app (y', z')) =
      T'.map (𝟙 x ×ₘ θ.hom.app (y, z)) ≫ T'.map (f.hom ×ₘ T'.map (g.hom ×ₘ h.hom)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg T'.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (θ.hom.naturality (g.hom ×ₘ h.hom)))
  have m₂ : T'.map (T.map (f.hom ×ₘ g.hom) ×ₘ h.hom) ≫ T'.map (θ.hom.app (x', y') ×ₘ 𝟙 z') =
      T'.map (θ.hom.app (x, y) ×ₘ 𝟙 z) ≫ T'.map (T'.map (f.hom ×ₘ g.hom) ×ₘ h.hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg T'.map (Prod.ext (θ.hom.naturality (f.hom ×ₘ g.hom))
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  have : IsIso (T.map (T.map (f.hom ×ₘ g.hom) ×ₘ h.hom)) :=
    (T.mapIso ((T.mapIso (f.prod g)).prod h)).isIso_hom
  rw [← cancel_epi (T.map (T.map (f.hom ×ₘ g.hom) ×ₘ h.hom)), reassoc_of% ha,
    θ.hom.naturality_assoc, m₁, reassoc_of% e, ← hb, θ.hom.naturality_assoc, reassoc_of% m₂]

end Transport

/-- The fold maps agree. -/
theorem map_foldMap (m : ℕ) : toCanonGamma.map (foldMap m) = Canon.SegalGamma.sumMap m :=
  Canon.SegalGamma.hom_ext fun _ => rfl

/-- **Special Γ-categories.**  A diagram of categories underlies a special Γ-category of the proofs
exactly when the functor that it gives is an official special Γ-category. -/
theorem exists_diagram_eq_iff (D : Canon.SegalGamma ⥤ Cat.{0, 0}) :
    (∃ P : Canon.GammaCategory, P.diagram = D) ↔ IsSpecial (toCanonGamma ⋙ D) := by
  have h (m : ℕ) : gammaSegal (toCanonGamma ⋙ D) m =
      Functor.pi' fun β : Fin m => (D.map (Canon.SegalGamma.proj m β)).toFunctor :=
    congrArg Functor.pi' (funext fun β =>
      congrArg (fun f => (D.map f).toFunctor) (toCanonGamma_map_segalMorphism m β))
  constructor
  · rintro ⟨P, rfl⟩ m
    rw [h]
    exact P.segal m
  · exact fun hD => ⟨⟨D, fun m => h m ▸ hD m⟩, rfl⟩

variable (P : Canon.GammaCategory)

/-- The underlying category of a Γ-category is its value at `⟨1⟩`. -/
theorem underlying_eq : Cat.of P.Underlying = (toCanonGamma ⋙ P.diagram).obj (1 : ℕ) :=
  rfl

/-- The Segal functors agree. -/
theorem segalFunctor_eq (m : ℕ) :
    P.segalFunctor m = segalFunctor (toCanonGamma ⋙ P.diagram) m :=
  congrArg Functor.pi' (funext fun β =>
    congrArg (fun f => (P.diagram.map f).toFunctor) (toCanonGamma_map_segalMorphism m β).symm)

/-- The functor given by a Γ-category of the proofs is special. -/
theorem isSpecial : IsSpecial (toCanonGamma ⋙ P.diagram) :=
  (exists_diagram_eq_iff _).1 ⟨P, rfl⟩

/-- The Segal functors of that functor are equivalences. -/
theorem segalDiagram : SegalDiagram (toCanonGamma ⋙ P.diagram) :=
  isSpecial P

/-- The tensor product of the proofs as a functor. -/
noncomputable abbrev tensorFunctor : gammaLevel (toCanonGamma ⋙ P.diagram) 1 ×
    gammaLevel (toCanonGamma ⋙ P.diagram) 1 ⥤ gammaLevel (toCanonGamma ⋙ P.diagram) 1 :=
  MonoidalCategory.tensor P.Underlying

variable {m : ℕ} {a b c : @Quiver.Hom HigherCat.SegalGamma _ m (1 : ℕ)}

/-- The comparison of a decomposition for the tensor product of the proofs. -/
noncomputable def splitNatIso (s : GammaSplit a b c) :
    (gammaPr (toCanonGamma ⋙ P.diagram) a).prod' (gammaPr (toCanonGamma ⋙ P.diagram) b) ⋙
      tensorFunctor P ≅ gammaPr (toCanonGamma ⋙ P.diagram) c :=
  sumNatIso (P := P) (isSum_toCanonGamma s.map s.fst_eq s.snd_eq s.fold_eq)

/-- The comparison at an image is that of the composite decomposition. -/
theorem sumIso_levelFunctor {m k : ℕ} {a b c : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1}
    {a' b' c' : Canon.SegalGamma.mk k ⟶ Canon.SegalGamma.mk 1}
    (e : Canon.SegalGamma.IsSum a' b' c') (h : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (ha : h ≫ a' = a) (hb : h ≫ b' = b) (hc : h ≫ c' = c) (e' : Canon.SegalGamma.IsSum a b c)
    (W : P.Level m) (ga : (P.pr a).obj W = (P.pr a').obj ((P.levelFunctor h).obj W))
    (gb : (P.pr b).obj W = (P.pr b').obj ((P.levelFunctor h).obj W))
    (gc : (P.pr c').obj ((P.levelFunctor h).obj W) = (P.pr c).obj W) :
    MonoidalCategoryStruct.tensorHom (eqToHom ga) (eqToHom gb) ≫
        (Canon.GammaCategory.sumIso e ((P.levelFunctor h).obj W)).hom ≫ eqToHom gc =
      (Canon.GammaCategory.sumIso e' W).hom := by
  simpa using sumIso_levelFunctor_of_eq e h ha hb hc e' W rfl ga gb gc rfl rfl rfl

/-- The natural isomorphism of the tensor product of the proofs with the official one. -/
noncomputable def tensorNatIso : tensorFunctor P ≅ (segalDiagram P).tensorFunctor :=
  have := (segalDiagram P).isEquivalence_pair
  ((Functor.whiskeringLeft _ _ _).obj (SegalDiagram.pair (toCanonGamma ⋙ P.diagram))).preimageIso
    (splitNatIso P SegalDiagram.split₂ ≪≫ (segalDiagram P).pairIso.symm)

/-- The isomorphism of the tensor products is compatible with their comparisons with the fold. -/
theorem tensorNatIso_app_pair (W : gammaLevel (toCanonGamma ⋙ P.diagram) 2) :
    (tensorNatIso P).hom.app ((SegalDiagram.pair (toCanonGamma ⋙ P.diagram)).obj W) ≫
      (segalDiagram P).pairIso.hom.app W = (splitNatIso P SegalDiagram.split₂).hom.app W := by
  have := (segalDiagram P).isEquivalence_pair
  have h := congrArg (fun f => f.app W) (((Functor.whiskeringLeft _ _ _).obj
    (SegalDiagram.pair (toCanonGamma ⋙ P.diagram))).map_preimage
      (splitNatIso P SegalDiagram.split₂ ≪≫ (segalDiagram P).pairIso.symm).hom)
  refine (congrArg (· ≫ (segalDiagram P).pairIso.hom.app W) h).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((segalDiagram P).pairIso.inv_hom_id_app W)).trans (Category.comp_id _))

/-- The isomorphism of the tensor products is compatible with the comparisons of every
decomposition. -/
theorem tensorNatIso_app_comp_fold (s : GammaSplit a b c)
    (W : gammaLevel (toCanonGamma ⋙ P.diagram) m) :
    (tensorNatIso P).hom.app ((gammaPr (toCanonGamma ⋙ P.diagram) a).obj W,
        (gammaPr (toCanonGamma ⋙ P.diagram) b).obj W) ≫
      (segalDiagram P).fold s (𝟙 _) (𝟙 _) = (splitNatIso P s).hom.app W := by
  have hid : (segalDiagram P).tensorFunctor.map
      (𝟙 ((gammaPr (toCanonGamma ⋙ P.diagram) a).obj W) ×ₘ
        𝟙 ((gammaPr (toCanonGamma ⋙ P.diagram) b).obj W)) = 𝟙 _ :=
    (segalDiagram P).tensorFunctor.map_id _
  rw [SegalDiagram.fold_eq, hid, Category.id_comp, ← NatTrans.naturality_assoc]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (tensorNatIso_app_pair P _)))).trans ?_
  exact sumIso_levelFunctor P _ (toCanonGamma.map s.map)
    ((toCanonGamma.map_comp _ _).symm.trans (congrArg _ s.fst_eq))
    ((toCanonGamma.map_comp _ _).symm.trans (congrArg _ s.snd_eq))
    ((toCanonGamma.map_comp _ _).symm.trans (congrArg _ s.fold_eq)) _ W
    (Functor.congr_obj (SegalDiagram.pr_comp _ _ s.fst_eq) W)
    (Functor.congr_obj (SegalDiagram.pr_comp _ _ s.snd_eq) W)
    (Functor.congr_obj (SegalDiagram.pr_comp _ _ s.fold_eq) W).symm

/-- **The tensor products of two objects** in the proofs and officially are isomorphic. -/
noncomputable def tensorIso (x y : P.Underlying) :
    Canon.GammaCategory.tensor x y ≅ (tensor (isSpecial P)).obj (x, y) :=
  (tensorNatIso P).app (x, y)

/-- **The tensor products of two morphisms** agree under the isomorphism of the tensor products. -/
theorem tensorMap_comp_tensorIso {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    Canon.GammaCategory.tensorMap f g ≫ (tensorIso P x' y').hom =
      (tensorIso P x y).hom ≫ (tensor (isSpecial P)).map (f ×ₘ g) :=
  (tensorNatIso P).hom.naturality (f ×ₘ g)

/-- **The unit objects** are isomorphic. -/
noncomputable def unitIso : P.unitObj ≅ unit (isSpecial P) :=
  (Canon.GammaCategory.baseIso (m := 0) ((segalDiagram P).lift Fin.elim0)) ≪≫
    eqToIso (congrArg (fun f => (P.pr f).obj ((segalDiagram P).lift Fin.elim0))
      (Canon.SegalGamma.hom_ext fun i => i.elim0))

/-- **The associators.**  A natural isomorphism is the official associator exactly when it
corresponds to the associator of the proofs under the isomorphism of the tensor products. -/
theorem isAssociator_iff (α : (tensor (isSpecial P)).prod (𝟭 _) ⋙ tensor (isSpecial P) ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (tensor (isSpecial P)) ⋙ tensor (isSpecial P)) :
    IsAssociator (isSpecial P) α ↔ ∀ x y z : P.Underlying,
      (Canon.GammaCategory.assocIso x y z).hom ≫
          (tensorIso P x (Canon.GammaCategory.tensor y z)).hom ≫
            (tensor (isSpecial P)).map (𝟙 x ×ₘ (tensorIso P y z).hom) =
        (tensorIso P (Canon.GammaCategory.tensor x y) z).hom ≫
          (tensor (isSpecial P)).map ((tensorIso P x y).hom ×ₘ 𝟙 z) ≫ α.hom.app ((x, y), z) := by
  have i₂ (W : gammaLevel (toCanonGamma ⋙ P.diagram) 3) :
      IsIso ((segalDiagram P).fold SegalDiagram.split₂₃ (W := W) (𝟙 _) (𝟙 _)) := inferInstance
  have i₄ (W : gammaLevel (toCanonGamma ⋙ P.diagram) 3) :
      IsIso ((segalDiagram P).fold SegalDiagram.split₁₂₃' (W := W) (𝟙 _) (𝟙 _)) := inferInstance
  have l (W : gammaLevel (toCanonGamma ⋙ P.diagram) 3) :=
    (segalDiagram P).map_comp_fold SegalDiagram.split₁₂₃' (W := W) (𝟙 _)
      ((segalDiagram P).fold SegalDiagram.split₂₃ (𝟙 _) (𝟙 _)) (𝟙 _) (𝟙 _)
  have r (W : gammaLevel (toCanonGamma ⋙ P.diagram) 3) :=
    (segalDiagram P).map_comp_fold SegalDiagram.split₁₂₃ (W := W)
      ((segalDiagram P).fold SegalDiagram.split₁₂ (𝟙 _) (𝟙 _)) (𝟙 _) (𝟙 _) (𝟙 _)
  simp only [Category.comp_id] at l r
  have key (W : gammaLevel (toCanonGamma ⋙ P.diagram) 3) := associator_iff (tensorNatIso P)
    (Canon.GammaCategory.assocIso (P := P) _ _ _).hom (α.hom.app ((_, _), _)) (i₂ W) (i₄ W)
    (tensorNatIso_app_comp_fold P SegalDiagram.split₁₂ W)
    (tensorNatIso_app_comp_fold P SegalDiagram.split₂₃ W)
    (tensorNatIso_app_comp_fold P SegalDiagram.split₁₂₃ W)
    (tensorNatIso_app_comp_fold P SegalDiagram.split₁₂₃' W)
    (Canon.GammaCategory.assocIso_eq _ _ _ _ W)
  rw [isAssociator_iff_fold]
  constructor
  · intro h x y z
    let W := (segalDiagram P).lift ![x, y, z]
    exact associator_of_iso (tensorNatIso P) ((segalDiagram P).tripleIso₁ x y z).symm
      ((segalDiagram P).tripleIso₂ x y z).symm ((segalDiagram P).tripleIso₃ x y z).symm
      (Canon.GammaCategory.assocIso_naturality _ _ _) (α.hom.naturality ((_ ×ₘ _) ×ₘ _))
      ((key W).1 ((congrArg (_ ≫ ·) (l W)).trans ((h W).trans (r W).symm)))
  · exact fun h W => (congrArg (_ ≫ ·) (l W)).symm.trans (((key W).2 (h _ _ _)).trans (r W))

end Published3.Links.GammaCategory
