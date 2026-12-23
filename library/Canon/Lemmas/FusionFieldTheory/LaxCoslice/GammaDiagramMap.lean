import Canon.Lemmas.CategoryTheory.BraidedTensorator
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# Maps of diagrams of categories over Segal's category

A natural transformation between diagrams of categories over `Γ` with invertible Segal functors
takes every folding to the folding of the images, so its functor at `⟨1⟩` is braided monoidal for
the symmetric monoidal structures of the two diagrams.

## Main results

* `HigherCat.SegalDiagram.map_fold`: images of foldings.
* `HigherCat.SegalDiagram.nonempty_braided_map`: the functor at `⟨1⟩` is braided monoidal.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod

namespace HigherCat.SegalDiagram

variable {P P' : SegalGamma ⥤ Cat.{v, u}} (η : P ⟶ P')

/-- The functor of a natural transformation at `⟨m⟩`. -/
abbrev levelFunctor (m : ℕ) : gammaLevel P m ⥤ gammaLevel P' m :=
  (η.app (m : SegalGamma)).toFunctor

/-- The functors of a natural transformation commute with those of the maps of `Γ`. -/
theorem levelFunctor_comm {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    gammaPr P f ⋙ levelFunctor η k = levelFunctor η m ⋙ gammaPr P' f :=
  congrArg Cat.Hom.toFunctor (η.naturality f)

/-- The images of objects commute with the maps of `Γ`. -/
theorem levelFunctor_obj {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (W : gammaLevel P m) :
    (levelFunctor η k).obj ((gammaPr P f).obj W) =
      (gammaPr P' f).obj ((levelFunctor η m).obj W) :=
  Functor.congr_obj (levelFunctor_comm η f) W

/-- The images of morphisms commute with the maps of `Γ`. -/
theorem levelFunctor_map {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) {W W' : gammaLevel P m}
    (φ : W ⟶ W') :
    (levelFunctor η k).map ((gammaPr P f).map φ) = eqToHom (levelFunctor_obj η f W) ≫
      (gammaPr P' f).map ((levelFunctor η m).map φ) ≫ eqToHom (levelFunctor_obj η f W').symm :=
  Functor.congr_hom (levelFunctor_comm η f) φ

/-- A morphism into an image, read into the image of the image. -/
abbrev pushInto {m : ℕ} {a : @Quiver.Hom SegalGamma _ m (1 : ℕ)} {W : gammaLevel P m}
    {x : gammaLevel P 1} (ix : x ⟶ (gammaPr P a).obj W) :
    (levelFunctor η 1).obj x ⟶ (gammaPr P' a).obj ((levelFunctor η m).obj W) :=
  (levelFunctor η 1).map ix ≫ eqToHom (levelFunctor_obj η a W)

variable (hP : SegalDiagram P) (hP' : SegalDiagram P')

omit hP in
/-- Folding at equal objects. -/
theorem fold_eqToHom {m : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c)
    {W W' : gammaLevel P' m} (e : W = W') {x y : gammaLevel P' 1}
    (ix : x ⟶ (gammaPr P' a).obj W) (iy : y ⟶ (gammaPr P' b).obj W) :
    hP'.fold s (ix ≫ eqToHom (congrArg (gammaPr P' a).obj e))
        (iy ≫ eqToHom (congrArg (gammaPr P' b).obj e)) =
      hP'.fold s ix iy ≫ eqToHom (congrArg (gammaPr P' c).obj e) := by
  subst e
  simp

/-- The comparison of the tensor product of images with the image of the tensor product. -/
noncomputable def tensorMapIso (x y : gammaLevel P 1) :
    hP'.tensorFunctor.obj ((levelFunctor η 1).obj x, (levelFunctor η 1).obj y) ≅
      (levelFunctor η 1).obj (hP.tensorFunctor.obj (x, y)) :=
  hP'.foldIso split₂ ((levelFunctor η 1).mapIso (hP.fstIso x y) ≪≫
      eqToIso (levelFunctor_obj η _ _)) ((levelFunctor η 1).mapIso (hP.sndIso x y) ≪≫
      eqToIso (levelFunctor_obj η _ _)) ≪≫
    eqToIso (levelFunctor_obj η _ _).symm ≪≫
      (levelFunctor η 1).mapIso (hP.foldIso split₂ (hP.fstIso x y) (hP.sndIso x y)).symm

/-- **Images of foldings** are foldings of images. -/
theorem map_fold {m : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c)
    {W : gammaLevel P m} {x y : gammaLevel P 1} (ix : x ⟶ (gammaPr P a).obj W)
    (iy : y ⟶ (gammaPr P b).obj W) :
    (tensorMapIso η hP hP' x y).hom ≫ (levelFunctor η 1).map (hP.fold s ix iy) =
      hP'.fold s (pushInto η ix) (pushInto η iy) ≫ eqToHom (levelFunctor_obj η c W).symm := by
  let Φ := levelFunctor η 1
  let T := (gammaPr P s.map).obj W
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift ![x, y]) (W' := T)
    (Fin.cons ((hP.fstIso x y).inv ≫ ix ≫ ((cmp s.map _ s.fst_eq).app W).hom)
      (Fin.cons ((hP.sndIso x y).inv ≫ iy ≫ ((cmp s.map _ s.snd_eq).app W).hom)
        fun i => i.elim0))
  have hS : (gammaPr P' s.map).obj ((levelFunctor η m).obj W) = (levelFunctor η 2).obj T :=
    (levelFunctor_obj η s.map W).symm
  have leg : ∀ {z : gammaLevel P 1} {d : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
      {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hd : s.map ≫ g = d)
      (iz : z ⟶ (gammaPr P d).obj W) (j : z ≅ (gammaPr P g).obj (hP.lift ![x, y]))
      (_ : (gammaPr P g).map φ = j.inv ≫ iz ≫ ((cmp s.map g hd).app W).hom),
      (Φ.map j.hom ≫ eqToHom (levelFunctor_obj η g _)) ≫
          (gammaPr P' g).map ((levelFunctor η 2).map φ) =
        (pushInto η iz ≫ ((cmp s.map g hd).app ((levelFunctor η m).obj W)).hom) ≫
          eqToHom (congrArg (gammaPr P' g).obj hS) := by
    intro z d g hd iz j hj
    have h := congrArg Φ.map hj
    rw [levelFunctor_map, Functor.map_comp, Functor.map_comp] at h
    rw [← cancel_mono (eqToHom (levelFunctor_obj η g T).symm)]
    simp only [Category.assoc]
    rw [h, Iso.map_hom_inv_id_assoc]
    simp [cmp, eqToHom_app, eqToHom_map, Φ]
  have e₀ : hP.fold s ix iy = hP.fold split₂ (hP.fstIso x y).hom (hP.sndIso x y).hom ≫
      (gammaPr P gammaFold).map φ ≫ ((cmp s.map _ s.fold_eq).app W).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, hP.fold_comp split₂ s.map s.fst_eq s.snd_eq s.fold_eq,
      hP.fold_comp_map]
    exact congrArg₂ (hP.fold split₂) ((congrArg (_ ≫ ·) (hφ 0)).trans
      ((hP.fstIso x y).hom_inv_id_assoc _)).symm ((congrArg (_ ≫ ·) (hφ 1)).trans
      ((hP.sndIso x y).hom_inv_id_assoc _)).symm
  rw [e₀, tensorMapIso]
  simp only [Iso.trans_hom, foldIso, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom,
    Functor.map_comp, Category.assoc, asIso_inv, Functor.map_inv, IsIso.inv_hom_id_assoc]
  rw [levelFunctor_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc,
    hP'.fold_comp_map, leg s.fst_eq ix (hP.fstIso x y) (hφ 0),
    leg s.snd_eq iy (hP.sndIso x y) (hφ 1), fold_eqToHom hP' split₂ hS,
    ← hP'.fold_comp split₂ s.map s.fst_eq s.snd_eq s.fold_eq s]
  simp [cmp, eqToHom_app, eqToHom_map]

/-- The comparison is natural. -/
theorem tensorMapIso_naturality {x x' y y' : gammaLevel P 1} (f : x ⟶ x') (g : y ⟶ y') :
    hP'.tensorFunctor.map ((levelFunctor η 1).map f ×ₘ (levelFunctor η 1).map g) ≫
        (tensorMapIso η hP hP' x' y').hom =
      (tensorMapIso η hP hP' x y).hom ≫
        (levelFunctor η 1).map (hP.tensorFunctor.map (f ×ₘ g)) := by
  rw [← cancel_mono ((levelFunctor η 1).map
    (hP.foldIso split₂ (hP.fstIso x' y') (hP.sndIso x' y')).hom)]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [← Functor.map_comp, hP.map_comp_fold, map_fold, map_fold, ← Category.assoc,
    hP'.map_comp_fold]
  simp [pushInto, Category.assoc]

/-- The comparison of the units. -/
noncomputable def unitMapIso : hP'.unitObj ≅ (levelFunctor η 1).obj hP.unitObj :=
  (gammaPr P' gammaFromZero).mapIso
      (hP'.zeroIso _ ((levelFunctor η 0).obj (hP.lift Fin.elim0))) ≪≫
    eqToIso (levelFunctor_obj η gammaFromZero _).symm

/-- The comparisons of the units commute. -/
theorem map_baseIso {m : ℕ} (W : gammaLevel P m) :
    (unitMapIso η hP hP').hom ≫ pushInto η (hP.baseIso W).hom =
      (hP'.baseIso ((levelFunctor η m).obj W)).hom := by
  have hz := levelFunctor_obj η (gammaToZero m) W
  simp only [unitMapIso, baseIso, pushInto, cmp, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    Iso.symm_hom, Iso.app_inv, eqToIso.inv, eqToHom_app, Functor.map_comp, levelFunctor_map,
    eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans]
  rw [← Category.assoc, ← Functor.map_comp, hP'.zero_hom_ext
    ((hP'.zeroIso _ _).hom ≫ (levelFunctor η 0).map _)
    ((hP'.zeroIso (hP'.lift Fin.elim0) _).hom ≫ eqToHom hz.symm), Functor.map_comp,
    eqToHom_map, Category.assoc, eqToHom_trans]

/-- **The functor at `⟨1⟩` of a natural transformation is braided monoidal.** -/
theorem nonempty_braided_map :
    letI := hP.monoidalCategory
    letI := hP.symmetricCategory
    letI := hP'.monoidalCategory
    letI := hP'.symmetricCategory
    Nonempty (levelFunctor η 1).Braided := by
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  let := hP'.monoidalCategory
  let := hP'.symmetricCategory
  let Φ := levelFunctor η 1
  let μ := tensorMapIso η hP hP'
  refine Functor.nonempty_braided_of_tensorator Φ μ (unitMapIso η hP hP')
    (fun f g => tensorMapIso_naturality η hP hP' f g) (fun x y z => ?_) (fun x => ?_)
    (fun x y => ?_)
  · change hP'.tensorFunctor.map ((μ x y).hom ×ₘ 𝟙 (Φ.obj z)) ≫
        (μ _ z).hom ≫ Φ.map (hP.assocIso x y z).hom =
      (hP'.assocIso _ _ _).hom ≫ hP'.tensorFunctor.map (𝟙 (Φ.obj x) ×ₘ (μ y z).hom) ≫
        (μ x _).hom
    rw [← cancel_mono (Φ.map (hP.foldIso split₁₂₃' (hP.tripleIso₁ x y z)
      (hP.foldIso split₂₃ (hP.tripleIso₂ x y z) (hP.tripleIso₃ x y z))).hom)]
    simp only [foldIso, asIso_hom, Category.assoc, ← Φ.map_comp, Φ, μ]
    rw [hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃', map_fold, map_fold,
      ← Category.assoc, hP'.map_comp_fold, ← Category.assoc (hP'.tensorFunctor.map _),
      hP'.map_comp_fold]
    simp only [pushInto, Category.id_comp, ← Category.assoc, map_fold]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc,
      hP'.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃']
  · change (hP'.leftIso (Φ.obj x)).hom = hP'.tensorFunctor.map
        ((unitMapIso η hP hP').hom ×ₘ 𝟙 (Φ.obj x)) ≫
      (μ _ x).hom ≫ Φ.map (hP.leftIso x).hom
    rw [← cancel_mono (pushInto η (hP.liftIso₁ x).hom)]
    simp only [pushInto, Category.assoc, Φ, μ]
    rw [← Category.assoc ((levelFunctor η 1).map (hP.leftIso x).hom), ← Functor.map_comp,
      hP.leftIso_fold (GammaSplit.unitLeft _), ← Category.assoc (tensorMapIso η hP hP' _ _).hom,
      map_fold, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      hP'.map_comp_fold, Category.id_comp, map_baseIso]
    exact hP'.leftIso_fold (GammaSplit.unitLeft _) _
  · change (μ x y).hom ≫ Φ.map (hP.braidIso x y).hom = (hP'.braidIso _ _).hom ≫ (μ y x).hom
    rw [← cancel_mono (Φ.map (hP.foldIso split₂.symm (hP.sndIso x y) (hP.fstIso x y)).hom)]
    simp only [foldIso, asIso_hom, Category.assoc, ← Φ.map_comp, Φ, μ]
    rw [hP.braidIso_fold split₂, map_fold, map_fold, ← Category.assoc, hP'.braidIso_fold split₂]

end HigherCat.SegalDiagram
