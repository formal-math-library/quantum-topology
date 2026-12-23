import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Functors
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Pull

/-!
# The path object of an identified multifusion 2-category

The equivalences in a multifusion 2-category with identified centres form another one, with the
constant equivalences at the central endomorphisms.  The source and the target of an equivalence
are compatible monoidal equivalences with a common section, so they have the same image in every
groupoid.

## Main definitions

* `FurtherNotions.PathGray.pathObject X`: the equivalences in `X`.
* `FurtherNotions.PathGray.pathObjectSource X`, `FurtherNotions.PathGray.pathObjectTarget X`: their ends.
* `FurtherNotions.PathGray.pathObjectConstant X`: the constant equivalences.

## Main results

* `FurtherNotions.PathGray.map_source_eq_map_target`: the ends have the same image in every groupoid.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

section Square

variable {B : LinearTwoCat.{w, u} k} {x y : pathTwoCat B}

/-- 2-morphisms between squares with the same source are equal. -/
theorem ext_src {f g : x ⟶ y} {η θ : f ⟶ g} (h : cell η.1.1 = cell θ.1.1) : η = θ :=
  have := (isEquivalence_source B).1 x y
  ((source B).map x y).map_injective (eq_of_cell h)

/-- 2-morphisms with the same source agree up to the names of their ends. -/
theorem comp_eqToHom_of_src {f f' g g' : x ⟶ y} {η : f ⟶ g} {θ : f' ⟶ g'} {h : g = g'} {h' : f = f'}
    (hη : cell η.1.1 = cell θ.1.1) : η ≫ eqToHom h = eqToHom h' ≫ θ := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ext_src hη

/-- The square of an endomorphism of an equivalence does not change with the name of the latter. -/
theorem sq_castEnd (h : x = y) (f : x ⟶ x) :
    sq (Path.Hom.iso ((castEnd h).obj f)) = sq (Path.Hom.iso f) := by
  subst h; rfl

end Square

section Section

variable {ι : Type} {D₁ D₂ : LinearGrayCat.{w, u} k ι} {Φ : D₁ ⟶ D₂} {Ψ : D₂ ⟶ D₁}
  (h : Φ ≫ Ψ = 𝟙 D₁) (i : ι)

include h in
/-- A section of a strict functor gives one on the endomorphisms of a unit. -/
theorem endMap_comp_endMap :
    LinearGrayCat.Functor.endMap Φ i ⋙ LinearGrayCat.Functor.endMap Ψ i = 𝟭 (D₁.EndUnit i) :=
  (LinearGrayCat.Functor.endMap_comp_eq Φ Ψ i).symm.trans
    ((congrArg (LinearGrayCat.Functor.endMap · i) h).trans rfl)

/-- The section on the endomorphisms of a unit is monoidal. -/
theorem isMonoidal_endMap_comp : NatTrans.IsMonoidal (eqToHom (endMap_comp_endMap h i)) where
  unit := by
    simp only [eqToHom_app, Functor.LaxMonoidal.comp_ε, eqToHom_trans, eqToHom_map,
      LinearGrayCat.Functor.endMap_ε, Functor.LaxMonoidal.id_ε]
    exact eqToHom_refl _ _
  tensor X Y := by
    simp only [eqToHom_app, Functor.LaxMonoidal.comp_μ, eqToHom_map, eqToHom_trans,
      LinearGrayCat.Functor.endMap_μ, Functor.LaxMonoidal.id_μ]
    rw [MonoidalCategory.tensorHom_def]
    simp

end Section

section Central

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- The constant equivalences on the endomorphisms of a unit. -/
abbrev constEnd (i : ι) : D.EndUnit i ⥤ (path D).EndUnit i :=
  LinearGrayCat.Functor.endMap (pathConstant D) i

/-- The source of the constant equivalences. -/
theorem constEnd_source (i : ι) :
    constEnd D i ⋙ LinearGrayCat.Functor.endMap (pathSource D) i = 𝟭 _ :=
  endMap_comp_endMap (pathConstant_pathSource D) i

/-- The right action of a constant endomorphism is an interchange. -/
theorem sq_actRight (x : (path D).hom i j) (z : D.EndUnit i) :
    sq (Path.Hom.iso (((path D).actRight x).obj ((constEnd D i).obj z))) =
      crossSq D (arr z) (arr (Path.mor x)) := by
  refine (sq_castEnd _ _).trans ((sq_rightHom (x : Path (D.hom i j)) (constHom z)).trans ?_)
  exact (congrArg (hpaste · _) (mapSq_idNat _ _)).trans (idNat_hpaste rfl)

/-- The left action of a constant endomorphism is an interchange. -/
theorem sq_actLeft (x : (path D).hom i j) (z : D.EndUnit j) :
    sq (Path.Hom.iso (((path D).actLeft x).obj ((constEnd D j).obj z))) =
      crossSqInv D (arr (Path.mor x)) (arr z) := by
  refine (sq_castEnd _ _).trans ((sq_leftHom (x : Path (D.hom i j)) (constHom z)).trans ?_)
  exact (congrArg (hpaste _ ·) (mapSq_idNat _ _)).trans (hpaste_idNat rfl)

variable {D} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (J : D.CentralFunctor E)

/-- The half-braidings past the ends of an equivalence, as one past the equivalence. -/
def pathHalfBraiding (e : E) (x : (path D).hom i j) :
    ((path D).actRight x).obj ((constEnd D i).obj ((J.fn i).obj e)) ≅
      ((path D).actLeft x).obj ((constEnd D j).obj ((J.fn j).obj e)) :=
  Path.Hom.isoMk
    (castIso (J.halfBraiding e (Path.src x))
      ((arr_actRight D _ _).trans (congrArg (fun S => arr S.left) (sq_actRight D x _)).symm)
      ((arr_actLeft D _ _).trans (congrArg (fun S => arr S.left) (sq_actLeft D x _)).symm))
    (castIso (J.halfBraiding e (Path.tgt x))
      ((arr_actRight D _ _).trans (congrArg (fun S => arr S.right) (sq_actRight D x _)).symm)
      ((arr_actLeft D _ _).trans (congrArg (fun S => arr S.right) (sq_actLeft D x _)).symm))
    (legsComm_of_cell (n := D.swapRight ((J.fn i).obj e) (Path.mor x))
      (m := D.swapLeft ((J.fn j).obj e) (Path.mor x)) (J.natural e (Path.mor x)) rfl rfl
      ((cell_swapRight_hom D _ _).trans
        (congrArg (fun S => cell S.iso.hom) (sq_actRight D x _)).symm)
      ((cell_swapLeft_hom D _ _).trans (congrArg (fun S => cell S.iso.hom) (sq_actLeft D x _)).symm)
      (cell_castIso_hom _ _ _).symm (cell_castIso_hom _ _ _).symm)

/-- The central functor to the equivalences in `D` over a central functor to `D`. -/
noncomputable abbrev pathCentral : (path D).CentralFunctor E :=
  pullCentral (pathSource D) (fun _ _ => (isEquivalence_source _).1) (constEnd D)
    (constEnd_source D) J (isMonoidal_endMap_comp (pathConstant_pathSource D))
    fun _ => ⟨inferInstance, inferInstance⟩

/-- The source of a half-braiding past an equivalence is that past its source. -/
theorem cell_source_halfBraiding (e : E) (x : (path D).hom i j) :
    mapCell (source (D.hom i j)) (cell ((pathCentral J).halfBraiding e x).hom) =
      cell (J.halfBraiding e (Path.src x)).hom :=
  cell_pullBraiding (pathSource D) (fun _ _ => (isEquivalence_source _).1) (constEnd D)
    (constEnd_source D) J e x

/-- The target of a half-braiding past an equivalence is that past its target. -/
theorem cell_target_halfBraiding (e : E) (x : (path D).hom i j) :
    mapCell (target (D.hom i j)) (cell ((pathCentral J).halfBraiding e x).hom) =
      cell (J.halfBraiding e (Path.tgt x)).hom := by
  have h : ((pathCentral J).halfBraiding e x).hom = (pathHalfBraiding J e x).hom :=
    ext_src ((cell_source_halfBraiding J e x).trans (cell_castIso_hom _ _ _).symm)
  exact (congrArg (fun η => mapCell (target _) (cell η)) h).trans (cell_castIso_hom _ _ _)

/-- The constant equivalences are compatible with the central functors. -/
def constantCompat : LinearGrayCat.CentralFunctor.Compat (pathConstant D) J (pathCentral J) where
  iso i := Iso.refl (J.fn i ⋙ constEnd D i)
  isMonoidal i := NatTrans.IsMonoidal.id
  halfBraiding e i j x := by
    refine (congrArg ((((pathConstant D).fn i j).map x x).map (J.halfBraiding e x).hom ≫ ·)
      ((congrArg (eqToHom _ ≫ ·) (((path D).actLeft _).map_id _)).trans
        (Category.comp_id _))).trans (Eq.trans ?_ (congrArg (eqToHom _ ≫ ·)
          ((congrArg (· ≫ _) (((path D).actRight _).map_id _)).trans (Category.id_comp _))).symm)
    exact comp_eqToHom_of_src (cell_source_halfBraiding J e (constObj x)).symm

end Central

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  (X : StrictIdentified.{w, u} (k := k) π)

/-- The equivalences in an identified multifusion 2-category form another one. -/
noncomputable def pathObject : StrictIdentified.{w, u} (k := k) π :=
  pullObject X (pathSource _) (fun _ _ => isEquivalence_source _) (fun _ _ x => ⟨constObj x, rfl⟩)
    (constEnd _) (fun _ => ⟨inferInstance, inferInstance⟩) (constEnd_source _)
    (isMonoidal_endMap_comp (pathConstant_pathSource _))

section End

variable {X} {Ψ : path X.toCentralCat.toGrayCat ⟶ X.toCentralCat.toGrayCat}
  (h : CategoryStruct.comp (Y := path X.toCentralCat.toGrayCat) (pathConstant _) Ψ = 𝟙 _)
  (he : (LinearGrayCat.Functor.fn Ψ 0 0).IsEquivalence)
  (hb : ∀ (e : E) {i j : Fin 1} (x : (path X.toCentralCat.toGrayCat).hom i j),
    mapCell (LinearGrayCat.Functor.fn Ψ i j)
        (cell ((pathCentral X.toCentralCat.central).halfBraiding e x).hom) =
      cell (X.toCentralCat.central.halfBraiding e (LinearGrayCat.Functor.obj Ψ i j x)).hom)

/-- An end of equivalences, as a compatible monoidal equivalence. -/
noncomputable def pathObjectEnd : pathObject X ⟶ X :=
  pullObjectHom X _ _ _ _ _ _ _ Ψ he (endMap_comp_endMap h) (isMonoidal_endMap_comp h) hb

end End

/-- The source of equivalences, as a compatible monoidal equivalence. -/
noncomputable def pathObjectSource : pathObject X ⟶ X :=
  pathObjectEnd (pathConstant_pathSource _) (isEquivalence_source _)
    fun e _ _ x => cell_source_halfBraiding _ e x

/-- The target of equivalences, as a compatible monoidal equivalence. -/
noncomputable def pathObjectTarget : pathObject X ⟶ X :=
  pathObjectEnd (pathConstant_pathTarget _) (isEquivalence_target _)
    fun e _ _ x => cell_target_halfBraiding _ e x

/-- The constant equivalences, as a compatible monoidal equivalence. -/
noncomputable def pathObjectConstant : X ⟶ pathObject X where
  toHom := ⟨pathConstant _, constantCompat _⟩
  isEquivalence := isEquivalence_constant _
  centreIso := Iso.refl _
  isMonoidal := NatTrans.IsMonoidal.id
  square e := (Category.comp_id _).trans
    ((pullObject_square X _ _ _ _ _ _ _ e).symm.trans (Category.id_comp _).symm)

/-- The constant equivalences are a section of the ends. -/
theorem pathObjectConstant_end {Ψ : path X.toCentralCat.toGrayCat ⟶ X.toCentralCat.toGrayCat}
    (h : CategoryStruct.comp (Y := path X.toCentralCat.toGrayCat) (pathConstant _) Ψ = 𝟙 _)
    (he : (LinearGrayCat.Functor.fn Ψ 0 0).IsEquivalence)
    (hb : ∀ (e : E) {i j : Fin 1} (x : (path X.toCentralCat.toGrayCat).hom i j),
      mapCell (LinearGrayCat.Functor.fn Ψ i j)
          (cell ((pathCentral X.toCentralCat.central).halfBraiding e x).hom) =
        cell (X.toCentralCat.central.halfBraiding e (LinearGrayCat.Functor.obj Ψ i j x)).hom) :
    pathObjectConstant X ≫ pathObjectEnd h he hb = 𝟙 X := by
  refine StrictIdentified.Hom.ext' (CentralCat.Hom.ext' h fun i e => ?_) fun z => ?_
  · refine (heq_of_eq ?_).trans (eqToHom_heq_id_cod _ _
      (Functor.congr_obj (LinearGrayCat.Functor.endMap_comp_eq _ Ψ i) _ |>.trans
        (Functor.congr_obj (endMap_comp_endMap h i) _)))
    refine (CentralCat.comp_app _ _ i e).trans ((congrArg (eqToHom _ ≫ ·) (congrArg₂ (· ≫ ·)
      ((LinearGrayCat.Functor.endMap Ψ i).map_id _) (sectionIso_app Ψ (constEnd _)
        (endMap_comp_endMap h) (X.toCentralCat.central.fn i) e))).trans ?_)
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)
  · refine (heq_of_eq ?_).trans (eqToHom_heq_id_cod _ _
      (Functor.congr_obj (LinearGrayCat.Functor.endMap_comp_eq _ Ψ 0) _ |>.trans
        (Functor.congr_obj (endMap_comp_endMap h 0) _)))
    refine (StrictIdentified.compIso_app _ _ z).trans ((congrArg (eqToHom _ ≫ ·) (congrArg₂
      (· ≫ ·) ((LinearGrayCat.Functor.endMap Ψ 0).map_id _) (sectionIso_app Ψ (constEnd _)
        (endMap_comp_endMap h) X.identification.centre z))).trans ?_)
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

/-- **The ends of equivalences have the same image in every groupoid.** -/
theorem map_source_eq_map_target {H : Type*} [Groupoid H]
    (G : StrictIdentified.{w, u} (k := k) π ⥤ H) :
    G.map (pathObjectSource X) = G.map (pathObjectTarget X) := by
  rw [← cancel_epi (G.map (pathObjectConstant X)), ← G.map_comp, ← G.map_comp]
  exact congrArg G.map ((pathObjectConstant_end X _ _ _).trans
    (pathObjectConstant_end X _ _ _).symm)

end FurtherNotions.PathGray
