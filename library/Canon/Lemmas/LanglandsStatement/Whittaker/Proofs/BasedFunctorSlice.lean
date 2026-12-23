import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SliceScheme

/-!
# Dg points of a map out of an affine scheme as maps out of one point

A map `h` of prestacks from the points of an affine scheme `Y` is determined by its value at the
tautological point: every point of `Y` receives exactly one map from it, so the image of a point
comes with a map from the image `a₀` of the tautological one.  So the dg points of `h` go through
the dg points with a map from `a₀`, by a strict section of the trivial fibration from these to
the dg points of `Y`.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_dgPointsMap_factor`: the factorisation.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemePointOfDgPoint
  isPullback_schemePointOfDgPoint)

/-- Functors to a category of elements are equal when their objects and their composites with the
projection are. -/
theorem CategoryTheory.CategoryOfElements.functor_ext {C D : Type*} [Category C] [Category D]
    {F : C ⥤ Type u} {P Q : D ⥤ F.Elements} (ho : ∀ z, P.obj z = Q.obj z)
    (h : P ⋙ CategoryOfElements.π F = Q ⋙ CategoryOfElements.π F) : P = Q := by
  refine CategoryTheory.Functor.ext ho fun z w f => (CategoryOfElements.π F).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] (X : ClassicalPrestack k) {Y : Over (Spec (CommRingCat.of k))}

/-- The tautological point of an affine scheme maps exactly once to every point. -/
theorem exists_forall_hom_eq_tautological {R : CommAlgCat.{u} k}
    (e₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y) [IsIso e₀]
    (z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements) :
    ∃ ψ : Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj Y) R e₀ ⟶ z,
      ∀ ψ', ψ' = ψ := by
  obtain ⟨f, hf⟩ := ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_bijective
    (op z.1) (op R)).2 ((show (algSpec _).obj (op z.1) ⟶ Y from z.2) ≫ inv e₀)
  have hf' : (algSpec (CommRingCat.of k)).map f.unop.op ≫ e₀ = z.2 := by
    rw [Quiver.Hom.op_unop, hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨⟨f.unop, hf'⟩, fun ψ => CategoryOfElements.ext _ _ _ ?_⟩
  exact congrArg Quiver.Hom.unop ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
    ((cancel_mono e₀).1 ((show (algSpec (CommRingCat.of k)).map ψ.1.op ≫ e₀ = z.2 from ψ.2).trans
      hf'.symm)))

/-- The spectrum of the algebra of the image of the tautological point, over the scheme. -/
def tautologicalSpec {R : CommAlgCat.{u} k} (e₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y)
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ X.toBasedCategory) :
    (algSpec (CommRingCat.of k)).obj (op (X.p.obj (h.toFunctor.obj ⟨R, e₀⟩))) ⟶ Y :=
  (algSpec (CommRingCat.of k)).map (eqToHom (Functor.congr_obj h.w ⟨R, e₀⟩).symm).op ≫ e₀

instance isIso_tautologicalSpec {R : CommAlgCat.{u} k}
    (e₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y) [IsIso e₀]
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ X.toBasedCategory) :
    IsIso (tautologicalSpec X e₀ h) := by
  have : IsIso ((algSpec (CommRingCat.of k)).map
      (eqToHom (Functor.congr_obj h.w ⟨R, e₀⟩).symm).op) :=
    inferInstance
  exact IsIso.comp_isIso' this ‹_›

/-- A map out of the points of an affine scheme lifts strictly to the maps out of the image of the
tautological point. -/
theorem exists_section_sliceToScheme {R : CommAlgCat.{u} k}
    (e₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y) [IsIso e₀]
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ X.toBasedCategory) :
    ∃ G : (schemePointsPrestack Y).obj ⥤ (X.mapsFrom (h.toFunctor.obj ⟨R, e₀⟩)).Elements,
      G ⋙ CategoryOfElements.π _ = h.toFunctor ∧
        G ⋙ sliceToScheme X (tautologicalSpec X e₀ h) = 𝟭 _ := by
  choose ψ hψ using exists_forall_hom_eq_tautological e₀
  refine ⟨{
    obj := fun z => ⟨h.toFunctor.obj z, ULift.up (h.toFunctor.map (ψ z))⟩
    map := fun {z w} f => ⟨h.toFunctor.map f, ULift.ext _ _
      ((h.toFunctor.map_comp _ _).symm.trans (congrArg h.toFunctor.map (hψ w _)))⟩
    map_id := fun z => CategoryOfElements.ext _ _ _ (h.toFunctor.map_id z)
    map_comp := fun f g => CategoryOfElements.ext _ _ _ (h.toFunctor.map_comp f g) }, rfl, ?_⟩
  refine CategoryOfElements.functor_ext (fun z => Functor.Elements.ext _ _
    (Functor.congr_obj h.w z) ?_) h.w
  change (algSpec (CommRingCat.of k)).map (eqToHom (Functor.congr_obj h.w z)).op ≫
    ((algSpec (CommRingCat.of k)).map (X.p.map (h.toFunctor.map (ψ z))).op ≫
      tautologicalSpec X e₀ h) = z.2
  have key : (eqToHom (Functor.congr_obj h.w ⟨R, e₀⟩).symm ≫
      X.p.map (h.toFunctor.map (ψ z)) ≫ eqToHom (Functor.congr_obj h.w z) : R ⟶ z.1) =
      (ψ z).1 :=
    (show ∀ {A A' B B' : CommAlgCat.{u} k} (a : A = A') (b : B = B') (f : A ⟶ B) (g : A' ⟶ B'),
        g = eqToHom a.symm ≫ f ≫ eqToHom b → eqToHom a ≫ g ≫ eqToHom b.symm = f from
      fun a b f g hg => by subst a b; simpa using hg) _ (Functor.congr_obj h.w z).symm _ _
        (Functor.congr_hom h.w (ψ z))
  rw [tautologicalSpec]
  refine Eq.trans ?_ ((congrArg (fun m : R ⟶ z.1 => (algSpec (CommRingCat.of k)).map m.op ≫ e₀)
    key).trans (ψ z).2)
  simp only [op_comp, Functor.map_comp, Category.assoc]
  rfl

/-- **The dg points of a map out of an affine scheme go through the slice under the image of the
tautological point**, strictly over the dg points of the scheme. -/
theorem exists_dgPointsMap_factor {R : CommAlgCat.{u} k}
    (e₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y) [IsIso e₀]
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ X.toBasedCategory) :
    ∃ σ : (Prestack.dgPoints (schemeDeRham Y) : SSet.{u + 1}) ⟶
        (nerveElements (classicalPoints X) (X.mapsFrom (h.toFunctor.obj ⟨R, e₀⟩))).left,
      σ ≫ slicePoints X (h.toFunctor.obj ⟨R, e₀⟩) = Prestack.dgPointsMap (deRhamMap h) ∧
        σ ≫ sliceScheme X (tautologicalSpec X e₀ h) = 𝟙 _ := by
  obtain ⟨G, hπ, hG⟩ := exists_section_sliceToScheme X e₀ h
  have hc : Prestack.dgPointsMap (deRhamMap h) ≫ classicalPoints X =
      (schemePointOfDgPoint Y ≫ nerveMap G) ≫ nerveMap (CategoryOfElements.π _) := by
    refine Eq.trans ?_ (((Category.assoc (schemePointOfDgPoint Y) (nerveMap G) _).trans
      (congrArg (schemePointOfDgPoint Y ≫ ·) (congrArg nerveMap hπ :))).symm)
    ext d x
    rfl
  refine ⟨pullback.lift (Prestack.dgPointsMap (deRhamMap h)) (schemePointOfDgPoint Y ≫ nerveMap G)
    hc, pullback.lift_fst _ _ _, (isPullback_schemePointOfDgPoint Y).hom_ext ?_ ?_⟩
  · rw [Category.assoc, sliceScheme_point, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (schemePointOfDgPoint Y ≫ ·) ?_).trans
      (Category.comp_id _))
    change nerveMap (G ⋙ sliceToScheme X _) = _
    rw [hG]
    rfl
  · rw [Category.assoc, sliceScheme_algebra, Category.id_comp, ← Category.assoc]
    refine (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_
    exact Prestack.dgPointsMap_algebra _

end DerivedGeometry.ClassicalPrestack

end
