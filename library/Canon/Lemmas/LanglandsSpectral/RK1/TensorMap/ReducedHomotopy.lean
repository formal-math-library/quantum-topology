import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Algebra
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal

/-!
# Natural transformations on the points over reduced algebras

The de Rham prestack of a prestack in groupoids only reads its points over reduced algebras, so a
transformation of two morphisms given and natural on those points gives a homotopy of the maps of
de Rham prestacks and an equivalence of the two pullbacks of D-modules.

## Main results

* `LanglandsSpectral.exists_deRhamHomotopy_of_reduced`.
* `LanglandsSpectral.areNaturallyEquivalent_dmodPullback_of_reduced`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open DerivedGeometry

noncomputable section

namespace LanglandsSpectral

/-- A transformation over the identity of a functor gives a functor on the cylinder over it. -/
theorem transformationFunctor_comp_of_eq {J D : Type (u + 1)} [Category.{u} J] [Category.{u} D]
    {E : Type (u + 1)} [Category.{u} E] {F G : J ⥤ D} (α : F ⟶ G) {H : D ⥤ E} {K : J ⥤ E}
    (hF : F ⋙ H = K) (hG : G ⋙ H = K)
    (hα : ∀ a, H.map (α.app a) =
      eqToHom ((Functor.congr_obj hF a).trans (Functor.congr_obj hG a).symm)) :
    InfinityCat.transformationFunctor α ⋙ H = CategoryTheory.Prod.snd _ _ ⋙ K := by
  refine CategoryTheory.Functor.ext (fun ⟨b, a⟩ => ?_) ?_
  · fin_cases b
    exacts [Functor.congr_obj hF a, Functor.congr_obj hG a]
  · rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    have hF' := Functor.congr_hom hF f
    have hG' := Functor.congr_hom hG f
    simp only [Functor.comp_map] at hF' hG'
    fin_cases b <;> fin_cases b'
    · exact (congrArg H.map (Category.id_comp _)).trans hF'
    · refine (H.map_comp _ _).trans ?_
      change H.map (α.app a) ≫ H.map (G.map f) = _
      rw [hα, hG']
      simp
      rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact (congrArg H.map (Category.id_comp _)).trans hG'

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- The points over reduced algebras. -/
abbrev reducedObjects (X : ClassicalPrestack k) : ObjectProperty X.obj := fun a =>
  _root_.IsReduced (X.p.obj a)

/-- The projection of chains of reduced points to their algebras. -/
abbrev reducedProjection (X : ClassicalPrestack k) :
    nerve (reducedObjects X).FullSubcategory ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap ((reducedObjects X).ι ⋙ X.p)

/-- Chains of points over reduced quotients are chains of reduced points. -/
theorem exists_reducedChains (X : ClassicalPrestack k) :
    ∃ K : (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k) : SSet.{u + 1}) ⟶
        fibreProduct (reducedProjection X) (animatedAlgebras.reducedPiZero k),
      K ≫ (fibreProduct (reducedProjection X) (animatedAlgebras.reducedPiZero k)).ι ≫ snd _ _ =
          (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ snd _ _ ∧
        K ≫ (fibreProduct (reducedProjection X) (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫
            nerveMap (reducedObjects X).ι =
          (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ := by
  have red : ∀ (n : SimplexCategoryᵒᵖ)
      (x : (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k) : SSet.{u + 1}).obj
        n) i, reducedObjects X ((x.1.1 : ComposableArrows X.obj n.unop.len).obj i) := by
    intro n x i
    have e : X.p.obj ((x.1.1 : ComposableArrows X.obj n.unop.len).obj i) =
        (CommAlgCat.nilradicalReduction k).obj
          (((animatedAlgebras.piZero k).app n x.1.2 :
            ComposableArrows (CommAlgCat.{u} k) n.unop.len).obj i) :=
      congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) n.unop.len => c.obj i) x.2
    change _root_.IsReduced (X.p.obj _)
    rw [e]
    exact ReducedPoints.isReduced_quotient_nilradical
  let K₀ : (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k) : SSet.{u + 1}) ⟶
      nerve (reducedObjects X).FullSubcategory :=
    { app := fun n => ↾fun x => (reducedObjects X).lift
        (x.1.1 : ComposableArrows X.obj n.unop.len) (red n x)
      naturality := fun n m f => rfl }
  refine ⟨Subcomplex.lift (lift K₀ ((fibreProduct X.pointsProjection
      (animatedAlgebras.reducedPiZero k)).ι ≫ snd _ _)) ?_, ?_, ?_⟩
  · rintro d _ ⟨x, rfl⟩
    exact x.2
  · exact (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)
  · refine (Subcomplex.lift_ι_assoc _ _ _).trans ((lift_fst_assoc _ _ _).trans ?_)
    ext n x
    rfl

variable {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (η : ∀ a, _root_.IsReduced (X.p.obj a) → (F.obj a ⟶ G.obj a))
  (hη : ∀ a ha, Y.p.map (η a ha) = eqToHom ((F.w_obj a).trans (G.w_obj a).symm))
  (hnat : ∀ {a b : X.obj} (ha : _root_.IsReduced (X.p.obj a)) (hb : _root_.IsReduced (X.p.obj b))
    (f : a ⟶ b), F.map f ≫ η b hb = η a ha ≫ G.map f)

include hη hnat

/-- **A natural transformation on reduced points gives a homotopy of de Rham maps.** -/
theorem exists_deRhamHomotopy_of_reduced :
    ∃ h : (ClassicalPrestack.deRham X).points ⊗ Δ[1] ⟶ (ClassicalPrestack.deRham Y).points,
      h ≫ (ClassicalPrestack.deRham Y).proj = fst _ _ ≫ (ClassicalPrestack.deRham X).proj ∧
        ι₀ ≫ h = Prestack.Hom.points (ClassicalPrestack.deRhamMap F) ∧
          ι₁ ≫ h = Prestack.Hom.points (ClassicalPrestack.deRhamMap G) := by
  let α : (reducedObjects X).ι ⋙ F.toFunctor ⟶ (reducedObjects X).ι ⋙ G.toFunctor :=
    { app := fun a => η a.obj a.property
      naturality := fun a b f => hnat a.property b.property f.hom }
  have hw : ∀ H : X.toBasedCategory ⥤ᵇ Y.toBasedCategory,
      ((reducedObjects X).ι ⋙ H.toFunctor) ⋙ Y.p = (reducedObjects X).ι ⋙ X.p := fun H => by
    rw [Functor.assoc, H.w]
  have hH : InfinityCat.nerveHomotopy α ≫ Y.pointsProjection =
      fst _ _ ≫ reducedProjection X := by
    ext n ⟨σ, t⟩
    exact (Functor.assoc _ _ _).trans
      (congrArg ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ ·)
        (transformationFunctor_comp_of_eq α (hw F) (hw G) fun a => hη a.obj a.property))
  obtain ⟨K, hK₂, hK₁⟩ := exists_reducedChains X
  let r := animatedAlgebras.reducedPiZero k
  let L := Subcomplex.lift _ (range_fibreProductHomotopy_le r hH)
  have hend : ∀ (H : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
      (hle : Subcomplex.range ((fibreProduct (reducedProjection X) r).ι ≫
        nerveMap ((reducedObjects X).ι ⋙ H.toFunctor) ▷ _) ≤ fibreProduct Y.pointsProjection r),
      K ≫ Subcomplex.lift _ hle = Prestack.Hom.points (ClassicalPrestack.deRhamMap H) := by
    intro H hle
    refine (cancel_mono (fibreProduct Y.pointsProjection r).ι).1 ?_
    change (K ≫ Subcomplex.lift _ hle) ≫ (fibreProduct Y.pointsProjection r).ι =
      Subcomplex.lift _ (ClassicalPrestack.range_deRhamMap_le H) ≫
        (fibreProduct Y.pointsProjection r).ι
    refine ((Category.assoc _ _ _).trans (congrArg (K ≫ ·) (Subcomplex.lift_ι _ _))).trans
      (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst]
      rw [show nerveMap ((reducedObjects X).ι ⋙ H.toFunctor) =
        nerveMap (reducedObjects X).ι ≫ ClassicalPrestack.pointsMap H from rfl]
      exact congrArg (· ≫ ClassicalPrestack.pointsMap H) hK₁
    · simp only [Category.assoc, whiskerRight_snd]
      exact hK₂
  have hrange : ∀ H : X.toBasedCategory ⥤ᵇ Y.toBasedCategory,
      Subcomplex.range ((fibreProduct (reducedProjection X) r).ι ≫
        nerveMap ((reducedObjects X).ι ⋙ H.toFunctor) ▷ _) ≤ fibreProduct Y.pointsProjection r := by
    intro H d y hy
    obtain ⟨⟨⟨x, a⟩, hx⟩, rfl⟩ := hy
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun T => nerveMap T) (hw H)) d) x
    exact h.trans hx
  refine ⟨K ▷ Δ[1] ≫ L, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (K ▷ Δ[1] ≫ ·)
      ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))).trans ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans ?_
    exact congrArg (fst _ _ ≫ ·) hK₂
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L) (ι₀_comp K).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (K ≫ ·)
        (end_fibreProductHomotopy r hH ι₀ (by intros; simp) (InfinityCat.ι₀_nerveHomotopy α)
          (hrange F))).trans (hend F _))))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L) (ι₁_comp K).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (K ≫ ·)
        (end_fibreProductHomotopy r hH ι₁ (by intros; simp) (InfinityCat.ι₁_nerveHomotopy α)
          (hrange G))).trans (hend G _))))

/-- **A natural transformation on reduced points identifies the pullbacks of D-modules.** -/
theorem areNaturallyEquivalent_dmodPullback_of_reduced [Algebra ℚ k] :
    InfinityCat.AreNaturallyEquivalent (ClassicalPrestack.dmodPullback F)
      (ClassicalPrestack.dmodPullback G) := by
  obtain ⟨h, hh, h₀, h₁⟩ := exists_deRhamHomotopy_of_reduced η hη hnat
  have := quasicategory_dgAlgebra k
  exact ⟨Prestack.pullbackHomotopy h hh, Prestack.lift_const_pullbackHomotopy _ h hh _ h₀,
    Prestack.lift_const_pullbackHomotopy _ h hh _ h₁,
    Prestack.isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k)
      h hh⟩

end LanglandsSpectral

end
