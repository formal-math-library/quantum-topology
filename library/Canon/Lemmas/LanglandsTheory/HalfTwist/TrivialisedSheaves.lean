import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegatedSection

/-!
# Half-twisted D-modules of a trivialised line

For a trivialised line every D-module is the inverse image of a half-twisted one along the section
of the gerbe of square roots: pull it back to the points with signs and twist it there by the signs.

## Main results

* `DerivedGeometry.Prestack.sectionMap_injective`: a sheaf is determined by its modules.
* `LanglandsTheory.exists_halfTwisted_sqrtSection`: the half-twisted D-module.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsStatement
open LanglandsTheory.SignTwist (twist)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The modules of a pulled back sheaf. -/
theorem sectionMap_underlyingPullback {Z : Prestack k} (f : Z ⟶ Y)
    (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sectionMap Z ((underlyingPullback f).app _ M) = dgPointsMap f ≫ sectionMap Y M := by
  unfold sectionMap
  rfl

/-- A sheaf is determined by its modules. -/
theorem sectionMap_injective : Function.Injective (sectionMap Y) := fun M N h => by
  have key : ∀ M : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (dgPoints Y : SSet.{u + 1}) ◁
      (SSet.yonedaEquiv.symm M : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ qcohFamily Y =
        fst _ _ ≫ sectionMap Y M := fun M => by
    rw [sectionMap_eq_qcohFamily, comp_lift_assoc, Category.comp_id, SSet.comp_const,
      SSet.yonedaEquiv_symm_zero]
    rfl
  exact SSet.yonedaEquiv.symm.injective (qcoh_hom_ext ((key M).trans
    ((congrArg (fst _ _ ≫ ·) h).trans (key N).symm)))

end DerivedGeometry.Prestack

namespace LanglandsTheory

/-- An invertible edge from the image of a vertex, under a further map. -/
theorem exists_edge_map {A B C : SSet.{u}} {g : A ⟶ B} {f : B ⟶ C} {h : A ⟶ C} (hh : h = g ≫ f)
    {a : A _⦋0⦌} {b : B _⦋0⦌} {c : C _⦋0⦌} (hc : f.app _ b = c) (r : Edge (g.app _ a) b)
    (hr : B.IsInvertibleEdge r.edge) : ∃ r' : Edge (h.app _ a) c, C.IsInvertibleEdge r'.edge := by
  subst hh hc
  obtain ⟨I⟩ := hr
  exact ⟨r.map f, ⟨(I.map f).ofEq rfl⟩⟩

variable {k : Type u}

/-- The points with signs, without their signs. -/
def forgetSigns [CommRing k] (X : ClassicalPrestack k) :
    (signedPoints X).toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := CategoryTheory.Prod.fst _ _
  w := rfl

/-- Minus one is the identity on the points without signs. -/
theorem dgPointsHomotopy_signedNeg_comp [CommRing k] (X : ClassicalPrestack k) :
    dgPointsHomotopy (deRhamHomotopy (signedNeg X)) (deRhamHomotopy_proj _) ≫
        dgPointsMap (ClassicalPrestack.deRhamMap (forgetSigns X)) =
      fst _ _ ≫ dgPointsMap (ClassicalPrestack.deRhamMap (forgetSigns X)) := by
  have h : InfinityCat.transformationFunctor (signedNeg X).toNatTrans ⋙ (forgetSigns X).toFunctor =
      CategoryTheory.Prod.snd _ _ ⋙ (forgetSigns X).toFunctor := by
    refine CategoryTheory.Functor.hext (fun ⟨i, a⟩ => by fin_cases i <;> rfl) ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨t, f⟩
    fin_cases i <;> fin_cases j <;> refine heq_of_eq ?_
    · exact Category.id_comp _
    · exact Category.id_comp _
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom t) (by decide)
    · exact Category.id_comp _
  ext d ⟨z, t⟩
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl)
  exact congrArg (Functor.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor
    z.1.1.1.1 ⋙ ·) h

/-- The points with the sign one on all their maps. -/
def withoutSigns [CommRing k] (X : ClassicalPrestack k) :
    X.toBasedCategory ⥤ᵇ (signedPoints X).toBasedCategory where
  toFunctor := Functor.prod' (𝟭 X.obj) ((Functor.const _).obj (SingleObj.star _))
  w := rfl

/-- Points without signs come from themselves. -/
theorem dgPointsMap_withoutSigns_comp [CommRing k] (X : ClassicalPrestack k) :
    dgPointsMap (ClassicalPrestack.deRhamMap (withoutSigns X)) ≫
      dgPointsMap (ClassicalPrestack.deRhamMap (forgetSigns X)) = 𝟙 _ := by
  ext d a
  rfl

/-- The signs of points without signs are one. -/
theorem signOf_pointSigns_withoutSigns [CommRing k] (X : ClassicalPrestack k)
    {d : SimplexCategoryᵒᵖ} (a : (dgPoints X.deRham : SSet.{u + 1}).obj d)
    (i j : ULift.{u} (Fin (d.unop.len + 1))) (hij : i ≤ j) :
    SignTwist.signOf (SignTwist.signsAt (pointSigns X)
      ((dgPointsMap (ClassicalPrestack.deRhamMap (withoutSigns X))).app d a)) hij = 1 :=
  rfl

/-- Pullback along the section of the gerbe goes through the points with signs. -/
theorem dmodPullback_sqrtSection [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k}
    {L : StackLine X} (e : StackLine.Iso (StackLine.trivial X) L) :
    dmodPullback (sqrtSection e) =
      dmodPullback (signedToGerbe e) ≫ dmodPullback (withoutSigns X) := by
  have key : ∀ {f g : X.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory},
      f.toFunctor = g.toFunctor → dmodPullback f = dmodPullback g := by
    rintro ⟨f, _⟩ ⟨g, _⟩ rfl
    rfl
  have hs : (sqrtSection e).toFunctor = ((withoutSigns X).comp (signedToGerbe e)).toFunctor :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ =>
      heq_of_eq (Category.comp_id ((sqrtSection e).map ψ)).symm
  rw [key hs]
  exact underlyingPullback_comp (ClassicalPrestack.deRhamMap (withoutSigns X))
    (ClassicalPrestack.deRhamMap (signedToGerbe e))

variable [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **For a trivialised line every D-module is the inverse image of a half-twisted one.** -/
theorem exists_halfTwisted_sqrtSection (e : StackLine.Iso (StackLine.trivial X) L)
    (M : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ (F : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (r : Edge ((dmodPullback (sqrtSection e)).app _ F) M),
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ∧
        (QCoh X.deRham : SSet.{u + 1}).IsInvertibleEdge r.edge := by
  let s := dgPointsMap (ClassicalPrestack.deRhamMap (forgetSigns X)) ≫ sectionMap X.deRham M
  have hp : s ≫ lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k) =
      lift (dgPoints.algebra _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sectionMap_proj M)).trans ?_)
    rw [comp_lift, dgPointsMap_algebra, SSet.comp_const]
  have hs : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    simpa using hp =≫ snd _ _
  obtain ⟨F, G, r, hF, hr, hG⟩ := exists_halfTwisted_twist e hs (by simpa using hp =≫ fst _ _)
    (fun a => isCoCartesianEdge_sectionMap M _)
    (by rw [← Category.assoc, dgPointsHomotopy_signedNeg_comp, Category.assoc])
  have ht : dgPointsMap (ClassicalPrestack.deRhamMap (withoutSigns X)) ≫
      twist s hs (pointSigns X) = sectionMap X.deRham M := by
    ext d a
    have h₁ := signOf_pointSigns_withoutSigns X a
    have h₂ := SignTwist.twist_app_of_forall _ hs (pointSigns X) _ h₁
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_withoutSigns_comp X) d) a
    exact h₂.trans (congrArg ((sectionMap X.deRham M).app d) h₃)
  have hM : (dmodPullback (withoutSigns X)).app _ G = M :=
    sectionMap_injective ((sectionMap_underlyingPullback _ G).trans
      ((congrArg (_ ≫ ·) hG).trans ht))
  obtain ⟨r', hr'⟩ := exists_edge_map (dmodPullback_sqrtSection e) hM r hr
  exact ⟨F, r', hF, hr'⟩

end LanglandsTheory

end
