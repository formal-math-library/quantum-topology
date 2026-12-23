import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.FurtherTheory.DerivedGeometry.QCAffine.Descent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Sheaves on a prestack with an initial point

If the points of a prestack have an initial one, as on the spectrum of an algebra, then evaluation
at any presentation of that point by a simplicial algebra is an equivalence from the sheaves, with
their tensor product, to the modules over the simplicial algebra.  The presentation need not be
initial among the simplicial points: modules descend to the animated algebras, and the coCartesian
sections over all points are their values at the initial one.  That animated algebras are the
localisation of simplicial algebras is a hypothesis here.

## Main results

* `FurtherTheory.QCAffine.isEquivalence_qcEvaluation_of_isStronglyInitial_point`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory.QCAffine

variable {k : Type u} [CommRing k]

section Evaluation

variable {K K' X X' S T : SSet.{u}}

/-- The values at a vertex of a restricted family of maps. -/
theorem comp_ev (f : T ⟶ S) (z : S ⟶ (ihom K).obj X) (x : K _⦋0⦌) :
    f ≫ lift (SSet.const x) (𝟙 S) ≫ MonoidalClosed.uncurry z =
      lift (SSet.const x) (𝟙 T) ≫ MonoidalClosed.uncurry (f ≫ z) := by
  rw [comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left]

/-- The images of the values at a vertex of a family of maps. -/
theorem ev_comp (z : S ⟶ (ihom K).obj X) (φ : X ⟶ X') (x : K _⦋0⦌) :
    (lift (SSet.const x) (𝟙 S) ≫ MonoidalClosed.uncurry z) ≫ φ =
      lift (SSet.const x) (𝟙 S) ≫ MonoidalClosed.uncurry (z ≫ (ihom K).map φ) := by
  rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right]

/-- The values at a vertex of a family of composites are those at its image. -/
theorem ev_pre (z : S ⟶ (ihom K').obj X) (a : K ⟶ K') (x : K _⦋0⦌) :
    lift (SSet.const x) (𝟙 S) ≫ MonoidalClosed.uncurry (z ≫ (MonoidalClosed.pre a).app X) =
      lift (SSet.const (a.app _ x)) (𝟙 S) ≫ MonoidalClosed.uncurry z := by
  rw [SectionKan.uncurry_pre, lift_whiskerRight_assoc, const_comp]

end Evaluation

/-- **Sheaves on a prestack with an initial point are the modules over its algebra**, with the
tensor products, by evaluation at any presentation of the point. -/
theorem isEquivalence_qcEvaluation_of_isStronglyInitial_point
    (hL : IsLocalizationAt (nerveEdges (ProductDiagram.simplicialWeakEquivalences k))
      (animatedAlgebras.ofSimplicialAlgebraFunctor k)) (Y : Prestack k)
    (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) (hy : IsStronglyInitial y.1.1) :
    IsEquivalence (qcEvaluation Y y) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (animatedAlgebras k) NFin.{u + 1}
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  have hp := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨M, N, q, t, r, Ψ, D, E, hq, sq, hΨ, hD, hE, hDE⟩ := exists_descendedModules hL Y
  let b := (simplicialPointsOf.algebra Y).app _ y
  have hr : IsCoCartesianFibration r := hq.of_isPullback sq
  have := hr.1
  have := hp.1.1
  -- the fibre at the algebra of the point, as a base change of the descended family
  have hbase : lift (SSet.const b) (𝟙 NFin.{u + 1}) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k ▷ NFin.{u + 1} =
        lift (SSet.const y.1.1) (𝟙 NFin.{u + 1}) ≫ Y.proj ▷ NFin.{u + 1} := by
    rw [lift_whiskerRight, lift_whiskerRight, const_comp, const_comp]
    exact congrArg (fun v => lift (SSet.const v) (𝟙 NFin.{u + 1})) y.2.symm
  have sqb := (isPullback_familyFibre r b).paste_horiz sq
  rw [hbase] at sqb
  obtain ⟨e, heπ, het, he⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hy sqb
  -- the equivalence of the two families at that algebra
  let Ψb := fibreMap Ψ (show Ψ ≫ simplicialModuleFamilyProj k ≫ fst _ _ = r ≫ fst _ _ by
    rw [reassoc_of% hΨ.1]) b
  have hΨb : IsEquivalence Ψb :=
    hΨ.isEquivalence_baseChange (isPullback_familyFibre r b)
      (isPullback_familyFibre (simplicialModuleFamilyProj k) b)
      (Straightening.fibreMap_ι _ _ _) (by
        rw [familyFibreProj, familyFibreProj, ← Category.assoc, Straightening.fibreMap_ι,
          Category.assoc, reassoc_of% hΨ.1])
  have hproj : E ≫ coCartesianSectionsProj r (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) =
      coCartesianSectionsProj q (Y.proj ▷ NFin.{u + 1}) := by
    have h := hE =≫ snd _ _
    simp only [Category.assoc, whiskerRight_snd] at h
    exact h
  have hEv : E ≫ coCartesianSectionsEval r (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y =
      lift (SSet.const y) (𝟙 _) ≫ MonoidalClosed.uncurry (E ≫ (coCartesianSections r _).ι ≫
        fst _ _) := comp_ev _ _ _
  have hev : e ≫ (fibre (r ≫ fst _ _) b).ι = E ≫ coCartesianSectionsEval r
      (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y := by
    refine sq.hom_ext ?_ ?_
    · have h := hE =≫ fst _ _
      simp only [Category.assoc, whiskerRight_fst] at h
      rw [Category.assoc, het, hEv, ev_comp, Category.assoc, Category.assoc, h, ← Category.assoc,
        ev_pre]
      rfl
    · rw [Category.assoc, Category.assoc, coCartesianSectionsEval_comp,
        (isPullback_familyFibre r b).w, ← Category.assoc e, heπ, lift_whiskerRight, const_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst]
        erw [lift_fst]
        rw [comp_const, comp_const, comp_const]
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, Category.comp_id]
        erw [lift_snd]
        exact hproj.symm
  have hcomp : D ≫ qcEvaluation Y y = e ≫ Ψb := by
    have h := hDE =≫ fst _ _
    simp only [Category.assoc, whiskerRight_fst] at h
    have hDv : D ≫ coCartesianSectionsEval (simplicialModuleFamilyProj k)
        (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y =
      lift (SSet.const y) (𝟙 _) ≫ MonoidalClosed.uncurry (D ≫ (QCTensor Y).ι ≫ fst _ _) :=
        comp_ev _ _ _
    rw [← cancel_mono (fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1}) b).ι,
      Category.assoc, Category.assoc, qcEvaluation_ι, Straightening.fibreMap_ι, reassoc_of% hev,
      hDv, h, ← Category.assoc E _ Ψ, hEv, ev_comp, Category.assoc, Category.assoc]
  have := quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have := (isSymmetricMonoidal_qcProj hp Y).isCoCartesianFibration.1
  have : Quasicategory (QCTensor Y : SSet.{u + 1}) := quasicategory_of_innerFibration (qcProj Y)
  have := hq.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_coCartesianSections_of_innerFibration q (Y.proj ▷ NFin.{u + 1})
  have := Straightening.innerFibration_of_isPullback (isPullback_familyFibre r b) inferInstance
  have := quasicategory_of_innerFibration (familyFibreProj r b)
  have he' : IsEquivalence e := isEquivalence_of_trivialFibration e fun n =>
    he _ (MorphismProperty.monomorphisms.infer_property _)
  exact hD.isEquivalence.of_comp_left (hcomp ▸ he'.comp hΨb)

end FurtherTheory.QCAffine

end
