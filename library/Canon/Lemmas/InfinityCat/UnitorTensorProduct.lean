import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition

/-!
# Unital actions exhibit tensor products

Let `S` be an object of `U` at which evaluation is an equivalence from the colimit-preserving
functors `U ⟶ E` to `E` for every presentable stable `E`, as for spectra and the sphere.  Then every
functor `a : U × C ⟶ C` that preserves colimits in each variable and for which `a (S, -)` is the
identity exhibits `C` as the tensor product of `U` and `C`: composition with it is inverse to
restriction to `S`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.1.

## Main result

* `InfinityCat.isStableTensorProduct_of_unit`: the universal property.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

namespace InfinityCat

variable {U C : SSet.{u}} [Quasicategory C] {S : U _⦋0⦌}

omit [Quasicategory C] in
/-- A map carrying one class of objects into another restricts to the full subcategories. -/
theorem exists_lift_fullSubcomplex {A B : SSet.{u}} {P : Set (A _⦋0⦌)} {Q : Set (B _⦋0⦌)}
    (φ : A ⟶ B) (h : ∀ x ∈ P, φ.app _ x ∈ Q) :
    ∃ R : (fullSubcomplex A P : SSet.{u}) ⟶ fullSubcomplex B Q,
      R ≫ (fullSubcomplex B Q).ι = (fullSubcomplex A P).ι ≫ φ :=
  ⟨Subcomplex.lift ((fullSubcomplex A P).ι ≫ φ) (range_le_fullSubcomplex (P := Q) _ fun x =>
    h x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)), Subcomplex.lift_ι _ _⟩

/-- **A unital action is a tensor product.** -/
theorem isStableTensorProduct_of_unit {a : U ⊗ C ⟶ C}
    (ha : PreservesColimitsInEachVariable.{w} a)
    (hunit : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 C) ≫ a) (𝟙 C))
    (hC : IsPresentable.{w} C) (hCs : SSet.IsStableCategory C)
    (hU : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S)) :
    IsStableTensorProduct.{w} a := by
  refine ⟨⟨inferInstance, hC⟩, hCs, ha, fun E hE hEp hEs => ?_⟩
  let ι := lift (SSet.const S) (𝟙 C)
  let L := cocontinuousFunctors.{w} C E
  let B := biCocontinuousFunctors.{w} U C E
  have hsym : ∀ {X : SSet.{u}} (x : ((ihom X).obj E) _⦋0⦌),
      (homVertexEquiv X E).symm x = SSet.homOfVertex x := fun _ => rfl
  obtain ⟨R, hR⟩ : ∃ R : (L : SSet.{u}) ⟶ B, R ≫ B.ι = L.ι ≫ (pre a).app E :=
    exists_lift_fullSubcomplex (P := cocontinuousMaps.{w} C E)
      (Q := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (U ⊗ C) E).symm x)}) _
      fun x hx => by
        rw [Set.mem_ofPred_eq, hsym, SSet.homOfVertex_pre_app_vertex]
        exact ha.comp hx
  refine ⟨R, hR, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : (B : SSet.{u}) ⟶ L, r ≫ L.ι = B.ι ≫ (pre ι).app E :=
    exists_lift_fullSubcomplex
      (P := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (U ⊗ C) E).symm x)})
      (Q := cocontinuousMaps.{w} C E) _ fun x hx => by
        rw [Set.mem_ofPred_eq, hsym] at hx
        change SSet.PreservesSmallColimits.{w} (homOfVertex _)
        rw [SSet.homOfVertex_pre_app_vertex]
        exact hx.2 S
  have hid : AreNaturallyEquivalent ((pre a).app E ≫ (pre ι).app E) (𝟙 ((ihom C).obj E)) := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    simpa only [MonoidalClosed.pre_id, NatTrans.id_app] using hunit.pre (E := E)
  have : Quasicategory (L : SSet.{u}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have : Quasicategory (B : SSet.{u}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  refine ⟨inferInstance, inferInstance, r, AreNaturallyEquivalent.symm ?_, ?_⟩
  · refine areNaturallyEquivalent_of_comp_ι ?_
    change AreNaturallyEquivalent ((R ≫ r) ≫ L.ι) (𝟙 _ ≫ L.ι)
    rw [Category.assoc, hr, ← Category.assoc, hR, Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using hid.comp_left L.ι
  · -- both agree after restriction to `S`
    obtain ⟨W, hW, hWe⟩ := exists_isEquivalence_firstCocontinuous (hU E hE hEp hEs) C
    obtain ⟨-, -, T, hT, -⟩ := hWe
    obtain ⟨incl, hi⟩ : ∃ incl : (B : SSet.{u}) ⟶
        (fullSubcomplex _ (firstCocontinuous.{w} U C E) : SSet.{u}),
        incl ≫ (fullSubcomplex _ _).ι = B.ι := by
      obtain ⟨i, hi⟩ := exists_lift_fullSubcomplex
        (P := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (U ⊗ C) E).symm x)})
        (Q := firstCocontinuous.{w} U C E) (𝟙 ((ihom (U ⊗ C)).obj E)) fun x hx => by
          rw [Set.mem_ofPred_eq, hsym] at hx
          exact hx.1
      exact ⟨i, hi.trans (Category.comp_id _)⟩
    have hs : AreNaturallyEquivalent ((r ≫ R ≫ incl) ≫ W) (incl ≫ W) := by
      refine areNaturallyEquivalent_of_comp_ι ?_
      simp only [Category.assoc]
      rw [hW, reassoc_of% hi, reassoc_of% hR, ← hr]
      simpa only [Category.comp_id] using (hid.comp_left L.ι).comp_left r
    have : AreNaturallyEquivalent (r ≫ R ≫ incl) incl := by
      refine AreNaturallyEquivalent.trans ?_ ((AreNaturallyEquivalent.trans
        (hs.comp_right T) ?_))
      · simpa only [Category.comp_id, Category.assoc] using hT.comp_left (r ≫ R ≫ incl)
      · simpa only [Category.comp_id, Category.assoc] using (hT.comp_left incl).symm
    refine areNaturallyEquivalent_of_comp_ι ?_
    have := this.comp_right (fullSubcomplex _ (firstCocontinuous.{w} U C E)).ι
    simp only [Category.assoc, hi] at this
    change AreNaturallyEquivalent ((r ≫ R) ≫ B.ι) (𝟙 _ ≫ B.ι)
    simpa only [Category.assoc, Category.id_comp] using this

end InfinityCat
