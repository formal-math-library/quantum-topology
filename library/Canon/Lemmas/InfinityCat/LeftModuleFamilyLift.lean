import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Evaluation

/-!
# Maps into left modules in a module

A map into the left modules over `A` in a module `(s, r)` is the same as a map to the sets with
a marked point, a map to `V`, a family of objects of the module over the sets with added steps
and two families of coCartesian edges, to `A` and to the objects of `V`, the family carrying the
inclusions of intervals that keep the last vertex to coCartesian edges.

## Main results

* `InfinityCat.leftModuleFamily.exists_lift`, `InfinityCat.leftModuleFamily.hom_ext`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

namespace leftModuleFamily

variable {V M K : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- Two maps into the left modules with the same set, the same object of `V` and the same
evaluation are equal. -/
theorem hom_ext {h h' : K ⟶ leftModuleFamily q s r A}
    (hb : h ≫ toBase q s r A = h' ≫ toBase q s r A)
    (ha : h ≫ toAlgebra q s r A = h' ≫ toAlgebra q s r A)
    (he : (NDelta.{u} 1 ◁ h) ≫ evaluation q s r A = (NDelta.{u} 1 ◁ h') ≫ evaluation q s r A) :
    h = h' := by
  have he' := congrArg (· ≫ fst _ _) he
  have he'' := congrArg (· ≫ snd _ _) he
  simp only [evaluation, Category.assoc, lift_fst, ← whiskerLeft_comp_assoc] at he'
  simp only [evaluation, Category.assoc, lift_snd, ← whiskerLeft_comp_assoc] at he''
  rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left] at he'
  rw [← cancel_mono (leftModuleVertices q s r A).ι]
  refine pullback.hom_ext ?_ (pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_)
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have := congrArg (· ≫ fst _ _) he''
      simp only [Category.assoc, tensorHom_fst] at this
      simp only [Category.assoc]
      exact (cancel_mono (coCartesianArrows q).ι).1
        (by simpa only [Category.assoc, leftModuleData.edges] using this)
    · have := congrArg (· ≫ snd _ _) he''
      simp only [Category.assoc, tensorHom_snd] at this
      simp only [Category.assoc]
      exact (cancel_mono (coCartesianArrows q).ι).1
        (by simpa only [Category.assoc, leftModuleData.edges] using this)
  · simpa only [Category.assoc, leftModuleData.sections, leftModuleData.toSections,
      stepSections.sections] using MonoidalClosed.uncurry_injective he'
  · exact hb
  · exact ha

/-- In a weak enrichment, a family over sets with added steps, with natural coCartesian edges from
its image to the algebra and to the objects of `V`, whose inclusions of intervals keeping the last
vertex are coCartesian, gives a map into the left modules. -/
theorem exists_lift (hM : IsWeakEnrichment q s r) (g : K ⟶ NMarked.{u} Unit) (c : K ⟶ V)
    (G : NDelta.{u} 1 ⊗ K ⟶ M) (e₁ e₂ : NDelta.{u} 1 ⊗ K ⟶ (coCartesianArrows q : SSet.{u}))
    (hc : c ≫ q = g ≫ NMarked.collapse)
    (hG : G ≫ s = (NDelta.{u} 1 ◁ g) ≫ uncurry (NMarked.addSteps ()))
    (h₁ : e₁ ≫ edgeSides q = lift (G ≫ r)
      (lift ((NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.keepSteps ()))
        (fst _ _ ≫ algebraFamily q A)))
    (h₂ : e₂ ≫ edgeSides q = lift (G ≫ r)
      (lift ((NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.forgetSteps ())) (snd _ _ ≫ c)))
    (hcart : ∀ (k : K _⦋0⦌) e, NDelta.IsLastVertexEdge e →
      IsCoCartesianEdge s (G.app _ (e, K.σ 0 k))) :
    ∃ h : K ⟶ leftModuleFamily q s r A, h ≫ toBase q s r A = g ∧ h ≫ toAlgebra q s r A = c ∧
      (NDelta.{u} 1 ◁ h) ≫ evaluation q s r A = lift G (lift e₁ e₂ ≫
        ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι)) := by
  let σ₁ : K ⟶ stepFamilies s := pullback.lift (curry G) g (by
    rw [← MonoidalClosed.curry_natural_right, hG, MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_uncurry])
  let σ₂ : K ⟶ stepSections q s := pullback.lift σ₁ c (by
    rw [stepFamilies.set, reassoc_of% (pullback.lift_snd _ _ _ : σ₁ ≫ pullback.snd _ _ = g)]
    exact hc.symm)
  have h21 : σ₂ ≫ stepSections.sections q s = curry G :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _)
      (pullback.lift_fst _ _ _))).trans (pullback.lift_fst _ _ _)
  have h22 : σ₂ ≫ stepSections.set q s = g :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ stepFamilies.set s)
      (pullback.lift_fst _ _ _))).trans (pullback.lift_snd _ _ _)
  have h23 : σ₂ ≫ stepSections.coefficient q s = c := pullback.lift_snd _ _ _
  have hw : (NDelta.{u} 1 ◁ σ₂) ≫ (NDelta.{u} 1 ◁ stepSections.set q s) = NDelta.{u} 1 ◁ g :=
    (whiskerLeft_comp _ _ _).symm.trans (congrArg (_ ◁ ·) h22)
  let σ₃ : K ⟶ leftModuleData q s r A := pullback.lift (curry (lift e₁ e₂)) σ₂ (by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
    refine congrArg curry ?_
    rw [lift_map, h₁, h₂, stepSections.sides, comp_lift, comp_lift, comp_lift, comp_lift, comp_lift]
    simp only [whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, h23,
      ← MonoidalClosed.uncurry_natural_left_assoc, h21, MonoidalClosed.uncurry_curry]
    exact congrArg₂ (fun a b => lift (lift (G ≫ r) (lift a (fst _ _ ≫ algebraFamily q A)))
      (lift (G ≫ r) (lift b (snd _ _ ≫ c)))) ((reassoc_of% hw) _).symm ((reassoc_of% hw) _).symm)
  have h30 : σ₃ ≫ leftModuleData.toSections q s r A = σ₂ := pullback.lift_snd _ _ _
  have hsec : σ₃ ≫ leftModuleData.sections q s r A = curry G := by
    rw [leftModuleData.sections, reassoc_of% h30, h21]
  have hmem : Subcomplex.range σ₃ ≤ leftModuleVertices q s r A :=
    range_le_fullSubcomplex _ fun k => ⟨hM, fun e he => by
      have : (leftModuleData.sections q s r A).app _ (σ₃.app _ k) = (curry G).app _ k :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hsec _) k
      rw [this, homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
        NatTrans.comp_app_apply, lift_id_const_app_one]
      exact hcart k e he⟩
  refine ⟨Subcomplex.lift σ₃ hmem, ?_, ?_, ?_⟩
  · rw [toBase, reassoc_of% (Subcomplex.lift_ι σ₃ hmem), reassoc_of% h30, h22]
  · rw [toAlgebra, reassoc_of% (Subcomplex.lift_ι σ₃ hmem), reassoc_of% h30, h23]
  · rw [evaluation, ← whiskerLeft_comp_assoc, Subcomplex.lift_ι, comp_lift,
      ← MonoidalClosed.uncurry_natural_left, ← Category.assoc,
      ← MonoidalClosed.uncurry_natural_left, hsec, MonoidalClosed.uncurry_curry]
    have : σ₃ ≫ leftModuleData.edges q s r A = curry (lift e₁ e₂) := pullback.lift_fst _ _ _
    rw [this, MonoidalClosed.uncurry_curry]

end leftModuleFamily

end InfinityCat
