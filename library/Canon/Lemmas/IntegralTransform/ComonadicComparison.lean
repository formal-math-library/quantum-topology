import Canon.Lemmas.IntegralTransform.LimitPointwise
import Canon.InfinityCat.Conservative
import Canon.Lemmas.IntegralTransform.MonadicComparison

/-!
# Comparison of two adjunctions to a common base by their comonads

Let `u ⊣ u^R` and `u' ⊣ u'^R` be adjunctions to a common base and let `l` be a left adjoint
between their sources with `l ≫ u' ≅ u`.  If the comparison `u^R ≫ l ⟶ u'^R` of cofree objects
is invertible, then the counit of `l` is invertible on cofree objects of the target, so
everywhere once every object of the target is a limit of cofree ones preserved by `u'`, as
comonadicity provides, `u` has a left adjoint and `u'` is conservative.  The unit is then
invertible after `u`, so `l` is an equivalence when `u` is conservative.

This is how a Fourier transform is compared with the forgetful functors to sheaves on the base:
the cofree objects are shifts of the free ones, and the comparison is computed by base change.

## Main results

* `CategoryTheory.Bicategory.isIso_whiskerLeft_unit_of_comonad`,
  `CategoryTheory.Bicategory.isIso_whiskerLeft_counit_of_comonad`: the two steps on cofree objects.
* `InfinityCat.TwoCells.isEquivalence_of_comonad`: the comparison of two comonadic adjunctions.
-/

universe w v u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)
  {f : a ⟶ c} {g : c ⟶ a} {f' : b ⟶ c} {g' : c ⟶ b} (adj₁ : f ⊣ g) (adj₂ : f' ⊣ g')

/-- The unit on cofree objects followed by the comparison of cofree objects is the conjugate of
the square of forgetful functors. -/
theorem whiskerLeft_unit_comp_mateEquiv (β : l ≫ f' ⟶ f ≫ 𝟙 c) :
    g ◁ adj.unit ≫ (α_ g l r).inv ≫ (mateEquiv adj₁ adj₂ β ≫ (λ_ g').hom) ▷ r =
      (ρ_ g).hom ≫ conjugateEquiv adj₁ (adj.comp adj₂) (β ≫ (ρ_ f).hom) := by
  simp only [mateEquiv_apply', conjugateEquiv_apply', Adjunction.comp_unit, Adjunction.compUnit]
  bicategory

/-- An invertible comparison of cofree objects makes the unit invertible on cofree objects. -/
theorem isIso_whiskerLeft_unit_of_comonad (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β]
    [IsIso (mateEquiv adj₁ adj₂ β)] : IsIso (g ◁ adj.unit) := by
  have h : IsIso (g ◁ adj.unit ≫ (α_ g l r).inv ≫
      (mateEquiv adj₁ adj₂ β ≫ (λ_ g').hom) ▷ r) := by
    rw [whiskerLeft_unit_comp_mateEquiv adj adj₁ adj₂ β]
    infer_instance
  simpa only [isIso_comp_right_iff] using h

include adj₁ in
/-- An invertible comparison of cofree objects makes the counit invertible on cofree objects. -/
theorem isIso_whiskerLeft_counit_of_comonad (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β]
    [IsIso (mateEquiv adj₁ adj₂ β)] : IsIso (g' ◁ adj.counit) := by
  have hη : IsIso (g ◁ adj.unit) := isIso_whiskerLeft_unit_of_comonad adj adj₁ adj₂ β
  have h : IsIso (g ◁ (adj.unit ▷ l ⊗≫ l ◁ adj.counit)) := by
    have := adj.left_triangle
    dsimp only [leftZigzag] at this
    rw [this]
    infer_instance
  have hu : IsIso (g ◁ (adj.unit ▷ l)) := by
    have : IsIso ((g ◁ adj.unit) ▷ l) := inferInstance
    simpa only [whisker_assoc, isIso_comp_left_iff, isIso_comp_right_iff] using this
  dsimp [bicategoricalComp] at h
  simp only [whiskerLeft_comp, isIso_comp_left_iff] at h
  have hc : IsIso ((g ≫ l) ◁ adj.counit) := (isIso_comp_whiskerLeft_iff g l adj.counit).2 h
  have hx : IsIso ((mateEquiv adj₁ adj₂ β ≫ (λ_ g').hom) ▷ (r ≫ l) ≫ g' ◁ adj.counit) := by
    rw [← whisker_exchange]
    infer_instance
  simpa only [isIso_comp_left_iff] using hx

/-- The counit, read after the forgetful functor: `r ≫ f ⟶ f'` for a square `β` of forgetful
functors. -/
noncomputable def counitForget (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β] : r ≫ f ⟶ f' :=
  r ◁ ((ρ_ f).inv ≫ inv β) ≫ (α_ r l f').inv ≫ adj.counit ▷ f' ≫ (λ_ f').hom

/-- The counit read after the forgetful functor is invertible on cofree objects when the
comparison of cofree objects is. -/
theorem isIso_whiskerLeft_counitForget (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β]
    [IsIso (g' ◁ adj.counit)] : IsIso (g' ◁ counitForget adj β) := by
  have : IsIso ((g' ◁ adj.counit) ▷ f') := inferInstance
  simp only [counitForget, whiskerLeft_comp, whisker_assoc, isIso_comp_left_iff,
    isIso_comp_right_iff] at this ⊢
  exact this

/-- When the counit is invertible, the unit is so after the forgetful functor of the source. -/
theorem isIso_unit_whiskerRight_forget (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β]
    [hε : IsIso adj.counit] : IsIso (adj.unit ▷ f) := by
  have hl : IsIso (adj.unit ▷ l) := by
    have h := adj.left_triangle
    dsimp only [leftZigzag] at h
    have : IsIso (adj.unit ▷ l ⊗≫ l ◁ adj.counit) := by
      rw [h]
      infer_instance
    dsimp [bicategoricalComp] at this
    simpa only [isIso_comp_right_iff] using this
  have : IsIso ((adj.unit ▷ l) ▷ f') := inferInstance
  have hlf : IsIso (adj.unit ▷ (l ≫ f')) := by
    rw [whiskerRight_comp]
    infer_instance
  have hfc : IsIso ((𝟙 a) ◁ β ≫ adj.unit ▷ (f ≫ 𝟙 c)) := by
    rw [whisker_exchange]
    infer_instance
  have hf : IsIso (adj.unit ▷ (f ≫ 𝟙 c)) := by simpa only [isIso_comp_left_iff] using hfc
  simpa only [whiskerRight_comp, whiskerRight_id, isIso_comp_left_iff,
    isIso_comp_right_iff] using hf

/-- The counit read after the forgetful functor is invertible exactly when the counit is so after
it. -/
theorem isIso_counitForget_iff (β : l ≫ f' ⟶ f ≫ 𝟙 c) [IsIso β] :
    IsIso (counitForget adj β) ↔ IsIso (adj.counit ▷ f') := by
  simp only [counitForget, isIso_comp_left_iff, isIso_comp_right_iff]

end CategoryTheory.Bicategory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatComonadic (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D E : SSet.QCat.{u}} {l : D ⟶ E} {r : E ⟶ D} (adj : Bicategory.Adjunction l r)

include adj in
/-- **Comparison of comonadic adjunctions.**  Let `f ⊣ g` and `f' ⊣ g'` be adjunctions to a
common base with conservative forgetful functors, that of the source having a left adjoint as
well and every object of the target being the apex of a limit of cofree objects that `f'`
preserves.  A left adjoint `l` with `l ≫ f' ≅ f` and invertible comparison of cofree objects is
an equivalence. -/
theorem isEquivalence_of_comonad {f : D ⟶ C} {g : C ⟶ D} {f' : E ⟶ C} {g' : C ⟶ E}
    {h : C ⟶ D} (adj₀ : Bicategory.Adjunction h f)
    (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction f' g')
    (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β] [IsIso (Bicategory.mateEquiv adj₁ adj₂ β)]
    (hf : IsConservative f.hom) (hf' : IsConservative f'.hom)
    (hlim : ∀ y : E.obj _⦋0⦌, ∃ (K : SSet.{u}) (c : K ⊗ Δ[1] ⟶ E.obj.op),
      IsColimitCocone c (opObjEquiv.symm y) ∧
      IsColimitCocone (c ≫ opFunctor.map f'.hom) (opObjEquiv.symm (f'.hom.app _ y)) ∧
      ∀ k : K _⦋0⦌, ∃ x, opObjEquiv ((ι₀ ≫ c).app _ k) = g'.hom.app _ x) :
    IsEquivalence l.hom := by
  have hm : IsIso (Bicategory.counitForget adj β) := by
    refine isIso_of_forall_pointMap _ fun y => ?_
    obtain ⟨K, c, hc, hc', hk⟩ := hlim y
    refine isIso_pointMap_whiskerLeft_of_isColimitCocone_op _ hc.1
      (isColimitCocone_comp_op_of_adjunction (adj₀.comp adj) hc) hc' fun k => ?_
    obtain ⟨x, hx⟩ := hk k
    have := Bicategory.isIso_whiskerLeft_counit_of_comonad adj adj₁ adj₂ β
    rw [hx, show pointMap (C := E) (g'.hom.app _ x) = pointMap x ≫ g' from
      ObjectProperty.hom_ext _ (SSet.const_comp x g'.hom).symm]
    exact (Bicategory.isIso_comp_whiskerLeft_iff _ _ _).2
      (@Bicategory.whiskerLeft_isIso _ _ _ _ _ _ _ _ _
        (Bicategory.isIso_whiskerLeft_counitForget adj β))
  have hε : IsIso adj.counit :=
    isIso_of_forall_whiskerRight (fun _ : Unit => f') (fun _ _ s hs => hf' s (hs ()))
      adj.counit fun _ => (Bicategory.isIso_counitForget_iff adj β).1 hm
  have hη : IsIso adj.unit := by
    refine isIso_of_forall_whiskerRight (fun _ : Unit => f) (fun _ _ s hs => hf s (hs ()))
      adj.unit fun _ => ?_
    exact Bicategory.isIso_unit_whiskerRight_forget adj β
  exact isEquivalence_of_adjunction adj

end InfinityCat.TwoCells
