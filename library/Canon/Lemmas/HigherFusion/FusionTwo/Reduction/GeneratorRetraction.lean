/-
Retractions onto the objects of a connected finite semisimple 2-category.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ObjectGenerator
import Canon.Lemmas.TensorCat.Suspension.ModFiniteSemisimple

/-!
# A generator of a connected 2-category

When every nonzero object of a finite semisimple 2-category receives a nonzero 1-morphism from
`e`, every object is a retract of `e` through a left adjoint whose counit has a section. A
pseudofunctor that is linear on the endomorphisms of such a generator is linear.

* `HigherFusion.Reduction.exists_pointRetraction_of_connected`: the retractions.
* `HigherFusion.Reduction.exists_pointRetraction_regular`: module categories over a multifusion
  category are retracts of the regular one.
* `HigherFusion.Reduction.isLinear_of_retraction`: linearity propagates from the generator.
-/

universe w₀ w w' v v' u u'

open CategoryTheory Bicategory Limits

namespace HigherFusion.Reduction

section Mate

variable {B : Type u} [Bicategory.{w, v} B] {e d : B}

/-- A retraction gives a section of the counit of any adjunction at its point. -/
theorem exists_section_counit_of_retraction (r : PointRetraction e d) {l : d ⟶ e}
    (adj : r.point ⊣ l) : ∃ s : 𝟙 d ⟶ l ≫ r.point, s ≫ adj.counit = 𝟙 (𝟙 d) := by
  let φ : r.back ⟶ l := 𝟙 _ ⊗≫ r.back ◁ adj.unit ⊗≫ r.ret ▷ l ⊗≫ 𝟙 _
  refine ⟨r.sec ≫ φ ▷ r.point, ?_⟩
  have h : φ ▷ r.point ≫ adj.counit = r.ret := by
    calc φ ▷ r.point ≫ adj.counit
        = 𝟙 _ ⊗≫ r.back ◁ adj.unit ▷ r.point ⊗≫ (r.ret ▷ (l ≫ r.point) ≫ 𝟙 d ◁ adj.counit) ⊗≫
            𝟙 _ := by simp only [φ]; bicategory
      _ = 𝟙 _ ⊗≫ r.back ◁ leftZigzag adj.unit adj.counit ⊗≫ r.ret ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  rw [Category.assoc, h, r.sec_ret]

/-- A split counit stays one after an equivalence of the source. -/
theorem exists_section_counit_of_equivalence {e' : B} (E : Bicategory.Equivalence e' e) {g : e ⟶ d}
    {g' : d ⟶ e} (adj : g ⊣ g') {s : 𝟙 d ⟶ g' ≫ g} (hs : s ≫ adj.counit = 𝟙 (𝟙 d)) :
    ∃ (l : e' ⟶ d) (l' : d ⟶ e') (adj' : l ⊣ l') (s' : 𝟙 d ⟶ l' ≫ l),
      s' ≫ adj'.counit = 𝟙 (𝟙 d) := by
  refine ⟨E.hom ≫ g, g' ≫ E.inv, Adjunction.comp
    ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩ adj,
    s ⊗≫ g' ◁ E.counit.inv ▷ g ⊗≫ 𝟙 _, ?_⟩
  calc (s ⊗≫ g' ◁ E.counit.inv ▷ g ⊗≫ 𝟙 _) ≫ Adjunction.compCounit
        ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩ adj
      = s ⊗≫ g' ◁ (E.counit.inv ≫ E.counit.hom) ▷ g ⊗≫ adj.counit := by
        simp only [Adjunction.compCounit]
        bicategory
    _ = s ≫ adj.counit := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := hs

end Mate

section Connected

variable {B : Type u} [Bicategory.{w, v} B] {k : Type w₀} [Field k] [IsAlgClosed k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

include k in
/-- **Every object of a connected finite semisimple 2-category is a retract of the generator**,
through an adjunction whose counit is the projection. -/
theorem exists_pointRetraction_of_connected (hB : IsFiniteSemisimpleTwoCategory B k) (e : B)
    (hconn : ∀ d : B, ¬ IsZero (𝟙 d) → ∃ f : e ⟶ d, ¬ IsZero f) (d : B) :
    ∃ (r : PointRetraction e d) (adj : r.point ⊣ r.back), adj.counit = r.ret := by
  obtain ⟨S⟩ := exists_simpleSummands hB d
  have := (hB.isFiniteSemisimple d e).1
  have := (hB.isFiniteSemisimple e d).1
  have hs : ∀ j, Nonempty (PointRetraction e (S.obj j)) := fun j => by
    have := S.simple j
    have := (hB.isFiniteSemisimple (S.obj j) (S.obj j)).1
    obtain ⟨f, hf⟩ := hconn (S.obj j) (Simple.not_isZero _)
    obtain ⟨⟨g, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints f
    obtain ⟨s, hs⟩ := exists_section_of_simple (counit_ne_zero (k := k) adj hf)
    exact ⟨⟨f, g, s, adj.counit, hs⟩⟩
  obtain ⟨r⟩ := nonempty_pointRetraction_of_summands (k := k) inferInstance inferInstance S hs
  obtain ⟨⟨l, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints r.point
  obtain ⟨s, hs⟩ := exists_section_counit_of_retraction r adj
  exact ⟨⟨r.point, l, s, adj.counit, hs⟩, adj, rfl⟩

end Connected

section Regular

/-- **Module categories are retracts of the regular one.** -/
theorem exists_pointRetraction_regular (k : Type w₀) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type (max u v)) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [TensorCat.IsMultifusion k A]
    (X : SemisimpleModuleCat.{v, max u v} k A) :
    haveI : TensorCat.IsSemisimple A := TensorCat.IsMultifusion.toIsSemisimple (k := k)
    ∃ (r : PointRetraction (TensorCat.Suspension.regular k A) X) (adj : r.point ⊣ r.back),
      adj.counit = r.ret := by
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := A)
  exact exists_pointRetraction_of_connected
    (SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w₀, v, u} k A) _
    (SemisimpleModuleCat.exists_hom_from_regular k A) X

end Regular

section Linearity

variable {M : Type u} [Bicategory.{w, v} M] {D : Type u'} [Bicategory.{w', v'} D]

/-- The image of a retraction as a retract of an identity. -/
def mapRetract (F : M ⥤ᵖ D) {R X : M} (r : PointRetraction R X) :
    Retract (𝟙 (F.obj X)) (F.map r.back ≫ F.map r.point) where
  i := (F.mapId X).inv ≫ F.map₂ r.sec ≫ (F.mapComp r.back r.point).hom
  r := (F.mapComp r.back r.point).inv ≫ F.map₂ r.ret ≫ (F.mapId X).hom
  retract := by simp [← F.map₂_comp_assoc, r.sec_ret]

variable (k : Type w₀) [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- **A pseudofunctor linear on the endomorphisms of a generator is linear.** -/
theorem isLinear_of_retraction (F : M ⥤ᵖ D) {R : M} (r : ∀ X, PointRetraction R X)
    [(F.mapFunctor R R).Additive] [Functor.Linear k (F.mapFunctor R R)] : F.IsLinear k := by
  have hR : ∀ {x y : R ⟶ R} (c : k) (u v : x ⟶ y),
      F.map₂ (u + c • v) = F.map₂ u + c • F.map₂ v := fun c u v =>
    ((F.mapFunctor R R).map_add).trans (congrArg (_ + ·) ((F.mapFunctor R R).map_smul c v))
  have key : ∀ {X Y : M} {f g : X ⟶ Y} (c : k) (η θ : f ⟶ g),
      F.map₂ (η + c • θ) = F.map₂ η + c • F.map₂ θ := by
    intro X Y f g c η θ
    refine eq_of_whiskerLeft_eq_of_section (mapRetract F (r X)).i (mapRetract F (r X)).r
      (mapRetract F (r X)).retract (eq_of_whiskerRight_retract (mapRetract F (r Y)) ?_)
    let conj : (F.map (((r X).point ≫ f) ≫ (r Y).back) ≅
        (F.map (r X).point ≫ F.map f) ≫ F.map (r Y).back) :=
      F.mapComp _ _ ≪≫ whiskerRightIso (F.mapComp _ _) _
    let conj' : (F.map (((r X).point ≫ g) ≫ (r Y).back) ≅
        (F.map (r X).point ≫ F.map g) ≫ F.map (r Y).back) :=
      F.mapComp _ _ ≪≫ whiskerRightIso (F.mapComp _ _) _
    have spread : ∀ t : f ⟶ g, (F.map (r X).point ◁ F.map₂ t) ▷ F.map (r Y).back =
        conj.inv ≫ F.map₂ (((r X).point ◁ t) ▷ (r Y).back) ≫ conj'.hom := fun t => by
      rw [F.map₂_whisker_right, F.map₂_whisker_left]
      simp only [conj, conj', Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv,
        whiskerRightIso_hom, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
        inv_hom_whiskerRight_assoc, inv_hom_whiskerRight, Category.comp_id]
    rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
      LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
      spread, spread, spread, LocallyLinear.whiskerLeft_add (k := k),
      LocallyLinear.whiskerLeft_smul, LocallyLinear.add_whiskerRight (k := k),
      LocallyLinear.smul_whiskerRight, hR]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
  have hadd : ∀ X Y : M, (F.mapFunctor X Y).Additive := fun X Y => ⟨fun {f g η θ} => by
    have h := key (1 : k) η θ
    simp only [one_smul] at h
    exact h⟩
  exact ⟨hadd, fun X Y => ⟨fun {f g} η c => by
    have := hadd X Y
    have h0 : F.map₂ (0 : f ⟶ g) = 0 := (F.mapFunctor X Y).map_zero _ _
    have h := key c 0 η
    simp only [h0, zero_add] at h
    exact h⟩⟩

end Linearity

end HigherFusion.Reduction
