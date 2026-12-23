/-
A finite group covering the simple objects of a pointed fusion 2-category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Lift

/-!
# A finite group covering the simple objects

When the simple objects of a fusion 2-category are invertible, some finite group maps onto their
equivalence classes by a family of invertible objects that multiplies up to equivalences, with
associativity up to invertible 2-morphisms.

* `HigherFusion.Reduction.invertibleObjects`: the invertible objects of a monoidal category, a
  categorical group with their isomorphisms.
* `HigherFusion.Reduction.exists_finite_cover`: the group and the family.
-/

universe w w' v u

open CategoryTheory MonoidalCategory
open CategoryTheory.Bicategory (IsFusionTwoCategory Equivalent IsEquivalence MonoidalBicategory)
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion.Reduction

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The objects whose isomorphism class is invertible. -/
def invertibleObjects : ObjectProperty C := fun X ↦ IsUnit (toSkeleton X)

instance : (invertibleObjects C).IsMonoidal where
  prop_unit := by
    change IsUnit _
    rw [← Skeleton.one_eq]
    exact isUnit_one
  prop_tensor X Y hX hY := by
    change IsUnit _
    rw [Skeleton.toSkeleton_tensorObj]
    exact hX.mul hY

instance : IsCategoricalGroup (Core (invertibleObjects C).FullSubcategory) where
  isUnit_skeleton x := by
    obtain ⟨⟨⟨X, hX⟩⟩, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    obtain ⟨y, h, h'⟩ := isUnit_iff_exists.1 hX
    obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = y := _root_.Quotient.exists_rep y
    let Y' : Core (invertibleObjects C).FullSubcategory :=
      ⟨⟨Y, isUnit_iff_exists.2 ⟨toSkeleton X, h', h⟩⟩⟩
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h h'
    obtain ⟨e⟩ := _root_.Quotient.exact h
    obtain ⟨e'⟩ := _root_.Quotient.exact h'
    refine isUnit_iff_exists.2 ⟨toSkeleton Y', ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨Core.isoMk ((invertibleObjects C).isoMk e)⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨Core.isoMk ((invertibleObjects C).isoMk e')⟩

end

variable {B : Type u} [Bicategory.{w', v} B]

/-- An isomorphism of the homotopy category gives an equivalence. -/
theorem equivalent_of_iso {X Y : Bicategory.Ho B} (e : X ≅ Y) :
    Equivalent B X.as Y.as := by
  obtain ⟨f, hf⟩ := Bicategory.Ho.exists_homMk_eq e.hom
  obtain ⟨g, hg⟩ := Bicategory.Ho.exists_homMk_eq e.inv
  have h₁ := e.hom_inv_id
  have h₂ := e.inv_hom_id
  rw [← hf, ← hg] at h₁ h₂
  obtain ⟨η⟩ := Bicategory.Ho.nonempty_iso_of_homMk_eq h₁
  obtain ⟨ε⟩ := Bicategory.Ho.nonempty_iso_of_homMk_eq h₂
  exact ⟨f, g, ⟨η.symm⟩, ⟨ε⟩⟩

/-- Equivalent objects are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_equivalent {X Y : B} (h : Equivalent B X Y) :
    Nonempty ((⟨X⟩ : Bicategory.Ho B) ≅ ⟨Y⟩) := by
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨Bicategory.Ho.isoMk f g η.symm ε⟩

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {M : MonoidalBicategory B}

/-- **A finite group covers the simple objects of a fusion 2-category with invertible simple
objects.** -/
theorem exists_finite_cover (hB : IsFusionTwoCategory k M)
    (hinv : ∀ X : B, Simple (𝟙 X) →
      ∃ Y : B, Equivalent B (M.tensorObj Y X) M.tensorUnit.unit ∧
        Equivalent B (M.tensorObj X Y) M.tensorUnit.unit) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (φ : K → B)
      (m : ∀ {g h u : K}, g * h = u → (M.tensorObj (φ g) (φ h) ⟶ φ u)),
      (∀ X : B, Simple (𝟙 X) → ∃ g, Equivalent B X (φ g)) ∧
      (∀ g, ∃ Y : B, Equivalent B (M.tensorObj Y (φ g)) M.tensorUnit.unit ∧
        Equivalent B (M.tensorObj (φ g) Y) M.tensorUnit.unit) ∧
      (∀ {g h u : K} (p : g * h = u), IsEquivalence (m p)) ∧
      ∀ {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n),
        Nonempty (M.tensorHom (m p) (𝟙 (φ l)) ≫ m r ≅
          M.assocApp (φ g) (φ h) (φ l) ≫ M.tensorHom (𝟙 (φ g)) (m q) ≫ m s) := by
  let := Bicategory.Ho.monoidalCategory M
  have := hB.isLinear.toLocallyLinear
  have hfin := hB.isFiniteSemisimpleTwoCategory
  have := hB.simple_unit
  let P := invertibleObjects (Bicategory.Ho B)
  let C := Core P.FullSubcategory
  have hY (X : Bicategory.Ho B) (hX : P X) : ∃ Y : B,
      Equivalent B (M.tensorObj Y X.as) M.tensorUnit.unit ∧
        Equivalent B (M.tensorObj X.as Y) M.tensorUnit.unit := by
    obtain ⟨y, h, h'⟩ := isUnit_iff_exists.1 hX
    obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = y := _root_.Quotient.exists_rep y
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h h'
    obtain ⟨e⟩ := _root_.Quotient.exact h
    obtain ⟨e'⟩ := _root_.Quotient.exact h'
    exact ⟨Y.as, equivalent_of_iso e', equivalent_of_iso e⟩
  -- finitely many automorphisms of the unit
  have : Finite (Aut (𝟙_ C)) := by
    obtain ⟨-, -, s, hs⟩ := hfin.isFiniteSemisimple M.tensorUnit.unit M.tensorUnit.unit
    let img (e : Aut (𝟙_ C)) : (𝟙_ (Bicategory.Ho B) ⟶ 𝟙_ (Bicategory.Ho B)) :=
      e.hom.iso.hom.hom
    have hinj : Function.Injective img := fun a b h ↦
      Iso.ext (Core.hom_ext (ObjectProperty.hom_ext _ h))
    have hsub : Set.range img ⊆ Bicategory.Ho.homMk '' (s : Set _) := by
      rintro - ⟨e, rfl⟩
      obtain ⟨f, hf⟩ := Bicategory.Ho.exists_homMk_eq (img e)
      obtain ⟨g, hg⟩ := Bicategory.Ho.exists_homMk_eq (e.hom.iso.inv.hom :
        𝟙_ (Bicategory.Ho B) ⟶ 𝟙_ (Bicategory.Ho B))
      obtain ⟨η⟩ := Bicategory.Ho.nonempty_iso_of_homMk_eq
        (f := f ≫ g) (g := 𝟙 M.tensorUnit.unit) (by
          change Bicategory.Ho.homMk f ≫ Bicategory.Ho.homMk g = _
          rw [hf, hg]
          exact congrArg (fun z ↦ z.hom) e.hom.iso.hom_inv_id)
      obtain ⟨ε⟩ := Bicategory.Ho.nonempty_iso_of_homMk_eq
        (f := g ≫ f) (g := 𝟙 M.tensorUnit.unit) (by
          change Bicategory.Ho.homMk g ≫ Bicategory.Ho.homMk f = _
          rw [hf, hg]
          exact congrArg (fun z ↦ z.hom) e.hom.iso.inv_hom_id)
      have := isEquivalence_precomp (z := M.tensorUnit.unit)
        (⟨g, ⟨η.symm⟩, ⟨ε⟩⟩ : IsEquivalence f)
      have : Simple f := @Simple.of_iso _ _ _ _ _
        (simple_obj (Bicategory.precomp M.tensorUnit.unit f) (𝟙 M.tensorUnit.unit))
        (Bicategory.rightUnitor f).symm
      obtain ⟨S, hS, ⟨i⟩⟩ := hs f this
      exact ⟨S, hS, (Bicategory.Ho.homMk_congr i).symm.trans hf⟩
    have := ((s.finite_toSet.image Bicategory.Ho.homMk).subset hsub).to_subtype
    exact Finite.of_injective (Set.rangeFactorization img)
      (Set.rangeFactorization_injective.2 hinj)
  -- finitely many classes of invertible objects
  have hsimple (X : C) : Simple (𝟙 X.of.obj.as) := by
    obtain ⟨Y, hYX, hXY⟩ := hY _ X.of.property
    have := (hfin.isFiniteSemisimple X.of.obj.as X.of.obj.as).1.toIsPresemisimple
    exact simple_id_of_inverses hB.isLinear hYX hXY
  have : Finite (Skeleton C) := by
    have := hfin.finite_equivalenceClasses
    refine Finite.of_injective (fun x : Skeleton C ↦ (Quot.mk _ ⟨x.out.of.obj.as, hsimple x.out⟩ :
      Quot fun X Y : {X : B // Simple (𝟙 X)} ↦ Nonempty (Bicategory.Equivalence X.1 Y.1)))
      fun x y h ↦ ?_
    have hE : Equivalence fun X Y : {X : B // Simple (𝟙 X)} ↦ Equivalent B X.1 Y.1 :=
      ⟨fun X ↦ equivalent_of_iso (Iso.refl (⟨X.1⟩ : Bicategory.Ho B)),
        fun h ↦ equivalent_of_iso (nonempty_iso_of_equivalent h).some.symm,
        fun h h' ↦ equivalent_of_iso
          ((nonempty_iso_of_equivalent h).some ≪≫ (nonempty_iso_of_equivalent h').some)⟩
    have h' := hE.eqvGen_iff.1 ((Quot.eqvGen_exact h).mono fun _ _ ⟨e⟩ ↦
      ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
    obtain ⟨e⟩ := nonempty_iso_of_equivalent h'
    rw [← _root_.Quotient.out_eq x, ← _root_.Quotient.out_eq y]
    exact _root_.Quotient.sound ⟨Core.isoMk (P.isoMk e)⟩
  let G := Shrink.{0} (Skeleton C)ˣ
  have : Finite G := Finite.of_equiv _ (equivShrink _)
  let x (g : G) : C := (((equivShrink _).symm g : (Skeleton C)ˣ) : Skeleton C).out
  have hx (g : G) : toSkeleton (x g) = (((equivShrink _).symm g : (Skeleton C)ˣ) : Skeleton C) :=
    _root_.Quotient.out_eq _
  have hφ (g h : G) : Nonempty (x g ⊗ x h ≅ x (g * h)) := by
    refine _root_.Quotient.exact (s := isIsomorphicSetoid C) ?_
    change toSkeleton (x g ⊗ x h) = toSkeleton (x (g * h))
    rw [Skeleton.toSkeleton_tensorObj, hx, hx, hx, equivShrink_symm_mul, Units.val_mul]
  obtain ⟨K, _, _, π, hπ, F, hF⟩ :=
    exists_surjective_monoidalFunctor (fun g h ↦ (hφ g h).some)
  -- the classes of the comparisons
  let cls {g h u : K} (p : g * h = u) : F.obj ⟨g⟩ ⊗ F.obj ⟨h⟩ ⟶ F.obj ⟨u⟩ :=
    Functor.LaxMonoidal.μ F.toFunctor ⟨g⟩ ⟨h⟩ ≫ F.map (Discrete.eqToHom p)
  have hrep {g h u : K} (p : g * h = u) :=
    Bicategory.Ho.exists_homMk_eq ((cls p).iso.hom.hom)
  choose m hm using @hrep
  have hid {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n) :
      cls p ▷ F.obj ⟨l⟩ ≫ cls r = (α_ _ _ _).hom ≫ F.obj ⟨g⟩ ◁ cls q ≫ cls s := by
    subst p q r
    have h0 : Functor.LaxMonoidal.μ F.toFunctor ⟨g⟩ ⟨h⟩ ▷ F.obj ⟨l⟩ ≫
        Functor.LaxMonoidal.μ F.toFunctor ⟨g * h⟩ ⟨l⟩ ≫
          F.map (α_ (⟨g⟩ : Discrete K) ⟨h⟩ ⟨l⟩).hom =
        (α_ _ _ _).hom ≫ F.obj ⟨g⟩ ◁ Functor.LaxMonoidal.μ F.toFunctor ⟨h⟩ ⟨l⟩ ≫
          Functor.LaxMonoidal.μ F.toFunctor ⟨g⟩ ⟨h * l⟩ :=
      Functor.LaxMonoidal.associativity F.toFunctor _ _ _
    simp only [cls, Discrete.eqToHom, eqToHom_refl, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rw [← reassoc_of% h0, ← Functor.map_comp,
      Subsingleton.elim (_ ≫ _) (𝟙 (Discrete.mk (g * h * l)))]
    exact (congrArg _ ((congrArg _ (F.toFunctor.map_id _)).trans (Category.comp_id _))).symm
  refine ⟨K, inferInstance, inferInstance, fun g ↦ (F.obj ⟨g⟩).of.obj.as, m,
    fun X hX ↦ ?_, fun g ↦ hY _ (F.obj ⟨g⟩).of.property, fun {g h u} p ↦ ?_,
    fun {g h l u v n} p q r s ↦ ?_⟩
  · obtain ⟨Y, hYX, hXY⟩ := hinv X hX
    obtain ⟨e⟩ := nonempty_iso_of_equivalent hYX
    obtain ⟨e'⟩ := nonempty_iso_of_equivalent hXY
    have hu : P ⟨X⟩ := isUnit_iff_exists.2 ⟨toSkeleton ⟨Y⟩, by
      rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨e'⟩, by
      rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨e⟩⟩
    obtain ⟨a, ha⟩ := hπ (equivShrink _
      (IsCategoricalGroup.isUnit_skeleton (toSkeleton (⟨⟨⟨X⟩, hu⟩⟩ : C))).unit)
    obtain ⟨i⟩ := hF a
    have hxa : toSkeleton (x (π a)) = toSkeleton (⟨⟨⟨X⟩, hu⟩⟩ : C) := by
      rw [hx, ha, Equiv.symm_apply_apply, IsUnit.unit_spec]
    obtain ⟨j⟩ := _root_.Quotient.exact hxa
    exact ⟨a, equivalent_of_iso
      (P.ι.mapIso ((Core.inclusion _).mapIso (j.symm ≪≫ i.symm)))⟩
  · obtain ⟨f, hf⟩ := Bicategory.Ho.exists_homMk_eq ((cls p).iso.inv.hom)
    obtain ⟨η⟩ := Bicategory.Ho.nonempty_iso_of_homMk_eq (f := m p ≫ f) (g := 𝟙 _) (by
      change Bicategory.Ho.homMk (m p) ≫ Bicategory.Ho.homMk f = _
      rw [hm, hf]
      exact congrArg (fun z ↦ z.hom) (cls p).iso.hom_inv_id)
    obtain ⟨ε⟩ := Bicategory.Ho.nonempty_iso_of_homMk_eq (f := f ≫ m p) (g := 𝟙 _) (by
      change Bicategory.Ho.homMk f ≫ Bicategory.Ho.homMk (m p) = _
      rw [hm, hf]
      exact congrArg (fun z ↦ z.hom) (cls p).iso.inv_hom_id)
    exact ⟨f, ⟨η.symm⟩, ⟨ε⟩⟩
  · refine Bicategory.Ho.nonempty_iso_of_homMk_eq ?_
    have h0 : ((cls p).iso.hom.hom ▷ _) ≫ (cls r).iso.hom.hom =
        (α_ _ _ _).hom ≫ (_ ◁ (cls q).iso.hom.hom) ≫ (cls s).iso.hom.hom :=
      congrArg (fun f ↦ f.iso.hom.hom) (hid p q r s)
    rw [← hm p, ← hm q, ← hm r, ← hm s] at h0
    exact h0

end HigherFusion.Reduction
