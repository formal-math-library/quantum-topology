/-
The simple objects of a pointed fusion 2-category as a finite group of legs.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Pointed
import Canon.Lemmas.HigherFusion.FusionTwo.Sums
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Legs

/-!
# The group of simple objects of a pointed fusion 2-category

In a fusion 2-category whose unit has no simple endomorphism but the identity, representatives of
the simple objects form a simple family indexed by a finite group, compatible with the tensor
product and the unit. Every object is a sum of representatives, every such sum exists, and
parallel equivalences out of a representative are isomorphic.

## Main definitions and results

* `HigherFusion.IsSimpleGroup`: the properties of the representatives that the recognition uses.
* `HigherFusion.exists_isSimpleGroup`: such representatives exist.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)]

variable (k) in
/-- A family of objects indexed by a group that is a skeleton of the simple objects of a pointed
monoidal 2-category. -/
structure IsSimpleGroup {G : Type} [Group G] (MD : MonoidalBicategory D) (X : G → D) :
    Prop where
  /-- The family is simple. -/
  isSimpleFamily : IsSimpleFamily k X
  /-- The product represents the tensor product. -/
  mul : ∀ g h, Equivalent D (X (g * h)) (MD.tensorObj (X g) (X h))
  /-- The member at one represents the unit. -/
  one : Equivalent D (X 1) MD.tensorUnit.unit
  /-- Parallel equivalences out of a member are isomorphic. -/
  parallel : ∀ g {a : D} {u u' : X g ⟶ a}, IsEquivalence u → IsEquivalence u' →
    Nonempty (u ≅ u')
  /-- Every object is a sum of members. -/
  exists_legs : ∀ a : D, ∃ A : GradedTwoVect k G, Nonempty (Legs X A a)
  /-- Every sum of members exists. -/
  exists_obj : ∀ A : GradedTwoVect k G, ∃ a : D, Nonempty (Legs X A a)

variable [LocallyLinear k D] {G : Type} {X : G → D} {A : GradedTwoVect k G} {a : D}

/-- A decomposition into simple objects gives legs over a graded 2-vector space whose degrees
match the summands. -/
theorem SimpleSummands.nonempty_legs (S : SimpleSummands a) (σ : A.ι ≃ Fin S.n)
    (h : ∀ x, Equivalent D (X (A.deg x)) (S.obj (σ x))) : Nonempty (Legs X A a) := by
  choose u v hu hv using h
  let w : ∀ x, S.ρ (σ x) ≫ S.ι (σ x) ≅ (S.ρ (σ x) ≫ v x) ≫ u x ≫ S.ι (σ x) := fun x =>
    whiskerLeftIso (S.ρ (σ x)) ((λ_ _).symm ≪≫ whiskerRightIso (hv x).some.symm _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm
  refine ⟨⟨fun x => u x ≫ S.ι (σ x), fun x => S.ρ (σ x) ≫ v x, fun x => ?_, fun x y hxy => ?_,
    fun x => S.ptIso.inv ≫ S.bicone.π (σ x) ≫ (w x).hom,
    fun x => (w x).inv ≫ S.bicone.ι (σ x) ≫ S.ptIso.hom, ?_⟩⟩
  · exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso (u x) ((α_ _ _ _).symm ≪≫
      whiskerRightIso (S.unit (σ x)) _ ≪≫ λ_ _) ≪≫ (hu x).some.symm⟩
  · exact (isZero_comp_right k (u x)
      (isZero_comp_left k (S.orth _ _ (σ.injective.ne hxy)) (v y))).of_iso
      (α_ _ _ _ ≪≫ whiskerLeftIso (u x) (α_ _ _ _).symm)
  · simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [Equiv.sum_comp σ fun i => S.ptIso.inv ≫ S.bicone.π i ≫ S.bicone.ι i ≫ S.ptIso.hom]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp [IsBilimit.total S.isBilimit]

variable [IsAlgClosed k] {MD : MonoidalBicategory D}

/-- In a fusion 2-category without line operators, representatives of the simple objects form a
finite group with the properties of `HigherFusion.IsSimpleGroup`. -/
theorem exists_isSimpleGroup (hC : IsFusionTwoCategory k MD)
    (hΩ : ∀ e : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple e →
      Nonempty (e ≅ 𝟙 MD.tensorUnit.unit)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (X : G → D), IsSimpleGroup k MD X := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨G₀, _, _, X, hs, hinj, hall, hmul, hone⟩ := exists_group_simpleClasses hC hΩ
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G₀
  let e : G₀ ≃ {i : Fin n // True} := e₀.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  let grp : Group {i : Fin n // True} := e.symm.group
  have hid : ∀ {g} (f : X g ⟶ X g), Simple f → Nonempty (f ≅ 𝟙 _) := fun {g} f hf =>
    haveI := hs g; haveI := hf; nonempty_iso_id_of_simple hC hΩ f
  refine ⟨{i : Fin n // True}, grp, inferInstance, fun g => X (e.symm g),
    ⟨⟨fun {g h} hgh f => ?_, fun g η => ?_, fun g => ?_, fun g f => ?_⟩, fun g h => ?_, ?_,
      fun g {a u u'} hu hu' => ?_, fun a => ?_, fun A => ?_⟩⟩
  · have := hs (e.symm g)
    have := hs (e.symm h)
    by_contra hf
    exact hgh (e.symm.injective (hinj _ _ (equivalent_of_not_isZero hC hΩ hf)))
  · have := hs (e.symm g)
    exact SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right (hB.isFiniteSemisimple _ _).isIso_of_ne_zero)
      ((hB.isFiniteSemisimple (X (e.symm g)) (X (e.symm g))).2.1 _ _) η
  · have := hs (e.symm g)
    exact id_nonzero _
  · have := (hB.isFiniteSemisimple (X (e.symm g)) (X (e.symm g))).1
    obtain ⟨m, p, b, hp, ⟨hb⟩, ⟨i⟩⟩ := IsPresemisimple.isSemisimpleObject f
    have q := fun j => hid (p j) (hp j)
    let q' := fun j => (q j).some
    exact ⟨⟨m, fun _ => (), fun j => (q' j).inv ≫ b.ι j ≫ i.hom,
      fun j => i.inv ≫ b.π j ≫ (q' j).hom, fun j => by simp, fun j j' hj => by
        simp [reassoc_of% bicone_ι_π_ne b hj], by
        simp [← Category.assoc, ← Preadditive.sum_comp]
        simp [← Preadditive.comp_sum, IsBilimit.total hb]⟩⟩
  · have h' := hmul (e.symm g) (e.symm h)
    exact (e.symm.mulEquiv.map_mul g h).symm ▸ equivalent_symm h'
  · exact (map_one e.symm.mulEquiv).symm ▸ equivalent_symm hone
  · have := hs (e.symm g)
    have : Simple (𝟙 a) :=
      Reduction.simple_id_of_equivalent (equivalent_symm ⟨u', hu'⟩)
    have := Reduction.isEquivalence_precomp (z := a) hu
    have hus : Simple u :=
      @Simple.of_iso _ _ _ _ _ (simple_obj (precomp a u) (𝟙 a)) (ρ_ u).symm
    obtain ⟨v, ⟨η⟩, ⟨ε⟩⟩ := hu'
    let E := postcompEquivalenceOfIso (f := v) (g := u') ε.symm η.symm (X (e.symm g))
    obtain ⟨r⟩ := hid (u ≫ v) (simple_obj E.functor u)
    exact ⟨(ρ_ u).symm ≪≫ whiskerLeftIso u ε.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso r u' ≪≫
      λ_ u'⟩
  · obtain ⟨S⟩ := exists_simpleSummands hB a
    choose g hg using fun i => hall (S.obj i) (S.simple i)
    exact ⟨⟨Fin S.n, fun i => e (g i)⟩, S.nonempty_legs (Equiv.refl _) fun i => by
      change Equivalent D (X (e.symm (e (g i)))) _
      rw [e.symm_apply_apply]
      exact equivalent_symm (hg i)⟩
  · let σ := Fintype.equivFin A.ι
    obtain ⟨a, S, hn, hS⟩ := exists_simpleSummands_family hB
      (fun i => X (e.symm (A.deg (σ.symm i)))) fun i => hs _
    exact ⟨a, S.nonempty_legs (σ.trans (finCongr hn.symm)) fun x => by
      have h := hS ((σ.trans (finCongr hn.symm)) x)
      simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.symm_apply_apply] at h
      exact equivalent_symm h⟩

end HigherFusion

end
