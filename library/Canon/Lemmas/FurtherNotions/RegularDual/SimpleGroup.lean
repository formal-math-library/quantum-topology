import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Degrees
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Chart
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Simples
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer

/-!
# Monoidal 2-categories with the underlying 2-category of graded 2-vector spaces

A linear pseudofunctor to graded 2-vector spaces that is an equivalence and preserves tensor
products and the unit up to equivalence of objects carries the group of simple objects back to its
source. No coherence of the pseudofunctor with the associators is needed.

## Main results

* `FurtherNotions.isSimpleGroup_of_simples`: the properties of a group of simple objects in a finite
  semisimple 2-category.
* `FurtherNotions.exists_isSimpleGroup_of_graded`: the group of simple objects of the source.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace FurtherNotions

open HigherFusion

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [IsAlgClosed k]
  {MD : MonoidalBicategory D} [LocallyLinear k D]

/-- Representatives of the simple objects of a finite semisimple 2-category, with no simple
1-morphisms but identities between them and multiplied by the tensor product as the elements of a
group, have the properties that recognise graded 2-vector spaces. -/
theorem isSimpleGroup_of_simples (hB : IsFiniteSemisimpleTwoCategory D k)
    {G : Type} [Group G] {X : G → D} (hs : ∀ g, Simple (𝟙 (X g)))
    (hne : ∀ {g h : G}, g ≠ h → ∀ f : X g ⟶ X h, IsZero f)
    (hall : ∀ a : D, Simple (𝟙 a) → ∃ g, Equivalent D a (X g))
    (hid : ∀ {g : G} (f : X g ⟶ X g), Simple f → Nonempty (f ≅ 𝟙 _))
    (hmul : ∀ g h, Equivalent D (X (g * h)) (MD.tensorObj (X g) (X h)))
    (hone : Equivalent D (X 1) MD.tensorUnit.unit) : IsSimpleGroup k MD X := by
  refine ⟨⟨hne, fun g η => ?_, fun g => ?_, fun g f => ?_⟩, hmul, hone,
    fun g {a u u'} hu hu' => ?_, fun a => ?_, fun A => ?_⟩
  · have := hs g
    exact SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right (hB.isFiniteSemisimple _ _).isIso_of_ne_zero)
      ((hB.isFiniteSemisimple (X g) (X g)).2.1 _ _) η
  · have := hs g
    exact id_nonzero _
  · have := (hB.isFiniteSemisimple (X g) (X g)).1
    obtain ⟨m, p, b, hp, ⟨hb⟩, ⟨i⟩⟩ := IsPresemisimple.isSemisimpleObject f
    let q' := fun j => (hid (p j) (hp j)).some
    exact ⟨⟨m, fun _ => (), fun j => (q' j).inv ≫ b.ι j ≫ i.hom,
      fun j => i.inv ≫ b.π j ≫ (q' j).hom, fun j => by simp, fun j j' hj => by
        simp [reassoc_of% bicone_ι_π_ne b hj], by
        simp [← Category.assoc, ← Preadditive.sum_comp]
        simp [← Preadditive.comp_sum, IsBilimit.total hb]⟩⟩
  · have := hs g
    have : Simple (𝟙 a) :=
      Reduction.simple_id_of_equivalent (equivalent_symm ⟨u', hu'⟩)
    have := Reduction.isEquivalence_precomp (z := a) hu
    have hus : Simple u :=
      @Simple.of_iso _ _ _ _ _ (simple_obj (precomp a u) (𝟙 a)) (ρ_ u).symm
    obtain ⟨v, ⟨η⟩, ⟨ε⟩⟩ := hu'
    let E := postcompEquivalenceOfIso (f := v) (g := u') ε.symm η.symm (X g)
    obtain ⟨r⟩ := hid (u ≫ v) (simple_obj E.functor u)
    exact ⟨(ρ_ u).symm ≪≫ whiskerLeftIso u ε.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso r u' ≪≫
      λ_ u'⟩
  · obtain ⟨S⟩ := exists_simpleSummands hB a
    choose g hg using fun i => hall (S.obj i) (S.simple i)
    exact ⟨⟨Fin S.n, g⟩, S.nonempty_legs (Equiv.refl _) fun i => equivalent_symm (hg i)⟩
  · let σ := Fintype.equivFin A.ι
    obtain ⟨a, S, hn, hS⟩ := exists_simpleSummands_family hB
      (fun i => X (A.deg (σ.symm i))) fun i => hs _
    exact ⟨a, S.nonempty_legs (σ.trans (finCongr hn.symm)) fun x => by
      have h := hS ((σ.trans (finCongr hn.symm)) x)
      simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.symm_apply_apply] at h
      exact equivalent_symm h⟩

open GradedTwoVect ShortProofs.HigherFusion

/-- A simple endomorphism of a simple graded 2-vector space is the identity. -/
theorem nonempty_iso_id_of_simple {k : Type u} [Field k] {G : Type v}
    {a : GradedTwoVect k G} (ha : Simple (𝟙 a)) (f : a ⟶ a) (hf : Simple f) :
    Nonempty (f ≅ 𝟙 a) := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 (card_of_simple_id a ha)
  have key : ∀ g : a ⟶ a, Simple g → Nonempty (g ≅ single ⟨(x, x), rfl⟩) := fun g hg => by
    obtain ⟨p, ⟨e⟩⟩ := (isSemisimple_of_forall_decomposition homOrthogonal_single single_scalar
      single_id_ne_zero nonempty_decomposition).2.2.2 g hg
    exact ⟨e ≪≫ eqToIso (congrArg single (Subtype.ext (Prod.ext (hx _) (hx _))))⟩
  exact ⟨(key f hf).some ≪≫ (key _ ha).some.symm⟩

/-- **The group of simple objects is carried back along an equivalence with graded 2-vector
spaces** that preserves tensor products and the unit up to equivalence. -/
theorem exists_isSimpleGroup_of_graded {G : Type} [Group G] [Finite G]
    {ω : (Fin 4 → G) → kˣ} (hω : IsNormalizedCocycle ω) (F : D ⥤ᵖ GradedTwoVect k G)
    [he : ∀ a b, (F.mapFunctor a b).IsEquivalence]
    [∀ a b, (F.mapFunctor a b).Additive] [∀ a b, (F.mapFunctor a b).Linear k]
    (hs : ∀ c : GradedTwoVect k G, ∃ a : D, Equivalent _ (F.obj a) c)
    (hmul : ∀ a b, Equivalent _ (F.obj (MD.tensorObj a b))
      ((monoidal ω hω).tensorObj (F.obj a) (F.obj b)))
    (hone : Equivalent _ (F.obj MD.tensorUnit.unit) (unitObj k G)) :
    ∃ X : G → D, IsSimpleGroup k MD X := by
  have hG := isFiniteSemisimpleTwoCategory k G
  have hs' : ∀ c : GradedTwoVect k G, ∃ a : D, Nonempty (Bicategory.Equivalence (F.obj a) c) :=
    fun c => let ⟨a, f, g, ⟨η⟩, ⟨ε⟩⟩ := hs c; ⟨a, ⟨.mkOfAdjointifyCounit η ε⟩⟩
  have hB := isFiniteSemisimpleTwoCategory_of_equivalence (k := k) F he hs' hG
  have lift : ∀ {a b : D}, Equivalent _ (F.obj a) (F.obj b) → Equivalent D a b := by
    rintro a b ⟨f, g, ⟨η⟩, ⟨ε⟩⟩
    obtain ⟨e⟩ := nonempty_equivalence_of_map F he (.mkOfAdjointifyCounit η ε)
    exact ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  choose X hX using fun g : G => hs (point g)
  have down : ∀ {a b : D} (f : a ⟶ b), Simple (F.map f) → Simple f := fun {a b} f hf =>
    let E := (F.mapFunctor a b).asEquivalence
    @Simple.of_iso _ _ _ _ _ (simple_obj E.inverse (F.map f)) (E.unitIso.app f)
  have up : ∀ {a b : D} (f : a ⟶ b), Simple f → Simple (F.map f) := fun {a b} f hf =>
    simple_obj (F.mapFunctor a b) f
  refine ⟨X, isSimpleGroup_of_simples hB (fun g => ?_) (fun {g h} hgh f => ?_) (fun a ha => ?_)
    (fun {g} f hf => ?_) (fun g h => ?_) ?_⟩
  · have : Simple (𝟙 (point (k := k) g)) :=
      @simple_id_of_unique k _ G _ (inferInstanceAs (Unique Unit))
    have := Reduction.simple_id_of_equivalent (hX g)
    exact down _ (Simple.of_iso (F.mapId (X g)))
  · obtain ⟨u, u', ⟨η⟩, -⟩ := hX g
    obtain ⟨v, v', ⟨η'⟩, -⟩ := hX h
    have hz : IsZero (u' ≫ F.map f ≫ v) := isZero_of_isPure hgh _ (fun _ => rfl) fun _ => rfl
    have hF : IsZero (F.map f) := (isZero_comp_right k u (isZero_comp_left k hz v')).of_iso
      ((λ_ _).symm ≪≫ whiskerRightIso η _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso u (whiskerLeftIso u'
        ((ρ_ _).symm ≪≫ whiskerLeftIso _ η' ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm))
    exact (F.mapFunctor _ _).asEquivalence.inverse.map_isZero hF |>.of_iso
      ((F.mapFunctor _ _).asEquivalence.unitIso.app f)
  · have := up _ ha
    have h := card_of_simple_id (F.obj a) (Simple.of_iso (F.mapId a).symm)
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
    obtain ⟨e⟩ := nonempty_equivalence (X := F.obj a) (Y := point ((F.obj a).deg x))
      ⟨fun _ => (), fun _ => x, fun y => (hx y).symm, fun _ => rfl⟩
      fun y => congrArg _ (hx y).symm
    exact ⟨_, lift (equivalent_trans ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
      (equivalent_symm (hX ((F.obj a).deg x))))⟩
  · have : Simple (𝟙 (point (k := k) g)) :=
      @simple_id_of_unique k _ G _ (inferInstanceAs (Unique Unit))
    obtain ⟨e⟩ := nonempty_iso_id_of_simple
      (Reduction.simple_id_of_equivalent (hX g)) (F.map f) (up f hf)
    exact nonempty_iso_of_map F he (e ≪≫ (F.mapId _).symm)
  · refine lift (equivalent_trans (hX _) (equivalent_symm (equivalent_trans (hmul _ _)
      (equivalent_trans (equivalent_tensor (monoidal ω hω) (hX g) (hX h)) ?_))))
    obtain ⟨e⟩ := nonempty_equivalence (X := (monoidal ω hω).tensorObj (point g) (point h))
      (Y := point (g * h)) (Equiv.punitProd _) fun _ => rfl
    exact ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  · exact lift (equivalent_trans (hX _) (equivalent_symm hone))

end FurtherNotions
