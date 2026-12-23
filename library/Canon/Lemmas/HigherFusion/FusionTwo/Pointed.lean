/-
Fusion 2-categories without line operators are pointed.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Grouplike
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Fusion 2-categories without line operators are pointed

In a fusion 2-category whose only simple 1-endomorphism of the unit is the identity, every simple
1-endomorphism of a simple object is the identity, simple objects are equivalent as soon as some
1-morphism between them is nonzero, and the tensor product of two simple objects is simple. So
the equivalence classes of simple objects form a finite group.

## Main results

* `HigherFusion.nonempty_iso_id_of_simple`: simple endomorphisms of simple objects are trivial.
* `HigherFusion.equivalent_of_not_isZero`: one simple object in each component.
* `HigherFusion.simple_tensorObj`: a tensor product of simple objects is simple.
* `HigherFusion.exists_group_of_inverses`: the group of classes of invertible simple objects.
* `HigherFusion.exists_group_simpleClasses`: the group of simple objects.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B]

/-- An object is equivalent to itself. -/
theorem equivalent_refl (a : B) : Equivalent B a a :=
  ⟨𝟙 a, 𝟙 a, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

/-- Equivalence of objects is symmetric. -/
theorem equivalent_symm {a b : B} : Equivalent B a b → Equivalent B b a
  | ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ => ⟨g, f, ⟨ε.symm⟩, ⟨η.symm⟩⟩

/-- Equivalence of objects is transitive. -/
theorem equivalent_trans {a b c : B} : Equivalent B a b → Equivalent B b c → Equivalent B a c
  | ⟨_, hf⟩, ⟨_, hg⟩ => ⟨_, isEquivalence_comp hf hg⟩

variable (M : MonoidalBicategory B)

/-- The tensor product respects equivalence of objects. -/
theorem equivalent_tensor {a a' b b' : B} : Equivalent B a a' → Equivalent B b b' →
    Equivalent B (M.tensorObj a b) (M.tensorObj a' b')
  | ⟨f, f', ⟨η⟩, ⟨ε⟩⟩, hb =>
    equivalent_trans ⟨M.tensorHom f (𝟙 b), M.tensorHom f' (𝟙 b),
        ⟨M.whiskerTensorRight η b⟩, ⟨(M.whiskerTensorRight ε.symm b).symm⟩⟩
      (hb.elim fun _ hg => ⟨_, isEquivalence_tensor_right M a' hg⟩)

/-- The associator as an equivalence of objects. -/
theorem equivalent_assoc (a b c : B) :
    Equivalent B (M.tensorObj (M.tensorObj a b) c) (M.tensorObj a (M.tensorObj b c)) :=
  ⟨M.assocApp a b c, M.assocInvApp a b c, ⟨(M.assocHomInvId a b c).symm⟩,
    ⟨M.assocInvHomId a b c⟩⟩

/-- A left inverse and a right inverse of an object are equivalent. -/
theorem equivalent_of_inverses {a b c : B}
    (hab : Equivalent B (M.tensorObj a b) M.tensorUnit.unit)
    (hbc : Equivalent B (M.tensorObj b c) M.tensorUnit.unit) : Equivalent B a c :=
  equivalent_trans (equivalent_symm ⟨M.tensorUnit.rApp a, M.rInv a,
      ⟨(M.rHomInvId a).symm⟩, ⟨M.rInvHomId a⟩⟩) <|
    equivalent_trans (equivalent_tensor M (equivalent_refl a) (equivalent_symm hbc)) <|
      equivalent_trans (equivalent_symm (equivalent_assoc M a b c)) <|
        equivalent_trans (equivalent_tensor M hab (equivalent_refl c))
          ⟨M.tensorUnit.lApp c, M.lInv c, ⟨lHomInvId M c⟩, ⟨M.lInvHomId c⟩⟩

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- If the objects with simple identity are closed under the tensor product and have inverses, and
there are finitely many of them up to equivalence, then their equivalence classes form a finite
group: there are a finite group `G` and objects `X g` with simple identity, pairwise inequivalent
and meeting every class, with `X g ⊗ X h` equivalent to `X (g * h)` and `X 1` equivalent to the
unit. -/
theorem exists_group_of_inverses
    (hfin : Finite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)))
    (h1 : Simple (𝟙 M.tensorUnit.unit))
    (h2 : ∀ X Y : B, Simple (𝟙 X) → Simple (𝟙 Y) → Simple (𝟙 (M.tensorObj X Y)))
    (h3 : ∀ X : B, Simple (𝟙 X) →
      ∃ Y : B, Simple (𝟙 Y) ∧ Equivalent B (M.tensorObj Y X) M.tensorUnit.unit) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (X : G → B),
      (∀ g, Simple (𝟙 (X g))) ∧ (∀ g h, Equivalent B (X g) (X h) → g = h) ∧
      (∀ Y, Simple (𝟙 Y) → ∃ g, Equivalent B Y (X g)) ∧
      (∀ g h, Equivalent B (M.tensorObj (X g) (X h)) (X (g * h))) ∧
      Equivalent B M.tensorUnit.unit (X 1) := by
  let r : Setoid {X : B // Simple (𝟙 X)} :=
    ⟨fun a b => Equivalent B a.1 b.1,
      ⟨fun a => equivalent_refl a.1, fun h => equivalent_symm h, fun h h' => equivalent_trans h h'⟩⟩
  let G := Quotient r
  let one : G := Quotient.mk r ⟨M.tensorUnit.unit, h1⟩
  let mul : G → G → G := Quotient.map₂
    (fun a b => (⟨M.tensorObj a.1 b.1, h2 a.1 b.1 a.2 b.2⟩ : {X : B // Simple (𝟙 X)}))
    fun _ _ ha _ _ hb => equivalent_tensor M ha hb
  have hinv : ∀ a : G, ∃ b : G, mul b a = one := by
    rintro ⟨a⟩
    obtain ⟨Y, hY, h⟩ := h3 a.1 a.2
    exact ⟨Quotient.mk r ⟨Y, hY⟩, Quotient.sound h⟩
  let iG : Group G :=
    letI : Mul G := ⟨mul⟩
    letI : One G := ⟨one⟩
    letI : Inv G := ⟨fun a => (hinv a).choose⟩
    Group.ofLeftAxioms
      (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact Quotient.sound (equivalent_assoc M a.1 b.1 c.1))
      (by rintro ⟨a⟩; exact Quotient.sound ⟨M.tensorUnit.lApp a.1, M.lInv a.1,
        ⟨lHomInvId M a.1⟩, ⟨M.lInvHomId a.1⟩⟩)
      (fun a => (hinv a).choose_spec)
  have hfin : Finite G := by
    refine Finite.of_surjective (Quot.lift (r := fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) (Quotient.mk r) ?_) ?_
    · rintro a b ⟨d⟩
      exact Quotient.sound ⟨d.hom, d.inv, ⟨d.unit⟩, ⟨d.counit⟩⟩
    · rintro ⟨a⟩
      exact ⟨Quot.mk _ a, rfl⟩
  refine ⟨G, iG, hfin, fun g => g.out.1, fun g => g.out.2, fun g h e => ?_, fun Y hY => ?_,
    fun g h => ?_, ?_⟩
  · rw [← Quotient.out_eq g, ← Quotient.out_eq h]
    exact Quotient.sound e
  · have h : r (Quotient.mk r ⟨Y, hY⟩).out ⟨Y, hY⟩ := Quotient.exact (Quotient.out_eq _)
    exact ⟨Quotient.mk r ⟨Y, hY⟩, equivalent_symm h⟩
  · have h0 : mul g h = Quotient.mk r
        ⟨M.tensorObj g.out.1 h.out.1, h2 g.out.1 h.out.1 g.out.2 h.out.2⟩ := by
      conv_lhs => rw [← Quotient.out_eq g, ← Quotient.out_eq h]
      rfl
    have h1 : r ⟨M.tensorObj g.out.1 h.out.1, h2 g.out.1 h.out.1 g.out.2 h.out.2⟩
        (mul g h).out := Quotient.exact (h0.symm.trans (Quotient.out_eq (mul g h)).symm)
    exact h1
  · have h : r one.out ⟨M.tensorUnit.unit, h1⟩ := Quotient.exact (Quotient.out_eq one)
    exact equivalent_symm h

variable {k : Type w} [Field k] [IsAlgClosed k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {M} (hC : IsFusionTwoCategory k M)
  (hΩ : ∀ e : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple e →
    Nonempty (e ≅ 𝟙 M.tensorUnit.unit))

include hC hΩ

/-- A simple endomorphism of the left object of a dual pair with a simple right object is
isomorphic to the identity. -/
theorem nonempty_iso_id_left (P : M.DualPair) [Simple (𝟙 P.right)] (p : P.left ⟶ P.left)
    [Simple p] : Nonempty (p ≅ 𝟙 P.left) := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have hM := hC.isLinear
  have := simple_left hC P
  have := simple_ev hC P
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_ev hC hΩ P
  let x := M.tensorHom p (𝟙 P.right) ≫ P.ev
  have := (hB.isFiniteSemisimple (M.tensorObj P.left P.right) M.tensorUnit.unit).1
  have := (hB.isFiniteSemisimple M.tensorUnit.unit M.tensorUnit.unit).1
  -- the evaluation is a retract of the pairing of `p`
  have hx : ¬IsZero (g ≫ x) := fun h0 => Simple.not_isZero p <|
    isZero_of_tensor_comp_ev hM P p <| (isZero_comp_right k P.ev h0).of_iso
      ((λ_ x).symm ≪≫ whiskerRightIso η x ≪≫ α_ _ _ _)
  obtain ⟨s, hs, ⟨R⟩⟩ := exists_simple_retract hx
  obtain ⟨es⟩ := hΩ s hs
  have R₁ : Retract P.ev x :=
    ((Retract.ofIso ((ρ_ P.ev).symm ≪≫ whiskerLeftIso P.ev es.symm)).trans
      (R.map (precomp M.tensorUnit.unit P.ev))).trans
      (Retract.ofIso ((α_ _ _ _).symm ≪≫ whiskerRightIso η.symm x ≪≫ λ_ x))
  have := postcomp_additive k P.left (M.tensorUnit.lApp P.left)
  let G : (M.tensorObj P.left P.right ⟶ M.tensorUnit.unit) ⥤ (P.left ⟶ P.left) :=
    tensorRightFunctor M _ _ (𝟙 P.left) ⋙ postcomp _ (M.tensorUnit.lApp P.left) ⋙
      precomp _ (M.assocInvApp P.left P.right P.left) ⋙
      precomp _ (M.tensorHom (𝟙 P.left) P.coev) ⋙ precomp _ (M.rInv P.left)
  have e₁ : G.obj P.ev ≅ 𝟙 P.left := P.cuspLeft
  have e₂ : G.obj x ≅ p := (leftMateIso M P p).symm
  exact (nonempty_iso_of_retract
    ((Retract.ofIso e₁.symm).trans ((R₁.map G).trans (Retract.ofIso e₂)))
    (Simple.not_isZero _)).map Iso.symm

/-- A simple endomorphism of an object with simple identity is isomorphic to the identity. -/
theorem nonempty_iso_id_of_simple {X : B} [Simple (𝟙 X)] (p : X ⟶ X) [Simple p] :
    Nonempty (p ≅ 𝟙 X) := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨Y, hY, -, hXY⟩ := exists_inverse_of_simple hC hΩ X
  obtain ⟨P, hP⟩ := hC.exists_leftDual Y
  subst hP
  have he : Equivalent B (M.tensorObj P.left P.right) M.tensorUnit.unit :=
    ⟨_, isEquivalence_ev hC hΩ P⟩
  obtain ⟨W, -, -, hW⟩ := exists_inverse_of_simple hC hΩ P.right
  obtain ⟨f, f', ⟨η⟩, ⟨ε⟩⟩ : Equivalent B X P.left := equivalent_trans
    (equivalent_of_inverses M hXY hW) (equivalent_symm (equivalent_of_inverses M he hW))
  have := simple_left hC P
  have := (hB.isFiniteSemisimple P.left P.left).1
  let H := precomp X f' ⋙ postcomp P.left f
  let H' := precomp P.left f ⋙ postcomp X f'
  let eH : H'.obj (H.obj p) ≅ p :=
    whiskerRightIso (whiskerLeftIso f (α_ f' p f) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso η.symm _ ≪≫ λ_ _) f' ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso p η.symm ≪≫ ρ_ p
  have hp : ¬IsZero (H.obj p) := fun h0 => Simple.not_isZero p
    ((isZero_comp_left k (isZero_comp_right k f h0) f').of_iso eH.symm)
  obtain ⟨s, hs, ⟨R⟩⟩ := exists_simple_retract hp
  obtain ⟨es⟩ := nonempty_iso_id_left hC hΩ P s
  let e₀ : 𝟙 X ≅ H'.obj s :=
    η ≪≫ whiskerRightIso ((ρ_ f).symm ≪≫ whiskerLeftIso f es.symm) f'
  exact (nonempty_iso_of_retract
    ((Retract.ofIso e₀).trans ((R.map H').trans (Retract.ofIso eH)))
    (Simple.not_isZero _)).map Iso.symm

/-- Two objects with simple identities and a nonzero 1-morphism between them are equivalent. -/
theorem equivalent_of_not_isZero {X Y : B} [Simple (𝟙 X)] [Simple (𝟙 Y)] {f : X ⟶ Y}
    (hf : ¬IsZero f) : Equivalent B X Y :=
  let ⟨u, hu, _⟩ := exists_isEquivalence_retract hC.isFiniteSemisimpleTwoCategory
    (fun e he => haveI := he; nonempty_iso_id_of_simple hC hΩ e) hf
  ⟨u, hu⟩

/-- The tensor product of two objects with simple identities has a simple identity. -/
theorem simple_tensorObj (X Y : B) [Simple (𝟙 X)] [Simple (𝟙 Y)] :
    Simple (𝟙 (M.tensorObj X Y)) := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have hM := hC.isLinear
  obtain ⟨P, rfl⟩ := hC.exists_leftDual X
  have := (hB.isFiniteSemisimple (M.tensorObj P.right Y) (M.tensorObj P.right Y)).1
  have he : IsEquivalence (evalPath M P Y) :=
    isEquivalence_comp ⟨M.assocApp P.left P.right Y, ⟨(M.assocInvHomId P.left P.right Y).symm⟩,
        ⟨M.assocHomInvId P.left P.right Y⟩⟩ <| isEquivalence_comp
      (isEquivalence_ev hC hΩ P |>.elim fun g ⟨⟨η⟩, ⟨ε⟩⟩ =>
        ⟨M.tensorHom g (𝟙 Y), ⟨M.whiskerTensorRight η Y⟩,
          ⟨(M.whiskerTensorRight ε.symm Y).symm⟩⟩)
      ⟨M.lInv Y, ⟨lHomInvId M Y⟩, ⟨M.lInvHomId Y⟩⟩
  obtain ⟨d, ⟨η⟩, ⟨ε⟩⟩ := he
  have := tensorLeftFunctor_additive hM (𝟙 P.left) (M.tensorObj P.right Y) (M.tensorObj P.right Y)
  have := postcomp_additive k (M.tensorObj P.left (M.tensorObj P.right Y)) (evalPath M P Y)
  have := precomp_additive k Y d
  let F : (M.tensorObj P.right Y ⟶ M.tensorObj P.right Y) ⥤ (Y ⟶ Y) :=
    tensorLeftFunctor M (𝟙 P.left) _ _ ⋙ postcomp _ (evalPath M P Y) ⋙ precomp _ d
  have : F.Additive := by infer_instance
  let eF : F.obj (𝟙 _) ≅ 𝟙 Y :=
    whiskerLeftIso d (whiskerRightIso (M.tensorIdIso _ _) _ ≪≫ λ_ _) ≪≫ ε
  have : Simple (F.obj (𝟙 _)) := Simple.of_iso eF
  refine simple_id_of_detecting F (fun p hp => isZero_of_comp_evPath hM P p ?_)
    fun p q h0 ⟨u⟩ => ?_
  · exact (isZero_comp_right k (evalPath M P Y) hp).of_iso
      ((λ_ _).symm ≪≫ whiskerRightIso η _ ≪≫ α_ _ _ _)
  · -- after `d ≫ (1 ⊗ q) ≫ ev ≅ 1` the composite with `p` is a composite with `p ≫ q`
    let w : M.tensorHom (𝟙 P.left) q ≫ evalPath M P Y ≅ evalPath M P Y :=
      (λ_ _).symm ≪≫ whiskerRightIso η _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (evalPath M P Y) (u ≪≫ eF) ≪≫ ρ_ _
    exact (isZero_comp_right k d (isZero_comp_left k (isZero_tensor_right hM (𝟙 P.left) h0)
      (evalPath M P Y))).of_iso
      (whiskerLeftIso d (whiskerLeftIso _ w.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (M.compLeftId P.left p q) _))

/-- In a fusion 2-category without line operators the equivalence classes of objects with simple
identity form a finite group under the tensor product: there are a finite group `G` and objects
`X g` with simple identity, pairwise inequivalent and meeting every class, with
`X g ⊗ X h` equivalent to `X (g * h)` and `X 1` equivalent to the unit. -/
theorem exists_group_simpleClasses :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (X : G → B),
      (∀ g, Simple (𝟙 (X g))) ∧ (∀ g h, Equivalent B (X g) (X h) → g = h) ∧
      (∀ Y, Simple (𝟙 Y) → ∃ g, Equivalent B Y (X g)) ∧
      (∀ g h, Equivalent B (M.tensorObj (X g) (X h)) (X (g * h))) ∧
      Equivalent B M.tensorUnit.unit (X 1) :=
  exists_group_of_inverses M hC.isFiniteSemisimpleTwoCategory.finite_equivalenceClasses
    hC.simple_unit (fun X Y _ _ => simple_tensorObj hC hΩ X Y) fun X _ =>
      (exists_inverse_of_simple hC hΩ X).imp fun _ h => ⟨h.1, h.2.1⟩

end HigherFusion
