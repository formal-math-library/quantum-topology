/-
The centre of a base change of a multifusion 2-category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.CounitEnd
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.UniversalArrow
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.MonoidalLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.CentralEnd
import Canon.Lemmas.TensorCat.FaithfulOfUnit
import Canon.Lemmas.TensorCat.MoritaCentre.EquivalenceCriterion

/-!
# The centre of a base change

Let `Φ` be a base change along `t : E ⥤ E'` of a linear Gray category whose central endomorphisms
are the values of `E`. The universal arrows from `t` give central counits to the values of `E'`, so
the functor from `E'` to the central endomorphisms of the target is fully faithful. The central
counits to a central endomorphism come from an object of `E`, whose value covers it. If the central
endomorphisms of the target are semisimple, each of them is therefore a retract of a value, and the
functor from `E'` is an equivalence.

## Main results

* `FurtherProofs.MultifusionClassification.IsBaseChange.full_faithful_lift`: it is fully faithful.
* `FurtherProofs.MultifusionClassification.IsBaseChange.exists_retract_lift`: central
  endomorphisms are retracts of values.
* `FurtherProofs.MultifusionClassification.IsBaseChange.isEquivalence_lift`: the centre of a base
  change of a multifusion 2-category to super vector spaces.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherProofs.MultifusionClassification

section

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k]

section

variable {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}

/-- 2-morphisms from the action of an object respect the half-braidings past values if and only if
they do from the value of the action. -/
theorem respectsBraiding_valueIso_iff (Φ : X ⟶ restricted t Y) {a : E} {b : Y.toGrayCat.CentralEnd}
    (m : ∀ j, (Y.central.fn j).obj (t.obj a) ⟶ b.app j) :
    RespectsBraiding (Φ := Φ.functor) (X.central.obj a) b (fun j => (valueIso Φ j a).hom ≫ m j) ↔
      ∀ {i j : ι} (x : X.toGrayCat.hom i j),
        (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map (m i) ≫
            (b.halfBraiding (Φ.functor.obj i j x)).hom =
          (Y.central.halfBraiding (t.obj a) (Φ.functor.obj i j x)).hom ≫
            (Y.toGrayCat.actLeft (Φ.functor.obj i j x)).map (m j) := by
  refine forall₂_congr fun i j => forall_congr' fun x => ?_
  let R := Y.toGrayCat.actRight (Φ.functor.obj i j x)
  let L := Y.toGrayCat.actLeft (Φ.functor.obj i j x)
  let e := eqToIso (Functor.congr_obj (LinearGrayCat.Functor.actRight_comp_fn Φ.functor x)
    ((X.central.fn i).obj a)) ≪≫ R.mapIso (valueIso Φ i a)
  have h₁ : ((Φ.functor.fn i j).map x x).map (X.central.halfBraiding a x).hom ≫
      actCounit Φ.functor ((valueIso Φ j a).hom ≫ m j) x =
        e.hom ≫ (Y.central.halfBraiding (t.obj a) (Φ.functor.obj i j x)).hom ≫ L.map (m j) := by
    have h := congrArg (· ≫ L.map (m j)) (valueIso_halfBraiding Φ a x)
    simp only [Category.assoc] at h
    simpa only [actCounit, Functor.map_comp, e, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
      Category.assoc] using h
  have h₂ : braidedValue (Φ := Φ.functor) b (fun j => (valueIso Φ j a).hom ≫ m j) x =
      e.hom ≫ R.map (m i) ≫ (b.halfBraiding (Φ.functor.obj i j x)).hom := by
    simp only [braidedValue, Functor.map_comp, e, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
      Category.assoc, R]
  refine (Eq.congr h₁ h₂).trans ((cancel_epi e.hom).trans eq_comm)

/-- The central counits are natural. -/
theorem map_comp_centralCounit (Φ : X ⟶ restricted t Y) (j : ι) {a e : E} {s : E'}
    (ε : t.obj a ⟶ s) (h : e ⟶ a) :
    (LinearGrayCat.Functor.endMap Φ.functor j).map ((X.central.fn j).map h) ≫ centralCounit Φ j ε =
      (valueIso Φ j e).hom ≫ (Y.central.fn j).map (t.map h ≫ ε) := by
  have h' : (LinearGrayCat.Functor.endMap Φ.functor j).map ((X.central.fn j).map h) ≫
      (valueIso Φ j a).hom = (valueIso Φ j e).hom ≫ (Y.central.fn j).map (t.map h) :=
    (Φ.compat.iso j).hom.naturality h
  rw [centralCounit, reassoc_of% h', Functor.map_comp]

/-- The central functor of a base change is bijective on the morphisms from images. -/
theorem IsBaseChange.lift_map_bijective {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ)
    (hX : X.central.lift.IsEquivalence) {a : E} {s : E'} {ε : t.obj a ⟶ s}
    (hε : IsUniversalArrow t ε) (e : E) :
    Function.Bijective fun h : t.obj e ⟶ s => Y.central.lift.map h := by
  have hu := hΦ.isActCounit hε
  refine ⟨fun h h' H => ?_, fun g => ?_⟩
  · obtain ⟨p, rfl⟩ := (hε e).2 h
    obtain ⟨p', rfl⟩ := (hε e).2 h'
    have : p = p' := X.central.lift.map_injective (CentralEnd.hom_ext fun j =>
      ((hu j).bijective _).1 ((map_comp_centralCounit Φ j ε p).trans (Eq.trans (congrArg
        (fun m : Y.central.obj (t.obj e) ⟶ Y.central.obj s => (valueIso Φ j e).hom ≫ m.app j) H)
          (map_comp_centralCounit Φ j ε p').symm)))
    rw [this]
  · obtain ⟨ξ, hξ⟩ := exists_hom_of_respectsBraiding (R := X.central.obj a) (b := Y.central.obj s)
      (u := fun j => centralCounit Φ j ε) hu
      (fun {i j} x => (map_halfBraiding_comp_actCounit Φ x ε).trans (Category.assoc _ _ _))
      ((respectsBraiding_valueIso_iff Φ fun j => g.app j).2 fun x => g.comm _)
    refine ⟨t.map (X.central.lift.preimage ξ) ≫ ε, CentralEnd.hom_ext fun j => ?_⟩
    refine (cancel_epi (valueIso Φ j e).hom).1 ((map_comp_centralCounit Φ j ε _).symm.trans
      (Eq.trans ?_ (hξ j)))
    exact congrArg (fun m : X.central.obj e ⟶ X.central.obj a =>
      (LinearGrayCat.Functor.endMap Φ.functor j).map (m.app j) ≫ centralCounit Φ j ε)
        (X.central.lift.map_preimage ξ)

/-- The central functor of a base change is fully faithful. -/
theorem IsBaseChange.full_faithful_lift {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ)
    (hX : X.central.lift.IsEquivalence)
    (hE : ∀ s : E', ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε)
    (hE' : ∀ s : E', ∃ s' : E', Nonempty (ExactPairing s s')) :
    Y.central.lift.Full ∧ Y.central.lift.Faithful := by
  have h (s : E') : Function.Bijective fun h : t.obj (𝟙_ E) ⟶ s => Y.central.lift.map h := by
    obtain ⟨a, ε, hε⟩ := hE s
    exact hΦ.lift_map_bijective hX hε _
  refine ⟨full_of_full_unit _ hE' fun s g => ?_, faithful_of_faithful_unit _ hE' fun s m m' e => ?_⟩
  · obtain ⟨m, hm⟩ := (h s).2 (Y.central.lift.map (η t) ≫ g)
    refine ⟨ε t ≫ m, ?_⟩
    have hm : Y.central.lift.map m = Y.central.lift.map (η t) ≫ g := hm
    rw [Functor.map_comp, hm, ← Functor.map_comp_assoc, Functor.Monoidal.ε_η,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · refine (cancel_epi (η t)).1 ((h s).1 ?_)
    simp [e]

/-- An isomorphism in front of a counit, and its image. -/
private theorem map_comp_inv {A : Type*} [Category A] {B : Type*} [Category B] (F : A ⥤ B)
    {f R R' : A} {b y : B} (e : R' ≅ R) (v : F.obj R' ≅ y) (u : F.obj R ⟶ b) (ξ : f ⟶ R) :
    (F.map (ξ ≫ e.inv) ≫ v.hom) ≫ v.inv ≫ F.map e.hom ≫ u = F.map ξ ≫ u := by
  simp

/-- Every central endomorphism of a base change is covered by the value of an image. -/
theorem IsBaseChange.exists_hom_lift {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ)
    (hX : X.central.lift.IsEquivalence) (hd : X.toGrayCat.HasDuals)
    (hi : ∀ j, IsIdempotentComplete (X.toGrayCat.EndUnit j))
    (hE : ∀ s : E', ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε)
    (b : Y.toGrayCat.CentralEnd) : ∃ (a : E) (m : Y.central.obj (t.obj a) ⟶ b),
      ∀ {j : ι} {f : X.toGrayCat.EndUnit j}
        (g : (LinearGrayCat.Functor.endMap Φ.functor j).obj f ⟶ b.app j),
        ∃ q : (LinearGrayCat.Functor.endMap Φ.functor j).obj f ⟶ (Y.central.fn j).obj (t.obj a),
          q ≫ m.app j = g := by
  choose R u hu using fun j => hΦ.exists_isActCounit hE (b.app j)
  let c := counitEnd hu hd
  let a := X.central.lift.objPreimage c
  let e : X.central.obj a ≅ c := X.central.lift.objObjPreimageIso c
  let m (j : ι) : (Y.central.fn j).obj (t.obj a) ⟶ b.app j :=
    (valueIso Φ j a).inv ≫ (LinearGrayCat.Functor.endMap Φ.functor j).map (e.hom.app j) ≫ u j
  have hm : RespectsBraiding (Φ := Φ.functor) (X.central.obj a) b
      (fun j => (valueIso Φ j a).hom ≫ m j) := by
    have h : RespectsBraiding (Φ := Φ.functor) c b u := fun _ _ => map_counitBraiding_comp hu
    have e' : (fun j => (valueIso Φ j a).hom ≫ m j) =
        fun j => (LinearGrayCat.Functor.endMap Φ.functor j).map (e.hom.app j) ≫ u j :=
      funext fun j => Iso.hom_inv_id_assoc _ _
    exact e' ▸ h.comp e.hom
  refine ⟨a, ⟨m, fun {i j} => CentralEnd.comm_of_generates (z := Y.central.obj (t.obj a))
    (z' := b) m (hΦ.generates i j) ((respectsBraiding_valueIso_iff Φ m).1 hm)⟩, fun {j f} g => ?_⟩
  obtain ⟨ξ, hξ⟩ := ((hu j).bijective f).2 g
  exact ⟨_, (map_comp_inv _ ((LinearGrayCat.CentralEnd.eval j).mapIso e) (valueIso Φ j a) (u j)
    ξ).trans hξ⟩

end

variable {X : CentralCat.{w, u} k (Fin 1) E} {Y : CentralCat.{w, u} k (Fin 1) E'}

/-- Every central endomorphism of a base change is a retract of the action of an object. -/
theorem IsBaseChange.exists_retract_lift {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ)
    (hX : X.central.lift.IsEquivalence) (hd : X.toGrayCat.HasDuals)
    (hi : ∀ j, IsIdempotentComplete (X.toGrayCat.EndUnit j))
    (hE : ∀ s : E', ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε)
    (hE' : ∀ s : E', ∃ s' : E', Nonempty (ExactPairing s s'))
    (hY : ∀ {z z' : Y.toGrayCat.CentralEnd} (f : z ⟶ z') [Epi f], IsSplitEpi f)
    (z : Y.toGrayCat.CentralEnd) : ∃ s : E', Nonempty (Retract z (Y.central.lift.obj s)) := by
  obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract_endUnit (z.app 0)
  obtain ⟨s', ⟨_⟩⟩ := hE' s
  let J := Y.central.lift
  let J₀ := Y.central.fn 0
  let _ := Functor.Monoidal.mapExactPairing J s s'
  let _ := Functor.Monoidal.mapExactPairing J₀ s s'
  obtain ⟨a, m, hm⟩ := hΦ.exists_hom_lift hX hd hi hE (z ⊗ J.obj s')
  let n : J.obj (t.obj a) ⊗ J.obj s ⟶ z :=
    (tensorRightHomEquiv (J.obj (t.obj a)) (J.obj s) (J.obj s') z).symm m
  let τ (g : Y.toGrayCat.EndUnit 0) := tensorRightHomEquiv g (J₀.obj s) (J₀.obj s') (z.app 0)
  obtain ⟨q, hq⟩ := hm (τ _ r.r)
  have hr : q ▷ J₀.obj s ≫ n.app 0 = r.r :=
    (tensorRightHomEquiv_symm_naturality (Y := J₀.obj s) (Y' := J₀.obj s') q (m.app 0)).symm.trans
      ((τ _).symm_apply_eq.2 hq)
  have hn : IsSplitEpi (n.app 0) := ⟨⟨r.i ≫ q ▷ J₀.obj s, (Category.assoc _ _ _).trans
    ((congrArg (r.i ≫ ·) hr).trans r.retract)⟩⟩
  have : Epi n := ⟨fun g h H => CentralEnd.hom_ext fun i => by
    obtain rfl := Subsingleton.elim 0 i
    exact (cancel_epi (n.app 0)).1 (congrArg (fun g => g.app 0) H)⟩
  have := hY n
  exact ⟨t.obj a ⊗ s, ⟨(⟨section_ n, n, IsSplitEpi.id n⟩ : Retract _ _).trans
    (Retract.ofIso (Functor.Monoidal.μIso J _ _))⟩⟩

end

/-- **The centre of a base change to super vector spaces** of a multifusion 2-category consists of
super vector spaces. -/
theorem IsBaseChange.isEquivalence_lift {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [SymmetricCategory E] [IsMultifusion k E] (t : SuperFiberFunctor k E)
    {X : CentralCat.{u, u} k (Fin 1) E} {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
    (hX : X.toGrayCat.IsMultifusion) (hX' : X.central.lift.IsEquivalence)
    (hY : Y.toGrayCat.IsMultifusion) {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ) :
    Y.central.lift.IsEquivalence := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  let _ : RigidCategory (SuperVec k).1 := IsMultitensor.rigidCategory k (SuperVec k).1
  have := isMultifusion_endUnit hX
  have := isMultifusion_centralEnd hY
  have (s s' : (SuperVec k).1) : Module.Finite k (s ⟶ s') := IsLocallyFinite.finite_hom s s'
  have hE := exists_isUniversalArrow (k := k) t.functor
  have hE' (s : (SuperVec k).1) : ∃ s', Nonempty (ExactPairing s s') := ⟨sᘁ, ⟨inferInstance⟩⟩
  have : IsIdempotentComplete (SuperVec k).1 :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  obtain ⟨_, _⟩ := hΦ.full_faithful_lift hX' hE hE'
  have : Y.central.lift.EssSurj := MoritaCentre.essSurj_of_retract _ fun z => by
    obtain ⟨s, ⟨r⟩⟩ := hΦ.exists_retract_lift hX' hX.hasDuals (fun j => by
      obtain rfl := Subsingleton.elim 0 j
      exact SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k) hE hE'
      (fun f => IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k f) z
    exact ⟨s, r.i, r.r, r.retract⟩
  exact { }

end FurtherProofs.MultifusionClassification
