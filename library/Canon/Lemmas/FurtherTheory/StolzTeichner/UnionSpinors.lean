import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderPairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.DisjointUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.FermionVacuum
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointCircle

/-!
# The spinors on a disjoint union of collars

In a fermionic twist the product of the spinors on two collars over the point is the product, in the
algebra of their disjoint union, of the spinors extended by zero.

## Main results

* `FurtherTheory.Fermion.union_spinor_mul`: the product of spinors on two collars.
* `FurtherTheory.Collar.exists_union_refl`: pairs of spinors come from spinors on the union.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

variable {S : CSManifold.{u}} {A C D : Collar.OverPoint S}

/-- The product of the spinors `a` and `c` on two collars is that of the spinors that extend them by
zero. -/
theorem Fermion.union_spinor_mul {T : Twist.{u} 𝓘(ℝ, Unit) Unit} (F : Fermion T) (hS : S.IsPoint)
    (w : Union (refl A) (refl C) (refl D)) {a : A.1.core.oddFunctions ⊤}
    {c : C.1.core.oddFunctions ⊤} {d d' : D.1.core.oddFunctions ⊤}
    (hd : Fermion.IsPullback w.left.onSource d a ∧ Fermion.IsPullback w.right.onSource d 0)
    (hd' : Fermion.IsPullback w.left.onSource d' 0 ∧ Fermion.IsPullback w.right.onSource d' c) :
    (T.union w).app ⊤ (F.spinor hS A a) (F.spinor hS C c) =
      (T.glue (.reflRight (refl D))).app ⊤ (F.spinor hS D d) (F.spinor hS D d') := by
  have e₁ := F.union_spinor hS w a 0 d hd.1 hd.2
  have e₂ := F.union_spinor hS w 0 c d' hd'.1 hd'.2
  rw [map_zero, map_zero, add_zero] at e₁
  rw [map_zero, map_zero, LinearMap.zero_apply, zero_add] at e₂
  rw [e₁, e₂]
  have h₀ {Y Z : Collar.OverPoint S} (φ : Germ (refl Y).core (refl Z).core) :
      φ.comp (Gluing.reflRight (refl Y)).second = (Gluing.reflRight (refl Z)).second.comp φ :=
    (congrArg φ.comp (Bordism.outgoing_refl_comp Y.1)).trans ((Germ.comp_id φ).trans
      ((Germ.id_comp φ).symm.trans
        (congrArg (Germ.comp · φ) (Bordism.outgoing_refl_comp Z.1).symm)))
  have h := T.glue_union (.reflRight (refl A)) (.reflRight (refl C)) (.reflRight (refl D)) w w w
    ((Germ.comp_id _).trans (Germ.id_comp _).symm) (h₀ _)
    ((Germ.comp_id _).trans (Germ.id_comp _).symm) (h₀ _) ⊤ (T.one A) (F.spinor hS C c)
    (F.spinor hS A a) (T.one C) 0 0 ((T.parity_one A).trans (one_smul _ _).symm)
    ((T.parity_one C).trans (one_smul _ _).symm)
  refine Eq.trans ?_ h.symm
  rw [T.mul_one, T.one_mul]
  exact (one_smul _ _).symm

/-- Two collars over the point have a disjoint union, on whose core there is a spinor for any two
spinors near the cores of both. -/
theorem Collar.exists_union_refl {S : CSManifold.{0}} (Y Z : Collar S) :
    ∃ (D : Collar S) (w : Union (refl (⟨Y, .const _ _ ()⟩ : Collar.OverPoint S))
      (refl ⟨Z, .const _ _ ()⟩) (refl ⟨D, .const _ _ ()⟩)),
      ∀ (f : Y.total.oddFunctions ⊤) (g : Z.total.oddFunctions ⊤), ∃ d, ∀ a c,
        Y.incl.onGlobal f.1 = a.1 → Z.incl.onGlobal g.1 = c.1 →
          Fermion.IsPullback w.left.onSource d a ∧ Fermion.IsPullback w.right.onSource d c := by
  obtain ⟨D, a, ha, h, -⟩ := exists_isCoproduct (Bool.rec Y Z)
  let φ (i) : Collar.Map (.id S) (Bool.rec Y Z i) D :=
    ⟨Quot.mk _ ⟨.ofHom (a i).map, (h i).1.mapsTo⟩, _, rfl, (h i).1⟩
  have h₁ : (φ false).IsUnion (φ true) :=
    ha.bijective_sumElim (f := fun i => (φ i).germ.toFun) (fun _ => Subtype.val_injective)
      (fun i => Subtype.range_coe.trans (h i).2.1.symm) fun _ _ => rfl
  have h₂ : Function.Bijective (Sum.elim (Bordism.Map.ofCollar (φ false)).onSurface.toFun
      (Bordism.Map.ofCollar (φ true)).onSurface.toFun) :=
    ha.bijective_sumElim (f := fun i => (Bordism.Map.ofCollar (φ i)).onSurface.toFun)
      (fun _ => Subtype.val_injective) (fun i => Subtype.range_coe.trans
        ((Bordism.core_refl (Bool.rec Y Z i)).trans ((h i).2.1.symm.trans
          (congrArg _ (Bordism.core_refl D).symm)))) fun _ _ => rfl
  refine ⟨D, ⟨.ofCollar (φ false), .ofCollar (φ true), ⟨h₁, h₁, h₂⟩, Germ.isOver_const _ (),
    Germ.isOver_const _ ()⟩, fun f g => ?_⟩
  obtain ⟨b, hb, hb'⟩ := (ha.isUnion (W := emptyManifold 0 0) default default).existsUnique_function
    (f := f.1) (g := g.1) (Subsingleton.elim _ _)
  have hp : (D.total.functions ⊤).parity b = -b := by
    have e {A : CSManifold.{0}} (k : Hom A D.total) {f : A.functions ⊤}
        (hf : f ∈ A.oddFunctions ⊤) (e : k.onGlobal b = f) :
        k.onGlobal (-(D.total.functions ⊤).parity b) = f := by
      rw [map_neg, k.onGlobal.map_parity, e, hf, neg_neg]
    exact neg_eq_iff_eq_neg.1 (hb' _ ⟨e _ f.2 hb.1, e _ g.2 hb.2⟩)
  exact ⟨⟨D.incl.onGlobal b, (D.incl.onGlobal.map_parity b).symm.trans
    ((congrArg D.incl.onGlobal hp).trans (map_neg _ _))⟩, fun c d hc hd => ⟨⟨⊤, b,
      Germ.isPullback_onOpen (U := ⊤) fun _ => trivial,
      Collar.isPullback_comp_inclGerm.2 ⟨fun _ => trivial, (Hom.onGlobal_comp _ _ b).trans
        ((congrArg Y.incl.onGlobal hb.1).trans hc)⟩⟩, ⟨⊤, b,
      Germ.isPullback_onOpen (U := ⊤) fun _ => trivial,
      Collar.isPullback_comp_inclGerm.2 ⟨fun _ => trivial, (Hom.onGlobal_comp _ _ b).trans
        ((congrArg Z.incl.onGlobal hb.2).trans hd)⟩⟩⟩⟩

open Fermion in
/-- Two circles have a disjoint union, on which the modes of both extend by zero. -/
theorem SuperCylinder.exists_union_mode : ∃ (D : Collar.OverPoint (superDomain 0 0 ⊤))
    (w : Union (refl pointCircle) (refl pointCircle) (refl D)), ∀ k l, ∃ d d',
      (IsPullback w.left.onSource d (mode ⊤ 0 k) ∧ IsPullback w.right.onSource d 0) ∧
        IsPullback w.left.onSource d' 0 ∧ IsPullback w.right.onSource d' (mode ⊤ 0 l) := by
  let f (k) : (circle (p := 0) ⊤ 0).total.oddFunctions ⊤ :=
    ⟨harmonicMode ⊤ 0 k, (harmonicMode_mem ⊤ 0 k).1⟩
  refine (Collar.exists_union_refl (circle (p := 0) ⊤ 0) (circle ⊤ 0)).elim fun D h =>
    h.elim fun w h => ⟨⟨D, .const _ _ ()⟩, w, fun k l => ?_⟩
  refine (h (f k) 0).elim fun d hd => (h 0 (f l)).elim fun d' hd' => ?_
  exact ⟨d, d', hd (mode ⊤ 0 k) 0 rfl (map_zero _), hd' 0 (mode ⊤ 0 l) (map_zero _) rfl⟩

end FurtherTheory

end
