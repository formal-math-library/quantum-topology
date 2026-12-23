import Canon.Lemmas.FurtherNotions.FermionTwist.FlatTwist

/-!
# The bimodules of a twist given on fibres

The fibres for the identity bordism of an object are algebras, which act on the fibres for the
bordisms that start or end at the object.

## Main definitions

* `FurtherNotions.FlatTwist.left T B`, `FurtherNotions.FlatTwist.right T B`: the actions of the algebras of
  the two ends of the bordism `B`.
-/

open TopologicalSpace

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

theorem comp_ofObject {S' S : Supermanifold.{u}} {f : Hom S' S} {Y' : LineObject S'}
    {Y : LineObject S} (χ : LineObject.Map f Y' Y) {M : Supermanifold.{u}} {C : Set M.space}
    (k : Germ (Set.range Y.incl) C) :
    (k.comp (.ofSubset (core_refl Y).subset)).comp (Map.ofObject χ).onFamily =
      (k.comp χ.germ).comp (.ofSubset (core_refl Y').subset) := by
  refine (Germ.comp_assoc _ _ _).symm.trans (congrArg (Germ.comp · _) ?_)
  refine (Germ.comp_assoc _ _ _).symm.trans (congrArg (Germ.comp · _) ?_)
  exact k.comp_ofSubset_comp_ofSubset (core_refl Y).superset (core_refl Y).subset

theorem onFamily_comp_outgoing {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : LineBordism.Map f B' B) :
    φ.onFamily.comp (B'.outgoing.comp (.ofSubset (core_refl Y₁').subset)) =
      (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)).comp (Map.ofObject φ.onTarget).onFamily :=
  (Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) φ.outgoing_comp.symm).trans
    (comp_ofObject φ.onTarget B.outgoing).symm)

theorem onFamily_comp_incoming {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : LineBordism.Map f B' B) :
    φ.onFamily.comp (B'.incoming.comp (.ofSubset (core_refl Y₀').subset)) =
      (B.incoming.comp (.ofSubset (core_refl Y₀).subset)).comp (Map.ofObject φ.onSource).onFamily :=
  (Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) φ.incoming_comp.symm).trans
    (comp_ofObject φ.onSource B.incoming).symm)

variable (T : FlatTwist.{u}) {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
  {Y Y₀ Y₁ Y₂ : LineObject S} {B' : LineBordism Y₀' Y₁'}

/-- The action of the algebra of the outgoing end. -/
def left (B : LineBordism Y₀ Y₁) : Mul (T.obj Y₁.refl) (T.obj B) (T.obj B) :=
  T.glue (isGluing_reflRight B)

/-- The action of the algebra of the incoming end. -/
def right (B : LineBordism Y₀ Y₁) : Mul (T.obj B) (T.obj Y₀.refl) (T.obj B) :=
  T.glue (isGluing_reflLeft B)

section Gluing

variable {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) (s : S.space)

theorem left_glue (a : (T.obj Y₂.refl).fibre s) (x : (T.obj B₂).fibre s) (y : (T.obj B₁).fibre s) :
    (T.left B).app s a ((T.glue g).app s x y) = (T.glue g).app s ((T.left B₂).app s a x) y :=
  T.glue_assoc g (isGluing_reflRight B) (isGluing_reflRight B₂) g g₁.id_comp
    (g₂.id_comp.trans g₂.comp_id.symm)
    ((congrArg (Germ.comp · _) g.2.1.2.1).symm.trans (Germ.comp_assoc _ _ _)) s y x a

theorem right_glue (x : (T.obj B₂).fibre s) (y : (T.obj B₁).fibre s) (a : (T.obj Y₀.refl).fibre s) :
    (T.right B).app s ((T.glue g).app s x y) a = (T.glue g).app s x ((T.right B₁).app s y a) :=
  (T.glue_assoc (isGluing_reflLeft B₁) g g (isGluing_reflLeft B)
    ((Germ.comp_assoc _ _ _).symm.trans (congrArg (Germ.comp · _) g.2.1.1))
    (g₁.comp_id.trans g₁.id_comp.symm) g₂.id_comp.symm s a y x).symm

theorem glue_right (x : (T.obj B₂).fibre s) (a : (T.obj Y₁.refl).fibre s) (y : (T.obj B₁).fibre s) :
    (T.glue g).app s ((T.right B₂).app s x a) y = (T.glue g).app s x ((T.left B₁).app s a y) :=
  (T.glue_assoc (isGluing_reflRight B₁) g (isGluing_reflLeft B₂) g g₁.comp_id
    ((Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) g.2.1.2.2).trans
      (Germ.comp_assoc _ _ _))) g₂.comp_id.symm s y a x).symm

end Gluing

variable (B : LineBordism Y₀ Y₁) (s : S.space)

theorem left_left (a b : (T.obj Y₁.refl).fibre s) (x : (T.obj B).fibre s) :
    (T.left B).app s a ((T.left B).app s b x) =
      (T.left B).app s ((T.left Y₁.refl).app s a b) x :=
  T.left_glue (isGluing_reflRight B) s a b x

theorem right_left (a : (T.obj Y₁.refl).fibre s) (x : (T.obj B).fibre s)
    (b : (T.obj Y₀.refl).fibre s) : (T.right B).app s ((T.left B).app s a x) b =
      (T.left B).app s a ((T.right B).app s x b) :=
  T.right_glue (isGluing_reflRight B) s a x b

theorem right_refl (Y : LineObject S) : T.right Y.refl = T.left Y.refl :=
  have h := Germ.ofSubset_comp_ofSubset (core_refl Y).subset (core_refl Y).superset
  T.glue_eq_glue h h.symm _ _

theorem right_right (x : (T.obj B).fibre s) (a b : (T.obj Y₀.refl).fibre s) :
    (T.right B).app s ((T.right B).app s x a) b =
      (T.right B).app s x ((T.left Y₀.refl).app s a b) :=
  (T.right_glue (isGluing_reflLeft B) s x a b).trans
    (congrArg (fun m => (T.right B).app s x (m.app s a b)) (T.right_refl Y₀))

variable {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise) (t : S'.space)

/-- The map of the algebras of the outgoing ends. -/
def onTarget : LocalSystem.Map f (T.obj Y₁.refl) (T.obj Y₁'.refl) :=
  T.map (Map.isFibrewise_ofObject h.2.1)

/-- The map of the algebras of the incoming ends. -/
def onSource : LocalSystem.Map f (T.obj Y₀.refl) (T.obj Y₀'.refl) :=
  T.map (Map.isFibrewise_ofObject h.1)

theorem map_left (a : (T.obj Y₁.refl).fibre (f t)) (x : (T.obj B).fibre (f t)) :
    (T.map h).app t ((T.left B).app (f t) a x) =
      (T.left B').app t ((T.onTarget h).app t a) ((T.map h).app t x) :=
  T.map_glue (isGluing_reflRight B') (isGluing_reflRight B) h _ h
    (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm) (onFamily_comp_outgoing φ) t a x

theorem map_right (x : (T.obj B).fibre (f t)) (a : (T.obj Y₀.refl).fibre (f t)) :
    (T.map h).app t ((T.right B).app (f t) x a) =
      (T.right B').app t ((T.map h).app t x) ((T.onSource h).app t a) :=
  T.map_glue (isGluing_reflLeft B') (isGluing_reflLeft B) _ h h (onFamily_comp_incoming φ)
    (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm) t x a

section Union

variable {Z₀ Z₁ W₀ W₁ : LineObject S} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
  {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ)
  {s : S.space} {p q : ℕ}

/-- The product of the algebras of the outgoing ends. -/
def unionTarget : Mul (T.obj Y₁.refl) (T.obj Z₁.refl) (T.obj W₁.refl) :=
  T.union (Map.isUnion_ofObject w.2.1)

/-- The product of the algebras of the incoming ends. -/
def unionSource : Mul (T.obj Y₀.refl) (T.obj Z₀.refl) (T.obj W₀.refl) :=
  T.union (Map.isUnion_ofObject w.1)

theorem left_union (a : (T.obj Y₁.refl).fibre s) {b : (T.obj Z₁.refl).fibre s}
    {x : (T.obj B).fibre s} (y : (T.obj C).fibre s) (hx : (T.obj B).parity s x = (-1 : ℤ) ^ p • x)
    (hb : (T.obj Z₁.refl).parity s b = (-1 : ℤ) ^ q • b) :
    (T.left D).app s ((T.unionTarget w).app s a b) ((T.union w).app s x y) =
      (-1 : ℤ) ^ (p * q) • (T.union w).app s ((T.left B).app s a x) ((T.left C).app s b y) :=
  T.glue_union (isGluing_reflRight B) (isGluing_reflRight C) (isGluing_reflRight D) w _ w
    (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm) (onFamily_comp_outgoing φ)
    (ψ.onFamily.comp_id.trans ψ.onFamily.id_comp.symm) (onFamily_comp_outgoing ψ) s a b x y p q hx
    hb

theorem right_union (x : (T.obj B).fibre s) {y : (T.obj C).fibre s} {a : (T.obj Y₀.refl).fibre s}
    (b : (T.obj Z₀.refl).fibre s) (ha : (T.obj Y₀.refl).parity s a = (-1 : ℤ) ^ p • a)
    (hy : (T.obj C).parity s y = (-1 : ℤ) ^ q • y) :
    (T.right D).app s ((T.union w).app s x y) ((T.unionSource w).app s a b) =
      (-1 : ℤ) ^ (p * q) • (T.union w).app s ((T.right B).app s x a) ((T.right C).app s y b) :=
  T.glue_union (isGluing_reflLeft B) (isGluing_reflLeft C) (isGluing_reflLeft D) _ w w
    (onFamily_comp_incoming φ) (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm)
    (onFamily_comp_incoming ψ) (ψ.onFamily.comp_id.trans ψ.onFamily.id_comp.symm) s x y a b p q ha
    hy

end Union

end FurtherNotions.FlatTwist

end
