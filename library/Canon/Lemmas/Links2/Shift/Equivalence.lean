/-
Every self-equivalence of a category is the shift by one of an action of the integers.
-/
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The shift by the integers that a self-equivalence generates

A self-equivalence `σ` of a category `C` is isomorphic to the shift by one of a shift of `C` by
the integers.  A sequence of objects `X n`, for all integers `n`, with isomorphisms between
`σ (X n)` and `X (n + 1)` is determined up to isomorphism by `X 0`, so these sequences form a
category equivalent to `C`, and there the integers act by renumbering.

## Main results

* `Published2.Links.Shift.exists_hasShift`: the shift by the integers.
* `Published2.Links.Shift.additive_shiftFunctor`: all its functors are additive if the shift by one
  is.
-/

open CategoryTheory

universe v u

noncomputable section

namespace Published2.Links.Shift

variable {C : Type u} [Category.{v} C]

/-- A family of objects, indexed by the integers, in which the functor `F` takes each member to the
next one, up to given isomorphisms. -/
structure TwistedSequence (F : C ⥤ C) where
  /-- The members of the family. -/
  obj : ℤ → C
  /-- The functor takes each member to the next one. -/
  step : ∀ m n : ℤ, m + 1 = n → (F.obj (obj m) ≅ obj n)

namespace TwistedSequence

variable {F : C ⥤ C}

/-- A family of morphisms that commutes with the given isomorphisms. -/
@[ext]
structure Hom (X Y : TwistedSequence F) where
  /-- The members of the family. -/
  app : ∀ n : ℤ, X.obj n ⟶ Y.obj n
  /-- The functor takes each member to the next one. -/
  comm : ∀ (m n : ℤ) (h : m + 1 = n),
    F.map (app m) ≫ (Y.step m n h).hom = (X.step m n h).hom ≫ app n

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (TwistedSequence F) where
  Hom := Hom
  id X := { app n := 𝟙 _, comm := by simp }
  comp f g := { app n := f.app n ≫ g.app n, comm := by simp }

/-- Two morphisms are equal if their members are. -/
@[ext]
theorem hom_ext {X Y : TwistedSequence F} {f g : X ⟶ Y} (h : ∀ n, f.app n = g.app n) : f = g :=
  Hom.ext (funext h)

theorem comp_app {X Y Z : TwistedSequence F} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    (f ≫ g).app n = f.app n ≫ g.app n :=
  rfl

theorem eqToHom_app {X Y : TwistedSequence F} (h : X = Y) (n : ℤ) :
    (eqToHom h).app n = eqToHom (by rw [h]) := by
  subst h; rfl

theorem app_eqToHom {X Y : TwistedSequence F} (f : X ⟶ Y) {m n : ℤ} (h : m = n) :
    f.app m ≫ eqToHom (congrArg Y.obj h) = eqToHom (congrArg X.obj h) ≫ f.app n := by
  subst h; simp

theorem map_eqToHom_step (X : TwistedSequence F) {m n m' n' : ℤ} (hm : m = m') (hn : n = n')
    (h : m + 1 = n) (h' : m' + 1 = n') :
    F.map (eqToHom (congrArg X.obj hm)) ≫ (X.step m' n' h').hom =
      (X.step m n h).hom ≫ eqToHom (congrArg X.obj hn) := by
  subst hm hn; simp

/-- Isomorphisms of the members that commute with the given isomorphisms. -/
def isoMk {X Y : TwistedSequence F} (e : ∀ n, X.obj n ≅ Y.obj n)
    (he : ∀ (m n : ℤ) (h : m + 1 = n),
      F.map (e m).hom ≫ (Y.step m n h).hom = (X.step m n h).hom ≫ (e n).hom) : X ≅ Y where
  hom := { app n := (e n).hom, comm := he }
  inv :=
    { app n := (e n).inv
      comm m n h := by
        rw [Iso.eq_comp_inv, Category.assoc, ← he, ← Functor.map_comp_assoc]
        simp }
  hom_inv_id := hom_ext fun n => (e n).hom_inv_id
  inv_hom_id := hom_ext fun n => (e n).inv_hom_id

/-- The functor that renumbers the members by `a`. -/
def shift (a : ℤ) : TwistedSequence F ⥤ TwistedSequence F where
  obj X := { obj n := X.obj (n + a), step m n h := X.step (m + a) (n + a) (by omega) }
  map f := { app n := f.app (n + a), comm _ _ _ := by simp }

theorem shift_map_app (a : ℤ) {X Y : TwistedSequence F} (f : X ⟶ Y) (n : ℤ) :
    ((shift a).map f).app n = f.app (n + a) :=
  rfl

/-- Renumbering by zero is the identity. -/
def shiftZero : shift 0 ≅ 𝟭 (TwistedSequence F) :=
  NatIso.ofComponents (fun X => isoMk (fun n => eqToIso (congrArg X.obj (add_zero n)))
    fun m n h => X.map_eqToHom_step (add_zero m) (add_zero n) _ _) fun f => by
      ext n
      exact app_eqToHom f (add_zero n)

theorem shiftZero_inv_app_app (X : TwistedSequence F) (n : ℤ) :
    (shiftZero.inv.app X).app n = eqToHom (congrArg X.obj (add_zero n).symm) :=
  rfl

/-- Renumbering by a sum is renumbering by the two summands. -/
def shiftAdd (a b : ℤ) : shift (a + b) ≅ shift (F := F) a ⋙ shift b :=
  NatIso.ofComponents (fun X => isoMk
    (fun n => eqToIso (congrArg X.obj (show n + (a + b) = n + b + a by omega)))
    fun m n h => X.map_eqToHom_step (by omega) (by omega) _ _) fun f => by
      ext n
      exact app_eqToHom f (show n + (a + b) = n + b + a by omega)

theorem shiftAdd_hom_app_app (a b : ℤ) (X : TwistedSequence F) (n : ℤ) :
    ((shiftAdd a b).hom.app X).app n =
      eqToHom (congrArg X.obj (show n + (a + b) = n + b + a by omega)) :=
  rfl

instance : HasShift (TwistedSequence F) ℤ := hasShiftMk _ _
  { F := shift
    zero := shiftZero
    add := shiftAdd
    assoc_hom_app a b c X := by
      ext n
      simp only [comp_app, eqToHom_app, shift_map_app, shiftAdd_hom_app_app]
      exact (eqToHom_trans _ _).trans
        ((congrArg _ (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
    zero_add_hom_app a X := by
      ext n
      simp only [comp_app, eqToHom_app, shift_map_app, shiftAdd_hom_app_app, shiftZero_inv_app_app]
      exact (eqToHom_trans _ _).symm
    add_zero_hom_app a X := by
      ext n
      simp only [comp_app, eqToHom_app, shiftAdd_hom_app_app, shiftZero_inv_app_app]
      exact (eqToHom_trans _ _).symm }

variable (F) in
/-- The functor that takes a sequence to its member with the number `n`. -/
@[simps]
def eval (n : ℤ) : TwistedSequence F ⥤ C where
  obj X := X.obj n
  map f := f.app n

section

variable [F.Full] [F.Faithful] {X Y : TwistedSequence F} (f : X.obj 0 ⟶ Y.obj 0)

/-- A morphism of the members with the number zero extends to the later members. -/
def extendUp : ∀ k : ℕ, X.obj k ⟶ Y.obj k
  | 0 => f
  | k + 1 => (X.step k _ rfl).inv ≫ F.map (extendUp k) ≫ (Y.step k _ rfl).hom

/-- A morphism of the members with the number zero extends to the earlier members. -/
def extendDown : ∀ k : ℕ, X.obj (.negSucc k) ⟶ Y.obj (.negSucc k)
  | 0 => F.preimage ((X.step (.negSucc 0) 0 rfl).hom ≫ f ≫ (Y.step (.negSucc 0) 0 rfl).inv)
  | k + 1 => F.preimage ((X.step (.negSucc (k + 1)) (.negSucc k) rfl).hom ≫ extendDown k ≫
      (Y.step (.negSucc (k + 1)) (.negSucc k) rfl).inv)

/-- A morphism of the members with the number zero extends to a morphism of the sequences. -/
def extend : X ⟶ Y where
  app
    | .ofNat k => extendUp f k
    | .negSucc k => extendDown f k
  comm
    | .ofNat k, n, h => by
      obtain rfl : n = .ofNat (k + 1) := h.symm
      simp [extendUp]
    | .negSucc 0, n, h => by
      obtain rfl : n = .ofNat 0 := h.symm
      simp [extendDown, extendUp]
    | .negSucc (k + 1), n, h => by
      obtain rfl : n = .negSucc k := h.symm
      simp [extendDown]

end

instance [F.Full] [F.Faithful] : (eval F 0).Full where
  map_surjective f := ⟨extend f, rfl⟩

instance [F.Faithful] : (eval F 0).Faithful where
  map_injective {X Y f g} h := by
    ext n
    induction n with
    | zero => exact h
    | succ k ih => rw [← cancel_epi (X.step k _ rfl).hom, ← Hom.comm, ih, Hom.comm]
    | pred k ih =>
      have hk : (-k - 1 : ℤ) + 1 = -k := by omega
      refine F.map_injective ?_
      rw [← cancel_mono (Y.step _ _ hk).hom, Hom.comm, Hom.comm, ih]

/-- The images of an object under the powers of a self-equivalence. -/
def orbit (σ : C ≌ C) (X : C) : TwistedSequence σ.functor where
  obj
    | .ofNat k => Nat.rec X (fun _ Y => σ.functor.obj Y) k
    | .negSucc k => Nat.rec (σ.inverse.obj X) (fun _ Y => σ.inverse.obj Y) k
  step
    | .ofNat k, n, h => eqToIso (by obtain rfl : n = .ofNat (k + 1) := h.symm; rfl)
    | .negSucc 0, n, h => σ.counitIso.app X ≪≫
        eqToIso (by obtain rfl : n = .ofNat 0 := h.symm; rfl)
    | .negSucc (k + 1), n, h => σ.counitIso.app _ ≪≫
        eqToIso (by obtain rfl : n = .negSucc k := h.symm; rfl)

instance (σ : C ≌ C) : (eval σ.functor 0).EssSurj where
  mem_essImage X := ⟨orbit σ X, ⟨Iso.refl _⟩⟩

instance (σ : C ≌ C) : (eval σ.functor 0).IsEquivalence where

theorem app_step_inv {A B : TwistedSequence F} (g : A ⟶ B) {X Y : C} (a : A.obj 0 ≅ X)
    (b : B.obj 0 ≅ Y) (f : X ⟶ Y) (h : g.app 0 ≫ b.hom = a.hom ≫ f) :
    g.app 1 ≫ (B.step 0 1 rfl).inv ≫ F.map b.hom =
      ((A.step 0 1 rfl).inv ≫ F.map a.hom) ≫ F.map f := by
  rw [Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp, Iso.eq_inv_comp,
    ← reassoc_of% g.comm 0 1 rfl, Iso.hom_inv_id_assoc]

end TwistedSequence

open TwistedSequence

/-- Every self-equivalence of a category is isomorphic to the shift by one of some shift of that
category by the integers. -/
theorem exists_hasShift (σ : C ≌ C) :
    ∃ _ : HasShift C ℤ, Nonempty (shiftFunctor C (1 : ℤ) ≅ σ.functor) := by
  let e := (eval σ.functor 0).asEquivalence
  let s (a : ℤ) : C ⥤ C := e.inverse ⋙ shiftFunctor _ a ⋙ e.functor
  let i (a : ℤ) : s a ⋙ e.inverse ≅ e.inverse ⋙ shiftFunctor _ a :=
    Functor.isoWhiskerLeft (e.inverse ⋙ shiftFunctor _ a) e.unitIso.symm
  exact ⟨e.fullyFaithfulInverse.hasShift s i, ⟨NatIso.ofComponents
    (fun X => ((e.inverse.obj X).step 0 1 rfl).symm ≪≫ σ.functor.mapIso (e.counitIso.app X))
    fun f => app_step_inv (e.inverse.map f) (e.counitIso.app _) (e.counitIso.app _) f
      (e.counitIso.hom.naturality f)⟩⟩

/-- If the shift by one of a preadditive category is additive, so are all shifts. -/
theorem additive_shiftFunctor [Preadditive C] [HasShift C ℤ] [(shiftFunctor C (1 : ℤ)).Additive]
    (n : ℤ) : (shiftFunctor C n).Additive := by
  induction n with
  | zero => exact Functor.additive_of_iso (shiftFunctorZero C ℤ).symm
  | succ k ih => exact Functor.additive_of_iso (shiftFunctorAdd C (k : ℤ) 1).symm
  | pred k ih =>
    have : (shiftEquiv C (1 : ℤ)).functor.Additive :=
      inferInstanceAs (shiftFunctor C (1 : ℤ)).Additive
    have : (shiftFunctor C (-1 : ℤ)).Additive := (shiftEquiv C (1 : ℤ)).inverse_additive
    exact Functor.additive_of_iso (shiftFunctorAdd' C (-k : ℤ) (-1) (-k - 1) (by omega)).symm

end Published2.Links.Shift
