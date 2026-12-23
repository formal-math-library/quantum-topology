/-
Strict lifts of a numbered covering are the maps that classify it.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Selections

/-!
# Strict lifts as a fibre

An equivariant map from the nerve of `Q` to the space of coverings with lifts has an underlying
numbered covering of `Q`. The maps with a given underlying covering `s` are the equivariant maps
from this covering to `B` together with equivariant maps from its selections to `W`.

## Main definitions

* `CoveringSimplex.liftAt`, `CoveringSimplex.valueAt`: the lift of a point and the value at a
  selection of points of a covering with lifts.
* `fibreMap`: strict lifts give maps to the space of coverings with lifts.

## Main results

* `isPullback_fibreMap`: these are the maps with the given underlying covering.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion Limits

namespace FurtherProofs.MultifusionClassification

/-! ### Values of a covering with lifts -/

namespace CoveringSimplex

variable {B W : Superspace.{w}} {Br : B ⟶ W} {n : SimplexCategory}

/-- The string of points of a covering of a simplex. -/
abbrev pointString {n : ℕ} (t : ComposableArrows Numbers n)
    (i : ∀ j, Fin ((t.obj j).last + 1))
    (hi : ∀ {j l : Fin (n + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l) :
    ComposableArrows (t ⋙ Numbers.elements).Elements n where
  obj j := ⟨j, i j⟩
  map f := ⟨f, hi f⟩

/-- The string of selections of points of a covering of a simplex. -/
abbrev selectionString {n : ℕ} (t : ComposableArrows Numbers n)
    (i : ∀ j, Fin ((t.obj j).last + 1)) : ComposableArrows (Selection t) n where
  obj j := ⟨j, i j⟩
  map f := f

/-- The lift of a point of the covering. -/
def liftAt (x : CoveringSimplex Br n) {t : ComposableArrows Numbers n.len} (h : x.sheets = t)
    (i : ∀ j, Fin ((t.obj j).last + 1))
    (hi : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l) :
    B.X.obj (op n) :=
  x.lift.app (pointString x.sheets (fun j => by subst h; exact i j) (by subst h; exact hi))

/-- The value at a selection of points of the covering. -/
def valueAt (x : CoveringSimplex Br n) {t : ComposableArrows Numbers n.len} (h : x.sheets = t)
    (i : ∀ j, Fin ((t.obj j).last + 1)) : W.X.obj (op n) :=
  x.value.app (selectionString x.sheets fun j => by subst h; exact i j)

theorem liftAt_congr {x x' : CoveringSimplex Br n} (e : x = x')
    {t t' : ComposableArrows Numbers n.len} (h : x.sheets = t) (h' : x'.sheets = t')
    {i : ∀ j, Fin ((t.obj j).last + 1)} {i' : ∀ j, Fin ((t'.obj j).last + 1)}
    (hi : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l)
    (hi' : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (t'.map f) (i' j) = i' l)
    (ei : ∀ j, i j ≍ i' j) : x.liftAt h i hi = x'.liftAt h' i' hi' := by
  subst h h' e
  obtain rfl : i = i' := funext fun j => eq_of_heq (ei j)
  rfl

theorem valueAt_congr {x x' : CoveringSimplex Br n} (e : x = x')
    {t t' : ComposableArrows Numbers n.len} (h : x.sheets = t) (h' : x'.sheets = t')
    {i : ∀ j, Fin ((t.obj j).last + 1)} {i' : ∀ j, Fin ((t'.obj j).last + 1)}
    (ei : ∀ j, i j ≍ i' j) : x.valueAt h i = x'.valueAt h' i' := by
  subst h h' e
  obtain rfl : i = i' := funext fun j => eq_of_heq (ei j)
  rfl

theorem map_liftAt {m : SimplexCategory} (φ : m ⟶ n) (x : CoveringSimplex Br n)
    {t : ComposableArrows Numbers n.len} (h : x.sheets = t)
    (i : ∀ j, Fin ((t.obj j).last + 1))
    (hi : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l) :
    B.X.map φ.op (x.liftAt h i hi) = (x.restrict φ).liftAt
      (t := φ.toOrderHom.monotone.functor ⋙ t) (by rw [← h]; rfl)
      (fun j => i (φ.toOrderHom j)) (fun f => hi (φ.toOrderHom.monotone.functor.map f)) := by
  subst h
  exact x.lift.map_app φ _

theorem map_valueAt {m : SimplexCategory} (φ : m ⟶ n) (x : CoveringSimplex Br n)
    {t : ComposableArrows Numbers n.len} (h : x.sheets = t)
    (i : ∀ j, Fin ((t.obj j).last + 1)) :
    W.X.map φ.op (x.valueAt h i) = (x.restrict φ).valueAt
      (t := φ.toOrderHom.monotone.functor ⋙ t) (by rw [← h]; rfl)
      (fun j => i (φ.toOrderHom j)) := by
  subst h
  exact x.value.map_app φ _

theorem act_liftAt (z : ComposableArrows ParityCat.{w} n.len) (x : CoveringSimplex Br n)
    {t : ComposableArrows Numbers n.len} (h : x.sheets = t)
    (i : ∀ j, Fin ((t.obj j).last + 1))
    (hi : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l) :
    (act z x).liftAt h i hi = smulApp BZTwo.{w}.X B.X (n := op n) z (x.liftAt h i hi) :=
  rfl

theorem act_valueAt (z : ComposableArrows ParityCat.{w} n.len) (x : CoveringSimplex Br n)
    {t : ComposableArrows Numbers n.len} (h : x.sheets = t)
    (i : ∀ j, Fin ((t.obj j).last + 1)) :
    (act z x).valueAt h i = smulApp BZTwo.{w}.X W.X (n := op n) z (x.valueAt h i) :=
  rfl

theorem comm_liftAt (x : CoveringSimplex Br n) {t : ComposableArrows Numbers n.len}
    (h : x.sheets = t) (i : ∀ j, Fin ((t.obj j).last + 1))
    (hi : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l) :
    Br.hom.app (op n) (x.liftAt h i hi) = x.valueAt h i := by
  subst h
  exact x.comm _

/-- The simplicial operator of a string of a simplex. -/
abbrev operator {m n : SimplexCategory} (y : Fin (m.len + 1) ⥤ Fin (n.len + 1)) : m ⟶ n :=
  SimplexCategory.Hom.mk ⟨y.obj, y.monotone⟩

/-- Coverings with lifts are determined by their lifts and values at points. -/
theorem ext_at {x x' : CoveringSimplex Br n} {t : ComposableArrows Numbers n.len}
    (h : x.sheets = t) (h' : x'.sheets = t)
    (hl : ∀ {m : SimplexCategory} (φ : m ⟶ n)
      (i : ∀ j, Fin ((t.obj (φ.toOrderHom j)).last + 1))
      (hi : ∀ {j l : Fin (m.len + 1)} (f : j ⟶ l),
        Equiv.toFun (t.map (φ.toOrderHom.monotone.functor.map f)) (i j) = i l),
      (x.restrict φ).liftAt (t := φ.toOrderHom.monotone.functor ⋙ t) (by rw [← h]; rfl) i hi =
        (x'.restrict φ).liftAt (t := φ.toOrderHom.monotone.functor ⋙ t) (by rw [← h']; rfl) i hi)
    (hv : ∀ {m : SimplexCategory} (φ : m ⟶ n)
      (i : ∀ j, Fin ((t.obj (φ.toOrderHom j)).last + 1)),
      (x.restrict φ).valueAt (t := φ.toOrderHom.monotone.functor ⋙ t) (by rw [← h]; rfl) i =
        (x'.restrict φ).valueAt (t := φ.toOrderHom.monotone.functor ⋙ t) (by rw [← h']; rfl) i) :
    x = x' := by
  obtain ⟨t₁, l, v, c⟩ := x
  obtain ⟨t₂, l', v', c'⟩ := x'
  obtain rfl : t₁ = t := h
  obtain rfl : t₂ = t₁ := h'
  exact ext_maps (fun m y => hl (operator (y ⋙ CategoryOfElements.π _)) (fun j => (y.obj j).2)
    fun f => (y.map f).2) fun m y => hv (operator (y ⋙ Selection.forget _)) fun j => (y.obj j).point

theorem liftAt_eq (x : CoveringSimplex Br n) {t : ComposableArrows Numbers n.len}
    (h : x.sheets = t) {i : ∀ j, Fin ((t.obj j).last + 1)}
    (hi : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l)
    {i' : ∀ j, Fin ((x.sheets.obj j).last + 1)}
    (hi' : ∀ {j l : Fin (n.len + 1)} (f : j ⟶ l), Equiv.toFun (x.sheets.map f) (i' j) = i' l)
    (e : ∀ j, i j ≍ i' j) : x.liftAt h i hi = x.lift.app (pointString x.sheets i' hi') :=
  liftAt_congr rfl h rfl hi hi' e

theorem valueAt_eq (x : CoveringSimplex Br n) {t : ComposableArrows Numbers n.len}
    (h : x.sheets = t) {i : ∀ j, Fin ((t.obj j).last + 1)}
    {i' : ∀ j, Fin ((x.sheets.obj j).last + 1)} (e : ∀ j, i j ≍ i' j) :
    x.valueAt h i = x.value.app (selectionString x.sheets i') :=
  valueAt_congr rfl h rfl e

end CoveringSimplex

open CoveringSimplex

/-! ### Maps that give a covering -/

section

variable {Q : Type w} [Category.{v} Q] {τ : IdInvolution Q} {s : Q ⥤ Numbers}
  {hs : ∀ q, s.map (τ.app q) = 𝟙 (s.obj q)} {B W : Superspace.{max w v}} {Br : B ⟶ W}

/-- The string of points over a string of the base. -/
abbrev coveringString {n : ℕ} (x : ComposableArrows Q n)
    (i : ∀ j, Fin ((s.obj (x.obj j)).last + 1))
    (hi : ∀ {j l : Fin (n + 1)} (f : j ⟶ l), Equiv.toFun (s.map (x.map f)) (i j) = i l) :
    ComposableArrows (s ⋙ Numbers.elements).Elements n where
  obj j := ⟨x.obj j, i j⟩
  map f := ⟨x.map f, hi f⟩
  map_id j := Subtype.ext (x.map_id j)
  map_comp f g := Subtype.ext (x.map_comp f g)

/-- The string of selections over a string of the base. -/
abbrev selectedString {n : ℕ} (x : ComposableArrows Q n)
    (i : ∀ j, Fin ((s.obj (x.obj j)).last + 1)) : ComposableArrows (Selection s) n where
  obj j := ⟨x.obj j, i j⟩
  map f := x.map f
  map_id j := x.map_id j
  map_comp f g := x.map_comp f g

/-- A simplex of maps from a covering and its selections gives coverings with lifts of the simplices
of the base. -/
noncomputable def fibreSimplex {n c : SimplexCategoryᵒᵖ}
    (b : (strictMaps (coveringInvolution τ s hs).superspace B).obj n)
    (w : (strictMaps (selectionInvolution τ s).superspace W).obj n)
    (h : (strictMapsPost _ Br).app n b = (strictMapsPre (selectionMap τ s hs) W).app n w)
    (φ : n ⟶ c) (x : ComposableArrows Q c.unop.len) : CoveringSimplex Br c.unop where
  sheets := x ⋙ s
  lift :=
    { app := fun m y => b.1.app (op m) (φ ≫ (operator (y ⋙ CategoryOfElements.π _)).op)
        (y ⋙ Selection.pullElements x s)
      map_app := fun _ _ θ y => (ConcreteCategory.congr_hom (b.1.naturality θ.op
        (φ ≫ (operator (y ⋙ CategoryOfElements.π _)).op)) (y ⋙ Selection.pullElements x s)).symm }
  value :=
    { app := fun m y => w.1.app (op m) (φ ≫ (operator (y ⋙ Selection.forget _)).op)
        (y ⋙ Selection.pull x s)
      map_app := fun _ _ θ y => (ConcreteCategory.congr_hom (w.1.naturality θ.op
        (φ ≫ (operator (y ⋙ Selection.forget _)).op)) (y ⋙ Selection.pull x s)).symm }
  comm m y :=
    let z : ComposableArrows (s ⋙ Numbers.elements).Elements m.len :=
      y ⋙ Selection.pullElements x s
    congrArg (fun a : (strictMaps (coveringInvolution τ s hs).superspace W).obj n =>
      a.1.app (op m) (φ ≫ (operator (y ⋙ CategoryOfElements.π _)).op) z) h

theorem fibreSimplex_congr {n c : SimplexCategoryᵒᵖ}
    {b b' : (strictMaps (coveringInvolution τ s hs).superspace B).obj n}
    {w w' : (strictMaps (selectionInvolution τ s).superspace W).obj n}
    (h : (strictMapsPost _ Br).app n b = (strictMapsPre (selectionMap τ s hs) W).app n w)
    (h' : (strictMapsPost _ Br).app n b' = (strictMapsPre (selectionMap τ s hs) W).app n w')
    (hb : b = b') (hw : w = w') (φ : n ⟶ c) (x : ComposableArrows Q c.unop.len) :
    fibreSimplex b w h φ x = fibreSimplex b' w' h' φ x := by
  subst hb hw
  rfl

theorem coveringInvolution_pow (z : Parity.{max w v}) (y : (s ⋙ Numbers.elements).Elements) :
    ((coveringInvolution τ s hs).pow z y).1 = τ.pow z y.1 := by
  unfold IdInvolution.pow
  split <;> rfl

theorem selectionInvolution_pow (z : Parity.{max w v}) (y : Selection s) :
    (selectionInvolution τ s).pow z y = τ.pow z y.base := by
  unfold IdInvolution.pow
  split <;> rfl

theorem smul_coveringString {n : ℕ} (z : ComposableArrows ParityCat.{max w v} n)
    (x : ComposableArrows Q n) (i : ∀ j, Fin ((s.obj (x.obj j)).last + 1))
    (hi : ∀ {j l : Fin (n + 1)} (f : j ⟶ l), Equiv.toFun (s.map (x.map f)) (i j) = i l)
    (hi' : ∀ {j l : Fin (n + 1)} (f : j ⟶ l), Equiv.toFun
      (s.map ((Functor.prod' z x ⋙ τ.actFunctor).map f)) (i j) = i l) :
    coveringString (Functor.prod' z x ⋙ τ.actFunctor) i hi' =
      Functor.prod' z (coveringString x i hi) ⋙ (coveringInvolution τ s hs).actFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun j l f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Subtype.ext (congrArg (x.map f ≫ ·)
      (coveringInvolution_pow (hs := hs) (z.map f) ⟨x.obj l, i l⟩).symm)

theorem smul_selectedString {n : ℕ} (z : ComposableArrows ParityCat.{max w v} n)
    (x : ComposableArrows Q n) (i : ∀ j, Fin ((s.obj (x.obj j)).last + 1)) :
    selectedString (s := s) (Functor.prod' z x ⋙ τ.actFunctor) i =
      Functor.prod' z (selectedString x i) ⋙ (selectionInvolution τ s).actFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun j l f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (x.map f ≫ ·) (selectionInvolution_pow (z.map f) ⟨x.obj l, i l⟩).symm

theorem liftAt_fibreSimplex {n c : SimplexCategoryᵒᵖ}
    (b : (strictMaps (coveringInvolution τ s hs).superspace B).obj n)
    (w : (strictMaps (selectionInvolution τ s).superspace W).obj n)
    (h : (strictMapsPost _ Br).app n b = (strictMapsPre (selectionMap τ s hs) W).app n w)
    (φ : n ⟶ c) (x : ComposableArrows Q c.unop.len) {t : ComposableArrows Numbers c.unop.len}
    (ht : (fibreSimplex b w h φ x).sheets = t) {i : ∀ j, Fin ((t.obj j).last + 1)}
    (hi : ∀ {j l : Fin (c.unop.len + 1)} (f : j ⟶ l), Equiv.toFun (t.map f) (i j) = i l)
    {i' : ∀ j, Fin ((s.obj (x.obj j)).last + 1)}
    (hi' : ∀ {j l : Fin (c.unop.len + 1)} (f : j ⟶ l),
      Equiv.toFun (s.map (x.map f)) (i' j) = i' l) (e : ∀ j, i j ≍ i' j) :
    (fibreSimplex b w h φ x).liftAt ht i hi = b.1.app c φ (coveringString x i' hi') :=
  (liftAt_eq _ ht hi hi' e).trans (congrArg (fun ψ => b.1.app c ψ (coveringString x i' hi'))
    (Category.comp_id φ))

theorem valueAt_fibreSimplex {n c : SimplexCategoryᵒᵖ}
    (b : (strictMaps (coveringInvolution τ s hs).superspace B).obj n)
    (w : (strictMaps (selectionInvolution τ s).superspace W).obj n)
    (h : (strictMapsPost _ Br).app n b = (strictMapsPre (selectionMap τ s hs) W).app n w)
    (φ : n ⟶ c) (x : ComposableArrows Q c.unop.len) {t : ComposableArrows Numbers c.unop.len}
    (ht : (fibreSimplex b w h φ x).sheets = t) {i : ∀ j, Fin ((t.obj j).last + 1)}
    {i' : ∀ j, Fin ((s.obj (x.obj j)).last + 1)} (e : ∀ j, i j ≍ i' j) :
    (fibreSimplex b w h φ x).valueAt ht i = w.1.app c φ (selectedString x i') :=
  (valueAt_eq _ ht e).trans (congrArg (fun ψ => w.1.app c ψ (selectedString x i'))
    (Category.comp_id φ))

include hs in
theorem map_smul {n : ℕ} (z : ComposableArrows ParityCat.{max w v} n) (x : ComposableArrows Q n)
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    s.map ((Functor.prod' z x ⋙ τ.actFunctor).map f) = s.map (x.map f) :=
  (s.map_comp _ _).trans ((congrArg (s.map (x.map f) ≫ ·)
    (map_pow_eq_id τ s hs (z.map f) (x.obj j))).trans (Category.comp_id _))

theorem fibreSimplex_smul {n c : SimplexCategoryᵒᵖ}
    (b : (strictMaps (coveringInvolution τ s hs).superspace B).obj n)
    (w : (strictMaps (selectionInvolution τ s).superspace W).obj n)
    (h : (strictMapsPost _ Br).app n b = (strictMapsPre (selectionMap τ s hs) W).app n w)
    (φ : n ⟶ c) (z : ComposableArrows ParityCat.{max w v} c.unop.len)
    (x : ComposableArrows Q c.unop.len) :
    fibreSimplex b w h φ (Functor.prod' z x ⋙ τ.actFunctor) = act z (fibreSimplex b w h φ x) := by
  have ht : (Functor.prod' z x ⋙ τ.actFunctor) ⋙ s = x ⋙ s :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      (map_smul (hs := hs) z x f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ext_at (t := x ⋙ s) ht rfl (fun {m} ψ i hi => ?_) fun {m} ψ i => ?_
  · have hi' : ∀ {j l : Fin (m.len + 1)} (f : j ⟶ l), Equiv.toFun (s.map
        ((Functor.prod' (ψ.toOrderHom.monotone.functor ⋙ z) (ψ.toOrderHom.monotone.functor ⋙ x) ⋙
          τ.actFunctor).map f)) (i j) = i l := fun f =>
      (congrArg (fun g => Equiv.toFun g (i _)) (map_smul (hs := hs) z x
        (ψ.toOrderHom.monotone.functor.map f))).trans (hi f)
    refine (liftAt_fibreSimplex b w h (φ ≫ ψ.op) (ψ.toOrderHom.monotone.functor ⋙
      Functor.prod' z x ⋙ τ.actFunctor) _ hi hi' fun _ => HEq.rfl).trans ?_
    refine Eq.trans ?_ (congrArg (smulApp BZTwo.{max w v}.X B.X (n := op m)
      (ψ.toOrderHom.monotone.functor ⋙ z : ComposableArrows ParityCat.{max w v} m.len))
      (liftAt_fibreSimplex b w h (φ ≫ ψ.op) (ψ.toOrderHom.monotone.functor ⋙ x) rfl hi hi
        fun _ => HEq.rfl).symm)
    exact (congrArg (b.1.app (op m) (φ ≫ ψ.op)) (smul_coveringString
      (ψ.toOrderHom.monotone.functor ⋙ z) (ψ.toOrderHom.monotone.functor ⋙ x) i hi hi')).trans
      (b.2 (op m) (φ ≫ ψ.op) (ψ.toOrderHom.monotone.functor ⋙ z)
        (coveringString (ψ.toOrderHom.monotone.functor ⋙ x) i hi))
  · refine (valueAt_fibreSimplex b w h (φ ≫ ψ.op) (ψ.toOrderHom.monotone.functor ⋙
      Functor.prod' z x ⋙ τ.actFunctor) _ fun _ => HEq.rfl).trans ?_
    refine Eq.trans ?_ (congrArg (smulApp BZTwo.{max w v}.X W.X (n := op m)
      (ψ.toOrderHom.monotone.functor ⋙ z : ComposableArrows ParityCat.{max w v} m.len))
      (valueAt_fibreSimplex b w h (φ ≫ ψ.op) (ψ.toOrderHom.monotone.functor ⋙ x) rfl
        fun _ => HEq.rfl).symm)
    exact (congrArg (w.1.app (op m) (φ ≫ ψ.op)) (smul_selectedString
      (ψ.toOrderHom.monotone.functor ⋙ z) (ψ.toOrderHom.monotone.functor ⋙ x) i)).trans
      (w.2 (op m) (φ ≫ ψ.op) (ψ.toOrderHom.monotone.functor ⋙ z)
        (selectedString (ψ.toOrderHom.monotone.functor ⋙ x) i))

variable (τ s hs Br)

/-- The map from the covering of strict lifts. -/
noncomputable abbrev strictLifts.fst :
    strictLifts τ s hs Br ⟶ strictMaps (coveringInvolution τ s hs).superspace B :=
  pullback.fst _ _

/-- The map from the selections of strict lifts. -/
noncomputable abbrev strictLifts.snd :
    strictLifts τ s hs Br ⟶ strictMaps (selectionInvolution τ s).superspace W :=
  pullback.snd _ _

theorem strictLifts.condition_apply {n : SimplexCategoryᵒᵖ} (p : (strictLifts τ s hs Br).obj n) :
    (strictMapsPost _ Br).app n ((strictLifts.fst τ s hs Br).app n p) =
      (strictMapsPre (selectionMap τ s hs) W).app n ((strictLifts.snd τ s hs Br).app n p) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := strictMapsPost (coveringInvolution τ s hs).superspace Br)
    (g := strictMapsPre (selectionMap τ s hs) W)) n) p

/-- Strict lifts give maps to the space of coverings with lifts. -/
noncomputable def fibreMap :
    strictLifts τ s hs Br ⟶ strictMaps τ.superspace (coveringSpace Br) where
  app n := ↾fun p =>
    ⟨{ app := fun _ φ => ↾fun x => fibreSimplex _ _ (strictLifts.condition_apply τ s hs Br p) φ x
       naturality := fun _ _ => rfl },
      fun c φ z x => fibreSimplex_smul _ _ (strictLifts.condition_apply τ s hs Br p) φ z x⟩
  naturality n m θ := by
    ext p
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun φ => ?_))
    ext x
    have h := strictLifts.condition_apply τ s hs Br ((strictLifts τ s hs Br).map θ p)
    have hb := NatTrans.naturality_apply (strictLifts.fst τ s hs Br) θ p
    have hw := NatTrans.naturality_apply (strictLifts.snd τ s hs Br) θ p
    exact fibreSimplex_congr h ((congrArg _ hb).symm.trans (h.trans (congrArg _ hw))) hb hw φ x

section

variable {τ s hs Br} {n : SimplexCategoryᵒᵖ}
  (a : (strictMaps τ.superspace (coveringSpace Br)).obj n)
  (h : ∀ (c : SimplexCategoryᵒᵖ) (φ : n ⟶ c) (x : ComposableArrows Q c.unop.len),
    CoveringSimplex.sheets (a.1.app c φ x) = x ⋙ s)

/-- Maps to the space of coverings with lifts that give the covering `s` give maps from it. -/
noncomputable def liftOfFibre : (strictMaps (coveringInvolution τ s hs).superspace B).obj n :=
  ⟨{ app := fun c φ => ↾fun y => liftAt (a.1.app c φ (y ⋙ CategoryOfElements.π _)) (h c φ _)
      (fun j => (y.obj j).2) fun f => (y.map f).2
     naturality := fun {c d} θ φ => by
      ext y
      refine Eq.trans ?_ (map_liftAt θ.unop _ (h c φ _) _ _).symm
      exact liftAt_congr (ConcreteCategory.congr_hom (a.1.naturality θ φ)
        (y ⋙ CategoryOfElements.π _)) _ _ _ _ fun _ => HEq.rfl },
    fun c φ z y => by
      have e := (isModHom_iff_smulApp _ _ _ (coveringMap τ s hs).hom).1 inferInstance c z y
      exact (liftAt_congr (x' := act z (a.1.app c φ (y ⋙ CategoryOfElements.π _)))
        ((congrArg (a.1.app c φ) e).trans (a.2 c φ z (y ⋙ CategoryOfElements.π _)))
        (h c φ _) (h c φ (y ⋙ CategoryOfElements.π _)) (i' := fun j => (y.obj j).2) _
        (fun f => (y.map f).2) fun _ => HEq.rfl).trans (act_liftAt z _ _ _ _)⟩

/-- Maps to the space of coverings with lifts that give the covering `s` give maps from the
selections of its points. -/
noncomputable def valueOfFibre : (strictMaps (selectionInvolution τ s).superspace W).obj n :=
  ⟨{ app := fun c φ => ↾fun y => valueAt (a.1.app c φ (y ⋙ Selection.forget _)) (h c φ _)
      fun j => (y.obj j).point
     naturality := fun {c d} θ φ => by
      ext y
      refine Eq.trans ?_ (map_valueAt θ.unop _ (h c φ _) _).symm
      exact valueAt_congr (ConcreteCategory.congr_hom (a.1.naturality θ φ)
        (y ⋙ Selection.forget _)) _ _ fun _ => HEq.rfl },
    fun c φ z y => by
      have e : (Functor.prod' z y ⋙ (selectionInvolution τ s).actFunctor) ⋙ Selection.forget _ =
          Functor.prod' z (y ⋙ Selection.forget _) ⋙ τ.actFunctor :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
          refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
          exact congrArg (y.map f ≫ ·) (selectionInvolution_pow (z.map f) (y.obj j))
      exact (valueAt_congr (x' := act z (a.1.app c φ (y ⋙ Selection.forget _)))
        ((congrArg (a.1.app c φ) e).trans (a.2 c φ z (y ⋙ Selection.forget _)))
        (h c φ _) (h c φ (y ⋙ Selection.forget _)) (i' := fun j => (y.obj j).point)
        fun _ => HEq.rfl).trans (act_valueAt z _ _ _)⟩

end

theorem isPullback_fibreMap :
    IsPullback (fibreMap τ s hs Br) (SSet.stdSimplex.isTerminalObj₀.from _)
      (strictMapsPost τ.superspace (coveringSpace.sheets Br))
      (strictPoint (numbersMap τ s hs)) := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun p q e => ?_, fun a y h => ?_⟩
  · ext p
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun φ => ?_))
    ext x
    rfl
  · refine ((Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback
      (strictMapsPost (coveringInvolution τ s hs).superspace Br)
      (strictMapsPre (selectionMap τ s hs) W)).app n)).2.1 p q ⟨?_, ?_⟩
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun φ => ?_))
      ext y
      have e' := congrArg (fun a : (strictMaps τ.superspace (coveringSpace Br)).obj n =>
        a.1.app c φ (y ⋙ CategoryOfElements.π _)) e.1
      exact (liftAt_fibreSimplex _ _ (strictLifts.condition_apply τ s hs Br p) φ
        (y ⋙ CategoryOfElements.π _) rfl (i := fun j => (y.obj j).2) (fun f => (y.map f).2)
        (i' := fun j => (y.obj j).2) (fun f => (y.map f).2) fun _ => HEq.rfl).symm.trans
          ((liftAt_congr e' rfl rfl _ _ fun _ => HEq.rfl).trans
            (liftAt_fibreSimplex _ _ (strictLifts.condition_apply τ s hs Br q) φ
              (y ⋙ CategoryOfElements.π _) rfl (i := fun j => (y.obj j).2) (fun f => (y.map f).2)
              (i' := fun j => (y.obj j).2) (fun f => (y.map f).2) fun _ => HEq.rfl))
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun φ => ?_))
      ext y
      have e' := congrArg (fun a : (strictMaps τ.superspace (coveringSpace Br)).obj n =>
        a.1.app c φ (y ⋙ Selection.forget _)) e.1
      exact (valueAt_fibreSimplex _ _ (strictLifts.condition_apply τ s hs Br p) φ
        (y ⋙ Selection.forget _) rfl (i := fun j => (y.obj j).point)
        (i' := fun j => (y.obj j).point) fun _ => HEq.rfl).symm.trans
          ((valueAt_congr e' rfl rfl fun _ => HEq.rfl).trans
            (valueAt_fibreSimplex _ _ (strictLifts.condition_apply τ s hs Br q) φ
              (y ⋙ Selection.forget _) rfl (i := fun j => (y.obj j).point)
              (i' := fun j => (y.obj j).point) fun _ => HEq.rfl))
  · have h' (c : SimplexCategoryᵒᵖ) (φ : n ⟶ c) (x : ComposableArrows Q c.unop.len) :
        CoveringSimplex.sheets (a.1.app c φ x) = x ⋙ s :=
      congrArg ULift.down (congrArg (fun d : (strictMaps τ.superspace numbersSpace).obj n =>
        d.1.app c φ x) h)
    obtain ⟨p, hb, hw⟩ := ((Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback
      (strictMapsPost (coveringInvolution τ s hs).superspace Br)
      (strictMapsPre (selectionMap τ s hs) W)).app n)).2.2 (liftOfFibre a h')
        (valueOfFibre a h') (by
        refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun φ => ?_))
        ext y
        exact comm_liftAt (a.1.app c φ (y ⋙ CategoryOfElements.π _))
          (h' c φ (y ⋙ CategoryOfElements.π _)) (fun j => (y.obj j).2) fun f => (y.map f).2)
    refine ⟨p, Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun φ => ?_)),
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
    ext x
    refine ext_at (t := x ⋙ s) rfl (h' c φ x) (fun {m} ψ i hi => ?_) fun {m} ψ i => ?_
    · refine (liftAt_fibreSimplex _ _ (strictLifts.condition_apply τ s hs Br p) (φ ≫ ψ.op)
        (ψ.toOrderHom.monotone.functor ⋙ x) rfl hi hi fun _ => HEq.rfl).trans ?_
      refine (congrArg (fun b : (strictMaps (coveringInvolution τ s hs).superspace B).obj n =>
        b.1.app (op m) (φ ≫ ψ.op) (coveringString (ψ.toOrderHom.monotone.functor ⋙ x) i hi))
          hb).trans ?_
      exact liftAt_congr (ConcreteCategory.congr_hom (a.1.naturality ψ.op φ) x)
        (t := ψ.toOrderHom.monotone.functor ⋙ x ⋙ s) (t' := ψ.toOrderHom.monotone.functor ⋙ x ⋙ s)
        _ _ (i := i) (i' := i) hi hi fun _ => HEq.rfl
    · refine (valueAt_fibreSimplex _ _ (strictLifts.condition_apply τ s hs Br p) (φ ≫ ψ.op)
        (ψ.toOrderHom.monotone.functor ⋙ x) rfl (i := i) (i' := i) fun _ => HEq.rfl).trans ?_
      refine (congrArg (fun b : (strictMaps (selectionInvolution τ s).superspace W).obj n =>
        b.1.app (op m) (φ ≫ ψ.op) (selectedString (ψ.toOrderHom.monotone.functor ⋙ x) i))
          hw).trans ?_
      exact valueAt_congr (ConcreteCategory.congr_hom (a.1.naturality ψ.op φ) x) _ _
        fun _ => HEq.rfl

end

end FurtherProofs.MultifusionClassification
