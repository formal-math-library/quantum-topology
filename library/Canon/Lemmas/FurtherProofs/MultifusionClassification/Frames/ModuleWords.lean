/-
Free left modules on multiples of values of free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeModules

/-!
# Words of free left modules

Let `g` and `h` be elements of two algebroids in a linear Gray monoid and `r` an object.  The free
left module at `g` on the value at `h`, multiplied by `r` on the left, is a strict 2-functor of free
left modules that commutes with their action on the right.  Such functors are closed under
composition.

## Main definitions

* `Algebroid.word hA g r h`: the strict 2-functor.
* `Algebroid.IsWord hA U`: `U` is an identity or one of these functors.
* `Algebroid.actCell hA α X`: the action of a 2-morphism on the right.

## Main results

* `Algebroid.word_comp`: the composite of two words.
* `Algebroid.IsWord.cell_actCell`: words preserve the action of 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (tensorLeft tensorRight mapFun)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

section

variable {G : Type u} {A : Algebroid D G} {X Y X' Y' : G × D.hom 0 0}

/-- Homomorphisms with equal values and commutations are equal, up to the names of their ends. -/
theorem ModuleHom.heq_of_arr (hX : X = X') (hY : Y = Y') {p : A.ModuleHom X Y}
    {q : A.ModuleHom X' Y'} (h : ∀ g, arr (p.app g) = arr (q.app g))
    (h' : ∀ g h, Cells.cell (p.nat g h).hom = Cells.cell (q.nat g h).hom) : p ≍ q := by
  subst hX hY
  exact heq_of_eq (ModuleHom.ext' (fun g => eq_of_arr (h g)) h')

/-- Functors to homomorphisms are equal, up to the names of their ends, if their values are. -/
theorem ModuleHom.functor_heq {E : Type*} [Category E] {P : E ⥤ A.ModuleHom X Y}
    {Q : E ⥤ A.ModuleHom X' Y'} (hX : X = X') (hY : Y = Y')
    (h : ∀ a g, arr ((P.obj a).app g) = arr ((Q.obj a).app g))
    (h' : ∀ a g h, Cells.cell ((P.obj a).nat g h).hom = Cells.cell ((Q.obj a).nat g h).hom)
    (h'' : ∀ {a b : E} (α : a ⟶ b) (g : G),
      Cells.cell (component (P.map α) g) = Cells.cell (component (Q.map α) g)) : P ≍ Q := by
  subst hX hY
  have e (a : E) : P.obj a = Q.obj a := ModuleHom.ext' (fun g => eq_of_arr (h a g)) (h' a)
  exact heq_of_eq (CategoryTheory.Functor.ext e fun a b α =>
    (conj_eqToHom_iff_heq _ _ (e a) (e b)).2 (maps_heq (e a) (e b) (h'' α)))

/-- Maps with equal values have the same element, if their ends are equal up to names. -/
theorem ModuleHom.cell_congr {hA : A.IsCoherent} {X Y X' Y' : modules hA} {p q : X ⟶ Y}
    {p' q' : X' ⟶ Y'} (hX : X = X') (hY : Y = Y') (hp : p ≍ p') (hq : q ≍ q') {κ : p ⟶ q}
    {κ' : p' ⟶ q'}
    (h : ∀ g, Cells.cell (component κ g) = Cells.cell (component κ' g)) :
    Cells.cell κ = Cells.cell κ' := by
  subst hX hY
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  exact congrArg Cells.cell (maps_ext h)

variable (hA : A.IsCoherent) {r s : D.hom 0 0} {φ ψ : r ⟶ s} (α : φ ⟶ ψ)

/-- The action of a 2-morphism on free left modules, on the right. -/
def actCell (X : modules hA) : actEdge hA φ X ⟶ actEdge hA ψ X :=
  freeMap X.1 (((D.left X.2).map r s).map α)

/-- The values of the action of a 2-morphism. -/
theorem cell_actCell (X : modules hA) (g : G) :
    Cells.cell (component (actCell hA α X) g) = tensorLeft D (A.value X g) (Cells.cell α) :=
  (Cells.tensorLeft_tensor D (A.obj g X.1) X.2 (Cells.cell α)).symm

end

section

variable {G H : Type u} {A : Algebroid D G} {B : Algebroid D H} (hA : A.IsCoherent)
  (hB : B.IsCoherent) (g : H) (r : D.hom 0 0) (h : G)

/-- The value at `h`, multiplied by `r` on the left, as a free left module at `g`. -/
def wordObj (X : modules hA) : modules hB := (g, D.tensor r (A.value X h))

/-- The 2-functor to free left modules at `g` of the value at `h`, multiplied by `r` on the left. -/
def wordFun : LinearTwoFun (modules hA) (modules hB) (wordObj hA hB g r h) :=
  (valueFun hA h).comp ((D.left r).comp (freeFun g hB))

/-- Words commute with products on the right, on objects. -/
theorem wordFun_actObj (s : D.hom 0 0) (X : modules hA) :
    wordObj hA hB g r h (actObj hA s X) = actObj hB s (wordObj hA hB g r h X) :=
  congrArg (Prod.mk g) ((congrArg (D.tensor r) (D.tensor_assoc _ _ _).symm).trans
    (D.tensor_assoc _ _ _).symm)

/-- Words commute with products on the right. -/
theorem wordFun_act (s : D.hom 0 0) (X Y : modules hA) :
    (actFun hA s).map X Y ⋙ (wordFun hA hB g r h).map _ _ ≍
      (wordFun hA hB g r h).map X Y ⋙ (actFun hB s).map _ _ := by
  refine ModuleHom.functor_heq (wordFun_actObj hA hB g r h s X) (wordFun_actObj hA hB g r h s Y)
    (fun p g' => ?_) (fun p g' h' => ?_) fun α g' => ?_
  · refine (congrArg (fun t => leftArr D (B.obj g' g) (leftArr D r t))
      (arr_actApp s p h)).trans (Eq.trans ?_ (arr_actApp s _ g').symm)
    exact ((congrArg (leftArr D _) (leftArr_rightArr D _ _ _)).trans (leftArr_rightArr D _ _ _))
  · refine (B.cell_freeNat g _ g' h').trans (((cross_of_arr (B.mulHom g' h' g) ?_).trans
      (Cells.tensorRight_cross D s _ _).symm).trans ((congrArg (tensorRight D s)
        (B.cell_freeNat g _ g' h').symm).trans (cell_actNat s (B.freeHom g _) g' h').symm))
    exact (congrArg (leftArr D r) (arr_actApp s p h)).trans (leftArr_rightArr D _ _ _)
  · refine (congrArg (fun t => tensorLeft D (B.obj g' g) (tensorLeft D r t))
      (cell_actMap s α h)).trans (Eq.trans ?_ (cell_actMap s _ g').symm)
    exact (congrArg _ (Cells.tensorLeft_tensorRight D _ _ _)).trans
      (Cells.tensorLeft_tensorRight D _ _ _)

/-- Words commute with products with 1-morphisms on the right. -/
theorem wordFun_edge {s t : D.hom 0 0} (φ : s ⟶ t) (X : modules hA) :
    ((wordFun hA hB g r h).map _ _).obj (actEdge hA φ X) ≍
      actEdge hB φ (wordObj hA hB g r h X) := by
  have e : leftArr D r (leftArr D (A.obj h X.1) (leftArr D X.2 (arr φ))) =
      leftArr D (D.tensor r (A.value X h)) (arr φ) := by
    rw [leftArr_leftArr, leftArr_leftArr]
    exact congrArg (leftArr D · (arr φ)) (D.tensor_assoc _ _ _)
  exact ModuleHom.heq_of_arr (wordFun_actObj hA hB g r h s X) (wordFun_actObj hA hB g r h t X)
    (fun g' => congrArg (leftArr D _) e) fun g' h' => (B.cell_freeNat g _ g' h').trans
      ((cross_of_arr (B.mulHom g' h' g) e).trans (B.cell_freeNat g _ g' h').symm)

/-- Words preserve the naturality of products with 1-morphisms on the right. -/
theorem wordFun_swap {s t : D.hom 0 0} (φ : s ⟶ t) {X Y : modules hA} (p : X ⟶ Y) :
    Cells.cell (((wordFun hA hB g r h).map _ _).map (actSwap hA φ p).hom) =
      Cells.cell (actSwap hB φ (((wordFun hA hB g r h).map X Y).obj p)).hom := by
  refine ModuleHom.cell_congr (wordFun_actObj hA hB g r h s X) (wordFun_actObj hA hB g r h t Y)
    ?_ ?_ fun g' => ?_
  · exact (heq_of_eq ((wordFun hA hB g r h).map_comp _ _)).trans (LinearTwoCat.heq_comp
      (wordFun_actObj hA hB g r h s X) (wordFun_actObj hA hB g r h s Y)
      (wordFun_actObj hA hB g r h t Y) (LinearTwoCat.heq_obj (wordFun_actObj hA hB g r h s X)
        (wordFun_actObj hA hB g r h s Y) (wordFun_act hA hB g r h s X Y) p)
      (wordFun_edge hA hB g r h φ Y))
  · exact (heq_of_eq ((wordFun hA hB g r h).map_comp _ _)).trans (LinearTwoCat.heq_comp
      (wordFun_actObj hA hB g r h s X) (wordFun_actObj hA hB g r h t X)
      (wordFun_actObj hA hB g r h t Y) (wordFun_edge hA hB g r h φ X)
      (LinearTwoCat.heq_obj (wordFun_actObj hA hB g r h t X)
        (wordFun_actObj hA hB g r h t Y) (wordFun_act hA hB g r h t X Y) p))
  · refine (congrArg (fun t => tensorLeft D (B.obj g' g) (tensorLeft D r t))
      (cell_actSwap hA φ p h)).trans (Eq.trans ?_ (cell_actSwap hB φ _ g').symm)
    exact (congrArg _ (Cells.tensorLeft_cross D r _ φ)).trans (Cells.tensorLeft_cross D _ _ φ)

end

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  {i j l : ι}

/-- The value at `h`, multiplied by `r` on the left, as a free left module at `g`. -/
def word (g : G i) (r : D.hom 0 0) (h : G j) : (moduleFamily hA).Fun i j where
  obj := wordObj (hA j) (hA i) g r h
  fn := wordFun (hA j) (hA i) g r h
  obj_act := wordFun_actObj (hA j) (hA i) g r h
  fn_act := wordFun_act (hA j) (hA i) g r h
  fn_edge := wordFun_edge (hA j) (hA i) g r h
  fn_swap φ _ _ := wordFun_swap (hA j) (hA i) g r h φ

/-- The composite of two words is a word. -/
theorem word_comp (g : G i) (r : D.hom 0 0) (h : G j) (g' : G j) (r' : D.hom 0 0) (h' : G l) :
    (word hA g r h).comp (word hA g' r' h') =
      word hA g (D.tensor r (D.tensor ((A j).obj h g') r')) h' := by
  have e (X : modules (hA l)) : wordObj (hA j) (hA i) g r h (wordObj (hA l) (hA j) g' r' h' X) =
      wordObj (hA l) (hA i) g (D.tensor r (D.tensor ((A j).obj h g') r')) h' X :=
    congrArg (Prod.mk g) ((congrArg (D.tensor r) (D.tensor_assoc _ _ _).symm).trans
      (D.tensor_assoc _ _ _).symm)
  have e' (p : Quiver.Total (D.hom 0 0)) :
      leftArr D r (leftArr D ((A j).obj h g') (leftArr D r' p)) =
        leftArr D (D.tensor r (D.tensor ((A j).obj h g') r')) p := by
    rw [leftArr_leftArr, leftArr_leftArr, D.tensor_assoc]
  have e'' (x : Cells (D.hom 0 0)) : tensorLeft D r (tensorLeft D ((A j).obj h g')
      (tensorLeft D r' x)) = tensorLeft D (D.tensor r (D.tensor ((A j).obj h g') r')) x := by
    rw [Cells.tensorLeft_tensor, Cells.tensorLeft_tensor]
  refine ActedFamily.Fun.ext' e fun X Y => ModuleHom.functor_heq (e X) (e Y)
    (fun p g'' => congrArg (leftArr D ((A i).obj g'' g)) (e' (arr (ModuleHom.app p h'))))
    (fun p g'' h'' => ((A i).cell_freeNat g _ g'' h'').trans ((cross_of_arr ((A i).mulHom g'' h'' g)
      (e' (arr (ModuleHom.app p h')))).trans ((A i).cell_freeNat g _ g'' h'').symm)) fun α g'' =>
        congrArg (tensorLeft D ((A i).obj g'' g)) (e'' (Cells.cell (component α h')))

/-- Identities and words. -/
inductive IsWord : ∀ {i j : ι}, (moduleFamily hA).Fun i j → Prop
  /-- Identities. -/
  | one (i : ι) : IsWord (ActedFamily.Fun.id _ i)
  /-- Words. -/
  | word {i j : ι} (g : G i) (r : D.hom 0 0) (h : G j) : IsWord (word hA g r h)

variable {hA} in
/-- Composites of words are words. -/
theorem IsWord.comp {U : (moduleFamily hA).Fun i j} {V : (moduleFamily hA).Fun j l}
    (hU : IsWord hA U) (hV : IsWord hA V) : IsWord hA (U.comp V) := by
  cases hU with
  | one => exact hV
  | word g r h =>
    cases hV with
    | one => exact .word g r h
    | word g' r' h' =>
      rw [word_comp]
      exact .word _ _ _

variable {hA} in
/-- Words preserve the action of 2-morphisms. -/
theorem IsWord.cell_actCell {s t : D.hom 0 0} {φ ψ : s ⟶ t} (α : φ ⟶ ψ)
    {U : (moduleFamily hA).Fun i j} (hU : IsWord hA U) (X : (moduleFamily hA).hom j) :
    mapFun U.fn (Cells.cell (actCell (hA j) α X)) = Cells.cell (actCell (hA i) α (U.obj X)) := by
  cases hU with
  | one => rfl
  | word g r h =>
    have e : tensorLeft D r (tensorLeft D ((A j).obj h X.1) (tensorLeft D X.2 (Cells.cell α))) =
        tensorLeft D (D.tensor r (D.tensor ((A j).obj h X.1) X.2)) (Cells.cell α) := by
      rw [Cells.tensorLeft_tensor, Cells.tensorLeft_tensor]
    exact ModuleHom.cell_congr (wordFun_actObj (hA j) (hA i) g r h s X)
      (wordFun_actObj (hA j) (hA i) g r h t X) (wordFun_edge (hA j) (hA i) g r h φ X)
      (wordFun_edge (hA j) (hA i) g r h ψ X) fun g' => congrArg (tensorLeft D ((A i).obj g' g)) e

end Algebroid

end FurtherProofs.MultifusionClassification
