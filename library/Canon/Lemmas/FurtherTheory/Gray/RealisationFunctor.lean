import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.FurtherTheory.Gray.BijectiveFunctor
import Canon.Lemmas.FurtherTheory.Gray.CubicalExt
import Canon.Lemmas.FurtherTheory.Gray.RealisationLaws

/-!
# Two realisations of the same operations are isomorphic

Gray operations determine the linear Gray category that realises them up to a strict isomorphism:
the functor that sends the cell of one realisation to the cell of the other with the same name.

## Main definitions

* `FurtherTheory.GrayComparison.comparison`: this strict functor.

## Main results

* `FurtherTheory.GrayComparison.comparison_isBijective`,
  `FurtherTheory.GrayComparison.comparison_isLinear`: it is a linear isomorphism.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT FurtherTheory.GrayRealisation
open scoped CategoryTheory.Prod

namespace FurtherTheory.GrayComparison

section Congr

variable (G : GrayCategory.{w, v, u, u₀}) {a a' b b' c c' : G.Obj}

/-- Equal 1-morphisms have equal sets of 2-morphisms. -/
theorem hom_congr (ha : a = a') (hb : b = b') {f g : G.Hom a b} {f' g' : G.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') : (f ⟶ g) = (f' ⟶ g') := by
  subst ha hb; cases hf; cases hg; rfl

/-- Equal 2-morphisms have equal sets of 3-morphisms. -/
theorem hom₂_congr (ha : a = a') (hb : b = b') {f g : G.Hom a b} {f' g' : G.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') {X Y : f ⟶ g} {X' Y' : f' ⟶ g'} (hX : HEq X X')
    (hY : HEq Y Y') : (X ⟶ Y) = (X' ⟶ Y') := by
  subst ha hb; cases hf; cases hg; cases hX; cases hY; rfl

/-- The identification of equal spaces of 3-morphisms is linear. -/
theorem isLinearMap_cast (k : Type uk) [Field k] [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)]
    [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)] (ha : a = a') (hb : b = b') {f g : G.Hom a b}
    {f' g' : G.Hom a' b'} (hf : HEq f f') (hg : HEq g g') {X Y : f ⟶ g} {X' Y' : f' ⟶ g'}
    (hX : HEq X X') (hY : HEq Y Y') :
    IsLinearMap k (cast (hom₂_congr G ha hb hf hg hX hY)) := by
  subst ha hb; cases hf; cases hg; cases hX; cases hY
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Equal 1-morphisms have equal identities, between any equal objects. -/
theorem one_congr (ha : a = a') (hb : b = b') {f : G.Hom a b} {f' : G.Hom a' b'} (hf : HEq f f') :
    HEq (𝟙 f) (𝟙 f') := by
  subst ha hb; cases hf; rfl

/-- Equal 2-morphisms have equal composites, between any equal objects. -/
theorem hcomp_congr (ha : a = a') (hb : b = b') {f g h : G.Hom a b} {f' g' h' : G.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') {X : f ⟶ g} {X' : f' ⟶ g'} {Y : g ⟶ h}
    {Y' : g' ⟶ h'} (hX : HEq X X') (hY : HEq Y Y') : HEq (X ≫ Y) (X' ≫ Y') := by
  subst ha hb; cases hf; cases hg; cases hh; cases hX; cases hY; rfl

/-- Equal 2-morphisms have equal identities, between any equal objects. -/
theorem two_congr (ha : a = a') (hb : b = b') {f g : G.Hom a b} {f' g' : G.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') {X : f ⟶ g} {X' : f' ⟶ g'} (hX : HEq X X') :
    HEq (𝟙 X) (𝟙 X') := by
  subst ha hb; cases hf; cases hg; cases hX; rfl

/-- Equal 3-morphisms have equal composites, between any equal objects. -/
theorem vcomp_congr (ha : a = a') (hb : b = b') {f g : G.Hom a b} {f' g' : G.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') {X Y W : f ⟶ g} {X' Y' W' : f' ⟶ g'} (hX : HEq X X')
    (hY : HEq Y Y') (hW : HEq W W') {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {ψ : Y ⟶ W} {ψ' : Y' ⟶ W'}
    (hφ : HEq φ φ') (hψ : HEq ψ ψ') : HEq (φ ≫ ψ) (φ' ≫ ψ') := by
  subst ha hb; cases hf; cases hg; cases hX; cases hY; cases hW; cases hφ; cases hψ; rfl

/-- Equal cells have equal left whiskerings, between any equal objects. -/
theorem left_congr (ha : a = a') (hb : b = b') {f g h : G.Hom a b} {f' g' h' : G.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') {X : f ⟶ g} {X' : f' ⟶ g'} {Y W : g ⟶ h}
    {Y' W' : g' ⟶ h'} (hX : HEq X X') (hY : HEq Y Y') (hW : HEq W W') {φ : Y ⟶ W} {φ' : Y' ⟶ W'}
    (hφ : HEq φ φ') : HEq (X ◁ φ) (X' ◁ φ') := by
  subst ha hb; cases hf; cases hg; cases hh; cases hX; cases hY; cases hW; cases hφ; rfl

/-- Equal cells have equal right whiskerings, between any equal objects. -/
theorem right_congr (ha : a = a') (hb : b = b') {f g h : G.Hom a b} {f' g' h' : G.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') {X W : f ⟶ g} {X' W' : f' ⟶ g'} {Y : g ⟶ h}
    {Y' : g' ⟶ h'} (hX : HEq X X') (hW : HEq W W') (hY : HEq Y Y') {φ : X ⟶ W} {φ' : X' ⟶ W'}
    (hφ : HEq φ φ') : HEq (φ ▷ Y) (φ' ▷ Y') := by
  subst ha hb; cases hf; cases hg; cases hh; cases hX; cases hW; cases hY; cases hφ; rfl

/-- Equal 1-morphisms have equal composites. -/
theorem compObj_congr (ha : a = a') (hb : b = b') (hc : c = c') {f : G.Hom a b} {f' : G.Hom a' b'}
    {g : G.Hom b c} {g' : G.Hom b' c'} (hf : HEq f f') (hg : HEq g g') :
    HEq ((G.comp a b c).obj (f, g)) ((G.comp a' b' c').obj (f', g')) := by
  subst ha hb hc; cases hf; cases hg; rfl

/-- Equal 2-morphisms have equal products. -/
theorem compMap_congr (ha : a = a') (hb : b = b') (hc : c = c') {f p : G.Hom a b}
    {f' p' : G.Hom a' b'} {g q : G.Hom b c} {g' q' : G.Hom b' c'} (hf : HEq f f') (hp : HEq p p')
    (hg : HEq g g') (hq : HEq q q') {X : f ⟶ p} {X' : f' ⟶ p'} {Y : g ⟶ q} {Y' : g' ⟶ q'}
    (hX : HEq X X') (hY : HEq Y Y') :
    HEq ((G.comp a b c).map (X ×ₘ Y)) ((G.comp a' b' c').map (X' ×ₘ Y')) := by
  subst ha hb hc; cases hf; cases hp; cases hg; cases hq; cases hX; cases hY; rfl

/-- Equal 3-morphisms have equal products. -/
theorem compMap₂_congr (ha : a = a') (hb : b = b') (hc : c = c') {f p : G.Hom a b}
    {f' p' : G.Hom a' b'} {g q : G.Hom b c} {g' q' : G.Hom b' c'} (hf : HEq f f') (hp : HEq p p')
    (hg : HEq g g') (hq : HEq q q') {X W : f ⟶ p} {X' W' : f' ⟶ p'} {Y V : g ⟶ q} {Y' V' : g' ⟶ q'}
    (hX : HEq X X') (hW : HEq W W') (hY : HEq Y Y') (hV : HEq V V') {φ : X ⟶ W} {φ' : X' ⟶ W'}
    {ψ : Y ⟶ V} {ψ' : Y' ⟶ V'} (hφ : HEq φ φ') (hψ : HEq ψ ψ') :
    HEq ((G.comp a b c).map₂ (φ ×ₘ ψ : (X ×ₘ Y) ⟶ (W ×ₘ V)))
      ((G.comp a' b' c').map₂ (φ' ×ₘ ψ' : (X' ×ₘ Y') ⟶ (W' ×ₘ V'))) := by
  subst ha hb hc; cases hf; cases hp; cases hg; cases hq
  cases hX; cases hW; cases hY; cases hV; cases hφ; cases hψ; rfl

/-- Equal 2-morphisms have equal tensorators. -/
theorem tensorator_congr (ha : a = a') (hb : b = b') (hc : c = c') {f p : G.Hom a b}
    {f' p' : G.Hom a' b'} {g q : G.Hom b c} {g' q' : G.Hom b' c'} (hf : HEq f f') (hp : HEq p p')
    (hg : HEq g g') (hq : HEq q q') {X : f ⟶ p} {X' : f' ⟶ p'} {Y : g ⟶ q} {Y' : g' ⟶ q'}
    (hX : HEq X X') (hY : HEq Y Y') : HEq (G.tensorator X Y).hom (G.tensorator X' Y').hom := by
  subst ha hb hc; cases hf; cases hp; cases hg; cases hq; cases hX; cases hY; rfl

end Congr

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} (R S : O.Realisation)

section Names

variable {a b : R.G.Obj} {f g h : R.G.Hom a b} {X Y W : f ⟶ g}

/-- The 1-morphism of the operations that a realisation sends to a given one. -/
def name₁ (f : R.G.Hom a b) : O.Hom₁ (R.e₀.symm a) (R.e₀.symm b) :=
  R.e₁.symm (cast (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]) f)

/-- The realisation sends it there. -/
theorem e₁_name₁ (f : R.G.Hom a b) : HEq (R.e₁ (name₁ R f)) f :=
  (heq_of_eq (R.e₁.apply_symm_apply _)).trans (cast_heq _ _)

/-- The 2-morphism of the operations that a realisation sends to a given one. -/
def name₂ (X : f ⟶ g) : O.Hom₂ (name₁ R f) (name₁ R g) :=
  R.e₂.symm (cast (hom_congr R.G (R.e₀.apply_symm_apply a).symm (R.e₀.apply_symm_apply b).symm
    (e₁_name₁ R f).symm (e₁_name₁ R g).symm) X)

/-- The realisation sends it there. -/
theorem e₂_name₂ (X : f ⟶ g) : HEq (R.e₂ (name₂ R X)) X :=
  (heq_of_eq (R.e₂.apply_symm_apply _)).trans (cast_heq _ _)

/-- The 3-morphism of the operations that a realisation sends to a given one. -/
def name₃ (φ : X ⟶ Y) : O.Hom₃ (name₂ R X) (name₂ R Y) :=
  R.e₃.symm (cast (hom₂_congr R.G (R.e₀.apply_symm_apply a).symm (R.e₀.apply_symm_apply b).symm
    (e₁_name₁ R f).symm (e₁_name₁ R g).symm (e₂_name₂ R X).symm (e₂_name₂ R Y).symm) φ)

/-- The realisation sends it there. -/
theorem e₃_name₃ (φ : X ⟶ Y) : HEq (R.e₃ (name₃ R φ)) φ :=
  (heq_of_eq (R.e₃.apply_symm_apply _)).trans (cast_heq _ _)

end Names

section Transfer

variable {x x' y y' : O.Obj} (hx : R.e₀ x = R.e₀ x') (hy : R.e₀ y = R.e₀ y') {f g : O.Hom₁ x y}
  {f' g' : O.Hom₁ x' y'} (hf : HEq (R.e₁ f) (R.e₁ f')) (hg : HEq (R.e₁ g) (R.e₁ g'))
  {X Y : O.Hom₂ f g} {X' Y' : O.Hom₂ f' g'} (hX : HEq (R.e₂ X) (R.e₂ X'))
  (hY : HEq (R.e₂ Y) (R.e₂ Y'))
include hx hy hf

/-- 1-morphisms with equal images under one realisation have equal images under every other. -/
theorem transfer₁ : HEq (S.e₁ f) (S.e₁ f') := by
  obtain rfl := R.e₀.injective hx
  obtain rfl := R.e₀.injective hy
  obtain rfl := R.e₁.injective (eq_of_heq hf)
  rfl

include hg hX

/-- 2-morphisms with equal images under one realisation have equal images under every other. -/
theorem transfer₂ : HEq (S.e₂ X) (S.e₂ X') := by
  obtain rfl := R.e₀.injective hx
  obtain rfl := R.e₀.injective hy
  obtain rfl := R.e₁.injective (eq_of_heq hf)
  obtain rfl := R.e₁.injective (eq_of_heq hg)
  obtain rfl := R.e₂.injective (eq_of_heq hX)
  rfl

include hY

/-- 3-morphisms with equal images under one realisation have equal images under every other. -/
theorem transfer₃ {φ : O.Hom₃ X Y} {φ' : O.Hom₃ X' Y'} (hφ : HEq (R.e₃ φ) (R.e₃ φ')) :
    HEq (S.e₃ φ) (S.e₃ φ') := by
  obtain rfl := R.e₀.injective hx
  obtain rfl := R.e₀.injective hy
  obtain rfl := R.e₁.injective (eq_of_heq hf)
  obtain rfl := R.e₁.injective (eq_of_heq hg)
  obtain rfl := R.e₂.injective (eq_of_heq hX)
  obtain rfl := R.e₂.injective (eq_of_heq hY)
  obtain rfl := R.e₃.injective (eq_of_heq hφ)
  rfl

end Transfer

/-- The whiskering of a 3-morphism on the left, read in the operations. -/
theorem mapWhiskerLeft {x y : O.Obj} {f g h : O.Hom₁ x y} (X : O.Hom₂ f g) {Y Y' : O.Hom₂ g h}
    (φ : O.Hom₃ Y Y') : HEq (R.e₃ (O.hcomp₃ (O.id₃ X) φ)) (R.e₂ X ◁ R.e₃ φ) := by
  refine (R.map_hcomp₃ _ _).trans (heq_of_eq ?_)
  rw [R.map_id₃, id_whiskerRight, Category.id_comp]

/-- The whiskering of a 3-morphism on the right, read in the operations. -/
theorem mapWhiskerRight {x y : O.Obj} {f g h : O.Hom₁ x y} {X X' : O.Hom₂ f g} (φ : O.Hom₃ X X')
    (Y : O.Hom₂ g h) : HEq (R.e₃ (O.hcomp₃ φ (O.id₃ Y))) (R.e₃ φ ▷ R.e₂ Y) := by
  refine (R.map_hcomp₃ _ _).trans (heq_of_eq ?_)
  rw [R.map_id₃, whiskerLeft_id, Category.comp_id]

section Functor

variable {a b : R.G.Obj}

/-- The name of an identity. -/
theorem name₂_id (f : R.G.Hom a b) : HEq (R.e₂ (name₂ R (𝟙 f))) (R.e₂ (O.id₂ (name₁ R f))) := by
  rw [R.map_id₂]
  exact (e₂_name₂ R _).trans (one_congr R.G (R.e₀.apply_symm_apply a).symm
    (R.e₀.apply_symm_apply b).symm (e₁_name₁ R f).symm)

/-- The name of a composite. -/
theorem name₂_comp {f g h : R.G.Hom a b} (X : f ⟶ g) (Y : g ⟶ h) :
    HEq (R.e₂ (name₂ R (X ≫ Y))) (R.e₂ (O.comp₂ (name₂ R X) (name₂ R Y))) := by
  rw [R.map_comp₂]
  exact (e₂_name₂ R _).trans (hcomp_congr R.G (R.e₀.apply_symm_apply a).symm
    (R.e₀.apply_symm_apply b).symm (e₁_name₁ R f).symm (e₁_name₁ R g).symm (e₁_name₁ R h).symm
    (e₂_name₂ R X).symm (e₂_name₂ R Y).symm)

/-- The comparison of two realisations on the 2-category of morphisms between two objects. -/
def mapHom (a b : R.G.Obj) :
    StrictPseudofunctor (R.G.Hom a b) (S.G.Hom (S.e₀ (R.e₀.symm a)) (S.e₀ (R.e₀.symm b))) :=
  StrictPseudofunctor.mk'' {
    obj := fun f => S.e₁ (name₁ R f)
    map := fun X => S.e₂ (name₂ R X)
    map₂ := fun φ => S.e₃ (name₃ R φ)
    map₂_id := fun {f g} X => by
      rw [← S.map_id₃]
      refine eq_of_heq (transfer₃ R S rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_)
      rw [R.map_id₃]
      exact (e₃_name₃ R _).trans (two_congr R.G (R.e₀.apply_symm_apply a).symm
        (R.e₀.apply_symm_apply b).symm (e₁_name₁ R f).symm (e₁_name₁ R g).symm (e₂_name₂ R X).symm)
    map₂_comp := fun {f g X Y W} φ ψ => by
      rw [← S.map_comp₃]
      refine eq_of_heq (transfer₃ R S rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_)
      rw [R.map_comp₃]
      exact (e₃_name₃ R _).trans (vcomp_congr R.G (R.e₀.apply_symm_apply a).symm
        (R.e₀.apply_symm_apply b).symm (e₁_name₁ R f).symm (e₁_name₁ R g).symm
        (e₂_name₂ R X).symm (e₂_name₂ R Y).symm (e₂_name₂ R W).symm (e₃_name₃ R φ).symm
        (e₃_name₃ R ψ).symm)
    map_id := fun f => by
      rw [← S.map_id₂]
      exact eq_of_heq (transfer₂ R S rfl rfl HEq.rfl HEq.rfl (name₂_id R f))
    map_comp := fun X Y => by
      rw [← S.map_comp₂]
      exact eq_of_heq (transfer₂ R S rfl rfl HEq.rfl HEq.rfl (name₂_comp R X Y))
    map₂_whisker_left := fun {f g h} X {Y Y'} φ => by
      refine eq_of_heq (HEq.trans ?_ (Pasting.conj_eqToHom_heq _ _ _).symm)
      refine (transfer₃ R S rfl rfl HEq.rfl HEq.rfl (name₂_comp R X Y) (name₂_comp R X Y') ?_).trans
        (mapWhiskerLeft S (name₂ R X) (name₃ R φ))
      exact (e₃_name₃ R _).trans ((mapWhiskerLeft R (name₂ R X) (name₃ R φ)).trans
        (left_congr R.G (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b) (e₁_name₁ R f)
          (e₁_name₁ R g) (e₁_name₁ R h) (e₂_name₂ R X) (e₂_name₂ R Y) (e₂_name₂ R Y')
          (e₃_name₃ R φ))).symm
    map₂_whisker_right := fun {f g h} {X X'} φ Y => by
      refine eq_of_heq (HEq.trans ?_ (Pasting.conj_eqToHom_heq _ _ _).symm)
      refine (transfer₃ R S rfl rfl HEq.rfl HEq.rfl (name₂_comp R X Y) (name₂_comp R X' Y) ?_).trans
        (mapWhiskerRight S (name₃ R φ) (name₂ R Y))
      exact (e₃_name₃ R _).trans ((mapWhiskerRight R (name₃ R φ) (name₂ R Y)).trans
        (right_congr R.G (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b) (e₁_name₁ R f)
          (e₁_name₁ R g) (e₁_name₁ R h) (e₂_name₂ R X) (e₂_name₂ R X') (e₂_name₂ R Y)
          (e₃_name₃ R φ))).symm }

end Functor

section Values

variable {a b : R.G.Obj} {x y : O.Obj} (hx : R.e₀ x = a) (hy : R.e₀ y = b) {f g : O.Hom₁ x y}
  {p q : R.G.Hom a b} (hf : HEq (R.e₁ f) p) (hg : HEq (R.e₁ g) q)
include hx hy hf

/-- The comparison sends a 1-morphism of the first realisation to the one of the second with the
same name. -/
theorem mapHom_obj : HEq ((mapHom R S a b).obj p) (S.e₁ f) :=
  transfer₁ R S ((R.e₀.apply_symm_apply a).trans hx.symm) ((R.e₀.apply_symm_apply b).trans hy.symm)
    ((e₁_name₁ R p).trans hf.symm)

include hg

/-- The comparison sends a 2-morphism of the first realisation to the one of the second with the
same name. -/
theorem mapHom_map {X : O.Hom₂ f g} {U : p ⟶ q} (hX : HEq (R.e₂ X) U) :
    HEq ((mapHom R S a b).map U) (S.e₂ X) :=
  transfer₂ R S ((R.e₀.apply_symm_apply a).trans hx.symm) ((R.e₀.apply_symm_apply b).trans hy.symm)
    ((e₁_name₁ R p).trans hf.symm) ((e₁_name₁ R q).trans hg.symm) ((e₂_name₂ R U).trans hX.symm)

/-- The comparison sends a 3-morphism of the first realisation to the one of the second with the
same name. -/
theorem mapHom_map₂ {X Y : O.Hom₂ f g} {U V : p ⟶ q} (hX : HEq (R.e₂ X) U) (hY : HEq (R.e₂ Y) V)
    {φ : O.Hom₃ X Y} {m : U ⟶ V} (hφ : HEq (R.e₃ φ) m) :
    HEq ((mapHom R S a b).map₂ m) (S.e₃ φ) :=
  transfer₃ R S ((R.e₀.apply_symm_apply a).trans hx.symm) ((R.e₀.apply_symm_apply b).trans hy.symm)
    ((e₁_name₁ R p).trans hf.symm) ((e₁_name₁ R q).trans hg.symm) ((e₂_name₂ R U).trans hX.symm)
    ((e₂_name₂ R V).trans hY.symm) ((e₃_name₃ R m).trans hφ.symm)

end Values

section Comparison

variable {a b c : R.G.Obj}

/-- The composite of two 1-morphisms, read in the operations. -/
theorem comp_heq₁ (f : R.G.Hom a b) (g : R.G.Hom b c) :
    HEq (R.e₁ (O.comp₁ (name₁ R f) (name₁ R g))) ((R.G.comp a b c).obj (f, g)) :=
  (heq_of_eq (R.map_comp₁ _ _)).trans (compObj_congr R.G (R.e₀.apply_symm_apply a)
    (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R f) (e₁_name₁ R g))

/-- The composition of a 2-morphism with a 1-morphism on the right, read in the operations. -/
theorem comp_heq_right {f f' : R.G.Hom a b} (X : f ⟶ f') (g : R.G.Hom b c) :
    HEq (R.e₂ (O.box₂ (name₂ R X) (O.id₂ (name₁ R g)))) ((R.G.comp a b c).map (X ×ₘ 𝟙 g)) :=
  (mapRight R _ _).trans (compMap_congr R.G (R.e₀.apply_symm_apply a)
    (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R f) (e₁_name₁ R f')
    (e₁_name₁ R g) (e₁_name₁ R g) (e₂_name₂ R X) (one_congr R.G (R.e₀.apply_symm_apply b)
      (R.e₀.apply_symm_apply c) (e₁_name₁ R g)))

/-- The composition of a 2-morphism with a 1-morphism on the left, read in the operations. -/
theorem comp_heq_left (f : R.G.Hom a b) {g g' : R.G.Hom b c} (Y : g ⟶ g') :
    HEq (R.e₂ (O.box₂ (O.id₂ (name₁ R f)) (name₂ R Y))) ((R.G.comp a b c).map (𝟙 f ×ₘ Y)) :=
  (mapLeft R _ _).trans (compMap_congr R.G (R.e₀.apply_symm_apply a)
    (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R f) (e₁_name₁ R f)
    (e₁_name₁ R g) (e₁_name₁ R g') (one_congr R.G (R.e₀.apply_symm_apply a)
      (R.e₀.apply_symm_apply b) (e₁_name₁ R f)) (e₂_name₂ R Y))

/-- The composition of a 3-morphism with a 1-morphism on the right, read in the operations. -/
theorem comp_heq_right₃ {f f' : R.G.Hom a b} {X X' : f ⟶ f'} (φ : X ⟶ X') (g : R.G.Hom b c) :
    HEq (R.e₃ (O.box₃ (name₃ R φ) (O.id₃ (O.id₂ (name₁ R g))))) ((R.G.comp a b c).map₂
      (φ ×ₘ 𝟙 (𝟙 g) : (X ×ₘ 𝟙 g) ⟶ (X' ×ₘ 𝟙 g))) :=
  have h := one_congr R.G (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R g)
  (mapRight₃ R _ _).trans (compMap₂_congr R.G (R.e₀.apply_symm_apply a)
    (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R f) (e₁_name₁ R f')
    (e₁_name₁ R g) (e₁_name₁ R g) (e₂_name₂ R X) (e₂_name₂ R X') h h (e₃_name₃ R φ)
    (two_congr R.G (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R g)
      (e₁_name₁ R g) h))

/-- The composition of a 3-morphism with a 1-morphism on the left, read in the operations. -/
theorem comp_heq_left₃ (f : R.G.Hom a b) {g g' : R.G.Hom b c} {Y Y' : g ⟶ g'} (ψ : Y ⟶ Y') :
    HEq (R.e₃ (O.box₃ (O.id₃ (O.id₂ (name₁ R f))) (name₃ R ψ))) ((R.G.comp a b c).map₂
      (𝟙 (𝟙 f) ×ₘ ψ : (𝟙 f ×ₘ Y) ⟶ (𝟙 f ×ₘ Y'))) :=
  have h := one_congr R.G (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b) (e₁_name₁ R f)
  (mapLeft₃ R _ _).trans (compMap₂_congr R.G (R.e₀.apply_symm_apply a)
    (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R f) (e₁_name₁ R f)
    (e₁_name₁ R g) (e₁_name₁ R g') h h (e₂_name₂ R Y) (e₂_name₂ R Y')
    (two_congr R.G (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b) (e₁_name₁ R f)
      (e₁_name₁ R f) h) (e₃_name₃ R ψ))

/-- The source of the interchange of two 2-morphisms, read in the operations. -/
theorem comp_heq_source {f f' : R.G.Hom a b} (X : f ⟶ f') {g g' : R.G.Hom b c} (Y : g ⟶ g') :
    HEq (R.e₂ (O.comp₂ (O.box₂ (name₂ R X) (O.id₂ (name₁ R g)))
      (O.box₂ (O.id₂ (name₁ R f')) (name₂ R Y))))
      ((R.G.comp a b c).map ((𝟙 f ×ₘ Y) ≫ (X ×ₘ 𝟙 g'))) := by
  rw [R.map_comp₂]
  refine (hcomp_congr R.G (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c) (comp_heq₁ R f g)
    (comp_heq₁ R f' g) (comp_heq₁ R f' g') (comp_heq_right R X g) (comp_heq_left R f' Y)).trans
    (heq_of_eq ?_)
  rw [← Cubical.map_eq (R.G.comp_isCubical a b c)]
  exact congrArg (R.G.comp a b c).map (Prod.ext (Category.id_comp X).symm (Category.comp_id Y).symm)

/-- The target of the interchange of two 2-morphisms, read in the operations. -/
theorem comp_heq_target {f f' : R.G.Hom a b} (X : f ⟶ f') {g g' : R.G.Hom b c} (Y : g ⟶ g') :
    HEq (R.e₂ (O.comp₂ (O.box₂ (O.id₂ (name₁ R f)) (name₂ R Y))
      (O.box₂ (name₂ R X) (O.id₂ (name₁ R g')))))
      ((R.G.comp a b c).map (𝟙 f ×ₘ Y) ≫ (R.G.comp a b c).map (X ×ₘ 𝟙 g')) := by
  rw [R.map_comp₂]
  exact hcomp_congr R.G (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c) (comp_heq₁ R f g)
    (comp_heq₁ R f g') (comp_heq₁ R f' g') (comp_heq_left R f Y) (comp_heq_right R X g')

/-- The interchange of two 2-morphisms is the tensorator, read in the operations. -/
theorem comp_heq_tensorator {f f' : R.G.Hom a b} (X : f ⟶ f') {g g' : R.G.Hom b c} (Y : g ⟶ g') :
    HEq (R.e₃ (O.tensorator (name₂ R X) (name₂ R Y)))
      ((R.G.comp a b c).mapComp (𝟙 f ×ₘ Y) (X ×ₘ 𝟙 g')).hom :=
  ((R.map_tensorator _ _).trans (tensorator_congr R.G (R.e₀.apply_symm_apply a)
    (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply c) (e₁_name₁ R f) (e₁_name₁ R f')
    (e₁_name₁ R g) (e₁_name₁ R g') (e₂_name₂ R X) (e₂_name₂ R Y))).trans
    (GrayLaws.tensorator_heq R.G X Y)

/-- If both homomorphisms compare by identifications, so does their composite. -/
theorem comp_mapComp_triv {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D] (P : B ⥤ᵖ C)
    (Q : C ⥤ᵖ D) {x y z : B} (f : x ⟶ y) (g : y ⟶ z) (hP : ∃ e, P.mapComp f g = eqToIso e)
    (hQ : ∃ e, Q.mapComp (P.map f) (P.map g) = eqToIso e) :
    ∃ e, (P.comp Q).mapComp f g = eqToIso e := by
  obtain ⟨e, h⟩ := hP
  obtain ⟨e', h'⟩ := hQ
  refine ⟨(congrArg Q.map e).trans e', Iso.ext ?_⟩
  change Q.map₂ (P.mapComp f g).hom ≫ (Q.mapComp (P.map f) (P.map g)).hom = _
  simp only [h, h', eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  exact eqToHom_trans _ e'

/-- If both homomorphisms preserve an identity up to an identification, so does their composite. -/
theorem comp_mapId_triv {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D] (P : B ⥤ᵖ C)
    (Q : C ⥤ᵖ D) (x : B) (hP : ∃ e, P.mapId x = eqToIso e)
    (hQ : ∃ e, Q.mapId (P.obj x) = eqToIso e) : ∃ e, (P.comp Q).mapId x = eqToIso e := by
  obtain ⟨e, h⟩ := hP
  obtain ⟨e', h'⟩ := hQ
  refine ⟨(congrArg Q.map e).trans e', Iso.ext ?_⟩
  change Q.map₂ (P.mapId x).hom ≫ (Q.mapId (P.obj x)).hom = _
  simp only [h, h', eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  exact eqToHom_trans _ e'

/-- A product of homomorphisms preserves an identity up to an identification when both factors
do. -/
theorem prod_mapId_triv {B C B' C' : Type*} [Bicategory B] [Bicategory C] [Bicategory B']
    [Bicategory C'] (P : B ⥤ᵖ C) (Q : B' ⥤ᵖ C') (x : B × B') (hP : ∃ e, P.mapId x.1 = eqToIso e)
    (hQ : ∃ e, Q.mapId x.2 = eqToIso e) : ∃ e, (P.prod Q).mapId x = eqToIso e := by
  obtain ⟨e₁, h₁⟩ := hP
  obtain ⟨e₂, h₂⟩ := hQ
  refine ⟨Prod.ext e₁ e₂, Iso.ext ?_⟩
  change ((P.mapId x.1).hom, (Q.mapId x.2).hom) = _
  rw [h₁, h₂]
  exact GrayLaws.eqToHom_pair e₁ e₂

/-- The comparison of two realisations respects composition with all its comparison cells. -/
theorem mapHom_comp (a b c : R.G.Obj) :
    (R.G.comp a b c).comp (mapHom R S a c).toPseudofunctor =
      ((mapHom R S a b).toPseudofunctor.prod (mapHom R S b c).toPseudofunctor).comp
        (S.G.comp (S.e₀ (R.e₀.symm a)) (S.e₀ (R.e₀.symm b)) (S.e₀ (R.e₀.symm c))) := by
  have hR := R.G.comp_isCubical a b c
  have hS := S.G.comp_isCubical (S.e₀ (R.e₀.symm a)) (S.e₀ (R.e₀.symm b)) (S.e₀ (R.e₀.symm c))
  have hm : ∀ {x y z : R.G.Hom a b × R.G.Hom b c} (f : x ⟶ y) (g : y ⟶ z),
      ∃ e, ((mapHom R S a b).toPseudofunctor.prod (mapHom R S b c).toPseudofunctor).mapComp f g =
        eqToIso e := fun f g => GrayLaws.prod_mapComp_triv _ _ f g
    ⟨_, (mapHom R S a b).mapComp_eq_eqToIso _ _⟩ ⟨_, (mapHom R S b c).mapComp_eq_eqToIso _ _⟩
  refine Cubical.ext ?_ ?_ (fun f g => ?_) (fun X g => ?_) (fun f _ _ Y => ?_)
    (fun φ g => ?_) (fun f _ _ _ _ ψ => ?_) (fun X Y => ?_)
  · exact ⟨fun x => Pseudofunctor.comp_strict_mapId _ _ (hR.1 x),
      fun f g₁ g₂ => Pseudofunctor.comp_strict_mapComp _ _ (hR.2.1 f g₁ g₂),
      fun f₁ f₂ g => Pseudofunctor.comp_strict_mapComp _ _ (hR.2.2 f₁ f₂ g)⟩
  · refine ⟨fun x => ?_, fun f g₁ g₂ => comp_mapComp_triv _ _ _ _ (hm _ _) ?_,
      fun f₁ f₂ g => comp_mapComp_triv _ _ _ _ (hm _ _) ?_⟩
    · exact comp_mapId_triv _ _ x (prod_mapId_triv _ _ x ⟨_, (mapHom R S a b).mapId_eq_eqToIso _⟩
        ⟨_, (mapHom R S b c).mapId_eq_eqToIso _⟩) (hS.1 _)
    · have h := hS.2.1 ((mapHom R S a b).map f) ((mapHom R S b c).map g₁) ((mapHom R S b c).map g₂)
      rw [← (mapHom R S a b).map_id] at h
      exact h
    · have h := hS.2.2 ((mapHom R S a b).map f₁) ((mapHom R S a b).map f₂) ((mapHom R S b c).map g)
      rw [← (mapHom R S b c).map_id] at h
      exact h
  · exact eq_of_heq ((mapHom_obj R S (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c)
      (comp_heq₁ R f g)).trans (heq_of_eq (S.map_comp₁ _ _)))
  · refine (mapHom_map R S (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c) (comp_heq₁ R _ g)
      (comp_heq₁ R _ g) (comp_heq_right R X g)).trans ((mapRight S _ _).trans (heq_of_eq ?_))
    exact congrArg (fun Y => (S.G.comp _ _ _).map ((mapHom R S a b).map X ×ₘ Y))
      ((mapHom R S b c).map_id g).symm
  · refine (mapHom_map R S (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c) (comp_heq₁ R f _)
      (comp_heq₁ R f _) (comp_heq_left R f Y)).trans ((mapLeft S _ _).trans (heq_of_eq ?_))
    exact congrArg (fun X => (S.G.comp _ _ _).map (X ×ₘ (mapHom R S b c).map Y))
      ((mapHom R S a b).map_id f).symm
  · refine (mapHom_map₂ R S (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c) (comp_heq₁ R _ g)
      (comp_heq₁ R _ g) (comp_heq_right R _ g) (comp_heq_right R _ g)
      (comp_heq_right₃ R φ g)).trans ((mapRight₃ S _ _).trans ?_)
    have h := heq_of_eq ((mapHom R S b c).map_id g).symm
    refine compMap₂_congr S.G rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl h h
      HEq.rfl (HEq.trans ?_ (heq_of_eq ((mapHom R S b c).map₂_id (𝟙 g)).symm))
    exact two_congr S.G rfl rfl HEq.rfl HEq.rfl h
  · refine (mapHom_map₂ R S (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c) (comp_heq₁ R f _)
      (comp_heq₁ R f _) (comp_heq_left R f _) (comp_heq_left R f _)
      (comp_heq_left₃ R f ψ)).trans ((mapLeft₃ S _ _).trans ?_)
    have h := heq_of_eq ((mapHom R S a b).map_id f).symm
    refine compMap₂_congr S.G rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl h h HEq.rfl HEq.rfl
      (HEq.trans ?_ (heq_of_eq ((mapHom R S a b).map₂_id (𝟙 f)).symm)) HEq.rfl
    exact two_congr S.G rfl rfl HEq.rfl HEq.rfl h
  · refine (GrayLaws.comp_mapComp_right _ _ _ _
      ⟨_, (mapHom R S a c).mapComp_eq_eqToIso _ _⟩).trans (HEq.trans ?_
        (GrayLaws.comp_mapComp_left _ _ _ _ (hm _ _)).symm)
    refine (mapHom_map₂ R S (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply c) (comp_heq₁ R _ _)
      (comp_heq₁ R _ _) (comp_heq_source R X Y) (comp_heq_target R X Y)
      (comp_heq_tensorator R X Y)).trans ((S.map_tensorator _ _).trans
        ((GrayLaws.tensorator_heq S.G _ _).trans (Cubical.mapComp_congr _
          (Prod.ext ((mapHom R S a b).map_id _).symm rfl)
          (Prod.ext rfl ((mapHom R S b c).map_id _).symm))))

/-- The comparison of two realisations: the strict functor that sends every cell of the first to the
cell of the second with the same name. -/
def comparison : R.G.StrictFunctor S.G where
  obj a := S.e₀ (R.e₀.symm a)
  mapHom := mapHom R S
  map_id a := by
    refine eq_of_heq ((mapHom_obj R S (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply a)
      (f := O.id₁ (R.e₀.symm a)) ?_).trans (heq_of_eq (S.map_id₁ _)))
    rw [R.map_id₁, R.e₀.apply_symm_apply]
  map_comp := mapHom_comp R S

/-- The comparison is a bijection on cells of every dimension. -/
theorem comparison_isBijective : IsBijective (comparison R S) where
  obj := S.e₀.bijective.comp R.e₀.symm.bijective
  mapHom_obj _ _ := S.e₁.bijective.comp (R.e₁.symm.bijective.comp (cast_bijective _))
  map _ _ := S.e₂.bijective.comp (R.e₂.symm.bijective.comp (cast_bijective _))
  map₂ _ _ := S.e₃.bijective.comp (R.e₃.symm.bijective.comp (cast_bijective _))

/-- Names of 3-morphisms are linear. -/
theorem isLinearMap_name₃ {f g : R.G.Hom a b} {X Y : f ⟶ g} :
    IsLinearMap k fun φ : X ⟶ Y => name₃ R φ :=
  have h := isLinearMap_cast R.G k (R.e₀.apply_symm_apply a).symm (R.e₀.apply_symm_apply b).symm
    (e₁_name₁ R f).symm (e₁_name₁ R g).symm (e₂_name₂ R X).symm (e₂_name₂ R Y).symm
  ⟨fun φ ψ => (congrArg R.e₃.symm (h.map_add φ ψ)).trans (map_add R.e₃.symm _ _),
    fun r φ => (congrArg R.e₃.symm (h.map_smul r φ)).trans (map_smul R.e₃.symm r _)⟩

/-- The comparison is linear on 3-morphisms. -/
theorem comparison_isLinear : (comparison R S).IsLinear k := fun _ _ =>
  ⟨fun φ ψ => (congrArg S.e₃ ((isLinearMap_name₃ R).map_add φ ψ)).trans (map_add S.e₃ _ _),
    fun r φ => (congrArg S.e₃ ((isLinearMap_name₃ R).map_smul r φ)).trans (map_smul S.e₃ r _)⟩

end Comparison

end FurtherTheory.GrayComparison
