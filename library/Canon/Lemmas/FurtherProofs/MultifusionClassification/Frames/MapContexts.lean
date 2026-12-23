/-
Morita contexts of words over algebroids and over their images under a weak equivalence.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.MapRelation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.MapWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleLifts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Realized
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Spans
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordCorner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Contexts

/-!
# Words over the image of an algebroid

A strictly surjective weak equivalence `θ` relates the words over some algebroids with those over
their images.  The former are a Morita context if the latter are.

## Main results

* `InvertibleContext.of_relation`: Morita contexts along relations.
* `invertibleContext_of_map`: words over algebroids with images whose words are a Morita context.
-/

universe w u

open CategoryTheory Bicategory HigherFusion TensorCat
open LinearGrayCat.Functor (IsWeakEquivalence)
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

/-- 2-morphisms with equal ends and the same element are the same cell. -/
theorem cell_of_arr_of_cell {B : Type*} [Bicategory B] {x y x' y' : B} {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} {η : f ⟶ g} {η' : f' ⟶ g'} (hf : arr f = arr f') (hg : arr g = arr g')
    (h : Cells.cell η = Cells.cell η') : GrayCategories.cell η = GrayCategories.cell η' := by
  cases hf
  cases hg
  exact congrArg GrayCategories.cell (Cells.cell_injective h)

/-! ### Relations -/

section

variable {k : Type u} [Field k] {n n' : ℕ} {X : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}
  {Y : CentralCat.{u, u} k (Fin (n' + 1)) (SuperVec k).1}

/-- The image of a 2-morphism of the endomorphisms of an object. -/
def endCell {o : Fin (n + 1)} {z : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
    (θ : X.reindex (fun _ => o) ⟶ z) {x y : X.toGrayCat.hom o o} {p q : x ⟶ y} (α : p ⟶ q) :
    GrayCategories.Cells (z.toGrayCat.hom 0 0) :=
  let Φ : LinearTwoFun (X.toGrayCat.hom o o) (z.toGrayCat.hom 0 0) (θ.functor.obj 0 0) :=
    θ.functor.fn 0 0
  GrayCategories.cell ((Φ.map x y).map α)

/-- A morphism on the endomorphisms of an object, with other names of the objects. -/
def ofReindex (f : Fin (n + 1) → Fin (n' + 1)) {o : Fin (n + 1)}
    {z : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} (η : Y.reindex (fun _ => f o) ⟶ z) :
    (Y.reindex f).reindex (fun _ => o) ⟶ z := η

/-- **Relations carry Morita contexts to Morita contexts** if both sides have equal images at one
object and all objects of the second side belong to some of the first. -/
theorem InvertibleContext.of_relation (hX : InvertibleContext k X) (f : Fin (n + 1) → Fin (n' + 1))
    (R : GrayRelation X.toGrayCat (Y.reindex f).toGrayCat) (hR : R.HasDuals)
    (hR' : IsWeakEquivalence R.fstFunctor) (o : Fin (n + 1)) {z : BimoduleContext k 0}
    (θ : X.reindex (fun _ => o) ⟶ z.toCentralCat) (hθ : IsWeakEquivalence θ.functor)
    (η : Y.reindex (fun _ => f o) ⟶ z.toCentralCat) (hη : IsWeakEquivalence η.functor)
    (hη' : Function.Surjective (η.functor.obj 0 0))
    (h : ∀ {a b : R.P.Obj o o} {p q : PairPredicates.Hom a b} {α : p.fst ⟶ q.fst}
      {β : p.snd ⟶ q.snd}, R.two α β → endCell θ α = endCell (ofReindex f η) β)
    (hY : ∀ {i j} (y : (Y.reindex f).toGrayCat.hom i j), ∃ a : R.P.Obj i j, a.snd = y) :
    InvertibleContext k (Y.reindex f) := by
  refine InvertibleContext.of_products hX hR' (GrayRelation.hasDuals_gray hR hR') R.sndFunctor o θ
    hθ η hη hη' (GrayCategories.functor_ext fun {i j x y p q} α => ?_) fun y => .inl (hY y)
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  exact h (a := x) (b := y) (p := p) (q := q) (GrayRelation.two_second α)

end

namespace Algebroid

/-- Trivial algebroids have trivial images. -/
theorem IsTrivial.map {k : Type w} [Field k] {D D' : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
    {A : Algebroid D G} {e : G} (h : A.IsTrivial e) (Φ : LinearGrayCat.Functor D D') :
    (A.map Φ).IsTrivial e where
  eq := h.eq
  obj := (congrArg (Φ.obj 0 0) h.obj).trans (Φ.obj_unit 0)
  mul := (congrArg (mapArr (Φ.fn 0 0)) h.mul).trans
    ((mapArr_id _ _).trans (congrArg idArr (Φ.obj_unit 0)))
  assoc := (congrArg (mapCell (Φ.fn 0 0)) h.assoc).trans (congrArg
    (fun A : Algebroid D' PUnit.{u + 1} => A.assoc .unit .unit .unit .unit) (map_trivial Φ))

variable {k : Type u} [Field k] {n n' : ℕ} {z z' : BimoduleContext k 0} {θ : z ⟶ z'}
  {G : Fin (n + 1) → Type u} {A : ∀ i, Algebroid (gray z) (G i)} {hA : ∀ i, (A i).IsCoherent}

/-- Words are given by elements, or they are identities of objects that are not trivial. -/
theorem IsWord.eq_word_or {i j : Fin (n + 1)} {U : (moduleFamily hA).Fun i j} (hU : IsWord hA U) :
    (∃ (g : G i) (r : (gray z).hom 0 0) (h : G j), U = Algebroid.word hA g r h) ∨
      i = j ∧ U ≍ ActedFamily.Fun.id (moduleFamily hA) i ∧ ∀ e, ¬ (A i).IsTrivial e := by
  cases hU with
  | one =>
    by_cases h : ∃ e, (A i).IsTrivial e
    · obtain ⟨e, he⟩ := h
      exact .inl ⟨e, _, e, (word_eq_id hA he).symm⟩
    · exact .inr ⟨rfl, HEq.rfl, not_exists.1 h⟩
  | word g r h => exact .inl ⟨g, r, h, rfl⟩

variable (hθ : IsStrictlySurjective θ) (f : Fin (n' + 1) → Fin (n + 1))
  {hA' : ∀ i, ((A (f i)).map θ.1.functor).IsCoherent} {i j : Fin (n' + 1)}

include hθ in
/-- Words over images come from words. -/
theorem exists_funOver {U' : (moduleFamily hA').Fun i j} (hU' : IsWord hA' U') :
    ∃ U : (moduleFamily hA).Fun (f i) (f j), IsWord hA U ∧
      (mapFamily θ.1.functor hA f hA').FunOver U' U := by
  cases hU' with
  | one => exact ⟨_, .one _, ActedFamily.Map.funOver_id _⟩
  | word g r h =>
    obtain ⟨r, rfl⟩ := hθ.obj_surjective r
    exact ⟨_, .word g r h, funOver_word _ hA f hA' g r h⟩

/-- Words have images. -/
theorem exists_funOver' (hf : f i = f j → i = j ∨ ∃ e, (A (f i)).IsTrivial e)
    {U : (moduleFamily hA).Fun (f i) (f j)} (hU : IsWord hA U) :
    ∃ U' : (moduleFamily hA').Fun i j, IsWord hA' U' ∧
      (mapFamily θ.1.functor hA f hA').FunOver U' U := by
  obtain ⟨g, r, h, rfl⟩ | ⟨hij, hU, he⟩ := hU.eq_word_or
  · exact ⟨word hA' g (θ.1.functor.obj 0 0 r) h, .word _ _ _, funOver_word _ hA f hA' g r h⟩
  · obtain rfl | ⟨e, h⟩ := hf hij
    · obtain rfl := eq_of_heq hU
      exact ⟨_, .one _, ActedFamily.Map.funOver_id _⟩
    · exact (he e h).elim

/-- Modifications that correspond have corresponding values at the unit. -/
theorem cell_unitValue {U' V' : (moduleFamily hA').Fun i j}
    {U V : (moduleFamily hA).Fun (f i) (f j)} (g : G (f i)) (l : G (f j))
    (hU : (mapFamily θ.1.functor hA f hA').FunOver U' U)
    (hV : (mapFamily θ.1.functor hA f hA').FunOver V' V) {T₁' T₂' : ActedFamily.Trans U' V'}
    {T₁ T₂ : ActedFamily.Trans U V} (h₁ : (mapFamily θ.1.functor hA f hA').TransOver T₁' T₁)
    (h₂ : (mapFamily θ.1.functor hA f hA').TransOver T₂' T₂) {Γ' : T₁' ⟶ T₂'} {Γ : T₁ ⟶ T₂}
    (h : (mapFamily θ.1.functor hA f hA').ModificationOver Γ' Γ) :
    GrayCategories.cell (ModuleHom.component (ActedFamily.component Γ' (l, (gray z').unit 0)) g) =
      GrayCategories.cell (((θ.1.functor.fn 0 0).map _ _).map
        (ModuleHom.component (ActedFamily.component Γ (l, (gray z).unit 0)) g)) := by
  have e₀ : (l, (gray z').unit 0) =
      (mapFamily θ.1.functor hA f hA').obj (l, (gray z).unit 0) :=
    congrArg (Prod.mk l) (θ.1.functor.obj_unit 0).symm
  have e₁ {T' : ActedFamily.Trans U' V'} {T : ActedFamily.Trans U V}
      (h : (mapFamily θ.1.functor hA f hA').TransOver T' T) :
      arr (ModuleHom.app (T'.app (l, (gray z').unit 0)) g) =
        arr (((θ.1.functor.fn 0 0).map _ _).obj
          (ModuleHom.app (T.app (l, (gray z).unit 0)) g)) :=
    (ModuleHom.arr_app_of_heq ((congrArg U'.obj e₀).trans (hU.obj _))
      ((congrArg V'.obj e₀).trans (hV.obj _)) ((T'.app_heq e₀).trans (h.app _)) g).trans
        (arr_mapModules_app θ.1.functor (hA (f i)) (hA' i) _ g)
  refine cell_of_arr_of_cell (e₁ h₁) (e₁ h₂) ?_
  refine (congrArg (Cells.mapFun (valueFun (hA' i) g))
    ((ActedFamily.cell_component_congr Γ' e₀).trans (h _))).trans ?_
  exact cell_mapModules_component θ.1.functor (hA (f i)) (hA' i) _ g

variable {hG : ∀ i, Nonempty (G i)} {hs : ∀ i, (A i).IsSplit} {hG' : ∀ i, Nonempty (G (f i))}
  {hs' : ∀ i, ((A (f i)).map θ.1.functor).IsSplit} {e : G (f 0)} (he : (A (f 0)).IsTrivial e)
  (hf : ∀ i j, f i = f j → i = j ∨ ∃ e, (A (f i)).IsTrivial e)

include hθ he hf in
/-- **Words over algebroids are a Morita context** if those over their images under a strictly
surjective weak equivalence are. -/
theorem invertibleContext_of_map
    (h : InvertibleContext k (wordCentralCat hA' hG' hs' z'.toCentralCat.central)) :
    InvertibleContext k ((wordCentralCat hA hG hs z.toCentralCat.central).reindex f) := by
  have hΘ i X Y := full_mapModules θ.1.functor (hA (f i)) (hA' i) (θ.2.isEquivalence 0 0) X Y
  let R := (mapFamily θ.1.functor hA f hA').relation (words hA' hG' hs') (words hA hG hs)
    (fun i X Y => (hΘ i X Y).1) (fun i X Y => (hΘ i X Y).2)
  have h₀ {i j} (U' : (wordGray hA' hG' hs').hom i j) : ∃ a : R.P.Obj i j, a.fst = U' := by
    obtain ⟨U, hU, hU'⟩ := exists_funOver hθ f U'.2
    exact ⟨⟨U', ⟨U, hU⟩, hU'⟩, rfl⟩
  refine InvertibleContext.of_relation h f R (fun a => ?_)
    (R.isWeakEquivalence_fstFunctor (fun {i j a b} T' => ?_) (fun i j U' => ?_)) 0
    (cornerHom hA' hG' hs' z'.toCentralCat.central (he.map _))
    (isWeakEquivalence_unitValueFunctor hA' hG' hs' (he.map _))
    (cornerHom hA hG hs z.toCentralCat.central he ≫ θ.1)
    ((isWeakEquivalence_unitValueFunctor hA hG hs he).comp θ.2) (fun r => ?_)
    (fun {a b p q α β} h => cell_unitValue f e e a.mem b.mem p.mem q.mem h) fun {i j} U => ?_
  · obtain ⟨⟨b, hb⟩, c, hc⟩ := h.hasDuals a.fst
    obtain ⟨b, rfl⟩ := h₀ b
    obtain ⟨c, rfl⟩ := h₀ c
    exact ⟨⟨b, hb⟩, c, hc⟩
  · obtain ⟨t, ht, ht'⟩ := exists_app θ.1.functor hA f hA' (θ.2.isEquivalence 0 0)
      hθ.map_surjective a.mem b.mem T'
    obtain ⟨T, hT⟩ := ActedFamily.Map.exists_transOver a.mem b.mem (fun X Y => (hΘ i X Y).1)
      (fun X Y => (hΘ i X Y).2) T' t ht ht'
    exact ⟨⟨T', T, hT⟩, ⟨Iso.refl _⟩⟩
  · obtain ⟨a, rfl⟩ := h₀ U'
    exact ⟨1, fun _ => a, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => (leftUnitor _).inv,
      fun _ => (leftUnitor _).hom, by simp⟩
  · obtain ⟨r, rfl⟩ := hθ.obj_surjective r
    exact ⟨⟨word hA e r e, .word e r e⟩,
      congrArg (θ.1.functor.obj 0 0) (he.value_wordObj (hA (f 0)) r)⟩
  · obtain ⟨U', hU', h'⟩ := exists_funOver' f (hA' := hA') (hf i j) U.2
    exact ⟨⟨⟨U', hU'⟩, U, h'⟩, rfl⟩

end Algebroid

end FurtherProofs.MultifusionClassification
