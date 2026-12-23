import Canon.Lemmas.InfinityCat.Stable.InvolutiveTransformation
import Canon.Lemmas.InfinityCat.Stable.Powers

/-!
# Minus the identity of a functor

A functor to a stable infinity-category with colimits has minus one as an automorphism.  If twice an
identity is invertible there, this automorphism is not the identity, unless the functor is zero.

## Main result

* `InfinityCat.TwoCells.exists_comp_self_eq_id_ne_id`
-/

universe w u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial SSet InfinityFoundations

noncomputable section

namespace InfinityCat.TwoCells

attribute [local instance] homCategoryQCat

/-- **An automorphism that is not the identity**: minus one, for a functor that is not zero. -/
theorem exists_comp_self_eq_id_ne_id [UnivLE.{w, u}] {K M : SSet.QCat.{u}}
    (hM : IsStableCategory M.obj) (hMc : SSet.IsCocomplete.{w} M.obj)
    (h2 : ∀ [Preadditive (hoFunctor.obj M.obj)] (X : hoFunctor.obj M.obj), IsIso (𝟙 X + 𝟙 X))
    (Φ : K ⟶ M) {x : K.obj _⦋0⦌} (hx : ¬ IsZeroVertex M.obj (Φ.hom.app _ x)) :
    ∃ n : Φ ⟶ Φ, n ≫ n = 𝟙 Φ ∧ n ≠ 𝟙 Φ := by
  have := M.property
  let _ : Preadditive (hoFunctor.obj M.obj) := hoPreadditive hM
  let _ : Preadditive (hoFunctor.obj ((ihom K.obj).obj M.obj)) :=
    hoPreadditive (isStableCategory_ihom K.obj hM)
  let v : hoFunctor.obj ((ihom K.obj).obj M.obj) := SSet.hoObj (vertex Φ)
  let m : v ⟶ v := -𝟙 v
  refine ⟨CatEnrichedOrdinary.Hom.mk m, CatEnrichedOrdinary.Hom.ext _ _ ?_, fun h => hx ?_⟩
  · change m ≫ m = 𝟙 v
    rw [Preadditive.neg_comp_neg, Category.id_comp]
  · have h' : m = 𝟙 v := congrArg CatEnrichedOrdinary.Hom.base h
    let A := (hoFunctor.map (SSet.evalAt M.obj x)).toFunctor
    have : A.Additive := additive_hoFunctor_map_evalAt.{w} hM hMc x
    have e : 𝟙 (A.obj v) + 𝟙 (A.obj v) = 0 := by
      rw [← neg_eq_iff_add_eq_zero, ← A.map_id, ← A.map_neg]
      exact congrArg A.map h'
    have := h2 (A.obj v)
    have hs : Subsingleton (A.obj v ⟶ A.obj v) :=
      ⟨fun f g => (cancel_epi (𝟙 (A.obj v) + 𝟙 (A.obj v))).1 (by rw [e, zero_comp, zero_comp])⟩
    have ex : (SSet.evalAt M.obj x).app _ (vertex Φ) = Φ.hom.app _ x := evalAt_mapVertex Φ.hom x
    exact ex ▸ isZeroVertex_of_subsingleton hM hs

end InfinityCat.TwoCells

end
