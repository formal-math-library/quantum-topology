import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteLift
import Canon.Published3.SegalSpace.GammaObject

/-!
# Constant objects of diagrams of sets

A diagram of sets on `Γ × (Δ^op)^n` has constant objects in the direction `i` in the proofs when its
elements at the multi-indices with `k i = 0` are degenerate in the later directions.  Officially, a
functor from `Γ` to n-uple simplicial spaces has constant objects when its values are n-fold Segal
spaces: n-uple Segal spaces that are essentially constant behind every index `0`.  For the discrete
spaces of a diagram of sets that satisfy the Segal conditions this is the condition of the proofs in
all directions, and each direction by itself is given by the essential constancy behind an index `0`
at that place.

## Main results

* `Published3.Links.ConstantObjects.hasConstantObjects_iff_isEssentiallyConstant`: one direction.
* `Published3.Links.ConstantObjects.hasConstantObjects_iff`: all directions.
-/

universe u

open CategoryTheory Function Opposite Simplicial HigherCat HigherCat.Bridge
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (zeroAbove toZeroAbove)

namespace Published3.Links.ConstantObjects

variable {n : ℕ} {i : Fin n}

/-- An endomorphism of a frozen multi-index is the identity up to the place `i`. -/
theorem freezeFunctor_map_self {k a : Fin n → SimplexCategory} (g : a ⟶ a) {j : Fin n}
    (hj : ¬i < j) : (freezeFunctor i k).map g j = 𝟙 _ := by
  have h (G : (Fin n → SimplexCategory) ⥤ SimplexCategory)
      (hG : ∃ c, G = (Functor.const _).obj c) : G.map g = 𝟙 _ := by
    obtain ⟨c, rfl⟩ := hG
    rfl
  refine h _ ?_
  rcases (not_lt.1 hj).lt_or_eq with h | h
  · exact ⟨_, if_pos h⟩
  · exact ⟨_, (if_neg h.not_lt).trans (if_pos h)⟩

/-- The map to the multi-index that vanishes above the place `i` has a section, and their composite
is the identity up to the place `i`. -/
theorem exists_section (k : MultiSimplex n) :
    ∃ s : zeroAbove i k ⟶ k, ∀ j, ¬i < j → (toZeroAbove i k ≫ s) j = 𝟙 _ := by
  refine ⟨fun j => if h : i < j then eqToHom (if_pos h) ≫ SimplexCategory.const _ _ 0
    else eqToHom (if_neg h), fun j hj => ?_⟩
  rw [Pi.comp_apply, toZeroAbove, dif_neg hj, dif_neg hj]
  exact eqToHom_trans _ _

/-- Two maps to a multi-index that vanishes above the place `i` are equal when they are so up to the
place `i`. -/
theorem hom_ext_of_zeroAbove {a b : Fin n → SimplexCategory} {f g : a ⟶ b}
    (hb : ∀ j, i < j → b j = ⦋0⦌) (h : ∀ j, ¬i < j → f j = g j) : f = g := by
  funext j
  by_cases hj : i < j
  · have h0 (c : SimplexCategory) (hc : c = ⦋0⦌) (x y : a j ⟶ c) : x = y := by
      subst hc
      exact Subsingleton.elim _ _
    exact h0 _ (hb j hj) _ _
  · exact h j hj

/-- **One direction.**  The maps from the multi-indices that vanish above the place `i` are onto, at
the multi-indices with `k i = 0`, exactly when the degeneracy maps of the diagram behind an index
`0` at the place `i` are bijective. -/
theorem surjective_map_iff (X : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u) :
    (∀ k, k i = ⦋0⦌ → Surjective (X.map (toZeroAbove i k).op)) ↔
      ∀ k a, Bijective (X.map ((freezeFunctor i k).map (toZero a)).op) := by
  have hi (k a : Fin n → SimplexCategory) : (freezeFunctor i k).obj a i = ⦋0⦌ := by
    simp [freezeFunctor]
  constructor
  · intro h k a
    let v : zeroIndex n ⟶ a := fun j => SimplexCategory.const _ _ 0
    constructor
    · refine LeftInverse.injective (g := X.map ((freezeFunctor i k).map v).op) fun x => ?_
      rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp,
        show v ≫ toZero a = 𝟙 _ from funext fun j => Subsingleton.elim _ _]
      simp
    · intro x
      obtain ⟨y, rfl⟩ := h _ (hi k a) x
      refine ⟨X.map ((freezeFunctor i k).map v).op (X.map (toZeroAbove i _).op y), ?_⟩
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        ← Functor.map_comp]
      refine congrArg (fun u => X.map (Quiver.Hom.op u) y)
        (hom_ext_of_zeroAbove (fun j hj => if_pos hj) fun j hj => ?_)
      rw [Pi.comp_apply, freezeFunctor_map_self _ hj, Category.id_comp]
  · intro h k hk x
    have e : k = (freezeFunctor i k).obj k := by
      funext j
      simp only [freezeFunctor, Functor.pi'_obj]
      split_ifs with h1 h2
      · rfl
      · rw [h2, hk]
        rfl
      · rfl
    let q : k ⟶ (freezeFunctor i k).obj (zeroIndex n) :=
      eqToHom e ≫ (freezeFunctor i k).map (toZero k)
    obtain ⟨y, rfl⟩ : ∃ y, X.map q.op y = x := by
      obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (X.map (eqToHom e).op)).2 x
      obtain ⟨y, rfl⟩ := (h k k).2 z
      exact ⟨y, by rw [op_comp, Functor.map_comp_apply]⟩
    obtain ⟨s, hs⟩ := exists_section (i := i) k
    refine ⟨X.map (s ≫ q).op y, ?_⟩
    rw [← Functor.map_comp_apply, ← op_comp, ← Category.assoc]
    refine congrArg (fun u => X.map (Quiver.Hom.op u) y)
      (hom_ext_of_zeroAbove (i := i) (fun j hj => ?_) fun j hj => ?_)
    · simp [freezeFunctor, hj.not_gt, hj.ne']
    · rw [Pi.comp_apply, hs j hj, Category.id_comp]

variable (T : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type u)

/-- A diagram of sets has constant objects in the direction `i` exactly when its discrete spaces are
essentially constant behind an index `0` at the place `i`. -/
theorem hasConstantObjects_iff_isEssentiallyConstant :
    Canon.GammaSpace.HasConstantObjects i T ↔
      ∀ (m : ℕ) (k : Fin n → SimplexCategory), IsEssentiallyConstant ((freezeFunctor i k).op ⋙
        (ofGammaSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ)).obj m) := by
  have h1 : Canon.GammaSpace.HasConstantObjects i T ↔ ∀ (m : ℕ) (k : MultiSimplex n), k i = ⦋0⦌ →
      Surjective (((Functor.curry.obj T).obj ⟨m⟩).map (toZeroAbove i k).op) := by
    refine ⟨fun h m k hk x => ?_, fun h γ k k' φ hk x => h γ.card k' hk _⟩
    obtain ⟨y, hy⟩ := h ⟨m⟩ (𝟙 k) hk x
    exact ⟨y, hy.trans (ConcreteCategory.congr_hom (T.map_id _) x)⟩
  rw [h1]
  refine forall_congr' fun m => (surjective_map_iff _).trans ?_
  refine forall_congr' fun k => forall_congr' fun a => ?_
  rw [← isIso_iff_bijective, ← isWeakEquivalence_discrete_map_iff_isIso]
  rfl

/-- **Constant objects.**  The discrete spaces of a diagram of sets are n-fold Segal spaces exactly
when they are n-uple Segal spaces and the diagram has constant objects in all directions. -/
theorem hasConstantObjects_iff :
    GammaObject.HasConstantObjects (ofGammaSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ)) ↔
      (∀ m : ℕ, IsNUpleSegal ((ofGammaSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ)).obj m)) ∧
        ∀ i, Canon.GammaSpace.HasConstantObjects i T := by
  simp only [hasConstantObjects_iff_isEssentiallyConstant]
  exact forall_and.trans (and_congr_right fun _ => forall_comm)

end Published3.Links.ConstantObjects
