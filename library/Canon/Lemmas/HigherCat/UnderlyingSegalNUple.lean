import Canon.Lemmas.HigherCat.UnderlyingSegalTwo

/-!
# The Segal conditions of the underlying n-fold Segal space

The underlying n-fold Segal space of an n-uple Segal space whose levels are Kan complexes
satisfies the Segal condition in each of the `n` directions, for every `n`.

The route is the following. The construction is an iteration: the step in the first direction,
then the same construction on every level. The step in the first direction keeps the Segal
conditions in the first and in the later directions. For the iteration one needs more: the
construction on the levels must keep the Segal condition in the first direction, along which the
levels vary. So one proves, by induction on `n`, that the underlying n-fold Segal space keeps the
Segal condition along any simplicial diagram of n-uple simplicial spaces with Kan complexes as
levels; here the step in the first direction is a levelwise homotopy fibre product of Segal
spaces along the diagram.

## Main statements

* `HigherCat.isSegalSpace_comp_underlyingSegal_comp_evaluation`: the Segal condition along a
  simplicial diagram is kept.
* `HigherCat.isNUpleSegal_underlyingSegal`: the Segal conditions of the underlying n-fold Segal
  space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The levels of an n-uple Segal space with at least one direction are Kan complexes. -/
theorem IsNUpleSegal.kanComplex_obj {n : ℕ} {X : NUpleSimplicialSpace.{u} n} (h : IsNUpleSegal X)
    (i : Fin n) (k : Fin n → SimplexCategory) : SSet.KanComplex (X.obj (op k)) := by
  have e : (sliceFunctor i k).obj ⦋(k i).len⦌ = k := by
    funext j
    show (if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k j)).obj ⦋(k i).len⦌ = k j
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl]
      exact SimplexCategory.mk_len _
    · rw [if_neg hj]
      rfl
  have h2 : SSet.KanComplex (X.obj (op ((sliceFunctor i k).obj ⦋(k i).len⦌))) :=
    (h i k).1 (k i).len
  rw [e] at h2
  exact h2

section Restrict

variable {n : ℕ}

/-- The levels of the step in the first direction are Kan complexes when the levels of the
simplicial object are. -/
theorem kanComplex_restrictObjects_obj_obj (S : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((restrictObjects n).obj S).obj a).obj k) := by
  have := hS
  have h₁ : SSet.KanComplex ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj k)) :=
    kanComplex_vertexPower _ _
  have h₂ : SSet.KanComplex
      ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))) :=
    kanComplex_vertexPower _ _
  exact @kanComplex_hoPullback _ _ _ _ _ (hS a k) h₂ h₁

/-- The step in the first direction, applied to a simplicial diagram `W` of simplicial objects
in n-uple simplicial spaces, keeps the Segal condition along the diagram: for a fixed first
index `a` and fixed later indices `κ`, the levels `(a, κ)` of the results form a Segal space when
the levels `(a, κ)`, `(0, κ)` and `(0, 0)` of the members of `W` do. -/
theorem isSegalSpace_comp_restrictObjects_comp_evaluation
    (W : SimplexCategoryᵒᵖ ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n))
    (a : SimplexCategoryᵒᵖ) (κ : Fin n → SimplexCategory)
    (h₁ : IsSegalSpace (W ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj (op κ)))
    (h₂ : IsSegalSpace (W ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ (evaluation _ _).obj (op κ)))
    (h₃ : IsSegalSpace
      (W ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ (evaluation _ _).obj (op (zeroIndex n)))) :
    IsSegalSpace (W ⋙ restrictObjects n ⋙ (evaluation _ _).obj a ⋙
      (evaluation _ _).obj (op κ)) := by
  refine isSegalSpace_comp_hoPullbackFunctor (W ⋙ Prod.sectL _ a ⋙ Prod.sectL _ (op κ)) _ _
    ?_ ?_ ?_
  · have e : W ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj (op κ) ≅
        (W ⋙ Prod.sectL _ a ⋙ Prod.sectL _ (op κ)) ⋙ simplicialLevels n :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro b b' β
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show ((W.map β).app a).app (op κ) =
          ((W.map β).app a ≫ (W.obj b').map (𝟙 a)).app (op κ) ≫
            ((W.obj b').obj a).map (𝟙 (op κ))
        simp)
    exact h₁.of_iso e
  · have e : (W ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ (evaluation _ _).obj (op κ)) ⋙
          vertexPower.obj a ≅
        (W ⋙ Prod.sectL _ a ⋙ Prod.sectL _ (op κ)) ⋙ Functor.uncurry.obj
          (Functor.uncurry.obj
            ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌) ⋙
              vertexPowers n)) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro b b' β
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (vertexPower.obj a).map (((W.map β).app (op ⦋0⦌)).app (op κ)) =
          (((vertexPowers n).map ((W.map β).app (op ⦋0⦌))).app a ≫
            ((vertexPowers n).obj ((W.obj b').obj (op ⦋0⦌))).map (𝟙 a)).app (op κ) ≫
            (((vertexPowers n).obj ((W.obj b').obj (op ⦋0⦌))).obj a).map (𝟙 (op κ))
        simp
        rfl)
    exact (isSegalSpace_comp_vertexPower_obj h₂ a).of_iso e
  · have e : (W ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ (evaluation _ _).obj (op (zeroIndex n))) ⋙
          vertexPower.obj a ≅
        (W ⋙ Prod.sectL _ a ⋙ Prod.sectL _ (op κ)) ⋙ Functor.uncurry.obj
          (Functor.uncurry.obj
            ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌) ⋙
              ((evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex n)) ⋙
                Functor.const (Fin n → SimplexCategory)ᵒᵖ) ⋙ vertexPowers n)) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro b b' β
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (vertexPower.obj a).map (((W.map β).app (op ⦋0⦌)).app (op (zeroIndex n))) =
          (((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
              (((W.map β).app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
            ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
              (((W.obj b').obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map (𝟙 a)).app (op κ) ≫
            (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
              (((W.obj b').obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj a).map (𝟙 (op κ))
        simp
        rfl)
    exact (isSegalSpace_comp_vertexPower_obj h₃ a).of_iso e

end Restrict

universe w₁ z₁

/-- Evaluating a joined diagram is evaluating in the first direction and then in the later ones. -/
theorem comp_joinFirst_evaluation {n : ℕ} {A : Type w₁} [Category.{z₁} A]
    (T : SimplexCategoryᵒᵖ ⥤ A) (P : A ⥤ SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (R : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)) ⥤
      SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (U : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (κ : Fin (n + 1 + 1) → SimplexCategory) :
    (T ⋙ P ⋙ R ⋙ (Functor.whiskeringRight _ _ _).obj U ⋙ joinFirst (n + 1)) ⋙
        (evaluation _ _).obj (op κ) =
      ((T ⋙ P ⋙ R ⋙ (evaluation _ _).obj (op (κ 0))) ⋙ U) ⋙
        (evaluation _ _).obj (op fun j => κ j.succ) :=
  rfl

/-- The underlying n-fold Segal space keeps the Segal condition along a simplicial diagram: if
`T` is a simplicial diagram of n-uple simplicial spaces and, for every multi-index `κ`, the
levels `κ` of the members of `T` form a Segal space, then the same holds for the diagram of the
underlying n-fold Segal spaces of the members of `T`. -/
theorem isSegalSpace_comp_underlyingSegal_comp_evaluation :
    ∀ (n : ℕ) (T : SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} n),
      (∀ κ : Fin n → SimplexCategory, IsSegalSpace (T ⋙ (evaluation _ _).obj (op κ))) →
      ∀ κ : Fin n → SimplexCategory,
        IsSegalSpace ((T ⋙ underlyingSegal n) ⋙ (evaluation _ _).obj (op κ)) := by
  intro n
  induction n with
  | zero => exact fun _ h κ => h κ
  | succ m ih =>
    cases m with
    | zero => exact fun _ h κ => h κ
    | succ n =>
      intro T h κ
      have h' : ∀ (c : SimplexCategory) (κ' : Fin (n + 1) → SimplexCategory),
          IsSegalSpace ((T ⋙ splitFirst (n + 1)) ⋙ (evaluation _ _).obj (op c) ⋙
            (evaluation _ _).obj (op κ')) :=
        fun c κ' => h ((consFunctor (n + 1)).obj (c, κ'))
      rw [underlyingSegal_succ_succ n, comp_joinFirst_evaluation]
      exact ih (T ⋙ splitFirst (n + 1) ⋙ restrictObjects (n + 1) ⋙
          (evaluation _ _).obj (op (κ 0)))
        (fun κ' => isSegalSpace_comp_restrictObjects_comp_evaluation (T ⋙ splitFirst (n + 1))
          (op (κ 0)) κ' (h' _ _) (h' _ _) (h' _ _))
        (fun j => κ j.succ)

/-- The Segal conditions of the join of the underlying Segal spaces of the levels of a step. -/
theorem isNUpleSegal_step {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (hzero : ∀ κ : Fin (n + 1) → SimplexCategory,
      IsSegalSpace (S ⋙ (evaluation _ _).obj (op κ)))
    (hcol : ∀ (a : SimplexCategory) (i : Fin (n + 1)) (κ : Fin (n + 1) → SimplexCategory),
      IsSegalSpace ((S.obj (op a)).slice i κ))
    (ih : ∀ Y : NUpleSimplicialSpace.{u} (n + 1), (∀ k, SSet.KanComplex (Y.obj k)) →
      IsNUpleSegal Y → IsNUpleSegal ((underlyingSegal (n + 1)).obj Y)) :
    IsNUpleSegal ((joinFirst (n + 1)).obj
      ((restrictObjects (n + 1)).obj S ⋙ underlyingSegal (n + 1))) := by
  intro i K
  induction i using Fin.cases with
  | zero =>
    refine isSegalSpace_slice_zero_joinFirst _ K ?_
    exact isSegalSpace_comp_underlyingSegal_comp_evaluation (n + 1)
      ((restrictObjects (n + 1)).obj S)
      (fun κ => isSegalSpace_restrictObjects_comp_evaluation S κ (hS _ _) (hzero κ)) _
  | succ i =>
    refine isSegalSpace_slice_succ_joinFirst _ i K ?_
    exact ih (((restrictObjects (n + 1)).obj S).obj (op (K 0)))
      (fun k => kanComplex_restrictObjects_obj_obj _ hS _ _)
      (fun i' κ' => isSegalSpace_slice_restrictObjects_obj S (op (K 0)) i' κ'
        (hS _ _) (hcol _ _ _) (hcol _ _ _)) i _

/-- The underlying n-fold Segal space of an n-uple Segal space whose levels are Kan complexes
satisfies the Segal condition in each of the `n` directions. -/
theorem isNUpleSegal_underlyingSegal :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (X.obj k)) →
      IsNUpleSegal X → IsNUpleSegal ((underlyingSegal n).obj X) := by
  intro n
  induction n with
  | zero => exact fun X _ h => h
  | succ m ih =>
    cases m with
    | zero => exact fun X _ h => h
    | succ n =>
      intro X hK hX
      rw [underlyingSegal_obj_succ_succ n X]
      refine isNUpleSegal_step ((splitFirst (n + 1)).obj X)
        (fun a k => hK (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))) (fun κ => ?_)
        (fun a i κ => ?_) ih
      · have h := hX 0 ((consFunctor (n + 1)).obj (⦋0⦌, κ))
        rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at h
        exact h
      · have h := hX i.succ ((consAt (n + 1) a).obj κ)
        rw [← NUpleSimplicialSpace.slice_curry_obj] at h
        exact h

end HigherCat
