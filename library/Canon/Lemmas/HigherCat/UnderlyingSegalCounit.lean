import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# The underlying n-fold Segal space of a globular space

The natural map from the underlying n-fold Segal space of an n-uple simplicial space `X` to `X`
is a levelwise weak homotopy equivalence when the levels of `X` are Kan complexes and `X` is
globular, that is, essentially constant behind a `0` at any place. In particular the
construction does not change an n-fold Segal space, up to levelwise weak homotopy equivalence.

The route is an induction on `n` through the recursive construction. At a level `(a, κ)` the
natural map is the natural map for the level `a` of the step in the first direction, at `κ`,
followed by the projection from the step and by a relabelling of the multi-index. The
projection is a levelwise weak homotopy equivalence, since the level `0` of `X` in the first
direction is essentially constant; so the levels of the step are globular, as those of `X` are,
and the induction applies to them.

## Main statements

* `HigherCat.stepCounit_app`, `HigherCat.stepCounit_app_app`: the natural map of one step of the
  recursion, and its value at a level.
* `HigherCat.underlyingSegalCounit_induction`: the natural map from the underlying n-fold Segal
  space is that of a step.
* `HigherCat.isWeakEquivalence_underlyingSegalCounit_app_app`: the natural map is a levelwise
  weak homotopy equivalence on the globular n-uple simplicial spaces whose levels are Kan
  complexes.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

section Freeze

variable {n : ℕ}

/-- A diagram is essentially constant when it becomes so after a first index is added on which
it does not depend. -/
theorem IsEssentiallyConstant.of_pi'_eval_succ_op_comp {W : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant
      ((Functor.pi' (fun j : Fin n =>
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ)).op ⋙ W)) :
    IsEssentiallyConstant W :=
  fun l => h ((consAt n ⦋0⦌).obj l)

variable (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The level `0` in the first direction of a diagram that is essentially constant behind a `0`
at the first place is essentially constant. -/
theorem isEssentiallyConstant_splitFirst_obj_zero
    (h : IsEssentiallyConstant ((freezeFunctor 0 (zeroIndex (n + 1))).op ⋙ X)) :
    IsEssentiallyConstant (((splitFirst n).obj X).obj (op ⦋0⦌)) := by
  rw [freezeFunctor_zero_eq] at h
  exact IsEssentiallyConstant.of_pi'_eval_succ_op_comp (W := (consAt n ⦋0⦌).op ⋙ X) h

/-- The levels in the first direction of a diagram that is essentially constant behind a `0` at
a later place are essentially constant behind the corresponding `0`. -/
theorem isEssentiallyConstant_freezeFunctor_splitFirst_obj (a : SimplexCategory) (i : Fin n)
    (K : Fin n → SimplexCategory)
    (h : IsEssentiallyConstant ((freezeFunctor i.succ ((consAt n a).obj K)).op ⋙ X)) :
    IsEssentiallyConstant ((freezeFunctor i K).op ⋙ ((splitFirst n).obj X).obj (op a)) := by
  rw [freezeFunctor_succ_eq] at h
  exact IsEssentiallyConstant.of_pi'_eval_succ_op_comp
    (W := (freezeFunctor i K).op ⋙ (consAt n a).op ⋙ X) h

end Freeze

/-- The relabelling of a multi-index is an isomorphism. -/
instance isIso_relabelFirst (n : ℕ) (k : Fin (n + 1) → SimplexCategory) :
    IsIso (relabelFirst n k) :=
  (isIso_pi_iff _).2 fun i => by
    induction i using Fin.cases with
    | zero => exact inferInstanceAs (IsIso (𝟙 (k 0)))
    | succ j => exact inferInstanceAs (IsIso (𝟙 (k j.succ)))

section Step

variable {n : ℕ} {F : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} (ε : F ⟶ 𝟭 _)
  (X : NUpleSimplicialSpace.{u} (n + 1)) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)

/-- The natural map to the identity from the step in the first direction followed by a functor on
the levels, for a natural map `ε` from that functor to the identity. -/
noncomputable def stepCounit :
    splitFirst n ⋙ restrictObjects n ⋙ (Functor.whiskeringRight _ _ _).obj F ⋙ joinFirst n ⟶
      𝟭 (NUpleSimplicialSpace.{u} (n + 1)) :=
  Functor.whiskerLeft (splitFirst n)
    (Functor.whiskerLeft (restrictObjects n)
      (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map ε) (joinFirst n)) ≫
      Functor.whiskerRight (restrictObjectsι n) (joinFirst n)) ≫
    splitJoin n

/-- The natural map of the step: `ε` on the levels of the step followed by the projection from the
step, joined, and then the map that puts the first index back. -/
theorem stepCounit_app :
    (stepCounit ε).app X = (joinFirst n).map (Functor.whiskerLeft
        ((restrictObjects n).obj ((splitFirst n).obj X)) ε ≫
          (restrictObjectsι n).app ((splitFirst n).obj X)) ≫ (splitJoin n).app X :=
  (rfl)

/-- The natural map of the step, at a level: first `ε` on the levels of the step, then the
projection from the step, then the relabelling of the multi-index. -/
theorem stepCounit_app_app :
    ((stepCounit ε).app X).app k =
      (((joinFirst n).map (Functor.whiskerLeft
          ((restrictObjects n).obj ((splitFirst n).obj X)) ε)).app k ≫
        ((joinFirst n).map ((restrictObjectsι n).app ((splitFirst n).obj X))).app k) ≫
      X.map (relabelFirst n k.unop).op :=
  (rfl)

/-- A map of simplicial objects in n-uple simplicial spaces is a weak homotopy equivalence at a
level of the (n+1)-uple simplicial spaces made from them when it is one at the indices that make
up this level. -/
theorem isWeakEquivalence_joinFirst_map_app {V W : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (σ : V ⟶ W) (h : IsWeakEquivalence ((σ.app (op (k.unop 0))).app (op fun j => k.unop j.succ))) :
    IsWeakEquivalence (((joinFirst n).map σ).app k) :=
  h

/-- The natural map of the step is a weak homotopy equivalence at a level where `ε` and the
projection from the step are ones. -/
theorem isWeakEquivalence_stepCounit_app_app
    (h : IsWeakEquivalence ((ε.app (((restrictObjects n).obj ((splitFirst n).obj X)).obj
      (op (k.unop 0)))).app (op fun j => k.unop j.succ)))
    (hι : IsWeakEquivalence ((((restrictObjectsι n).app ((splitFirst n).obj X)).app
      (op (k.unop 0))).app (op fun j => k.unop j.succ))) :
    IsWeakEquivalence (((stepCounit ε).app X).app k) := by
  have hr : IsWeakEquivalence (X.map (relabelFirst n k.unop).op) :=
    @isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso X (relabelFirst n k.unop).op)
  rw [stepCounit_app_app]
  exact ((isWeakEquivalence_joinFirst_map_app k
    (Functor.whiskerLeft ((restrictObjects n).obj ((splitFirst n).obj X)) ε) h).comp
      (isWeakEquivalence_joinFirst_map_app k
        ((restrictObjectsι n).app ((splitFirst n).obj X)) hι)).comp hr

end Step

/-- What holds of the step in the first direction followed by the underlying (n+1)-fold Segal
spaces of the levels, with its natural map to the identity, holds of the underlying (n+2)-fold
Segal space with its natural map. -/
theorem underlyingSegalCounit_induction (n : ℕ)
    {P : ∀ G : NUpleSimplicialSpace.{u} (n + 1 + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1),
      (G ⟶ 𝟭 _) → Prop} (h : P _ (stepCounit (underlyingSegalCounit (n + 1)))) :
    P (underlyingSegal (n + 1 + 1)) (underlyingSegalCounit (n + 1 + 1)) := by
  have key : ∀ G (η : G ⟶ 𝟭 (NUpleSimplicialSpace.{u} (n + 1 + 1))),
      G = splitFirst (n + 1) ⋙ restrictObjects (n + 1) ⋙
        (Functor.whiskeringRight _ _ _).obj (underlyingSegal (n + 1)) ⋙ joinFirst (n + 1) →
      η ≍ stepCounit (underlyingSegalCounit (n + 1)) → P G η := by
    rintro _ η rfl hη
    exact eq_of_heq hη ▸ h
  exact key _ _ (underlyingSegal_succ_succ n) (heq_of_eq (underlyingSegalCounit.eq_3 n))

/-- The underlying n-fold Segal space does not change the globular n-uple simplicial spaces,
in particular the n-fold Segal spaces: when the levels of `X` are Kan complexes and `X` is
essentially constant behind a `0` at any place, the natural map from the underlying n-fold Segal
space of `X` to `X` is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegalCounit_app_app :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (X.obj k)) →
      (∀ (i : Fin n) (K : Fin n → SimplexCategory),
        IsEssentiallyConstant ((freezeFunctor i K).op ⋙ X)) →
      ∀ k, IsWeakEquivalence (((underlyingSegalCounit n).app X).app k) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ => isWeakEquivalence_id _
  | succ m ih =>
    cases m with
    | zero => exact fun _ _ _ _ => isWeakEquivalence_id _
    | succ n =>
      intro X hX hG k
      have hS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj k) :=
        fun a k => hX (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      have h₀ : IsEssentiallyConstant (((splitFirst (n + 1)).obj X).obj (op ⦋0⦌)) :=
        isEssentiallyConstant_splitFirst_obj_zero X (hG 0 _)
      have hι : ∀ a κ, IsWeakEquivalence
          ((((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)).app a).app κ) :=
        fun a κ => isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant _ hS h₀
          a κ
      refine underlyingSegalCounit_induction n (P := fun _ η => IsWeakEquivalence ((η.app X).app k))
        (isWeakEquivalence_stepCounit_app_app _ X k ?_ (hι _ _))
      exact ih (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op (k.unop 0)))
        (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k')
        (fun i K => isEssentiallyConstant_of_forall_isWeakEquivalence
          (W' := (freezeFunctor i K).op ⋙ ((splitFirst (n + 1)).obj X).obj (op (k.unop 0)))
          (fun κ => (((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)).app
            (op (k.unop 0))).app ((freezeFunctor i K).op.obj κ))
          (fun κ => hι _ _)
          (fun l => (((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)).app
            (op (k.unop 0))).naturality _)
          (isEssentiallyConstant_freezeFunctor_splitFirst_obj X (k.unop 0) i K (hG i.succ _)))
        (op fun j => k.unop j.succ)

end HigherCat
