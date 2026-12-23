import Canon.Lemmas.InfinityCat.Descent.CofaceChains
import Canon.Lemmas.InfinityCat.Descent.TransportComposite
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal

/-!
# Pasting the squares of bottom cofaces

Let `p` be a coCartesian fibration over the augmented simplex category whose squares of bottom
cofaces are left adjointable.  Bottom cofaces compose to the maps `[-1] ⟶ [n]` and to the maps
`[0] ⟶ [m]` that take `0` to `m`; so transport along these has a left adjoint, and the squares
that the last cofaces `[n] ⟶ [n + 1]` form with them preserve universal pairs (compare Lurie,
*Higher algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.AugDelta.exists_leftAdjoint_fromPoint`,
  `InfinityCat.AugDelta.exists_leftAdjoint_const_last`: the left adjoints.
* `InfinityCat.AugDelta.preservesUniversalAlong_fromPoint`: the pasted squares.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

section Change

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]
  {R S S₁ : P} {f : R ⟶ S}

/-- A transport with a left adjoint, read with another name of the target. -/
theorem exists_leftAdjoint_congr (hS : S = S₁)
    (h : ∃ (t : Transport p f) (L : fibreQCat p S ⟶ fibreQCat p R),
      Nonempty (Bicategory.Adjunction L t.functor)) :
    ∃ (t : Transport p (f ≫ eqToHom hS)) (L : fibreQCat p S₁ ⟶ fibreQCat p R),
      Nonempty (Bicategory.Adjunction L t.functor) := by
  subst hS
  rw [eqToHom_refl, Category.comp_id]
  exact h

end Change

namespace AugDelta

/-- The map that takes `0` to the greatest element is made of first cofaces. -/
theorem ofHom_const_last_succ (m : ℕ) :
    ofHom.{u} (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))) =
      ofHom (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) ≫
        ofHom (SimplexCategory.δ (0 : Fin (m + 2))) :=
  hom_ext fun _ => rfl

variable {X : SSet.{u}} {p : X ⟶ nerve AugDelta.{u}} [InnerFibration p]

/-- The first cofaces have transports with left adjoints. -/
theorem exists_leftAdjoint_δ_zero
    (h : ∀ ⦃x y : AugDelta.{u}⦄ (a : x ⟶ y),
      IsLeftAdjointableAlong p (bottomCoface x) a (bottomShift.map a) (bottomCoface y)) (n : ℕ) :
    ∃ (t : Transport p (ofHom (SimplexCategory.δ (0 : Fin (n + 2)))))
      (L : fibreQCat p (ofLen (n + 1)) ⟶ fibreQCat p (ofLen n)),
        Nonempty (Bicategory.Adjunction L t.functor) := by
  obtain ⟨G, -, -, -, -, -, F, -, adj, -, -⟩ := h (𝟙 (ofLen n))
  have := exists_leftAdjoint_congr (bottomShift_ofLen n) ⟨G, F, ⟨adj⟩⟩
  rwa [bottomCoface_ofLen] at this

/-- Transport along `[-1] ⟶ [n]` has a left adjoint. -/
theorem exists_leftAdjoint_fromPoint (hp : IsCoCartesianFibration p)
    (h : ∀ ⦃x y : AugDelta.{u}⦄ (a : x ⟶ y),
      IsLeftAdjointableAlong p (bottomCoface x) a (bottomShift.map a) (bottomCoface y)) (n : ℕ) :
    ∃ (t : Transport p (fromPoint.{u} n)) (L : fibreQCat p (ofLen n) ⟶ fibreQCat p point),
      Nonempty (Bicategory.Adjunction L t.functor) := by
  induction n with
  | zero =>
    obtain ⟨G, -, -, -, -, -, F, -, adj, -, -⟩ := h (𝟙 point)
    rw [show fromPoint.{u} 0 = bottomCoface point from point_hom_ext _ _]
    exact ⟨G, F, ⟨adj⟩⟩
  | succ n ih =>
    rw [show fromPoint.{u} (n + 1) =
      fromPoint.{u} n ≫ ofHom (SimplexCategory.δ (0 : Fin (n + 2))) from point_hom_ext _ _]
    exact Transport.exists_leftAdjoint_comp hp ih (exists_leftAdjoint_δ_zero h n)

/-- Transport along `[0] ⟶ [m]`, `0 ↦ m`, has a left adjoint. -/
theorem exists_leftAdjoint_const_last (hp : IsCoCartesianFibration p)
    (h : ∀ ⦃x y : AugDelta.{u}⦄ (a : x ⟶ y),
      IsLeftAdjointableAlong p (bottomCoface x) a (bottomShift.map a) (bottomCoface y)) (m : ℕ) :
    ∃ (t : Transport p (ofHom (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))))
      (L : fibreQCat p (ofLen m) ⟶ fibreQCat p (ofLen 0)),
        Nonempty (Bicategory.Adjunction L t.functor) := by
  induction m with
  | zero =>
    rw [show ofHom.{u} (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0)) = 𝟙 (ofLen 0) from
      hom_ext fun i => (congrArg Fin.val (Subsingleton.elim (α := Fin 1) (Fin.last 0) i))]
    exact Transport.exists_leftAdjoint_id _
  | succ m ih =>
    rw [ofHom_const_last_succ]
    exact Transport.exists_leftAdjoint_comp hp ih (exists_leftAdjoint_δ_zero h m)

/-- **The pasted squares.**  The square on `[-1] ⟶ [n]`, `[-1] ⟶ [0]`, the last coface and
`0 ↦ n + 1` preserves universal pairs. -/
theorem preservesUniversalAlong_fromPoint (hp : IsCoCartesianFibration p)
    (h : ∀ ⦃x y : AugDelta.{u}⦄ (a : x ⟶ y),
      IsLeftAdjointableAlong p (bottomCoface x) a (bottomShift.map a) (bottomCoface y)) (n : ℕ) :
    (indexFunctor p).PreservesUniversalAlong (fromPoint.{u} n) (fromPoint.{u} 0)
      (ofHom (SimplexCategory.δ (Fin.last (n + 1))))
      (ofHom (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))) := by
  have hQ : ∀ ⦃x y : AugDelta.{u}⦄ (a : x ⟶ y), (indexFunctor p).PreservesUniversalAlong
      (bottomCoface x) a (bottomShift.map a) (bottomCoface y) :=
    fun x y a => (h a).preservesUniversalAlong
  induction n with
  | zero =>
    rw [show fromPoint.{u} 0 = bottomCoface point from point_hom_ext _ _,
      show ofHom.{u} (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ (Fin.last (0 + 1))) =
        ofHom (SimplexCategory.δ (0 : Fin 2)) from hom_ext fun i => by
          obtain rfl := Fin.fin_one_eq_zero i
          rfl]
    exact firstSquare_of_forall (Q := fun f u v g =>
      (indexFunctor p).PreservesUniversalAlong f u v g) hQ
  | succ n ih =>
    obtain ⟨t, L, ⟨adj⟩⟩ := exists_leftAdjoint_fromPoint hp h n
    obtain ⟨s, M, ⟨adj'⟩⟩ := exists_leftAdjoint_δ_zero h n
    have hpaste := ih.comp (hasCocartesianLifts_indexFunctor p hp) (t.hasUniversalAlong adj)
      (s.hasUniversalAlong adj') (point_hom_ext _ _)
      (congrArg (fun f => AsSmall.up.map (AugmentedSimplexCategory.inclusion.map f))
        (SimplexCategory.δ_comp_δ (i := (0 : Fin (n + 2))) (j := Fin.last (n + 1)) (Fin.zero_le _)))
      (square_of_forall (Q := fun f u v g =>
        (indexFunctor p).PreservesUniversalAlong f u v g) hQ n)
    rw [← ofHom_const_last_succ] at hpaste
    rw [show fromPoint.{u} (n + 1) =
      fromPoint.{u} n ≫ ofHom (SimplexCategory.δ (0 : Fin (n + 2))) from point_hom_ext _ _]
    exact hpaste

end AugDelta

end InfinityCat
