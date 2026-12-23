import Canon.Lemmas.InfinityCat.ChainCocycle
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Sections of a diagram of simplicial groups from two-cocycles

Let a diagram `P` of simplicial abelian groups receive from a diagram `M` of abelian groups, in
every dimension and naturally, a map for each pair of vertices, alternating, summing to zero over
one of the vertices and moving to the sum over the lifts of a pair.  A normalised two-cocycle with
values in `M` then gives a compatible family in `P`, additively in the cocycle and naturally in
the category of indices.

## Main definitions

* `InfinityCat.RelativeNerve.pairValue`, `InfinityCat.RelativeNerve.pairFamily`

## Main results

* `InfinityCat.RelativeNerve.pairValue_compat`
* `InfinityCat.RelativeNerve.pairValue_comp`: naturality in the indices.
-/

universe v w u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat.RelativeNerve

open InfinityCat.Monadicity (Family)

variable {I : Type u} [SmallCategory I] {M : I ⥤ AddCommGrpCat.{v}}
  {P : I ⥤ SimplicialObject AddCommGrpCat.{u}}
  (c : ∀ ⦃x y z : I⦄, (x ⟶ y) → (y ⟶ z) → M.obj z)
  (ω : ∀ n : ℕ, Fin (n + 1) → Fin (n + 1) → ∀ i, M.obj i →+ (P.obj i).obj (op ⦋n⦌))

/-- The increasing pairs of vertices. -/
abbrev increasingPairs (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The value of the family of a cocycle on a chain. -/
def pairValue {n : ℕ} (A : ComposableArrows I n) : (P.obj (A.obj (Fin.last n))).obj (op ⦋n⦌) :=
  ∑ p ∈ increasingPairs n, ω n p.1 p.2 _ (chainValue c A 0 p.1 p.2)

variable
  (hc : ∀ ⦃x y z w : I⦄ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
    M.map h (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0)
  (hn : ∀ ⦃x y : I⦄ (f : x ⟶ y), c f (𝟙 y) = 0 ∧ c (𝟙 x) f = 0)
  (hnat : ∀ (n : ℕ) (a b : Fin (n + 1)) ⦃i j : I⦄ (f : i ⟶ j) (m : M.obj i),
    ((P.map f).app (op ⦋n⦌)).hom (ω n a b i m) = ω n a b j (M.map f m))
  (hswap : ∀ (n : ℕ) (a b : Fin (n + 1)) (i : I) (m : M.obj i), ω n a b i m = -ω n b a i m)
  (hself : ∀ (n : ℕ) (a : Fin (n + 1)) (i : I) (m : M.obj i), ω n a a i m = 0)
  (hsum : ∀ (n : ℕ) (b : Fin (n + 1)) (i : I) (m : M.obj i), ∑ a, ω n a b i m = 0)
  (hmap : ∀ {l n : ℕ} (θ : ⦋l⦌ ⟶ ⦋n⦌) (a b : Fin (n + 1)) (i : I) (m : M.obj i),
    ((P.obj i).map θ.op).hom (ω n a b i m) =
      ∑ a' ∈ Finset.univ.filter (fun j => θ.toOrderHom j = a),
        ∑ b' ∈ Finset.univ.filter (fun j => θ.toOrderHom j = b), ω l a' b' i m)

include hswap hself in
omit hc hn hnat hsum hmap in
/-- A sum over the increasing pairs of a difference of swapped terms is the sum over all. -/
theorem sum_increasingPairs_sub_swap (n : ℕ) {i : I} (g : Fin (n + 1) → M.obj i) :
    ∑ p ∈ increasingPairs n, (ω n p.1 p.2 i (g p.1) - ω n p.1 p.2 i (g p.2)) =
      ∑ a, ∑ b, ω n a b i (g a) := by
  rw [← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2), Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Eq.symm ?_)
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => ¬p.1 < p.2)
    (fun p => p.2 < p.1)]
  refine Eq.trans (congrArg (_ + ·) (Finset.sum_eq_zero fun p hp => ?_)) ((add_zero _).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    rw [le_antisymm hp.2 hp.1, hself]
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl) fun p _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact ⟨hp.not_gt, hp⟩
  · simp only [Prod.fst_swap, Prod.snd_swap]
    exact hswap n p.1 p.2 i _

include hc hn hnat hswap hself hsum hmap in
/-- **The values are compatible with the operators.** -/
theorem pairValue_compat {l n : ℕ} (A : ComposableArrows I n) (θ : ⦋l⦌ ⟶ ⦋n⦌) :
    ((P.map (A.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l)))))).app (op ⦋l⦌)).hom
        (pairValue c ω ((nerve I).map θ.op A)) =
      ((P.obj (A.obj (Fin.last n))).map θ.op).hom (pairValue c ω A) := by
  let e (i : Fin (l + 1)) : Fin (n + 1) := θ.toOrderHom i
  let Z (i j m : Fin (n + 1)) := chainValue c A i j m
  let g (a : Fin (l + 1)) := Z 0 (e 0) (e a)
  have hl : ((P.map (A.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l)))))).app
        (op ⦋l⦌)).hom (pairValue c ω ((nerve I).map θ.op A)) =
      ∑ p ∈ increasingPairs l, ω l p.1 p.2 _ (Z (e 0) (e p.1) (e p.2)) := by
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun p hp => ?_)
    refine (hnat l _ _ _ _).trans (congrArg (ω l p.1 p.2 _) ?_)
    exact map_chainValue c A θ (Fin.zero_le _) (Finset.mem_filter.1 hp).2.le
  have hz : ∀ p ∈ increasingPairs l, e p.1 = e p.2 → Z 0 (e p.1) (e p.2) = 0 := fun p _ h => by
    simp only [Z, h]
    exact chainValue_self c (fun _ _ f => (hn f).1) A _ _
  have hr : ((P.obj (A.obj (Fin.last n))).map θ.op).hom (pairValue c ω A) =
      ∑ p ∈ increasingPairs l, ω l p.1 p.2 _ (Z 0 (e p.1) (e p.2)) := by
    rw [← Finset.sum_filter_of_ne (p := fun p => e p.1 < e p.2) fun p hp h => lt_of_le_of_ne
      (θ.toOrderHom.monotone (Finset.mem_filter.1 hp).2.le) fun h' => h (by
        rw [hz p hp h', map_zero])]
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := Prod.map e e)
      (t := increasingPairs n)
      (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩) _)
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun q hq => ?_)
    refine (hmap θ q.1 q.2 _ _).trans ?_
    rw [← Finset.sum_product']
    refine Finset.sum_congr ?_ fun p hp => ?_
    · have hq' := (Finset.mem_filter.1 hq).2
      ext p
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h₁, h₂⟩
        have hlt : e p.1 < e p.2 := by
          simp only [e, h₁, h₂]
          exact hq'
        exact ⟨⟨lt_of_not_ge fun h => hlt.not_ge (θ.toOrderHom.monotone h), hlt⟩,
          Prod.ext h₁ h₂⟩
      · rintro ⟨-, h⟩
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · simp only [Finset.mem_filter] at hp
      rw [← hp.2]
      rfl
  have hg : ∑ p ∈ increasingPairs l, (ω l p.1 p.2 _ (g p.1) - ω l p.1 p.2 _ (g p.2)) = 0 := by
    refine (sum_increasingPairs_sub_swap ω hswap hself l g).trans
      (Finset.sum_eq_zero fun a _ => ?_)
    rw [Finset.sum_congr rfl fun b _ => hswap l a b _ _, Finset.sum_neg_distrib, hsum, neg_zero]
  rw [hl, hr, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [show Z (e 0) (e p.1) (e p.2) = g p.1 - g p.2 + Z 0 (e p.1) (e p.2) from
    chainValue_eq c hc A (Fin.zero_le _) (θ.toOrderHom.monotone (Fin.zero_le _))
      (θ.toOrderHom.monotone (Finset.mem_filter.1 hp).2.le),
    map_add, map_sub, add_sub_cancel_right]

/-- **The family of a cocycle.** -/
def pairFamily :
    Family (𝟙 (nerve I)) (P ⋙ (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})) where
  val _ A := pairValue c ω A
  compat {n m} θ A := by
    refine Eq.trans ?_ (pairValue_compat c ω hc hn hnat hswap hself hsum hmap A θ)
    exact congrArg (fun f => ((P.map f).app (op m)).hom (pairValue c ω ((nerve I).map θ.op A)))
      (Category.id_comp _)

omit hc hn hnat hswap hself hsum hmap in
/-- **Naturality in the indices**: along a functor the values are those of the pulled back
cocycle. -/
theorem pairValue_comp {J : Type u} [SmallCategory J] (L : J ⥤ I) {n : ℕ}
    (A : ComposableArrows J n) :
    pairValue (P := L ⋙ P) (M := L ⋙ M) (fun _ _ _ f g => c (L.map f) (L.map g))
        (fun m a b j => ω m a b (L.obj j)) A =
      pairValue c ω (A ⋙ L) := by
  refine Finset.sum_congr rfl fun p hp => congrArg (ω n p.1 p.2 _) ?_
  rw [chainValue_of_le _ _ (Fin.zero_le _) (Finset.mem_filter.1 hp).2.le,
    chainValue_of_le _ _ (Fin.zero_le _) (Finset.mem_filter.1 hp).2.le]
  rfl

end InfinityCat.RelativeNerve

end
