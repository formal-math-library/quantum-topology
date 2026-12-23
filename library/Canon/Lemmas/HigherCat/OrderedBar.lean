import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.DiscreteComplete
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# The ordered bar construction

A partially ordered commutative monoid `P`, such as the natural numbers with addition, is a
symmetric monoidal category: its objects are the elements of `P`, there is one arrow `p ⟶ q`
when `p ≤ q`, and the tensor product is the addition. Its only isomorphisms are identities.

The k-fold delooping of this monoidal category is presented here as a (k+1)-uple simplicial
space with discrete levels. Its first `k` directions are those of the k-fold bar construction of
the monoid `P`, and its last direction is the nerve of the partial order: a multi-simplex of
shape `(m_1, …, m_k, n)` is a chain `x_0 ≤ ⋯ ≤ x_n` of labellings of the grid `m_1 × ⋯ × m_k` by
elements of `P`, ordered label by label.

## Main definitions and results

* `HigherCat.orderedBar k P`: the ordered bar construction.
* `HigherCat.orderedBar_slice_last`: its slices in the last direction are nerves of partial
  orders.
* `HigherCat.orderedBar_freeze_castSucc_iso`: behind a `0` at one of the first `k` places it is
  the constant diagram at the point.
* `HigherCat.orderedBar_satisfiesCSS_last`: it is complete in its last direction.
* `HigherCat.orderedBarSliceCubeIso`: its levels `(1, …, 1, •)` form the nerve of `P`.
* `HigherCat.orderedBar_isNFoldSegal`: it is a (k+1)-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- Two functors into a preorder that agree on objects are equal. -/
theorem functor_ext_of_preorder {C : Type*} [Category C] {Q : Type*} [Preorder Q]
    {F G : C ⥤ Q} (h : ∀ x, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The nerves of isomorphic preorders are isomorphic. -/
def nerveIsoOfOrderIso {Q R : Type u} [Preorder Q] [Preorder R] (e : Q ≃o R) :
    nerve Q ≅ nerve R where
  hom := nerveMap e.monotone.functor
  inv := nerveMap e.symm.monotone.functor
  hom_inv_id := by
    ext l c t
    exact e.symm_apply_apply (c.obj t)
  inv_hom_id := by
    ext l c t
    exact e.apply_symm_apply (c.obj t)

/-! ### Index bookkeeping -/

section Index

variable {k : ℕ}

/-- Forgetting the last entry after inserting a simplex at the last place gives back the
remaining entries. -/
theorem sliceFunctor_last_comp_initFunctor (x : Fin (k + 1) → SimplexCategory) :
    sliceFunctor (Fin.last k) x ⋙ initFunctor k =
      (Functor.const SimplexCategory).obj ((initFunctor k).obj x) := by
  refine Functor.pi_ext _ _ fun j => ?_
  show (if j.castSucc = Fin.last k then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (x j.castSucc)) = _
  rw [if_neg (Fin.castSucc_lt_last j).ne]
  rfl

/-- Forgetting the last entry commutes with inserting a simplex at an earlier place. -/
theorem sliceFunctor_castSucc_comp_initFunctor (i : Fin k) (x : Fin (k + 1) → SimplexCategory) :
    sliceFunctor i.castSucc x ⋙ initFunctor k = sliceFunctor i ((initFunctor k).obj x) := by
  refine Functor.pi_ext _ _ fun j => ?_
  show (if j.castSucc = i.castSucc then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (x j.castSucc)) =
      if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (x j.castSucc)
  simp only [Fin.castSucc_inj]

/-- The last entry after inserting a simplex at an earlier place is the old last entry. -/
theorem sliceFunctor_castSucc_comp_eval (i : Fin k) (x : Fin (k + 1) → SimplexCategory) :
    sliceFunctor i.castSucc x ⋙ Pi.eval (fun _ : Fin (k + 1) => SimplexCategory) (Fin.last k) =
      (Functor.const SimplexCategory).obj (x (Fin.last k)) := by
  show (if Fin.last k = i.castSucc then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (x (Fin.last k))) = _
  rw [if_neg (Fin.castSucc_lt_last i).ne']

/-- The last entry after inserting a simplex at the last place is that simplex. -/
theorem sliceFunctor_last_comp_eval (x : Fin (k + 1) → SimplexCategory) :
    sliceFunctor (Fin.last k) x ⋙ Pi.eval (fun _ : Fin (k + 1) => SimplexCategory) (Fin.last k) =
      𝟭 SimplexCategory := by
  show (if Fin.last k = Fin.last k then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (x (Fin.last k))) = _
  rw [if_pos rfl]

/-- Freezing at the last place leaves no free index: the functor is constant. -/
theorem freezeFunctor_last (x : Fin (k + 1) → SimplexCategory) :
    freezeFunctor (Fin.last k) x = (Functor.const _).obj
      fun j => if j < Fin.last k then x j else ⦋0⦌ := by
  refine Functor.pi_ext _ _ fun j => ?_
  show (if j < Fin.last k then (Functor.const _).obj (x j)
    else if j = Fin.last k then (Functor.const _).obj ⦋0⦌
    else Pi.eval (fun _ : Fin (k + 1) => SimplexCategory) j) =
      (Functor.const _).obj (if j < Fin.last k then x j else ⦋0⦌)
  by_cases h : j < Fin.last k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_pos (Fin.eq_last_of_not_lt h)]

/-- Behind a `0` at the last place, every (k+1)-uple simplicial space is essentially constant:
no index is left to vary. -/
theorem isEssentiallyConstant_freeze_last (X : NUpleSimplicialSpace.{u} (k + 1))
    (x : Fin (k + 1) → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor (Fin.last k) x).op ⋙ X) := by
  rw [freezeFunctor_last]
  intro y
  show IsWeakEquivalence (X.map (𝟙 _))
  rw [X.map_id]
  exact isWeakEquivalence_id _

end Index

variable {k : ℕ} (P : Type u) [AddCommMonoid P] [PartialOrder P]

/-! ### The construction -/

/-- The multi-simplices of the bar construction of a partially ordered commutative monoid are
ordered label by label. -/
instance barSet.instPartialOrder (m : (Fin k → SimplexCategory)ᵒᵖ) :
    PartialOrder ((barSet k P).obj m) :=
  PartialOrder.lift (fun f => f.1) Subtype.val_injective

variable {P}

/-- The simplicial operators of the bar construction are monotone. -/
theorem barSet.map_monotone {m m' : (Fin k → SimplexCategory)ᵒᵖ} (θ : m ⟶ m') :
    Monotone fun f : (barSet k P).obj m => (barSet k P).map θ f :=
  fun _ _ h _ _ => h _ _

variable (k P)

/-- Chains in the bar construction, as a functor on pairs of a multi-index `m` and a simplex
`n`: the set of chains `x_0 ≤ ⋯ ≤ x_n` of multi-simplices of shape `m` of the bar construction.
A morphism of multi-indices acts on every term of a chain, and a morphism of simplices
reindexes the chain. -/
def orderedBarSet : ((Fin k → SimplexCategory) × SimplexCategory)ᵒᵖ ⥤ Type u where
  obj y := ComposableArrows ((barSet k P).obj (op y.unop.1)) y.unop.2.len
  map {y z} f := TypeCat.ofHom fun c =>
    (SimplexCategory.toCat.map f.unop.2).toFunctor ⋙ c ⋙
      (barSet.map_monotone (P := P) f.unop.1.op).functor
  map_id y := by
    ext c
    exact functor_ext_of_preorder fun t => by
      show (barSet k P).map (𝟙 _) (c.obj t) = c.obj t
      simp
  map_comp f g := by
    ext c
    exact functor_ext_of_preorder fun t => by
      show (barSet k P).map (g.unop.1 ≫ f.unop.1).op _ =
        (barSet k P).map g.unop.1.op ((barSet k P).map f.unop.1.op _)
      rw [op_comp, CategoryTheory.Functor.map_comp_apply]
      rfl

/-- The functor on multi-indices that splits off the last entry. -/
def splitLast : (Fin (k + 1) → SimplexCategory) ⥤ (Fin k → SimplexCategory) × SimplexCategory :=
  (initFunctor k).prod' (Pi.eval (fun _ : Fin (k + 1) => SimplexCategory) (Fin.last k))

/-- The ordered bar construction of a partially ordered commutative monoid `P`: the (k+1)-uple
simplicial space with discrete levels whose multi-simplices of shape `(m_1, …, m_k, n)` are the
chains `x_0 ≤ ⋯ ≤ x_n` of multi-simplices of shape `(m_1, …, m_k)` of the k-fold bar
construction of `P`. -/
def orderedBar : NUpleSimplicialSpace.{u} (k + 1) :=
  (splitLast k).op ⋙ orderedBarSet k P ⋙ discrete

variable {k}

/-! ### The last direction: the nerve of the order -/

/-- The slices of the ordered bar construction in its last direction are nerves of partial
orders, with discrete levels: the slice at `x` is the nerve of the multi-simplices of shape
`(x_1, …, x_k)` of the bar construction, ordered label by label. -/
theorem orderedBar_slice_last (x : Fin (k + 1) → SimplexCategory) :
    (orderedBar k P).slice (Fin.last k) x =
      nerve ((barSet k P).obj (op ((initFunctor k).obj x))) ⋙ discrete := by
  have e₁ : sliceFunctor (Fin.last k) x ⋙ splitLast k =
      ((Functor.const SimplexCategory).obj ((initFunctor k).obj x)).prod'
        (𝟭 SimplexCategory) := by
    show (sliceFunctor (Fin.last k) x ⋙ initFunctor k).prod'
      (sliceFunctor (Fin.last k) x ⋙ Pi.eval _ (Fin.last k)) = _
    rw [sliceFunctor_last_comp_initFunctor, sliceFunctor_last_comp_eval]
  have e₂ : (((Functor.const SimplexCategory).obj ((initFunctor k).obj x)).prod'
      (𝟭 SimplexCategory)).op ⋙ orderedBarSet k P =
        nerve ((barSet k P).obj (op ((initFunctor k).obj x))) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun l l' g => ?_
    show _ = 𝟙 _ ≫ (nerve ((barSet k P).obj (op ((initFunctor k).obj x)))).map g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    ext c
    exact functor_ext_of_preorder fun t => by
      show (barSet k P).map (𝟙 _) (c.obj _) = c.obj _
      simp
  show ((sliceFunctor (Fin.last k) x ⋙ splitLast k).op ⋙ orderedBarSet k P) ⋙ discrete = _
  rw [e₁, e₂]

/-- The ordered bar construction is complete in its last direction: a partial order has no
invertible arrows besides its identities. -/
theorem orderedBar_satisfiesCSS_last : SatisfiesCSS (orderedBar k P) (Fin.last k) := by
  intro x
  rw [orderedBar_slice_last]
  exact isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder _

/-- The levels of the ordered bar construction are Kan complexes. -/
theorem orderedBar_kanComplex (x : Fin (k + 1) → SimplexCategory) :
    SSet.KanComplex ((orderedBar k P).obj (op x)) :=
  discrete_kanComplex _

/-- The labellings of the unit cube, ordered label by label, are the elements of `P` with their
order. -/
def barSet.cubeOrderIso : (barSet k P).obj (op fun _ => ⦋1⦌) ≃o P where
  toEquiv := barSet.cubeEquiv P
  map_rel_iff' {f g} := by
    constructor
    · intro h p q
      have hf := (barSet.cubeEquiv (k := k) P).left_inv f
      have hg := (barSet.cubeEquiv (k := k) P).left_inv g
      rw [← hf, ← hg]
      show (if ∀ i, p i < q i then _ else 0) ≤ (if ∀ i, p i < q i then _ else 0)
      split
      · exact h
      · exact le_rfl
    · intro h
      exact h _ _

/-- The Segal space underlying the ordered bar construction, made of its levels `(1, …, 1, •)`,
is the nerve of the partial order `P`. -/
def orderedBarSliceCubeIso :
    (orderedBar k P).slice (Fin.last k) (fun _ => ⦋1⦌) ≅ nerve P ⋙ discrete :=
  eqToIso (orderedBar_slice_last P _) ≪≫
    Functor.isoWhiskerRight (nerveIsoOfOrderIso (barSet.cubeOrderIso P)) discrete

/-- A level of the ordered bar construction with a `1` at each of its first `k` places is weakly
contractible only when `P` has at most one element: it contains the constant chains in `P`. -/
theorem subsingleton_of_isWeakEquivalence_toUnit_orderedBar {x : Fin (k + 1) → SimplexCategory}
    (hx : ∀ i : Fin k, x i.castSucc = ⦋1⦌)
    (h : IsWeakEquivalence (toUnit ((orderedBar k P).obj (op x)))) : Subsingleton P := by
  have e : (initFunctor k).obj x = fun _ => ⦋1⦌ := funext hx
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 h
  have hQ : ∀ a b : (barSet k P).obj (op ((initFunctor k).obj x)), a = b := fun a b =>
    congrArg (fun c : ComposableArrows _ _ => c.obj 0)
      ((u.uniq ((Functor.const _).obj a)).trans (u.uniq ((Functor.const _).obj b)).symm)
  rw [e] at hQ
  exact ⟨fun a b => (barSet.cubeEquiv (k := k) P).symm.injective (hQ _ _)⟩

/-! ### Behind a `0` in a bar direction -/

/-- Two chains of multi-simplices of a shape with a `0` are equal: every term is the zero
labelling. -/
theorem orderedBarSet.eq_of_len_eq_zero {m : Fin k → SimplexCategory} {i : Fin k}
    (h : (m i).len = 0) (n : SimplexCategory) (c c' : (orderedBarSet k P).obj (op (m, n))) :
    c = c' :=
  functor_ext_of_preorder fun _ =>
    (barSet.eq_zero_of_len_eq_zero h _).trans (barSet.eq_zero_of_len_eq_zero h _).symm

/-- The chains of multi-simplices of a shape with a `0` form a one-point set. -/
def orderedBarSet.equivPUnit {m : Fin k → SimplexCategory} {i : Fin k} (h : (m i).len = 0)
    (n : SimplexCategory) : (orderedBarSet k P).obj (op (m, n)) ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := (Functor.const _).obj (barSet.zero P m)
  left_inv _ := orderedBarSet.eq_of_len_eq_zero P h n _ _
  right_inv _ := rfl

/-- Behind a `0` at one of its first `k` places, the ordered bar construction is the constant
diagram at the point. -/
def orderedBar_freeze_castSucc_iso (i : Fin k) (x : Fin (k + 1) → SimplexCategory) :
    (freezeFunctor i.castSucc x).op ⋙ orderedBar k P ≅
      NUpleSimplicialSpace.const (k + 1) ((SimplicialObject.const (Type u)).obj PUnit) :=
  NatIso.ofComponents
    (fun y => discrete.mapIso (Equiv.toIso (orderedBarSet.equivPUnit P (i := i)
      (freezeFunctor_len_self i.castSucc x y.unop) _)))
    (fun f => by
      ext n x
      rfl)

/-- A level of the ordered bar construction with a `0` at one of its first `k` places is weakly
contractible. -/
theorem isWeakEquivalence_toUnit_orderedBar {x : Fin (k + 1) → SimplexCategory} {i : Fin k}
    (h : (x i.castSucc).len = 0) : IsWeakEquivalence (toUnit ((orderedBar k P).obj (op x))) :=
  (isWeakEquivalence_toUnit_discrete_iff _).2
    ⟨(orderedBarSet.equivPUnit P (i := i) h _).unique⟩

/-- Behind a `0` at one of its first `k` places, the ordered bar construction is essentially
constant. -/
theorem orderedBar_isEssentiallyConstant_freeze_castSucc (i : Fin k)
    (x : Fin (k + 1) → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i.castSucc x).op ⋙ orderedBar k P) := by
  intro y
  refine (isWeakEquivalence_discrete_map_iff _).2 ⟨fun a b _ => ?_, fun b =>
    ⟨(orderedBarSet.equivPUnit P (i := i)
      (freezeFunctor_len_self i.castSucc x (zeroIndex _)) _).symm PUnit.unit, ?_⟩⟩
  · exact orderedBarSet.eq_of_len_eq_zero P (i := i)
      (freezeFunctor_len_self i.castSucc x (zeroIndex _)) _ a b
  · exact orderedBarSet.eq_of_len_eq_zero P (i := i)
      (freezeFunctor_len_self i.castSucc x y) _ _ b

/-! ### The Segal conditions -/

variable {P} [IsOrderedAddMonoid P]

/-- The order of the bar construction is detected on the two parts of a grid. Let `m₁` and `m₂`
be two grids that sit in the grid `m` as the parts below and above the height `a` in direction
`i`. If the restrictions of `x` to both parts are at most those of `x'`, then `x ≤ x'`. -/
theorem barSet.le_of_map_le {m m₁ m₂ : Fin k → SimplexCategory} (ι₁ : m₁ ⟶ m)
    (ι₂ : m₂ ⟶ m) (i : Fin k) (a : ℕ)
    (h₁ : ∀ (j : Fin k) (x : Fin ((m₁ j).len + 1)), ((ι₁ j).toOrderHom x : ℕ) = x)
    (h₂ : ∀ (j : Fin k) (x : Fin ((m₂ j).len + 1)),
      ((ι₂ j).toOrderHom x : ℕ) = x + if j = i then a else 0)
    (hl₁ : ∀ j : Fin k, (m₁ j).len = if j = i then a else (m j).len)
    (hl₂ : ∀ j : Fin k, (m₂ j).len + (if j = i then a else 0) = (m j).len)
    {x x' : (barSet k P).obj (op m)}
    (hx₁ : (barSet k P).map ι₁.op x ≤ (barSet k P).map ι₁.op x')
    (hx₂ : (barSet k P).map ι₂.op x ≤ (barSet k P).map ι₂.op x') : x ≤ x' := by
  intro p q
  show x.1 p q ≤ x'.1 p q
  rw [barSet.apply_eq_add ι₁ ι₂ i a h₁ h₂ hl₁ hl₂ x p q,
    barSet.apply_eq_add ι₁ ι₂ i a h₁ h₂ hl₁ hl₂ x' p q]
  exact add_le_add (hx₁ _ _) (hx₂ _ _)

variable (P)

/-- In each of the first `k` directions, the chains of the ordered bar construction form a
strict Segal simplicial set: chains of `a`-simplices and of `b`-simplices glue, term by term, to
exactly one chain of `(a + b)`-simplices. -/
theorem orderedBarSet_slice_isStrictSegal (i : Fin k) (m : Fin k → SimplexCategory)
    (n : SimplexCategory) :
    SSet.IsStrictSegal (((sliceFunctor i m).prod' ((Functor.const SimplexCategory).obj n)).op ⋙
      orderedBarSet k P : SSet.{u}) := by
  rw [isStrictSegal_iff_forall_isPullback]
  intro a b
  rw [isPullback_glue_iff]
  intro y z _
  have hex : ∀ t : Fin (n.len + 1),
      ∃ w : (barSet k P).obj (op ((sliceFunctor i m).obj ⦋a + b⦌)),
        (barSet k P).map ((sliceFunctor i m).map
          (SimplexCategory.subinterval (n := a + b) 0 a (by omega))).op w = y.obj t ∧
        (barSet k P).map ((sliceFunctor i m).map
          (SimplexCategory.subinterval (n := a + b) a b le_rfl)).op w = z.obj t :=
    fun t => (barSet_slice_existsUnique_glue P i m a b (y.obj t) (z.obj t)).exists
  choose g hg using hex
  have hmono : Monotone g := fun t t' h =>
    barSet.le_of_map_le _ _ i a (sliceFunctor_map_front_val i m a b)
      (sliceFunctor_map_back_val i m a b) (sliceFunctor_len_front i m a b)
      (sliceFunctor_len_back i m a b)
      (((hg t).1.trans_le (y.map (homOfLE h)).le).trans (hg t').1.ge)
      (((hg t).2.trans_le (z.map (homOfLE h)).le).trans (hg t').2.ge)
  refine ⟨hmono.functor, ⟨?_, ?_⟩, fun x' hx' => ?_⟩
  · exact functor_ext_of_preorder fun t => (hg t).1
  · exact functor_ext_of_preorder fun t => (hg t).2
  · exact functor_ext_of_preorder fun t =>
      (barSet_slice_existsUnique_glue P i m a b (y.obj t) (z.obj t)).unique
        ⟨congrArg (fun c : ComposableArrows _ _ => c.obj t) hx'.1,
          congrArg (fun c : ComposableArrows _ _ => c.obj t) hx'.2⟩ (hg t)

/-- The slices of the ordered bar construction in its first `k` directions are Segal spaces. -/
theorem orderedBar_slice_castSucc_isSegalSpace (i : Fin k) (x : Fin (k + 1) → SimplexCategory) :
    IsSegalSpace ((orderedBar k P).slice i.castSucc x) := by
  have e : sliceFunctor i.castSucc x ⋙ splitLast k =
      (sliceFunctor i ((initFunctor k).obj x)).prod'
        ((Functor.const SimplexCategory).obj (x (Fin.last k))) := by
    show (sliceFunctor i.castSucc x ⋙ initFunctor k).prod'
      (sliceFunctor i.castSucc x ⋙ Pi.eval _ (Fin.last k)) = _
    rw [sliceFunctor_castSucc_comp_initFunctor, sliceFunctor_castSucc_comp_eval]
  show IsSegalSpace
    (((sliceFunctor i.castSucc x ⋙ splitLast k).op ⋙ orderedBarSet k P) ⋙ discrete)
  rw [e]
  have := orderedBarSet_slice_isStrictSegal P i ((initFunctor k).obj x) (x (Fin.last k))
  exact isSegalSpace_comp_discrete_of_isStrictSegal _

/-- The ordered bar construction satisfies the Segal condition in each of its directions. -/
theorem orderedBar_isNUpleSegal : IsNUpleSegal (orderedBar k P) := by
  intro i x
  induction i using Fin.lastCases with
  | last =>
    rw [orderedBar_slice_last]
    exact isSegalSpace_comp_discrete_of_isStrictSegal _
  | cast i => exact orderedBar_slice_castSucc_isSegalSpace P i x

/-- The ordered bar construction is a (k+1)-fold Segal space. -/
theorem orderedBar_isNFoldSegal : IsNFoldSegal (orderedBar k P) :=
  ⟨orderedBar_isNUpleSegal P, fun i x => by
    induction i using Fin.lastCases with
    | last => exact isEssentiallyConstant_freeze_last _ x
    | cast i => exact orderedBar_isEssentiallyConstant_freeze_castSucc P i x⟩

end HigherCat
