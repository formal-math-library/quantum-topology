import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.InfinityCat.CompPred
import Canon.Lemmas.InfinityCat.TruthValuesRestriction

/-!
# The uple space of chains of composite monotone predicates

Restriction of composite monotone predicates on boxes along the morphisms of `Δⁿ`, and the
`(n + 1)`-uple simplicial space with discrete levels whose level at `(I, [m])` is the set of
chains `P₀ ≤ … ≤ Pₘ` of composite monotone predicates on the boxes of `I`.  Its structure maps
restrict the predicates along the morphisms of `Δⁿ` and compose the chains with the morphisms
of the simplex category.  It is the candidate for the uple space of composite algebras of the
truth values with `n` compatible tensor products.

## Main definitions

* `PropFam.CompPred.restrict`: restriction of composite monotone predicates along a morphism.
* `PropFam.chainSet`, `PropFam.chainType`: the functor of chains of composite monotone
  predicates, on pairs `(I, [m])` and on objects of the `(n + 1)`-fold product.
* `PropFam.chainSetEquiv`, `PropFam.chainEquiv`: the chains at a level are the monotone
  families of predicates.
* `PropFam.chainSpace`: the uple space with these discrete levels.
* `PropFam.chainSlice`: the simplicial set of chains in one of the first `n` directions.

## Main results

* `PropFam.chainSetEquiv_map`, `PropFam.chainEquiv_map`: the structure maps in terms of
  monotone families.
* `PropFam.chainSpace_slice_last`: the slices in the last direction are nerves of partial
  orders.
* `PropFam.chainSpace_satisfiesCSS_last`: the uple space is complete in its last direction.
* `PropFam.chainSpace_slice_castSucc`: the slices in the other directions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace InfinityCat

namespace PropFam

variable {n : ℕ}

namespace CompPred

variable {I I' I'' : Fin n → SimplexCategory}

/-- Restriction of composite monotone predicates along a morphism `g` from `I` to `I'`: the
restricted predicate holds at a box of `I` if the given predicate holds at its image under
`g`. -/
def restrict (g : DeltaN.of.{u} I ⟶ DeltaN.of I') : CompPred.{u} n I' →o CompPred.{u} n I where
  toFun P :=
    ⟨fun ξ => P.1 (ξ ≫ g), fun _ _ h hξ => P.mono (DeltaN.boxLE_comp h g) hξ, fun ξ hξ => by
      obtain ⟨a, c, hc⟩ := P.exists_actCell hξ
      obtain ⟨c', hc'⟩ := DeltaN.exists_cell_padded_boxLE g ξ a c
      exact ⟨DeltaN.ActCell.padded ξ, c', P.mono hc' hc⟩⟩
  monotone' _ _ h ξ hξ := h (ξ ≫ g) hξ

/-- The restricted predicate holds at a box exactly when the predicate holds at its image. -/
theorem restrict_apply (g : DeltaN.of.{u} I ⟶ DeltaN.of I') (P : CompPred.{u} n I')
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) : (restrict g P).1 ξ ↔ P.1 (ξ ≫ g) :=
  Iff.rfl

/-- Restriction along an identity is the identity. -/
theorem restrict_id (P : CompPred.{u} n I) : restrict (𝟙 (DeltaN.of.{u} I)) P = P :=
  ext fun ξ => by rw [restrict_apply, Category.comp_id]

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp (g : DeltaN.of.{u} I ⟶ DeltaN.of I')
    (g' : DeltaN.of.{u} I' ⟶ DeltaN.of I'') (P : CompPred.{u} n I'') :
    restrict (g ≫ g') P = restrict g (restrict g' P) :=
  ext fun ξ => by rw [restrict_apply, restrict_apply, restrict_apply, Category.assoc]

end CompPred

/-- The partially ordered set of composite monotone predicates on the boxes of `I`, lifted to
the universe `u` of the simplicial sets. -/
def CompPredLift (n : ℕ) (I : Fin n → SimplexCategory) : Type u :=
  ULift.{u} (CompPred.{u} n I)

namespace CompPredLift

variable {I I' : Fin n → SimplexCategory}

/-- The lifted predicates are ordered as the predicates are. -/
instance partialOrder : PartialOrder (CompPredLift.{u} n I) :=
  PartialOrder.lift ULift.down ULift.down_injective

/-- Restriction of lifted composite monotone predicates along a morphism. -/
def restrict (g : DeltaN.of.{u} I ⟶ DeltaN.of I') :
    CompPredLift.{u} n I' →o CompPredLift.{u} n I where
  toFun P := ULift.up (CompPred.restrict g P.down)
  monotone' _ _ h := (CompPred.restrict g).monotone h

end CompPredLift

/-- Chains of composite monotone predicates, as a functor on pairs of an object `I` of the
`n`-fold product of the simplex category and a simplex `[m]`: the set of chains
`P₀ ≤ … ≤ Pₘ` of composite monotone predicates on the boxes of `I`.  A morphism of the first
entries restricts every term of a chain, and a morphism of simplices reindexes the chain. -/
def chainSet (n : ℕ) : ((Fin n → SimplexCategory) × SimplexCategory)ᵒᵖ ⥤ Type u where
  obj y := (nerve (CompPredLift.{u} n y.unop.1)).obj (op y.unop.2)
  map f := ↾fun c => (nerveMap (CompPredLift.restrict
    ((DeltaN.lift.{u} n).map f.unop.1)).monotone.functor).app _
      ((nerve _).map f.unop.2.op c)
  map_id y := by
    ext c : 3
    exact nerve.ext_of_isThin (funext fun _ => ULift.ext _ _ (CompPred.restrict_id _))
  map_comp f g := by
    ext c : 3
    exact nerve.ext_of_isThin (funext fun _ => ULift.ext _ _ (CompPred.restrict_comp _ _ _))

/-- The chains of composite monotone predicates on the boxes of `I` indexed by `[m]` are the
monotone families `P₀ ≤ … ≤ Pₘ` of composite monotone predicates on the boxes of `I`. -/
def chainSetEquiv (I : Fin n → SimplexCategory) (m : SimplexCategory) :
    (chainSet.{u} n).obj (op (I, m)) ≃ (Fin (m.len + 1) →o CompPred.{u} n I) where
  toFun c := ⟨fun r => (c.obj r).down, fun _ _ h => (c.map (homOfLE h)).le⟩
  invFun P := (show Monotone fun r => (ULift.up (P r) : CompPredLift.{u} n I) from
    fun _ _ h => P.monotone h).functor
  left_inv _ := nerve.ext_of_isThin rfl
  right_inv _ := rfl

/-- The structure maps of the chains of composite monotone predicates: the term number `r` of
the image of a chain under a pair of a morphism `g` of `Δⁿ` and a morphism `φ` of simplices is
the restriction along `g` of the term of the chain whose number is the image of `r` under
`φ`. -/
theorem chainSetEquiv_map {I I' : Fin n → SimplexCategory} {m m' : SimplexCategory}
    (f : (I', m') ⟶ (I, m)) (c : (chainSet.{u} n).obj (op (I, m))) (r : Fin (m'.len + 1)) :
    chainSetEquiv I' m' ((chainSet n).map f.op c) r =
      CompPred.restrict ((DeltaN.lift.{u} n).map f.1) (chainSetEquiv I m c (f.2.toOrderHom r)) :=
  rfl

/-- The functor of chains of composite monotone predicates: its value at `(I, [m])`, where
`[m]` is the last entry and `I` consists of the others, is the set of chains `P₀ ≤ … ≤ Pₘ` of
composite monotone predicates on the boxes of `I`, and a morphism acts by composition with its
last component and restriction along its other components. -/
def chainType (n : ℕ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (splitLast n).op ⋙ chainSet.{u} n

/-- The chains of composite monotone predicates at the level `(I, [m])` are the monotone
families `P₀ ≤ … ≤ Pₘ` of composite monotone predicates on the boxes of `I`. -/
def chainEquiv (K : Fin (n + 1) → SimplexCategory) :
    (chainType.{u} n).obj (op K) ≃
      (Fin ((K (Fin.last n)).len + 1) →o CompPred.{u} n ((initFunctor n).obj K)) :=
  chainSetEquiv ((initFunctor n).obj K) (K (Fin.last n))

/-- The structure maps of the functor of chains: the term number `r` of the image of a chain
under a morphism `f` is the restriction, along the first `n` components of `f`, of the term of
the chain whose number is the image of `r` under the last component. -/
theorem chainEquiv_map {K K' : Fin (n + 1) → SimplexCategory} (f : K' ⟶ K)
    (c : (chainType.{u} n).obj (op K)) (r : Fin ((K' (Fin.last n)).len + 1)) :
    chainEquiv K' ((chainType n).map f.op c) r =
      CompPred.restrict ((DeltaN.lift.{u} n).map ((initFunctor n).map f))
        (chainEquiv K c ((f (Fin.last n)).toOrderHom r)) :=
  rfl

/-- The `(n + 1)`-uple simplicial space of chains of composite monotone predicates: its level
at `(I, [m])` is the discrete simplicial set of chains `P₀ ≤ … ≤ Pₘ` of composite monotone
predicates on the boxes of `I`. -/
def chainSpace (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) :=
  chainType.{u} n ⋙ discrete

/-! ### The last direction: the nerve of the order -/

/-- The slices of the uple space of chains in its last direction are nerves of partial orders,
with discrete levels: the slice at `K` is the nerve of the composite monotone predicates on the
boxes of the first `n` entries of `K`. -/
theorem chainSpace_slice_last (K : Fin (n + 1) → SimplexCategory) :
    (chainSpace.{u} n).slice (Fin.last n) K =
      nerve (CompPredLift.{u} n ((initFunctor n).obj K)) ⋙ discrete := by
  have e₁ : sliceFunctor (Fin.last n) K ⋙ splitLast n =
      ((Functor.const SimplexCategory).obj ((initFunctor n).obj K)).prod'
        (𝟭 SimplexCategory) := by
    show (sliceFunctor (Fin.last n) K ⋙ initFunctor n).prod'
      (sliceFunctor (Fin.last n) K ⋙ Pi.eval _ (Fin.last n)) = _
    rw [sliceFunctor_last_comp_initFunctor, sliceFunctor_last_comp_eval]
  have e₂ : (((Functor.const SimplexCategory).obj ((initFunctor n).obj K)).prod'
      (𝟭 SimplexCategory)).op ⋙ chainSet.{u} n =
        nerve (CompPredLift.{u} n ((initFunctor n).obj K)) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun l l' g => ?_
    show _ = 𝟙 _ ≫ (nerve (CompPredLift.{u} n ((initFunctor n).obj K))).map g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    ext c : 3
    exact nerve.ext_of_isThin (funext fun _ => ULift.ext _ _ (CompPred.restrict_id _))
  show ((sliceFunctor (Fin.last n) K ⋙ splitLast n).op ⋙ chainSet.{u} n) ⋙ discrete = _
  rw [e₁, e₂]

/-- The slices of the uple space of chains in its last direction are complete Segal spaces: a
partial order has no invertible arrows besides its identities. -/
theorem isCompleteSegalSpace_chainSpace_slice_last (K : Fin (n + 1) → SimplexCategory) :
    IsCompleteSegalSpace ((chainSpace.{u} n).slice (Fin.last n) K) := by
  rw [chainSpace_slice_last]
  exact isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder _

/-- The uple space of chains is complete in its last direction. -/
theorem chainSpace_satisfiesCSS_last : SatisfiesCSS (chainSpace.{u} n) (Fin.last n) :=
  fun _ => isCompleteSegalSpace_chainSpace_slice_last _

/-! ### The other directions -/

/-- The simplicial set of chains indexed by `[m]` of composite monotone predicates on the boxes
of the objects obtained from `I` by letting the entry at the place `i` vary. -/
def chainSlice (i : Fin n) (I : Fin n → SimplexCategory) (m : SimplexCategory) : SSet.{u} :=
  ((sliceFunctor i I).prod' ((Functor.const SimplexCategory).obj m)).op ⋙ chainSet.{u} n

/-- The slices of the uple space of chains in a direction other than the last one: the slice
at `K` in the direction `i` consists of the chains, indexed by the last entry of `K`, on the
objects obtained from the first `n` entries of `K` by letting the entry at the place `i`
vary. -/
theorem chainSpace_slice_castSucc (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
    (chainSpace.{u} n).slice i.castSucc K =
      chainSlice.{u} i ((initFunctor n).obj K) (K (Fin.last n)) ⋙ discrete := by
  show ((sliceFunctor i.castSucc K ⋙ initFunctor n).prod'
    (sliceFunctor i.castSucc K ⋙ Pi.eval _ (Fin.last n))).op ⋙ chainSet.{u} n ⋙ discrete = _
  rw [sliceFunctor_castSucc_comp_initFunctor, sliceFunctor_castSucc_comp_eval]
  rfl

end PropFam

end InfinityCat
