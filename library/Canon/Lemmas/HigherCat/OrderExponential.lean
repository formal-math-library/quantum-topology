import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.OneFoldSegal

/-!
# The exponential law for nerves of partially ordered sets

The nerve of a partially ordered set `P`, with discrete levels, is a complete Segal space
`N(P)`, hence an (∞,1)-category.  For two partially ordered sets `P` and `R`, the monotone maps
from `P` to `R` form a partially ordered set `P →o R` under the pointwise order, and the
evaluation is a map of simplicial spaces `N(P →o R) × N(P) ⟶ N(R)`.  This file proves that
composition with the evaluation is a bijection from the maps `E ⟶ N(P →o R)` to the maps
`E × N(P) ⟶ N(R)`, for every simplicial space `E`, and the same for the isomorphism classes of
functors when `E` is an (∞,1)-category.

## Main results

* `HigherCat.bijective_whiskerRight_comp_orderEval`: the strict exponential law.
* `HigherCat.InftyNCat.bijective_hoProdRight_map_comp_orderEval`: the exponential law in the
  homotopy category of (∞,1)-categories.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-! ### Maps into discrete simplicial sets -/

section DiscreteMaps

variable {K : SSet.{u}} {S T U : Type u}

/-- The constant map to a discrete simplicial set. -/
def discreteConst (K : SSet.{u}) (s : S) : K ⟶ discrete.obj S where
  app _ := ↾fun _ => s
  naturality _ _ _ := rfl

/-- The map of discrete simplicial sets given by a function of two variables. -/
def discreteMap₂ (f : S → T → U) : discrete.obj S ⊗ discrete.obj T ⟶ discrete.obj U where
  app _ := ↾fun p : S × T => f p.1 p.2
  naturality _ _ _ := rfl

end DiscreteMaps

/-! ### The nerve of a partially ordered set as a 1-uple simplicial space -/

section Order

open NUpleSimplicialSpace

variable (P R : Type u) [Preorder P] [Preorder R]

/-- The nerve of a preorder, with discrete levels, as a 1-uple simplicial space. -/
abbrev orderNUple : NUpleSimplicialSpace.{u} 1 :=
  ofSimplicial.obj (orderSpace P)

/-- The levels of the nerve of a preorder are discrete, so the nerve is the 1-uple simplicial
space of the connected components of its levels. -/
instance isIso_toComponents_app_orderNUple :
    IsIso ((toComponents 1).app (orderNUple P)) :=
  isIso_toComponents_app _ fun _ => isIso_toComponentsSSet_app_discrete _

/-- The evaluation of a chain of monotone maps on a chain: the chain of the values. -/
def orderEvalChain {l : ℕ} (d : Fin (l + 1) →o (P →o R)) (c : Fin (l + 1) →o P) :
    Fin (l + 1) →o R where
  toFun i := d i (c i)
  monotone' _ _ h := ((d.monotone h) _).trans ((d _).monotone (c.monotone h))

/-- The evaluation `N(P →o R) × N(P) ⟶ N(R)` of nerves of preorders: in every level it sends a
chain of monotone maps and a chain of `P` to the chain of the values. -/
def orderEval : orderNUple (P →o R) ⊗ orderNUple P ⟶ orderNUple R where
  app k := discreteMap₂ (orderEvalChain P R (l := (k.unop 0).len))
  naturality _ _ _ := rfl

end Order

/-! ### Currying -/

section Curry

open NUpleSimplicialSpace

variable {P R : Type u} [Preorder P] [Preorder R] {E : NUpleSimplicialSpace.{u} 1}

/-- The value of a map `h : E × N(P) ⟶ N(R)` on a vertex of a level of `E` and a chain of `P`:
a chain of `R`. -/
def orderValue (h : E ⊗ orderNUple P ⟶ orderNUple R) (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (x : (E.obj k) _⦋0⦌) (c : Fin ((k.unop 0).len + 1) →o P) : Fin ((k.unop 0).len + 1) →o R :=
  (h.app k).app (op ⦋0⦌) (x, c)

/-- The values of a map `E × N(P) ⟶ N(R)` are compatible with the maps between the levels. -/
theorem orderValue_map (h : E ⊗ orderNUple P ⟶ orderNUple R)
    {k k' : (Fin 1 → SimplexCategory)ᵒᵖ} (θ : k ⟶ k') (x : (E.obj k) _⦋0⦌)
    (c : Fin ((k.unop 0).len + 1) →o P) :
    orderValue h k' ((E.map θ).app (op ⦋0⦌) x) (c.comp (θ.unop 0).toOrderHom) =
      (orderValue h k x c).comp (θ.unop 0).toOrderHom :=
  congrArg (fun t : (E ⊗ orderNUple P).obj k ⟶ (orderNUple R).obj k' =>
    t.app (op ⦋0⦌) (x, c)) (h.naturality θ)

/-- The morphism of multi-indices with one entry that picks the vertex `i`. -/
def vertexIndex (k : Fin 1 → SimplexCategory) (i : Fin ((k 0).len + 1)) : zeroIndex 1 ⟶ k :=
  fun j => Fin.cases (motive := fun j => (⦋0⦌ : SimplexCategory) ⟶ k j)
    (SimplexCategory.const ⦋0⦌ (k 0) i) (fun j' => j'.elim0) j

/-- The value at `i` of the value of `h` is its value at the vertex `i`. -/
theorem orderValue_apply (h : E ⊗ orderNUple P ⟶ orderNUple R)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) (x : (E.obj k) _⦋0⦌)
    (c : Fin ((k.unop 0).len + 1) →o P) (i : Fin ((k.unop 0).len + 1)) :
    orderValue h k x c i =
      orderValue h (op (zeroIndex 1)) ((E.map (vertexIndex k.unop i).op).app (op ⦋0⦌) x)
        (OrderHom.const _ (c i)) 0 := by
  have e := orderValue_map h (vertexIndex k.unop i).op x c
  have e' : c.comp ((vertexIndex k.unop i).op.unop 0).toOrderHom = OrderHom.const _ (c i) := by
    apply OrderHom.ext
    funext j
    rfl
  rw [e'] at e
  rw [e]
  rfl

/-- At the level `0`, the value of `h` on constant chains is monotone in the chain. -/
theorem orderValue_zero_mono (h : E ⊗ orderNUple P ⟶ orderNUple R)
    (z : (E.obj (op (zeroIndex 1))) _⦋0⦌) {p p' : P} (hp : p ≤ p') :
    orderValue h (op (zeroIndex 1)) z (OrderHom.const _ p) 0 ≤
      orderValue h (op (zeroIndex 1)) z (OrderHom.const _ p') 0 := by
  let one : Fin 1 → SimplexCategory := fun _ => ⦋1⦌
  let s : op (zeroIndex 1) ⟶ op one :=
    Quiver.Hom.op (fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 : one ⟶ zeroIndex 1)
  let d : Fin 2 → (op one ⟶ op (zeroIndex 1)) := fun j =>
    Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ j : zeroIndex 1 ⟶ one)
  have hsd : ∀ j, s ≫ d j = 𝟙 _ := fun j => by
    apply Quiver.Hom.unop_inj
    funext i
    exact SimplexCategory.hom_zero_zero _
  let y := (E.map s).app (op ⦋0⦌) z
  have hy : ∀ j, (E.map (d j)).app (op ⦋0⦌) y = z := fun j => by
    change (E.map s ≫ E.map (d j)).app (op ⦋0⦌) z = z
    rw [← E.map_comp, hsd, E.map_id]
    rfl
  have key : ∀ (j : Fin 2) (q : P) (c : Fin 2 →o P), c j = q →
      orderValue h (op (zeroIndex 1)) z (OrderHom.const _ q) 0 = orderValue h (op one) y c j := by
    intro j q c hc
    have e := orderValue_map h (d j) y c
    rw [hy j] at e
    have e' : c.comp ((d j).unop 0).toOrderHom = OrderHom.const _ q := by
      apply OrderHom.ext
      funext i
      exact hc
    rw [e'] at e
    rw [e]
    rfl
  rw [key 0 p (orderNerve.edge p p' hp) rfl, key 1 p' (orderNerve.edge p p' hp) rfl]
  exact (orderValue h (op one) y (orderNerve.edge p p' hp)).monotone (by decide)

/-- The value of `h` on constant chains is monotone in the chain. -/
theorem orderValue_const_mono (h : E ⊗ orderNUple P ⟶ orderNUple R)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) (x : (E.obj k) _⦋0⦌) {p p' : P} (hp : p ≤ p')
    (i : Fin ((k.unop 0).len + 1)) :
    orderValue h k x (OrderHom.const _ p) i ≤ orderValue h k x (OrderHom.const _ p') i := by
  rw [orderValue_apply, orderValue_apply h k x (OrderHom.const _ p')]
  exact orderValue_zero_mono h _ hp

/-- The function on the connected components of a level of `E` that sends the component of a
vertex `x` to the value of `h` on `x` and the constant chain at `p`. -/
def orderCurryFun (h : E ⊗ orderNUple P ⟶ orderNUple R) (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (p : P) : SSet.π₀ (E.obj k) → (Fin ((k.unop 0).len + 1) →o R) :=
  discreteHomEquiv (S := Fin ((k.unop 0).len + 1) →o R)
    (lift (𝟙 (E.obj k)) (discreteConst (E.obj k) (OrderHom.const _ p)) ≫ h.app k)

/-- On the component of a vertex, the function attached to `h` and `p` is the value of `h` on
the vertex and the constant chain at `p`. -/
theorem orderCurryFun_mk (h : E ⊗ orderNUple P ⟶ orderNUple R)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) (p : P) (x : (E.obj k) _⦋0⦌) :
    orderCurryFun h k p (SSet.π₀.mk x) = orderValue h k x (OrderHom.const _ p) :=
  rfl

/-- The chain of monotone maps that a map `h : E × N(P) ⟶ N(R)` attaches to a connected
component of a level of `E`: it sends `i` and `p` to the value at `i` of the value of `h` on a
vertex of the component and the constant chain at `p`. -/
def orderCurryChain (h : E ⊗ orderNUple P ⟶ orderNUple R) (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (a : SSet.π₀ (E.obj k)) : Fin ((k.unop 0).len + 1) →o (P →o R) where
  toFun i :=
    { toFun := fun p => orderCurryFun h k p a i
      monotone' := fun p p' hp => by
        induction a with | _ x
        exact orderValue_const_mono h k x hp i }
  monotone' i j hij p := by
    induction a with | _ x
    exact (orderValue h k x (OrderHom.const _ p)).monotone hij

/-- On the component of a vertex, the chain of monotone maps attached to `h` is given by the
values of `h` on the vertex. -/
theorem orderCurryChain_mk (h : E ⊗ orderNUple P ⟶ orderNUple R)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) (x : (E.obj k) _⦋0⦌) (i : Fin ((k.unop 0).len + 1))
    (p : P) :
    orderCurryChain h k (SSet.π₀.mk x) i p = orderValue h k x (OrderHom.const _ p) i :=
  rfl

/-- The map `E ⟶ N(P →o R)` that corresponds to a map `h : E × N(P) ⟶ N(R)`. -/
def orderCurry (h : E ⊗ orderNUple P ⟶ orderNUple R) : E ⟶ orderNUple (P →o R) where
  app k := discreteHomEquiv.symm (orderCurryChain h k)
  naturality k k' θ := by
    apply discrete_hom_ext
    intro x
    change (discreteHomEquiv.symm (orderCurryChain h k')).app (op ⦋0⦌) ((E.map θ).app _ x) =
      (show Fin ((k.unop 0).len + 1) →o (P →o R) from
        (discreteHomEquiv.symm (orderCurryChain h k)).app (op ⦋0⦌) x).comp
          (θ.unop 0).toOrderHom
    rw [discreteHomEquiv_symm_app, discreteHomEquiv_symm_app]
    apply OrderHom.ext
    funext i
    apply OrderHom.ext
    funext p
    exact DFunLike.congr_fun (orderValue_map h θ x (OrderHom.const _ p)) i

/-- On a vertex, the map that corresponds to `h` takes the chain of monotone maps attached to
`h` at the component of the vertex. -/
theorem orderCurry_app_app (h : E ⊗ orderNUple P ⟶ orderNUple R)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) (x : (E.obj k) _⦋0⦌) :
    ((orderCurry h).app k).app (op ⦋0⦌) x = orderCurryChain h k (SSet.π₀.mk x) :=
  discreteHomEquiv_symm_app _ x

/-- Evaluating the map that corresponds to `h` gives `h` back. -/
theorem whiskerRight_orderCurry_comp_orderEval (h : E ⊗ orderNUple P ⟶ orderNUple R) :
    orderCurry h ▷ orderNUple P ≫ orderEval P R = h := by
  ext k : 2
  apply discrete_hom_ext
  suffices H : ∀ (x : (E.obj k) _⦋0⦌) (c : Fin ((k.unop 0).len + 1) →o P),
      orderEvalChain P R (((orderCurry h).app k).app (op ⦋0⦌) x) c = orderValue h k x c from
    fun v => H v.1 v.2
  intro x c
  rw [orderCurry_app_app]
  refine OrderHom.ext _ _ (funext fun i : Fin ((k.unop 0).len + 1) => ?_)
  change orderValue h k x (OrderHom.const _ (c i)) i = orderValue h k x c i
  rw [orderValue_apply, orderValue_apply h k x c]
  rfl

/-- The strict exponential law for nerves of preorders: composition with the evaluation is a
bijection from the maps `E ⟶ N(P →o R)` to the maps `E × N(P) ⟶ N(R)`. -/
theorem bijective_whiskerRight_comp_orderEval (P R : Type u) [Preorder P] [Preorder R]
    (E : NUpleSimplicialSpace.{u} 1) :
    Function.Bijective fun g : E ⟶ orderNUple (P →o R) =>
      g ▷ orderNUple P ≫ orderEval P R := by
  refine ⟨fun g g' hg => ?_, fun h => ⟨orderCurry h, whiskerRight_orderCurry_comp_orderEval h⟩⟩
  ext k : 2
  apply discrete_hom_ext
  intro x
  apply OrderHom.ext
  funext i
  apply OrderHom.ext
  funext p
  have e : orderEvalChain P R ((g.app k).app (op ⦋0⦌) x) (OrderHom.const _ p) =
      orderEvalChain P R ((g'.app k).app (op ⦋0⦌) x) (OrderHom.const _ p) :=
    congrArg (fun t : E ⊗ orderNUple P ⟶ orderNUple R =>
      (t.app k).app (op ⦋0⦌) (x, OrderHom.const _ p)) hg
  exact DFunLike.congr_fun e i

end Curry

/-! ### The exponential law in the homotopy category -/

namespace InftyNCat

open NUpleSimplicialSpace

variable (P R : Type u) [PartialOrder P] [PartialOrder R]

/-- The nerve of a partially ordered set, with discrete levels, as an (∞,1)-category. -/
def orderCat : InftyNCat.{u} 1 :=
  ⟨orderNUple P, (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_orderSpace P)⟩

/-- The map `toComponents 1` is an isomorphism at the nerve `orderCat P` of a partial order. -/
instance isIso_toComponents_app_orderCat :
    IsIso ((toComponents 1).app (orderCat P).obj) :=
  isIso_toComponents_app_orderNUple P

/-- The evaluation `N(P →o R) × N(P) ⟶ N(R)`, as a strict functor of (∞,1)-categories. -/
def orderEvalCat : (orderCat P).prodRight.obj (orderCat (P →o R)) ⟶ orderCat R :=
  ObjectProperty.homMk (orderEval P R)

/-- The exponential law for nerves of partially ordered sets in the homotopy category of
(∞,1)-categories: for every (∞,1)-category `E`, composition with the evaluation is a bijection
from the isomorphism classes of functors `E ⟶ N(P →o R)` to the isomorphism classes of functors
`E × N(P) ⟶ N(R)`. -/
theorem bijective_hoProdRight_map_comp_orderEval (E : InftyNCat.{u} 1) :
    Function.Bijective fun F : (levelwiseWeakEquivalences.{u} 1).Q.obj E ⟶
        (levelwiseWeakEquivalences.{u} 1).Q.obj (orderCat (P →o R)) =>
      (orderCat P).hoProdRight.map F ≫
        (levelwiseWeakEquivalences.{u} 1).Q.map (orderEvalCat P R) := by
  have h₁ := bijective_Q_map E (orderCat (P →o R))
  have h₂ := bijective_Q_map ((orderCat P).prodRight.obj E) (orderCat R)
  have hs : Function.Bijective fun g : E ⟶ orderCat (P →o R) =>
      (orderCat P).prodRight.map g ≫ orderEvalCat P R := by
    have hb := bijective_whiskerRight_comp_orderEval P R E.obj
    refine ⟨fun g g' hg => ?_, fun h => ?_⟩
    · exact ObjectProperty.hom_ext _
        (hb.1 (congrArg (fun t : (orderCat P).prodRight.obj E ⟶ orderCat R => t.hom) hg))
    · obtain ⟨g, hg⟩ := hb.2 h.hom
      exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  have e : (fun F : (levelwiseWeakEquivalences.{u} 1).Q.obj E ⟶
        (levelwiseWeakEquivalences.{u} 1).Q.obj (orderCat (P →o R)) =>
      (orderCat P).hoProdRight.map F ≫
        (levelwiseWeakEquivalences.{u} 1).Q.map (orderEvalCat P R)) ∘
      (fun g : E ⟶ orderCat (P →o R) => (levelwiseWeakEquivalences.{u} 1).Q.map g) =
      (fun h : (orderCat P).prodRight.obj E ⟶ orderCat R =>
        (levelwiseWeakEquivalences.{u} 1).Q.map h) ∘
      fun g : E ⟶ orderCat (P →o R) => (orderCat P).prodRight.map g ≫ orderEvalCat P R := by
    funext g
    change (orderCat P).hoProdRight.map ((levelwiseWeakEquivalences.{u} 1).Q.map g) ≫ _ =
      (levelwiseWeakEquivalences.{u} 1).Q.map ((orderCat P).prodRight.map g ≫ orderEvalCat P R)
    rw [hoProdRight_map_Q, CategoryTheory.Functor.map_comp]
    rfl
  rw [e]
  exact h₂.comp hs

/-- The connected components of the level `0` of the nerve of a partially ordered set are its
elements. -/
def orderCatπ₀Equiv : SSet.π₀ ((orderCat P).obj.obj (op (zeroIndex 1))) ≃ P :=
  (π₀DiscreteEquiv (Fin 1 →o P)).trans
    { toFun := fun c => c 0
      invFun := fun p => OrderHom.const _ p
      left_inv := fun c => OrderHom.ext _ _ (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl)
      right_inv := fun _ => rfl }

variable {P R}

/-- The strict functor between the nerves of two partially ordered sets induced by a monotone
map. -/
def orderCatMap (f : P →o R) : orderCat P ⟶ orderCat R :=
  ObjectProperty.homMk (ofSimplicial.map (Functor.whiskerRight (orderNerve.map f) discrete))

/-- The strict functor induced by the identity is the identity. -/
theorem orderCatMap_id : orderCatMap (OrderHom.id : P →o P) = 𝟙 (orderCat P) :=
  rfl

/-- The strict functor induced by a composite of monotone maps is the composite. -/
theorem orderCatMap_comp {S : Type u} [PartialOrder S] (f : P →o R) (g : R →o S) :
    orderCatMap (g.comp f) = orderCatMap f ≫ orderCatMap g :=
  rfl

/-- The strict functor from the point to the nerve of a partially ordered set that picks an
element. -/
def pointOrder (d : R) : point 1 ⟶ orderCat R :=
  ObjectProperty.homMk
    { app := fun k => discreteConst _ (OrderHom.const (Fin ((k.unop 0).len + 1)) d)
      naturality := fun _ _ _ => rfl }

/-- The functors from the point to the nerve of a partially ordered set that pick different
elements are not isomorphic. -/
theorem injective_Q_map_pointOrder :
    Function.Injective fun d : R => (levelwiseWeakEquivalences.{u} 1).Q.map (pointOrder d) := by
  intro d d' h
  have e := injective_Q_map (point 1) (orderCat R) h
  have e' := congrArg (fun t : point 1 ⟶ orderCat R =>
    (show Fin 1 →o R from (t.hom.app (op (zeroIndex 1))).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0)) 0) e
  exact e'

/-- Two strict functors to the nerve of a partially ordered set with one element are equal. -/
theorem eq_of_hom_orderCat_subsingleton [Subsingleton R] {E : InftyNCat.{u} 1}
    (f g : E ⟶ orderCat R) : f = g := by
  apply ObjectProperty.hom_ext
  ext k : 2
  apply discrete_hom_ext
  intro x
  apply OrderHom.ext
  funext i
  exact Subsingleton.elim _ _

/-- Two morphisms of the homotopy category to the nerve of a partially ordered set with one
element are equal. -/
theorem eq_of_hom_Q_orderCat_subsingleton [Subsingleton R] {E : InftyNCat.{u} 1}
    (φ ψ : (levelwiseWeakEquivalences.{u} 1).Q.obj E ⟶
      (levelwiseWeakEquivalences.{u} 1).Q.obj (orderCat R)) : φ = ψ := by
  obtain ⟨f, rfl⟩ := surjective_Q_map E (orderCat R) φ
  obtain ⟨g, rfl⟩ := surjective_Q_map E (orderCat R) ψ
  exact congrArg _ (eq_of_hom_orderCat_subsingleton f g)

end InftyNCat

end HigherCat
