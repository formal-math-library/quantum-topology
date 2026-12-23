/-
Classes of elementary tensors in the coend algebra of a graph functor.
-/
import Canon.Lemmas.FockRosly.Crossing

/-!
# Classes of elementary tensors

* `Model LL`: the coend algebra of the graph functor on families of representations.
* `cls`: the class of an elementary tensor, linear in each leg.
* `cls_rel`, `cls_one`: the relation of the coend and the unit.
* `clsMul`, `pullList_clsMul`: the product of two classes, after all crossings the class of the
  product leg by leg.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct Function

open Combinatorics.CiliatedGraph (crossingOp)

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {S : Type}

/-- The pair of a family with itself. -/
abbrev dg (x : S → HadicWeightRep Λ B α) : Pairs S Λ B α := (op x, x)

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The coend algebra of the graph functor of a list of vertices. -/
abbrev Model (LL : List (List (S × Bool))) : Type 1 :=
  CoendAlgebra (graphFunctor (Λ := Λ) (B := B) (α := α) LL).toFunctor

/-- The list has every leg once. -/
def Covers (LL : List (List (S × Bool))) : Prop :=
  LL.flatten.Nodup ∧ ∀ p, p ∈ LL.flatten

/-- The class of an elementary tensor. -/
def cls (LL : List (List (S × Bool))) (x : S → HadicWeightRep Λ B α)
    (a : ∀ p, Leg (dg x) p) : Model (Λ := Λ) (B := B) (α := α) LL :=
  CoendAlgebra.incl (graphFunctor LL).toFunctor x (graphTprod LL a)

/-- The relation of the coend on elementary tensors. -/
theorem cls_rel (LL : List (List (S × Bool))) {x y : S → HadicWeightRep Λ B α} (f : x ⟶ y)
    (c : ∀ p, Leg ((op y, x) : Pairs S Λ B α) p) {a : ∀ p, Leg (dg x) p}
    {b : ∀ p, Leg (dg y) p}
    (ha : ∀ p, a p = ((leg p).map ((f.op, 𝟙 x) : (op y, x) ⟶ dg x)).hom (c p))
    (hb : ∀ p, b p = ((leg p).map ((𝟙 (op y), f) : (op y, x) ⟶ dg y)).hom (c p)) :
    cls LL x a = cls LL y b := by
  have h := CoendAlgebra.incl_map (graphFunctor LL).toFunctor f (graphTprod LL c)
  rw [graphFunctor_map_tprod, graphFunctor_map_tprod] at h
  rw [cls, cls, funext ha, funext hb]
  exact h

/-- The unit of a leg. -/
def legUnit (p : S × Bool) : Leg (𝟙_ (Pairs S Λ B α)) p :=
  (ε (leg p).toFunctor).hom (1 : ℂ⟦X⟧)

/-- The unit of a vertex is the tensor of the units of its legs. -/
theorem vertexFunctor_ε : ∀ L : List (S × Bool),
    (ε (vertexFunctor (Λ := Λ) (B := B) (α := α) L).toFunctor).hom (1 : ℂ⟦X⟧) =
      vertexTprod (x := 𝟙_ (Pairs S Λ B α)) L legUnit
  | [] => rfl
  | p :: L => by
    change (ε (@tensorPair _ _ _ _ _ _ (reverseBraiding (HadicWeightRep Λ B α)) (leg p)
      (vertexFunctor (Λ := Λ) (B := B) (α := α) L)).toFunctor).hom (1 : ℂ⟦X⟧) = _
    rw [@tensorPair_ε _ _ _ _ _ _ (reverseBraiding (HadicWeightRep Λ B α))]
    change (ε (leg (Λ := Λ) (B := B) (α := α) p).toFunctor).hom (1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
      (ε (vertexFunctor (Λ := Λ) (B := B) (α := α) L).toFunctor).hom (1 : ℂ⟦X⟧) = _
    rw [vertexFunctor_ε L]
    rfl

/-- The unit of the model is the class of the units of all legs. -/
theorem cls_one (LL : List (List (S × Bool))) :
    cls LL (𝟙_ (S → HadicWeightRep Λ B α)) legUnit = 1 := by
  suffices h : (ε (graphFunctor (Λ := Λ) (B := B) (α := α) LL).toFunctor).hom (1 : ℂ⟦X⟧) =
      graphTprod LL legUnit by
    rw [CoendAlgebra.one_def]
    exact congrArg _ h.symm
  induction LL with
  | nil => rfl
  | cons L LL ih =>
    erw [tensorPair_ε]
    change (ε (vertexFunctor (Λ := Λ) (B := B) (α := α) L).toFunctor).hom (1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
      (ε (graphFunctor (Λ := Λ) (B := B) (α := α) LL).toFunctor).hom (1 : ℂ⟦X⟧) = _
    rw [ih, vertexFunctor_ε]
    rfl

variable [DecidableEq S] {x y : Pairs S Λ B α}

/-- The tensor at a vertex is linear in each of its legs. -/
theorem linearAt_vertexTprod : ∀ {L : List (S × Bool)}, L.Nodup → ∀ {p}, p ∈ L →
    LinearAt (x := x) (vertexTprod L) p
  | q :: L, h, p, hp, a => by
    obtain ⟨hq, hL⟩ := List.nodup_cons.1 h
    by_cases e : p = q
    · subst e
      have key : (fun u => vertexTprod (p :: L) (update a p u)) =
          (TensorProduct.mk ℂ⟦X⟧ (Leg x p) _).flip (vertexTprod L a) := funext fun u => by
        simp only [vertexTprod, update_self, vertexTprod_update_of_notMem hq]
        rfl
      rw [key]
      exact LinearMap.isLinear _
    · have ih := linearAt_vertexTprod hL (List.mem_of_ne_of_mem e hp) a
      have key : (fun u => vertexTprod (q :: L) (update a p u)) =
          TensorProduct.mk ℂ⟦X⟧ (Leg x q) _ (a q) ∘ₗ ih.mk' := funext fun u => by
        simp only [vertexTprod, update_of_ne (Ne.symm e)]
        rfl
      rw [key]
      exact LinearMap.isLinear _

/-- The tensor of all legs is linear in each of them. -/
theorem linearAt_graphTprod : ∀ {LL : List (List (S × Bool))}, LL.flatten.Nodup → ∀ {p},
    p ∈ LL.flatten → LinearAt (graphTprod (x := x) LL) p
  | L :: LL, h, p, hp, a => by
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨hL, hLL, hd⟩ := h
    rw [List.flatten_cons, List.mem_append] at hp
    obtain hp | hp := hp
    · have hp' : p ∉ LL.flatten := fun h => hd p hp p h rfl
      have key : (fun u => graphTprod (L :: LL) (update a p u)) =
          (TensorProduct.mk ℂ⟦X⟧ _ _).flip (graphTprod LL a) ∘ₗ
            (linearAt_vertexTprod (x := x) hL hp a).mk' := funext fun u => by
        simp only [graphTprod, graphTprod_update_of_notMem hp']
        rfl
      rw [key]
      exact LinearMap.isLinear _
    · have hp' : p ∉ L := fun h => hd p h p hp rfl
      have key : (fun u => graphTprod (L :: LL) (update a p u)) =
          TensorProduct.mk ℂ⟦X⟧ _ _ (vertexTprod L a) ∘ₗ
            (linearAt_graphTprod hLL hp a).mk' := funext fun u => by
        simp only [graphTprod, vertexTprod_update_of_notMem hp']
        rfl
      rw [key]
      exact LinearMap.isLinear _

/-- The classes are linear in each leg. -/
theorem linearAt_cls {LL : List (List (S × Bool))} (h : Covers LL)
    (x : S → HadicWeightRep Λ B α) (p : S × Bool) : LinearAt (cls LL x) p :=
  fun a => (CoendAlgebra.incl (graphFunctor LL).toFunctor x ∘ₗ
    (linearAt_graphTprod (x := dg x) h.1 (h.2 p) a).mk').isLinear

/-- The product of two classes, as a function of their legs. -/
def clsMul (LL : List (List (S × Bool))) (x y : S → HadicWeightRep Λ B α)
    (a : ∀ p, Leg (dg x) p) (b : ∀ p, Leg (dg y) p) : Model (Λ := Λ) (B := B) (α := α) LL :=
  cls LL x a * cls LL y b

/-- After all crossings the product of two classes is the class of the product leg by leg. -/
theorem pullList_clsMul {LL : List (List (S × Bool))} (h : Covers LL)
    (x y : S → HadicWeightRep Λ B α) :
    pullList (graphCrossings LL) (clsMul LL x y) =
      fun a b => cls LL (x ⊗ y) fun p => legNormal (dg x) (dg y) p (a p) (b p) := by
  have h0 : clsMul LL x y = fun a b => CoendAlgebra.incl (graphFunctor LL).toFunctor (x ⊗ y)
      (graphMu LL (dg x) (dg y) (graphTprod LL a ⊗ₜ[ℂ⟦X⟧] graphTprod LL b)) :=
    funext fun a => funext fun b => CoendAlgebra.incl_mul_incl _ _ _
  rw [h0]
  have hfix := pullList_fix (x := dg x) (y := dg y)
    (Q := (graphFunctor LL).obj (dg x ⊗ dg y)) (k := fun _ _ => ())
    (fun _ : Unit => CoendAlgebra.incl (graphFunctor LL).toFunctor (x ⊗ y))
    (cs := graphCrossings LL) (fun _ _ _ _ _ _ => rfl)
    (fun a b => graphMu LL (dg x) (dg y) (graphTprod LL a ⊗ₜ[ℂ⟦X⟧] graphTprod LL b))
  refine hfix.trans ?_
  funext a b
  exact congrArg (CoendAlgebra.incl (graphFunctor LL).toFunctor (x ⊗ y))
    (congrFun (congrFun (pullList_graphMu (x := dg x) (y := dg y) h.1) a) b)

/-- A function of two families of legs is linear in each leg of each family. -/
def Bilin {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    (Ψ : (∀ p, Leg x p) → (∀ p, Leg y p) → P) : Prop :=
  (∀ p b a, IsLinearMap ℂ⟦X⟧ fun u => Ψ (update a p u) b) ∧
    ∀ p a b, IsLinearMap ℂ⟦X⟧ fun u => Ψ a (update b p u)

variable {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]

/-- A combination of linear functions is linear. -/
theorem isLinearMap_sum {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {κ : Type*} (s : Finset κ)
    {f : κ → M → P} (h : ∀ i ∈ s, IsLinearMap ℂ⟦X⟧ (f i)) :
    IsLinearMap ℂ⟦X⟧ fun u => ∑ i ∈ s, f i u where
  map_add u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).map_add u v
  map_smul r u := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).map_smul r u

/-- The pullback along a crossing stays linear in each leg. -/
theorem Bilin.crossPull {Ψ : (∀ p, Leg x p) → (∀ p, Leg y p) → P} (h : Bilin Ψ)
    (c : (S × Bool) × (S × Bool)) : Bilin (FockRoslyModel.crossPull c Ψ) := by
  constructor
  · intro p b a
    refine isLinearMap_sum _ fun i _ => isLinearMap_sum _ fun j _ => ?_
    by_cases e : p = c.1
    · subst e
      simp only [update_self, update_idem]
      exact (LinearMap.toSpanSingleton ℂ⟦X⟧ P _ ∘ₗ Finsupp.lapply (i, j) ∘ₗ
        (((Module.Free.chooseBasis ℂ⟦X⟧ (Leg x c.1)).tensorProduct
          (Module.Free.chooseBasis ℂ⟦X⟧ (Leg y c.2))).repr.toLinearMap) ∘ₗ
        crossingOp ((leg c.2).obj y) ((leg c.1).obj x) ∘ₗ
          (TensorProduct.mk ℂ⟦X⟧ (Leg x c.1) (Leg y c.2)).flip (b c.2)).isLinear
    · simp only [update_of_ne (Ne.symm e), update_comm e]
      exact (LinearMap.lsmul ℂ⟦X⟧ P _ ∘ₗ (h.1 p _ _).mk').isLinear
  · intro p a b
    refine isLinearMap_sum _ fun i _ => isLinearMap_sum _ fun j _ => ?_
    by_cases e : p = c.2
    · subst e
      simp only [update_self, update_idem]
      exact (LinearMap.toSpanSingleton ℂ⟦X⟧ P _ ∘ₗ Finsupp.lapply (i, j) ∘ₗ
        (((Module.Free.chooseBasis ℂ⟦X⟧ (Leg x c.1)).tensorProduct
          (Module.Free.chooseBasis ℂ⟦X⟧ (Leg y c.2))).repr.toLinearMap) ∘ₗ
        crossingOp ((leg c.2).obj y) ((leg c.1).obj x) ∘ₗ
          TensorProduct.mk ℂ⟦X⟧ (Leg x c.1) (Leg y c.2) (a c.1)).isLinear
    · simp only [update_of_ne (Ne.symm e), update_comm e]
      exact (LinearMap.lsmul ℂ⟦X⟧ P _ ∘ₗ (h.2 p _ _).mk').isLinear

/-- The pullback along a list stays linear in each leg. -/
theorem Bilin.pullList {Ψ : (∀ p, Leg x p) → (∀ p, Leg y p) → P} (h : Bilin Ψ) :
    ∀ cs, Bilin (FockRoslyModel.pullList cs Ψ)
  | [] => h
  | c :: cs => (Bilin.pullList h cs).crossPull c

/-- The product of two classes is linear in each leg. -/
theorem bilin_clsMul {LL : List (List (S × Bool))} (h : Covers LL)
    (x y : S → HadicWeightRep Λ B α) : Bilin (clsMul LL x y) :=
  ⟨fun p b a => ((LinearMap.mul ℂ⟦X⟧ (Model LL)).flip (cls LL y b) ∘ₗ
      (linearAt_cls h x p a).mk').isLinear,
    fun p a b => ((LinearMap.mul ℂ⟦X⟧ (Model LL)) (cls LL x a) ∘ₗ
      (linearAt_cls h y p b).mk').isLinear⟩

end FockRoslyModel
