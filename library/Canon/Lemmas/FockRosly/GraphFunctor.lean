/-
The functor whose coend is the model of the graph algebra.
-/
import Canon.Lemmas.FockRosly.CoendAlgebra
import Canon.Lemmas.FockRosly.Legs
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The functor of a list of vertices

A vertex is the list of the legs at it, a leg being an edge with one of its ends. The functor of a
vertex is the tensor product of its legs for the inverse of the braiding, the functor of a list of
vertices the tensor product of their modules.

* `vertexFunctor L`, `graphFunctor LL`: the two functors.
* `vertexTprod`, `graphTprod`: their elementary tensors.
* `vertexFunctor_μ_cons`, `graphFunctor_μ_cons`: their structure maps on elementary tensors.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {S : Type}

instance forgetLax : (HadicWeightRep.forget (Λ := Λ) (B := B) (α := α)).LaxMonoidal where
  ε := 𝟙 (ModuleCat.of ℂ⟦X⟧ ℂ⟦X⟧)
  μ M N := 𝟙 (ModuleCat.of ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M))
  μ_natural_left _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  μ_natural_right _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The leg of an edge at one of its ends: `true` is the target. -/
def leg : S × Bool → LaxMonoidalFunctor (Pairs S Λ B α) (HadicWeightRep Λ B α)
  | (e, true) => tgtLeg e
  | (e, false) => srcLeg e

/-- The value of the leg functor at a pair of families. -/
abbrev Leg (x : Pairs S Λ B α) (p : S × Bool) : Type := ((leg p).obj x).M

/-- The functor of a vertex: the tensor product of its legs for the inverse braiding. -/
def vertexFunctor (L : List (S × Bool)) :
    LaxMonoidalFunctor (Pairs S Λ B α) (HadicWeightRep Λ B α) :=
  @listTensor _ _ _ _ _ _ (reverseBraiding (HadicWeightRep Λ B α)) _ leg L

/-- The module of a vertex. -/
def vertexModule (L : List (S × Bool)) :
    LaxMonoidalFunctor (Pairs S Λ B α) (ModuleCat ℂ⟦X⟧) :=
  LaxMonoidalFunctor.of ((vertexFunctor L).toFunctor ⋙ HadicWeightRep.forget)

/-- The functor of a list of vertices. -/
def graphFunctor (LL : List (List (S × Bool))) :
    LaxMonoidalFunctor (Pairs S Λ B α) (ModuleCat ℂ⟦X⟧) :=
  listTensor vertexModule LL

/-- An elementary tensor of the legs at a vertex. -/
def vertexTprod {x : Pairs S Λ B α} : ∀ (L : List (S × Bool)), (∀ p, Leg x p) →
    ((vertexFunctor L).obj x).M
  | [], _ => (1 : ℂ⟦X⟧)
  | p :: L, a => (a p ⊗ₜ[ℂ⟦X⟧] vertexTprod L a : ((leg p).obj x).M ⊗[ℂ⟦X⟧] _)

/-- An elementary tensor of all legs. -/
def graphTprod {x : Pairs S Λ B α} : ∀ (LL : List (List (S × Bool))), (∀ p, Leg x p) →
    (graphFunctor LL).obj x
  | [], _ => (1 : ℂ⟦X⟧)
  | L :: LL, a => (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] graphTprod LL a :
      ((vertexFunctor L).obj x).M ⊗[ℂ⟦X⟧] _)

/-- The structure map of a vertex. -/
def vertexMu (L : List (S × Bool)) (x y : Pairs S Λ B α) :
    ((vertexFunctor L).obj x).M ⊗[ℂ⟦X⟧] ((vertexFunctor L).obj y).M →ₗ[ℂ⟦X⟧]
      ((vertexFunctor L).obj (x ⊗ y)).M :=
  (μ (vertexFunctor L).toFunctor x y).hom

/-- The structure map of a leg. -/
def legMu (p : S × Bool) (x y : Pairs S Λ B α) :
    Leg x p ⊗[ℂ⟦X⟧] Leg y p →ₗ[ℂ⟦X⟧] Leg (x ⊗ y) p :=
  (μ (leg p).toFunctor x y).hom

/-- The structure map at a vertex: the first leg of the second factor passes the remaining legs of
the first by the inverse of the braiding. -/
theorem vertexFunctor_μ_cons (p : S × Bool) (L : List (S × Bool)) (x y : Pairs S Λ B α)
    (a : Leg x p) (A : ((vertexFunctor L).obj x).M) (b : Leg y p)
    (Bt : ((vertexFunctor L).obj y).M) :
    vertexMu (p :: L) x y ((a ⊗ₜ[ℂ⟦X⟧] A : Leg x p ⊗[ℂ⟦X⟧] _) ⊗ₜ[ℂ⟦X⟧]
        (b ⊗ₜ[ℂ⟦X⟧] Bt : Leg y p ⊗[ℂ⟦X⟧] _)) =
      TensorProduct.map (legMu p x y ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ a)
        (vertexMu L x y ∘ₗ (TensorProduct.mk ℂ⟦X⟧ _ _).flip Bt)
        ((β_ ((leg p).obj y) ((vertexFunctor L).obj x)).inv.hom (A ⊗ₜ[ℂ⟦X⟧] b)) := by
  have h : μ (vertexFunctor (p :: L)).toFunctor x y = _ :=
    @tensorPair_μ _ _ _ _ _ _ (reverseBraiding (HadicWeightRep Λ B α)) (leg p) (vertexFunctor L) x y
  unfold vertexMu
  erw [h]
  change TensorProduct.map (legMu p x y) (vertexMu L x y)
    ((TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm (a ⊗ₜ[ℂ⟦X⟧] TensorProduct.assoc ℂ⟦X⟧ _ _ _
      (((β_ ((leg p).obj y) ((vertexFunctor L).obj x)).inv.hom (A ⊗ₜ[ℂ⟦X⟧] b)) ⊗ₜ[ℂ⟦X⟧] Bt))) = _
  generalize (β_ ((leg p).obj y) ((vertexFunctor L).obj x)).inv.hom (A ⊗ₜ[ℂ⟦X⟧] b) = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul u w => rfl
  | add c d hc hd => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hc, hd]

/-- The structure map of a list of vertices, the vertices staying apart. -/
theorem graphFunctor_μ_cons (L : List (S × Bool)) (LL : List (List (S × Bool)))
    (x y : Pairs S Λ B α) (A : ((vertexFunctor L).obj x).M) (As : (graphFunctor LL).obj x)
    (Bt : ((vertexFunctor L).obj y).M) (Bs : (graphFunctor LL).obj y) :
    (μ (graphFunctor (L :: LL)).toFunctor x y).hom
        ((A ⊗ₜ[ℂ⟦X⟧] As : ((vertexFunctor L).obj x).M ⊗[ℂ⟦X⟧] _) ⊗ₜ[ℂ⟦X⟧]
          (Bt ⊗ₜ[ℂ⟦X⟧] Bs : ((vertexFunctor L).obj y).M ⊗[ℂ⟦X⟧] _)) =
      (vertexMu L x y (A ⊗ₜ[ℂ⟦X⟧] Bt) ⊗ₜ[ℂ⟦X⟧]
        (μ (graphFunctor LL).toFunctor x y).hom (As ⊗ₜ[ℂ⟦X⟧] Bs) :
          ((vertexFunctor L).obj (x ⊗ y)).M ⊗[ℂ⟦X⟧] _) := by
  erw [tensorPair_μ]
  rfl

end FockRoslyModel
