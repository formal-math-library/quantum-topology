/-
The homology of a part of a quotient by groups with finite stabilisers.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ContractibleFactor
import Canon.Lemmas.StatementNotions.OpenModuli.Restrict

/-!
# Parts of quotients

An oriented simplicial set is covered by simplicial sets with group actions. A part of it is covered
by the simplices above the part.

## Main definitions

* `FurtherNotions.CircleCapping.preimage`: the simplices above a part.
* `FurtherNotions.CircleCapping.partCover`: they cover the part.

## Main results

* `FurtherNotions.CircleCapping.isHomologyIso_inclusion`: a part has the homology of the whole if the
  simplicial sets above both are trivially fibrant.
-/

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite ChainFactorization
open StatementNotions.OpenModuli OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {χ : ∀ i, G i → ℤ}
  {T : ∀ i, Action SSet.{u} (G i)} {X : OrientedSimplicialSet.{u}}

/-- The simplices of a cover above a part. -/
def preimage (c : X.Cover χ T) (A : X.simplices.Subcomplex) (i : I) : (T i).V.Subcomplex where
  obj d := {x | c.proj i (n := d.unop.len) x ∈ A.obj d}
  map {_ d'} θ x hx := (congrArg (· ∈ A.obj d') (c.map_proj θ.unop x)).mp (A.map θ hx)

variable (c : X.Cover χ T) {A : X.simplices.Subcomplex}
  (hA : ∀ ⦃n : ℕ⦄, ∀ σ ∈ A.obj (op ⦋n⦌), X.reverse σ ∈ A.obj (op ⦋n⦌))

theorem coe_turn {n : ℕ} (k : ℤ) (σ : (X.restrict A hA).simplices _⦋n⦌) :
    ((X.restrict A hA).turn k σ).1 = X.turn k σ.1 := by
  unfold turn
  split_ifs <;> rfl

include hA in
theorem act_mem_preimage {i : I} (g : G i) {d : SimplexCategoryᵒᵖ} {x : (T i).V.obj d}
    (hx : x ∈ (preimage c A i).obj d) : ((T i).ρ g).app d x ∈ (preimage c A i).obj d := by
  show c.proj i (n := d.unop.len) _ ∈ A.obj d
  rw [c.proj_act (n := d.unop.len) g x, ← coe_turn hA (χ i g) ⟨_, hx⟩]
  exact Subtype.property _

/-- The groups act on the simplices above a part. -/
def partAction (i : I) : Action SSet.{u} (G i) where
  V := preimage c A i
  ρ :=
    { toFun g := SSet.Subcomplex.lift ((preimage c A i).ι ≫ (T i).ρ g) (by
        rintro d _ ⟨x, rfl⟩
        exact act_mem_preimage c hA g x.2)
      map_one' := (cancel_mono (preimage c A i).ι).1
        (congrArg ((preimage c A i).ι ≫ ·) (map_one (T i).ρ))
      map_mul' g h := (cancel_mono (preimage c A i).ι).1
        (congrArg ((preimage c A i).ι ≫ ·) (map_mul (T i).ρ g h)) }

/-- A part is covered by the simplices above it. -/
def partCover : (X.restrict A hA).Cover χ (partAction c hA) where
  type σ := c.type σ.1
  proj i _ x := ⟨c.proj i x.1, x.2⟩
  type_turn k σ := by rw [coe_turn, c.type_turn]
  type_proj x := c.type_proj x.1
  map_proj θ x := Subtype.ext (c.map_proj θ x.1)
  exists_proj σ := by
    obtain ⟨i, x, k, h⟩ := c.exists_proj σ.1
    have h' := congrArg (X.turn k) h
    rw [turn_turn, turn_of_even ⟨k, rfl⟩, ← coe_turn hA] at h'
    exact ⟨i, ⟨x, show c.proj i x ∈ A.obj _ from h' ▸ Subtype.property _⟩, k,
      Subtype.ext ((coe_turn hA _ _).trans h)⟩
  proj_act g x := Subtype.ext ((c.proj_act g x.1).trans (coe_turn hA _ ⟨_, x.2⟩).symm)
  exists_act x y k h := by
    obtain ⟨g, hg, hk⟩ := c.exists_act x.1 y.1 k ((congrArg Subtype.val h).trans (coe_turn hA _ _))
    exact ⟨g, Subtype.ext hg, hk⟩

variable {hA} in
/-- **A part of a quotient** by groups with finite stabilisers has the homology of the whole, if the
simplicial sets above both are trivially fibrant. -/
theorem isHomologyIso_inclusion (K : Type u) [Field K] [CharZero K] (d : ℤ)
    (hT : ∀ i {n : ℕ} (x : (T i).V _⦋n⦌), {g | ((T i).ρ g).app (op ⦋n⦌) x = x}.Finite)
    (h : ∀ i, SSet.trivialFibrations (toUnit (T i).V))
    (h' : ∀ i, SSet.trivialFibrations (toUnit (preimage c A i : SSet.{u}))) :
    IsHomologyIso (boundary K d (X.restrict A hA)) (boundary K d X)
      ((inclusion (hA := hA)).mapChains K d) := by
  refine (partCover c hA).isHomologyIso c (fun i => ⟨(preimage c A i).ι, fun g => rfl⟩) _
    (fun i n x => rfl) (fun i n x => (hT i x.1).subset fun g hg => congrArg Subtype.val hg) hT
    fun i => ?_
  show IsHomologyIso (boundary K 0 (ofSSet (preimage c A i : SSet.{u}))) _
    ((homOfSSet (preimage c A i).ι).mapChains K 0)
  refine IsHomologyIso.of_comp_left (LinearMap.ext fun x =>
    ((homOfSSet (preimage c A i).ι).boundary_mapChains x).symm)
    (isHomologyIso_of_trivialFibrations K (h i)) ?_
  convert isHomologyIso_of_trivialFibrations K (h' i) using 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, ← mapChains_comp]
  rfl

end FurtherNotions.CircleCapping

end
