import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Tree
import Canon.Published2.Graph.InvolutionTree

/-!
# The Cayley graph of a free product of groups of order two

The proofs write the free product of groups of order two as the Coxeter group of a graph without
edges, and the official graph uses Mathlib's free product.

## Main results

* `mulEquiv`: the isomorphism of the two groups, which keeps the generators.
* `iso`: it is an isomorphism of the two Cayley graphs.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Monoid

namespace Published2.Links.InvolutionTree

variable {I : Type*}

/-- The generator of a factor of the free product. -/
abbrev gen (i : I) : CoprodI fun _ : I => Multiplicative (ZMod 2) :=
  CoprodI.of (i := i) (Multiplicative.ofAdd 1)

/-- The generators are involutions. -/
theorem gen_mul_self (i : I) : gen i * gen i = 1 := by
  rw [← map_mul, show (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * .ofAdd 1 = 1 by decide,
    map_one]

/-- A group of order two has one element besides the unit. -/
theorem eq_one_or (m : Multiplicative (ZMod 2)) : m = 1 ∨ m = .ofAdd 1 :=
  (by decide : ∀ m : ZMod 2, m = 0 ∨ m = 1) m

/-- The homomorphism from a group of order two given by an involution. -/
def involutionHom {G : Type*} [Group G] (g : G) (h : g * g = 1) : Multiplicative (ZMod 2) →* G where
  toFun m := if m = 1 then 1 else g
  map_one' := if_pos rfl
  map_mul' m n := by
    have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * .ofAdd 1 = 1 := by decide
    rcases eq_one_or m with rfl | rfl <;> rcases eq_one_or n with rfl | rfl <;> simp [h, h1, h2]

/-- The homomorphism sends the involution to the given one. -/
theorem involutionHom_ofAdd_one {G : Type*} [Group G] (g : G) (h : g * g = 1) :
    involutionHom g h (.ofAdd 1) = g := by
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  simp [involutionHom, h1]

/-- The Coxeter group of the graph without edges is the free product of groups of order two. -/
noncomputable def mulEquiv :
    (⊥ : SimpleGraph I).coxeterMatrix.Group ≃* CoprodI fun _ : I => Multiplicative (ZMod 2) :=
  MonoidHom.toMulEquiv
    ((⊥ : SimpleGraph I).coxeterLift gen gen_mul_self fun _ _ h => h.elim)
    (CoprodI.lift fun i => involutionHom ((⊥ : SimpleGraph I).cox.simple i)
      ((⊥ : SimpleGraph I).cox.simple_mul_simple_self i))
    ((⊥ : SimpleGraph I).cox.ext_simple fun i => by
      simp [gen, involutionHom_ofAdd_one])
    (CoprodI.ext_hom _ _ fun i => MonoidHom.ext fun m => by
      rcases eq_one_or m with rfl | rfl
      · simp
      · simp [involutionHom_ofAdd_one])

/-- The isomorphism keeps the generators. -/
theorem mulEquiv_simple (i : I) :
    mulEquiv ((⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.simple i) = gen i :=
  (⊥ : SimpleGraph I).coxeterLift_simple gen gen_mul_self (fun _ _ h => h.elim) i

/-- **The Cayley graph of a free product of groups of order two.**  The graph of the proofs and the
official one are isomorphic, by an isomorphism of groups that keeps the generators. -/
noncomputable def iso (I : Type*) : SimpleGraph.involutionTree I ≃g Graph.involutionTree I where
  toEquiv := mulEquiv.toEquiv
  map_rel_iff' {g h} := by
    have hne : ∀ i : I, gen i ≠ 1 := fun i hi => by
      have h1 := CoprodI.of_injective i (hi.trans (map_one _).symm)
      exact absurd h1 (by decide)
    have hadj : ∀ i, h = g * (⊥ : SimpleGraph I).coxeterMatrix.toCoxeterSystem.simple i ↔
        mulEquiv h = mulEquiv g * gen i := fun i => by
      rw [← mulEquiv_simple, ← map_mul, mulEquiv.apply_eq_iff_eq]
    refine (SimpleGraph.mulCayley_adj' _ _ _).trans (Iff.trans ?_ (exists_congr hadj).symm)
    constructor
    · rintro ⟨-, _, ⟨i, rfl⟩, e | e⟩
      · exact ⟨i, e.symm⟩
      · exact ⟨i, by rw [show mulEquiv g = _ from e, mul_assoc, gen_mul_self, mul_one]; rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨fun e => hne i (left_eq_mul.1 (e.trans hi)), _, ⟨i, rfl⟩, .inl hi.symm⟩

end Published2.Links.InvolutionTree
