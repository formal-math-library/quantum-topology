/-
Stable graphs of dimension one.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Mathlib.Tactic.FinCases

/-!
# Stable graphs of types `(0, 4)` and `(1, 1)`

The sphere with four legs, and the two graphs of type `(1, 1)`.  The class of a graph without edges
is an ordered product over its legs.

## Main definitions

* `FurtherTheory.GiventalWitness.sphereGraph`, `vertexCurve`: the graph of type `(0, 4)` without
  edges and the curve at its vertex.
* `FurtherTheory.GiventalWitness.torusGraph`, `loopGraph`: the graphs of type `(1, 1)`.

## Main results

* `FurtherTheory.GiventalWitness.sum_one_one`: there are no others of type `(1, 1)`.
* `FurtherTheory.GiventalWitness.sum_smul_prod_pow`: an ordered product of linear factors.
-/

noncomputable section

namespace FurtherTheory.GiventalWitness

universe u

/-- The sphere with four legs. -/
def sphereGraph : StableGraph 0 4 where
  numVertices := 1
  numEdges := 0
  genus _ := 0
  endVertex e := e.elim0
  legVertex _ := 0
  numVertices_pos := one_pos
  connected v w := by rw [Subsingleton.elim v w]; exact .refl _
  genus_eq := by simp
  stable v := by fin_cases v; decide

/-- The torus with one leg. -/
def torusGraph : StableGraph 1 1 where
  numVertices := 1
  numEdges := 0
  genus _ := 1
  endVertex e := e.elim0
  legVertex _ := 0
  numVertices_pos := one_pos
  connected v w := by rw [Subsingleton.elim v w]; exact .refl _
  genus_eq := by simp
  stable v := by fin_cases v; decide

/-- The sphere with a loop and one leg. -/
def loopGraph : StableGraph 1 1 where
  numVertices := 1
  numEdges := 1
  genus _ := 0
  endVertex _ _ := 0
  legVertex _ := 0
  numVertices_pos := one_pos
  connected v w := by rw [Subsingleton.elim v w]; exact .refl _
  genus_eq := by simp
  stable v := by fin_cases v; decide

/-- The graphs of type `(1, 1)` are the torus and the loop, of weights `1` and `1/2`. -/
theorem sum_one_one {A : Type*} [AddCommGroup A] [Module ℂ A] (f : StableGraph 1 1 → A) :
    ∑ Γ, (Γ.weight : ℂ) • f Γ = f torusGraph + (1 / 2 : ℂ) • f loopGraph := by
  classical
  have hne : torusGraph ≠ loopGraph := fun h =>
    Nat.zero_ne_one (congrArg StableGraph.numEdges h)
  have huniv : (Finset.univ : Finset (StableGraph 1 1)) = {torusGraph, loopGraph} := by
    refine (Finset.eq_univ_iff_forall.2 fun Γ => ?_).symm
    rw [Finset.mem_insert, Finset.mem_singleton]
    have hb := Γ.bounds
    obtain ⟨N, E, gen, ends, leg, hN, hc, hg, hs⟩ := Γ
    obtain rfl : N = 1 := by dsimp only at hb; omega
    obtain rfl : leg = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    obtain rfl : ends = fun _ _ => 0 := funext fun _ => funext fun _ => Subsingleton.elim _ _
    rw [Fin.sum_univ_one] at hg
    rcases (show E = 0 ∨ E = 1 by omega) with rfl | rfl
    · obtain rfl : gen = fun _ => 1 := funext fun w => by rw [Subsingleton.elim w 0]; omega
      exact .inl (StableGraph.ext rfl rfl HEq.rfl
        (heq_of_eq (funext fun e : Fin 0 => e.elim0)) HEq.rfl)
    · obtain rfl : gen = fun _ => 0 := funext fun w => by rw [Subsingleton.elim w 0]; omega
      exact .inr rfl
  rw [huniv, Finset.sum_pair hne]
  simp [StableGraph.weight, torusGraph, loopGraph]

/-- The curve at the only vertex of `sphereGraph`. -/
def vertexCurve (M : ModuliIntersectionData.{u}) :
    C(∀ w, M.space (sphereGraph.genus w) (sphereGraph.valence w), M.space 0 4) :=
  ⟨fun x => x (0 : Fin 1), continuous_apply _⟩

/-- An ordered product of linear factors, expanded. -/
theorem sum_smul_prod_pow {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (c : ℕ → ℂ) (x : Fin n → A) :
    ∑ k : Fin n → Fin 2, (∏ i, c (k i)) • (List.ofFn fun i => x i ^ (k i : ℕ)).prod =
      (List.ofFn fun i => c 0 • 1 + c 1 • x i).prod := by
  have h := (MultilinearMap.mkPiAlgebraFin ℂ n A).map_sum
    fun (i : Fin n) (j : Fin 2) => c j • x i ^ (j : ℕ)
  simp only [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  exact h.symm

end FurtherTheory.GiventalWitness

end
