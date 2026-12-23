/-
Two integral cocycles whose cup product is one on a torus.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Winding
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkCochain

/-!
# Two cocycles on a torus

Let two maps of a part of a space to the circle be the two coordinates of a torus in this part.
Their winding cochains are integral cocycles of degree one in the part, and the cup product has the
value one on the torus, which is a cycle modulo two of two triangles.

## Main definitions

* `HandleCalculus.Gompf.angleSimplex`: the simplex of the circle with affine angle and given whole
  numbers of turns at the vertices.
* `HandleCalculus.Gompf.windingOn`: the winding cochain of a map of a part of a space.

## Main results

* `HandleCalculus.Gompf.exists_cupTwo_windingOn`: the cup product on the torus.
-/

open Finsupp Set Real
open Canon (SingularSimplex TwistedChains ClosedSimplex chainBoundary twistedWithin simplexVertex
  subtypeInclusion)

noncomputable section

namespace HandleCalculus.Gompf

/-! ### Simplices of the circle -/

section Circle

variable {n : ℕ}

/-- The affine angle with given numbers of turns at the vertices. -/
def vertexAngle (a : Fin (n + 1) → ℤ) : C(ClosedSimplex n, ℝ) :=
  ⟨fun s => 2 * π * ∑ i, s i * a i, continuous_const.mul (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)⟩

/-- The simplex of the circle with affine angle and given numbers of turns at the vertices. -/
def angleSimplex (a : Fin (n + 1) → ℤ) : SingularSimplex Circle n := Circle.exp.comp (vertexAngle a)

theorem face_angleSimplex (a : Fin (n + 2) → ℤ) (i : Fin (n + 2)) :
    (angleSimplex a).face i = angleSimplex (a ∘ i.succAbove) := by
  refine ContinuousMap.ext fun s => congrArg (fun x : ℝ => Circle.exp (2 * π * x)) ?_
  show ∑ j, stdSimplex.map i.succAbove s j * (a j : ℝ) = _
  rw [Fin.sum_univ_succAbove _ i, Canon.stdSimplex_map_apply_of_notMem s i.succAbove_ne, zero_mul,
    zero_add]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Canon.stdSimplex_map_apply_of_injective i.succAbove_right_injective, Function.comp_apply]

theorem angleSimplex_add_const (a : Fin (n + 1) → ℤ) (k : ℤ) :
    (angleSimplex fun i => a i + k) = angleSimplex a := by
  refine ContinuousMap.ext fun s => Circle.exp_eq_exp.2 ⟨k, ?_⟩
  have h : ∑ i, s i * ((a i + k : ℤ) : ℝ) = ∑ i, s i * (a i : ℝ) + k := by
    simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  show 2 * π * ∑ i, s i * ((a i + k : ℤ) : ℝ) = 2 * π * ∑ i, s i * (a i : ℝ) + k * (2 * π)
  rw [h]
  ring

theorem vertexAngle_vertex (a : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    vertexAngle a (simplexVertex i) = 2 * π * a i := by
  simp [vertexAngle, simplexVertex, Pi.single_apply]

/-- The number of turns along an edge of the circle is the difference of those at the ends. -/
theorem winding_angleSimplex (a : Fin 2 → ℤ) :
    winding (.id Circle) (angleSimplex a) = a 1 - a 0 := by
  have h : vertexAngle a (simplexVertex 1) =
      vertexAngle a (simplexVertex 0) + 2 * π * (a 1 - a 0 : ℤ) := by
    rw [vertexAngle_vertex, vertexAngle_vertex]
    push_cast
    ring
  have he : angleSimplex a (simplexVertex 1) = angleSimplex a (simplexVertex 0) :=
    Circle.exp_eq_exp.2 ⟨a 1 - a 0, h.trans (by ring)⟩
  exact winding_eq (v := .id Circle) he (fun _ => rfl) h

end Circle

variable {X : Type} [TopologicalSpace X] {O : Set X}

/-- The winding cochain of a map of a part of a space to the circle, as a cochain of the space. -/
def windingOn (v : C(O, Circle)) : SingularSimplex X 1 → ℤ :=
  Function.extend (fun e : SingularSimplex O 1 => (subtypeInclusion O).comp e) (winding v) 0

theorem windingOn_comp (v : C(O, Circle)) (e : SingularSimplex O 1) :
    windingOn v ((subtypeInclusion O).comp e) = winding v e :=
  Function.Injective.extend_apply (f := fun e : SingularSimplex O 1 => (subtypeInclusion O).comp e)
    (fun _ _ h => ContinuousMap.ext fun s => Subtype.ext (DFunLike.congr_fun h s)) _ _ e

/-- The winding cochain is a cocycle in the part. -/
theorem windingOn_face (v : C(O, Circle)) {σ : SingularSimplex X 2} (hσ : range σ ⊆ O) :
    windingOn v (σ.face 1) = windingOn v (σ.face 2) + windingOn v (σ.face 0) := by
  have h := winding_face v ⟨fun s => ⟨σ s, hσ ⟨s, rfl⟩⟩, by fun_prop⟩
  rw [← windingOn_comp, ← windingOn_comp, ← windingOn_comp] at h
  exact h

/-- **Two cocycles on a torus.**  Let two maps of a part of a space to the circle be the two
coordinates of a torus in this part.  Then there is a cycle modulo two on the torus on which the cup
product of their winding cochains is one. -/
theorem exists_cupTwo_windingOn (u v : C(O, Circle)) (t : C(Circle × Circle, O))
    (hu : ∀ p, u (t p) = p.1) (hv : ∀ p, v (t p) = p.2) :
    ∃ a : TwistedChains X (ZMod 2) 2, chainBoundary X (ZMod 2) 1 a = 0 ∧
      a ∈ twistedWithin (ZMod 2) (range fun p => (t p : X)) 2 ∧
      linearCombination (ZMod 2) (cupTwo (windingOn u) (windingOn v)) a = 1 := by
  let S {n : ℕ} (a b : Fin (n + 1) → ℤ) : SingularSimplex X n :=
    (subtypeInclusion O).comp (t.comp ((angleSimplex a).prodMk (angleSimplex b)))
  have hS : ∀ (a b : Fin 3 → ℤ) i, (S a b).face i = S (a ∘ i.succAbove) (b ∘ i.succAbove) :=
    fun a b i => by simp only [S, ← face_angleSimplex]; rfl
  have hSu : ∀ a b : Fin 2 → ℤ, windingOn u (S a b) = a 1 - a 0 := fun a b => by
    rw [← winding_angleSimplex, ← show u.comp (t.comp ((angleSimplex a).prodMk (angleSimplex b))) =
      angleSimplex a from ContinuousMap.ext fun s => hu _]
    exact windingOn_comp u _
  have hSv : ∀ a b : Fin 2 → ℤ, windingOn v (S a b) = b 1 - b 0 := fun a b => by
    rw [← winding_angleSimplex, ← show v.comp (t.comp ((angleSimplex a).prodMk (angleSimplex b))) =
      angleSimplex b from ContinuousMap.ext fun s => hv _]
    exact windingOn_comp v _
  refine ⟨single (S ![0, 1, 1] ![0, 0, 1]) 1 + single (S ![0, 0, 1] ![0, 1, 1]) 1, ?_, ?_, ?_⟩
  · have hd : ∀ σ : SingularSimplex X 2, chainBoundary X (ZMod 2) 1 (single σ 1) =
        single (σ.face 0) 1 + single (σ.face 1) 1 + single (σ.face 2) 1 := fun σ => by
      simp [Canon.EdgeTwist.boundary, Fin.sum_univ_three, Canon.trivial_height, CharTwo.neg_eq]
    have h0 : angleSimplex (![0, 1, 1] ∘ (0 : Fin 3).succAbove) =
        angleSimplex (![0, 0, 1] ∘ (2 : Fin 3).succAbove) :=
      (congrArg angleSimplex (by decide)).trans (angleSimplex_add_const _ 1)
    have h1 : (![0, 1, 1] ∘ (1 : Fin 3).succAbove : Fin 2 → ℤ) =
      ![0, 0, 1] ∘ (1 : Fin 3).succAbove := by decide
    have h2 : (![0, 1, 1] ∘ (2 : Fin 3).succAbove : Fin 2 → ℤ) =
      ![0, 0, 1] ∘ (0 : Fin 3).succAbove := by decide
    rw [map_add, hd, hd]
    simp only [hS, S, h0, h1, h2]
    exact (congrArg _ (by abel)).trans (ZModModule.add_self _)
  · refine add_mem ?_ ?_ <;> refine single_mem_supported _ _ ?_ <;> rintro _ ⟨s, rfl⟩ <;>
      exact ⟨_, rfl⟩
  · rw [map_add, linearCombination_single, linearCombination_single]
    simp only [cupTwo, hS, hSu, hSv]
    decide

end HandleCalculus.Gompf
