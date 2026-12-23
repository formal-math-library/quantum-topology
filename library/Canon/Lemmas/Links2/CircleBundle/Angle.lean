/-
Sections of circle bundles over singular simplices, and the angles between them.
-/
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Canon.Lemmas.CobordismLow.HomotopyLifting
import Canon.Topology.PrincipalBundle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sections of circle bundles over simplices

## Main results

* `Published2.CircleBundle.exists_lift`: a principal bundle has sections over singular simplices.
* `Published2.CircleBundle.exists_angle`: two of them differ by a continuous angle, for a circle
  bundle.
* `Published2.CircleBundle.sub_eq_sub_of_exp`: changes of angles are determined by the rotations.
-/

open Set unitInterval Bundle

namespace Published2.CircleBundle

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] {n : ℕ}

/-- A singular simplex of the base of a principal bundle lifts. -/
theorem exists_lift {G : Type*} [Group G] [TopologicalSpace G] [MulAction G P] {p : P → X}
    (h : IsPrincipalBundle G p) (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ L : C(stdSimplex ℝ (Fin (n + 1)), P), ∀ x, p (L x) = f x := by
  choose e he _ using fun x : X ↦ h x
  let v : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
  have hmem (q : stdSimplex ℝ (Fin (n + 1)) × I) :
      (1 - (q.2 : ℝ)) • v.1 + (q.2 : ℝ) • q.1.1 ∈ stdSimplex ℝ (Fin (n + 1)) :=
    convex_stdSimplex ℝ _ v.2 q.1.2 (sub_nonneg.2 q.2.2.2) q.2.2.1 (by ring)
  let H : C(stdSimplex ℝ (Fin (n + 1)) × I, X) :=
    f.comp ⟨fun q ↦ ⟨_, hmem q⟩, Continuous.subtype_mk (by fun_prop) _⟩
  obtain ⟨q, hq⟩ := h.surjective (f v)
  obtain ⟨L, hL, -⟩ := CobordismLow.exists_homotopyLift e (fun b ↦ ⟨b, he b⟩) H
    (ContinuousMap.const _ q) fun z ↦ hq.trans (congrArg f (Subtype.ext (by simp)))
  exact ⟨⟨fun x ↦ L (x, 1), L.continuous.comp (by fun_prop)⟩,
    fun x ↦ (hL (x, 1)).trans (congrArg f (Subtype.ext (by simp)))⟩

/-- A rotation that depends continuously on a point of a simplex has a continuous angle, counted in
full turns. -/
theorem exists_turn (g : C(stdSimplex ℝ (Fin (n + 1)), Circle)) :
    ∃ θ : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ t, Circle.exp (2 * Real.pi * θ t) = g t := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g
    (a₀ := stdSimplex.vertex 0) (e₀ := Complex.arg (g (stdSimplex.vertex 0) : ℂ))
    (Circle.exp_arg _)
  refine ⟨⟨fun t ↦ θ t / (2 * Real.pi), by fun_prop⟩, fun t ↦ ?_⟩
  show Circle.exp (2 * Real.pi * (θ t / (2 * Real.pi))) = g t
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact congrFun hθ t

/-- Two sections of a circle bundle over a singular simplex differ by a continuous angle. -/
theorem exists_angle [MulAction Circle P] {p : P → X} (h : IsPrincipalBundle Circle p)
    (a b : C(stdSimplex ℝ (Fin (n + 1)), P)) (hab : ∀ t, p (a t) = p (b t)) :
    ∃ θ : C(stdSimplex ℝ (Fin (n + 1)), ℝ),
      ∀ t, b t = Circle.exp (2 * Real.pi * θ t) • a t := by
  obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq h a b hab
  obtain ⟨θ, hθ⟩ := exists_turn g
  exact ⟨θ, fun t ↦ by rw [hθ, hg]⟩

/-- Rotations by two angles agree exactly when the angles differ by full turns. -/
theorem exp_eq_exp_iff {a b : ℝ} :
    Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) ↔ ∃ k : ℤ, a = b + k := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun k ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans (by ring))

/-- The change of an angle between two points of a simplex is determined by the rotations. -/
theorem sub_eq_sub_of_exp {θ φ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)}
    (h : ∀ t, Circle.exp (2 * Real.pi * θ t) = Circle.exp (2 * Real.pi * φ t))
    (x y : stdSimplex ℝ (Fin (n + 1))) : θ y - θ x = φ y - φ x := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  choose k hk using fun t ↦ exp_eq_exp_iff.1 (h t)
  have hc : Continuous fun t ↦ (k t : ℝ) := by
    have e : (fun t ↦ (k t : ℝ)) = fun t ↦ θ t - φ t := funext fun t ↦ by rw [hk t]; ring
    rw [e]
    fun_prop
  have hk' : k x = k y :=
    PreconnectedSpace.constant this (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hc)
  rw [hk x, hk y, hk']
  ring

/-- The alternating sum over the sides of a triangle of the changes of a function of its vertices
is zero. -/
theorem sum_vertex_sub (a : Fin 3 → ℝ) :
    ∑ i : Fin 3, (-1) ^ (i : ℕ) * (a (i.succAbove 1) - a (i.succAbove 0)) = 0 := by
  simp only [Fin.sum_univ_three, show (0 : Fin 3).succAbove 1 = 2 from rfl,
    show (0 : Fin 3).succAbove 0 = 1 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
    show (1 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
    show (2 : Fin 3).succAbove 0 = 0 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

end Published2.CircleBundle
