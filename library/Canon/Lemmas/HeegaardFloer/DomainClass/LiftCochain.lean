/-
The integral cochain of a map to the circle and a real function that lifts it at each point.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.Duality.Support
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The winding cochain of a function to the circle relative to a lift

Let `θ` be a map of a space to the unit circle and `g` a real function with `θ = exp (2 π i g)`,
continuous or not.  Along every singular one-simplex the increase of a continuous lift of `θ` less
that of `g` is an integer.  These numbers form a cocycle.  It vanishes on the simplices in every
set on which `g` is continuous, and the cocycles of two functions differ by the coboundary of
their difference.

## Main definitions and results

* `AlgebraicTopology.IsLiftCochain θ g b`: `b` is the cochain above.
* `AlgebraicTopology.exists_isLiftCochain`: it exists.
* `AlgebraicTopology.IsLiftCochain.singularCoboundary_eq_zero`: it is a cocycle.
-/

open CategoryTheory Simplicial Opposite Set SingularSimplex

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cochain `b` takes on every singular one-simplex the increase of a lift of `θ` less that
of the function `g`. -/
def IsLiftCochain (θ : X → ℂ) (g : X → ℝ) (b : singularCochain X ℤ 1) : Prop :=
  ∀ (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) (F : C(stdSimplex ℝ (Fin 2), ℝ)),
    (∀ t, θ (toMap σ t) = Circle.exp (2 * Real.pi * F t)) →
      (b σ : ℝ) = F (stdSimplex.vertex 1) - g (toMap σ (stdSimplex.vertex 1)) -
        (F (stdSimplex.vertex 0) - g (toMap σ (stdSimplex.vertex 0)))

/-- Two real numbers with the same image on the circle differ by an integer. -/
theorem exists_int_sub_of_exp_eq {s t : ℝ}
    (h : (Circle.exp (2 * Real.pi * s) : ℂ) = Circle.exp (2 * Real.pi * t)) :
    ∃ k : ℤ, s - t = k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext h)
  refine ⟨k, ?_⟩
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  refine mul_left_cancel₀ hπ ?_
  linarith

/-- A map to the circle has a lift on every simplex. -/
theorem exists_lift_exp {θ : X → ℂ} (hθ : Continuous θ) (hn : ∀ x, ‖θ x‖ = 1) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ t, θ (σ t) = Circle.exp (2 * Real.pi * F t) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  let f : C(stdSimplex ℝ (Fin (n + 1)), Circle) :=
    ⟨fun t => ⟨θ (σ t), mem_sphere_zero_iff_norm.2 (hn _)⟩, by fun_prop⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f (stdSimplex.vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (stdSimplex.vertex 0) t ht
  refine ⟨⟨fun t => F t / (2 * Real.pi), by fun_prop⟩, fun t => ?_⟩
  have h := congrArg Subtype.val (congrFun hF t)
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simp only [ContinuousMap.coe_mk, mul_div_cancel₀ _ hπ]
  exact h.symm

/-- Two continuous lifts of one map of a connected space to the circle differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {W : Type*} [TopologicalSpace W] [PreconnectedSpace W] {F G : W → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ s, (Circle.exp (2 * Real.pi * F s) : ℂ) = Circle.exp (2 * Real.pi * G s)) (a b : W) :
    F a - G a = F b - G b := by
  choose k hk using fun s => exists_int_sub_of_exp_eq (h s)
  have hc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    exact (hF.sub hG).congr hk
  rw [hk, hk, PreconnectedSpace.constant inferInstance hc]

/-- **The cochain of a map to the circle and a lift at each point.** -/
theorem exists_isLiftCochain {θ : X → ℂ} (hθ : Continuous θ) {g : X → ℝ}
    (hg : ∀ x, θ x = Circle.exp (2 * Real.pi * g x)) :
    ∃ b : singularCochain X ℤ 1, IsLiftCochain θ g b := by
  have hn : ∀ x, ‖θ x‖ = 1 := fun x => by rw [hg]; exact Circle.norm_coe _
  choose F hF using fun σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ =>
    exists_lift_exp hθ hn (toMap σ)
  have hk : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, ∀ t,
      ∃ k : ℤ, F σ t - g (toMap σ t) = k := fun σ t =>
    exists_int_sub_of_exp_eq ((hF σ t).symm.trans (hg _))
  choose k hk using hk
  refine ⟨fun σ => k σ (stdSimplex.vertex 1) - k σ (stdSimplex.vertex 0), fun σ G hG => ?_⟩
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h := sub_eq_sub_of_exp_eq (F σ).continuous G.continuous
    (fun t => (hF σ t).symm.trans (hG t)) (stdSimplex.vertex 1) (stdSimplex.vertex 0)
  push_cast
  rw [← hk, ← hk]
  linarith

namespace IsLiftCochain

variable {θ : X → ℂ} {g g' : X → ℝ} {b b' : singularCochain X ℤ 1}

/-- The cochain is a cocycle. -/
theorem singularCoboundary_eq_zero (hb : IsLiftCochain θ g b) (hθ : Continuous θ)
    (hn : ∀ x, ‖θ x‖ = 1) : singularCoboundary ℤ X ℤ 1 b = 0 := by
  funext τ
  obtain ⟨F, hF⟩ := exists_lift_exp hθ hn (toMap τ)
  have key (i : Fin 3) : (b ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) : ℝ) =
      F (stdSimplex.vertex (i.succAbove 1)) - g (toMap τ (stdSimplex.vertex (i.succAbove 1))) -
        (F (stdSimplex.vertex (i.succAbove 0)) -
          g (toMap τ (stdSimplex.vertex (i.succAbove 0)))) := by
    have h := hb ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)
      (F.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) fun t => by
        rw [toMap_δ_apply]
        exact hF _
    simpa only [toMap_δ_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      stdSimplex.map_vertex] using h
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
  apply Int.cast_injective (α := ℝ)
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, key]
  rw [show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide]
  simp

/-- The cochains of two functions differ by the coboundary of the difference. -/
theorem singularCoboundary_functionCochain (hb : IsLiftCochain θ g b) (hb' : IsLiftCochain θ g' b')
    (hθ : Continuous θ) (hn : ∀ x, ‖θ x‖ = 1) {f : X → ℤ} (hf : ∀ x, (f x : ℝ) = g x - g' x) :
    singularCoboundary ℤ X ℤ 0 (functionCochain ℤ f) = b' - b := by
  funext σ
  obtain ⟨F, hF⟩ := exists_lift_exp hθ hn (toMap σ)
  rw [singularCoboundary_zero_apply, Pi.sub_apply]
  apply Int.cast_injective (α := ℝ)
  have h0 : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) default =
      toMap σ (stdSimplex.vertex 1) := by
    rw [toMap_δ_apply, Subsingleton.elim default (stdSimplex.vertex 0), stdSimplex.map_vertex]
    rfl
  have h1 : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) default =
      toMap σ (stdSimplex.vertex 0) := by
    rw [toMap_δ_apply, Subsingleton.elim default (stdSimplex.vertex 0), stdSimplex.map_vertex]
    rfl
  rw [functionCochain, functionCochain, h0, h1, Int.cast_sub, Int.cast_sub, hf, hf, hb σ F hF,
    hb' σ F hF]
  ring

/-- The cochain vanishes on the simplices in a set on which the function is continuous. -/
theorem eq_zero_of_continuousOn (hb : IsLiftCochain θ g b)
    (hg : ∀ x, θ x = Circle.exp (2 * Real.pi * g x)) {D : Set X} (hgD : ContinuousOn g D)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) (hσ : ∀ t, toMap σ t ∈ D) : b σ = 0 := by
  have h := hb σ ⟨fun t => g (toMap σ t), hgD.comp_continuous (toMap σ).continuous hσ⟩
    fun t => hg _
  simpa using h

/-- The pull-back of the cochain along a map. -/
theorem map (hb : IsLiftCochain θ g b) (ι : C(Y, X)) :
    IsLiftCochain (θ ∘ ι) (g ∘ ι) (singularCochainMap ℤ ℤ 1 ι b) := fun _ F hF =>
  hb _ F hF

end IsLiftCochain

end AlgebraicTopology
