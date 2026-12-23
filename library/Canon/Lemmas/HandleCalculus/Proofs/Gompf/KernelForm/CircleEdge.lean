/-
The edge round the circle, and closed curves that do not bound.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Push
import Canon.Lemmas.Links2.Proofs.SingularHomology.Cone
import Canon.Lemmas.SingularHomology.WindingCochain

/-!
# The edge round the circle

A map to the circle has a cocycle that counts its turns, with values in any ring.  So a closed
curve along which some map to the circle turns once is not a boundary.

## Main definitions

* `Canon.EdgeTwist.circleEdge`: the edge that runs once round the circle.

## Main results

* `Canon.EdgeTwist.exists_windingCocycle`: the cocycle.
* `Canon.EdgeTwist.boundary_ne_smul_circleEdge`: closed curves that do not bound.
-/

open Finsupp Set AlgebraicTopology

noncomputable section

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- **The winding cocycle** of a map to the circle, with values in any ring: on a closed edge it is
the number of turns. -/
theorem exists_windingCocycle (q : C(X, UnitAddCircle)) (R : Type) [CommRing R] :
    ∃ φ : SingularSimplex X 1 → R, (EdgeTwist.trivial X R).coboundary 1 φ = 0 ∧
      ∀ (σ : SingularSimplex X 1) (g : C(ClosedSimplex 1, ℝ)) (m : ℤ),
        (∀ s, (g s : UnitAddCircle) = q (σ s)) → σ (simplexVertex 0) = σ (simplexVertex 1) →
          g (simplexVertex 1) = g (simplexVertex 0) + m → φ σ = m := by
  let L : X → ℝ := fun x => (AddCircle.equivIco (1 : ℝ) 0 (q x) : ℝ)
  have hL : ∀ x, (L x : UnitAddCircle) = q x := fun x => AddCircle.coe_equivIco
  choose ℓ hℓ using fun σ : SingularSimplex X 1 => exists_lift_simplex q σ
  choose w hw using fun σ : SingularSimplex X 1 =>
    AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 (show (((ℓ σ (simplexVertex 1) -
      L (σ (simplexVertex 1))) - (ℓ σ (simplexVertex 0) -
      L (σ (simplexVertex 0))) : ℝ) : UnitAddCircle) = 0 by
      simp only [AddCircle.coe_sub, hℓ, hL, sub_self])
  have hconn : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  -- the number is computed with any lift
  have hlift : ∀ (σ : SingularSimplex X 1) (g : C(ClosedSimplex 1, ℝ)),
      (∀ s, (g s : UnitAddCircle) = q (σ s)) → (w σ : ℝ) =
        (g (simplexVertex 1) - L (σ (simplexVertex 1))) -
          (g (simplexVertex 0) - L (σ (simplexVertex 0))) := by
    intro σ g hg
    have h := lift_sub_eq_of_coe_eq (ℓ σ).continuous g.continuous
      (fun s => (hℓ σ s).trans (hg s).symm) (simplexVertex 1) (simplexVertex 0)
    have h2 := hw σ
    rw [zsmul_eq_mul, mul_one] at h2
    rw [h2]
    linarith
  refine ⟨fun σ => w σ, funext fun τ => ?_, fun σ g m hg hσ hm => ?_⟩
  · obtain ⟨g, hg⟩ := exists_lift_simplex q τ
    have key := fun i : Fin 3 => hlift (τ.face i) (g.comp ⟨stdSimplex.map i.succAbove,
      stdSimplex.continuous_map _⟩) fun s => hg _
    have hv : ∀ (i : Fin 3) (m : Fin 2),
        stdSimplex.map i.succAbove (simplexVertex m) = simplexVertex (i.succAbove m) := fun i m =>
      stdSimplex.map_vertex _ _
    have hf : ∀ (i : Fin 3) (m : Fin 2), τ.face i (simplexVertex m) =
      τ (simplexVertex (i.succAbove m)) := fun i m => congrArg τ (hv i m)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv, hf] at key
    rw [trivial_coboundary_one]
    have h0 : w (τ.face 0) - w (τ.face 1) + w (τ.face 2) = 0 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      rw [key, key, key, show (0 : Fin 3).succAbove 0 = 1 by decide,
        show (0 : Fin 3).succAbove 1 = 2 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
        show (1 : Fin 3).succAbove 1 = 2 by decide, show (2 : Fin 3).succAbove 0 = 0 by decide,
        show (2 : Fin 3).succAbove 1 = 1 by decide]
      simp
    exact_mod_cast congrArg (Int.cast : ℤ → R) h0
  · have h := hlift σ g hg
    rw [hσ, hm] at h
    have : w σ = m := by exact_mod_cast (show (w σ : ℝ) = m by linarith)
    exact congrArg _ this

/-- The edge that runs once round the circle. -/
def circleEdge : SingularSimplex Circle 1 where
  toFun t := Circle.exp (2 * Real.pi * t 1)
  continuous_toFun := Circle.exp.continuous.comp
    (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))

/-- The ends of the edge round the circle. -/
theorem circleEdge_vertex (i : Fin 2) : circleEdge (simplexVertex i) = 1 := by
  fin_cases i <;> simp [circleEdge, simplexVertex, Circle.exp_two_pi]

/-- The edge round the circle is a cycle if its unit is one. -/
theorem boundary_circleEdge {θ : EdgeTwist Circle R} (h : θ.val circleEdge = 1) :
    θ.boundary 0 (single circleEdge 1) = 0 := by
  rw [boundary_single_ends, h, Units.val_one, one_smul, circleEdge_vertex, circleEdge_vertex,
    sub_self]

/-- **A closed curve with a map to the circle that turns once** does not bound, and no multiple of
it does. -/
theorem boundary_ne_smul_circleEdge {γ : C(Circle, X)} {q : C(X, Circle)} (h : ∀ s, q (γ s) = s)
    {m : R} (hm : m ≠ 0) (w : TwistedChains X R 2) : (EdgeTwist.trivial X R).boundary 1 w ≠
      m • pushTwisted R γ 1 (single circleEdge 1) := by
  intro hw
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  obtain ⟨φ, hφ, hφ'⟩ := exists_windingCocycle (⟨fun x => e.symm (q x), by fun_prop⟩) R
  have h1 := (EdgeTwist.trivial X R).linearCombination_boundary φ w
  have h2 : φ (γ.comp circleEdge) = (1 : ℤ) := hφ' _
    ⟨fun t => t 1, (continuous_apply 1).comp continuous_subtype_val⟩ 1 (fun t => e.injective ?_)
    (congrArg γ ((circleEdge_vertex 0).trans (circleEdge_vertex 1).symm)) (by simp [simplexVertex])
  · rw [hφ, hw, map_smul, pushTwisted_single, linearCombination_single, h2, one_smul, Int.cast_one,
      smul_eq_mul, mul_one, linearCombination_zero, LinearMap.zero_apply] at h1
    exact hm h1
  · show e ((t 1 : ℝ) : UnitAddCircle) = e (e.symm (q (γ (circleEdge t))))
    rw [h, e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
    rfl

end Canon.EdgeTwist

end
