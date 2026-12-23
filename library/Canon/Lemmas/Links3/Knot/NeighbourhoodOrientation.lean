/-
A solid torus in the 3-sphere or its mirror image is an oriented tubular neighbourhood.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Knot.Quandle
import Canon.Lemmas.Topology.LocalDegreeDichotomy

/-!
# The orientation of an embedded solid torus

The local degree of a locally injective map is constant on a connected open set.  So an open
embedding of `S¹ × ℂ` in the 3-sphere preserves orientation, or its composite with a reflection of
the sphere does.

## Main results

* `LocalDegree.forall_isOrientationPreservingAt_or`: the constancy of the local degree.
* `Knot.isOrientedNeighbourhood_or`: an open embedding of `S¹ × ℂ` or its mirror image is an
  oriented tubular neighbourhood of its core.
-/

open Metric Set Filter Topology Module

/-- In dimension at least two, a locally injective continuous map of a connected open set, or its
composite with a reflection, has local degree one everywhere. -/
theorem LocalDegree.forall_isOrientationPreservingAt_or {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → E} {W : Set E}
    (hE : 2 ≤ finrank ℝ E) (hW : IsPreconnected W)
    (hg : ∀ x ∈ W, ∃ U, IsOpen U ∧ x ∈ U ∧ ContinuousOn g U ∧ InjOn g U) (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1) :
    (∀ x ∈ W, IsOrientationPreservingAt g x) ∨ ∀ x ∈ W, IsOrientationPreservingAt (R ∘ g) x := by
  let A : Set E := {x | IsOrientationPreservingAt g x}
  let B : Set E := {x | IsOrientationPreservingAt (R ∘ g) x}
  have hA : interior A ⊆ A := interior_subset
  have hB : interior B ⊆ B := interior_subset
  refine (isPreconnected_iff_subset_of_disjoint.1 hW _ _ (isOpen_interior (s := A))
    (isOpen_interior (s := B)) (fun x hx => ?_) (eq_empty_of_forall_notMem ?_)).imp
      (fun h x hx => hA (h hx)) fun h x hx => hB (h hx)
  · obtain ⟨U, hU, hxU, hc, hi⟩ := hg x hx
    exact (isOrientationPreservingAt_or_comp hE hU hc hi hxU R hR).imp
      (fun h => mem_interior_iff_mem_nhds.2 (eventually_isOrientationPreservingAt hU hc hi hxU h))
      fun h => mem_interior_iff_mem_nhds.2 (eventually_isOrientationPreservingAt hU
        (R.continuous.comp_continuousOn hc) (R.injective.comp_injOn hi) hxU h)
  · rintro x ⟨hx, h, h'⟩
    obtain ⟨U, hU, hxU, hc, hi⟩ := hg x hx
    exact not_isOrientationPreservingAt_comp hU hc hi hxU R hR (hA h) (hB h')

namespace Knot

/-- An open embedding of `S¹ × ℂ` in the 3-sphere or its mirror image is an oriented tubular
neighbourhood of its core. -/
theorem isOrientedNeighbourhood_or
    {μ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hμ : IsOpenEmbedding μ) :
    IsOrientedNeighbourhood (fun z => μ (z, 0)) μ ∨
      IsOrientedNeighbourhood (fun z => mirrorReflection (μ (z, 0))) (mirrorReflection ∘ μ) := by
  let W : Set (EuclideanSpace ℝ (Fin 4)) := {u | 0 < u 0 ∧ u 2 ^ 2 + u 3 ^ 2 < 1}
  let g (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
    v 0 • (μ (Circle.exp (v 1), (discPoint ⟨v 2, v 3⟩ : ℂ)) : EuclideanSpace ℝ (Fin 4))
  have hW : Convex ℝ W := convex_iff_forall_pos.2 fun u hu v hv a b ha hb hab => by
    refine ⟨add_pos (mul_pos ha hu.1) (mul_pos hb hv.1), ?_⟩
    change (a * u 2 + b * v 2) ^ 2 + (a * u 3 + b * v 3) ^ 2 < 1
    obtain rfl : a = 1 - b := by linarith
    nlinarith [hu.2, hv.2, mul_nonneg (mul_pos ha hb).le
      (add_nonneg (sq_nonneg (u 2 - v 2)) (sq_nonneg (u 3 - v 3)))]
  have hWo : IsOpen W := by
    have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 4) => u 0 := by fun_prop
    have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 4) => u 2 ^ 2 + u 3 ^ 2 := by fun_prop
    exact (isOpen_lt continuous_const h0).inter (isOpen_lt h1 continuous_const)
  have hgv {v} (hv : v ∈ W) :
      g v = v 0 • (μ (Circle.exp (v 1), ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4)) := by
    have h : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq]
      exact hv.2.le
    simp only [g, discPoint, max_eq_left h, Complex.ofReal_one, div_one]
  have hg : ∀ x ∈ W, ∃ U, IsOpen U ∧ x ∈ U ∧ ContinuousOn g U ∧ InjOn g U := fun x hx => by
    refine ⟨W ∩ ball x Real.pi, hWo.inter isOpen_ball, ⟨hx, mem_ball_self Real.pi_pos⟩, ?_, ?_⟩
    · have h : Continuous fun v : EuclideanSpace ℝ (Fin 4) => (⟨v 2, v 3⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun v : EuclideanSpace ℝ (Fin 4) => (v 2, v 3)) (by fun_prop)
      have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 4) => v 0 := by fun_prop
      have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 4) => Circle.exp (v 1) := by fun_prop
      exact (h0.smul (continuous_subtype_val.comp
        (hμ.continuous.comp (h1.prodMk h)))).continuousOn.congr fun v hv => hgv hv.1
    · intro v hv v' hv' h
      rw [hgv hv.1, hgv hv'.1] at h
      have h0 := congrArg norm h
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_of_nonneg hv.1.1.le, Real.norm_of_nonneg hv'.1.1.le] at h0
      rw [h0] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hμ.injective (Subtype.ext
        (smul_right_injective _ hv'.1.1.ne' h)))
      have h3 := Complex.ext_iff.1 h2
      have h4 {w} (hw : w ∈ ball x Real.pi) : w 1 ∈ Ico (x 1 - Real.pi) (x 1 + Real.pi) := by
        have h := abs_le.1 (PiLp.norm_apply_le (w - x) 1)
        rw [PiLp.sub_apply] at h
        have := mem_ball_iff_norm.1 hw
        constructor <;> linarith
      ext i
      fin_cases i
      exacts [h0, Circle.exp_injOn_Ico (by linarith) (h4 hv.2) (h4 hv'.2) h1, h3.1, h3.2]
  refine (LocalDegree.forall_isOrientationPreservingAt_or (by simp) hW.isPreconnected hg
    (SphereDegree.coordReflection 2) (SphereDegree.det_coordReflection 2)).imp
    (fun h => ⟨hμ, fun z => rfl, fun u h0 h1 => h u ⟨h0, h1⟩⟩)
    fun h => ⟨mirrorReflection.isOpenEmbedding.comp hμ, fun z => rfl, fun u h0 h1 =>
      (h u ⟨h0, h1⟩).congr (.of_forall fun v => ?_)⟩
  exact map_smul _ _ _

end Knot
