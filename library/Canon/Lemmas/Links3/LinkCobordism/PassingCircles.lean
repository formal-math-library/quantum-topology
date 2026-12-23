/-
The surface of two circles that pass each other at different heights.
-/
import Canon.Lemmas.Links3.Knot.EventTimeChange
import Canon.Lemmas.Links3.Knot.RaisedCurves
import Canon.Lemmas.Links3.LinkCobordism.MorseSlice
import Canon.Lemmas.Links3.LinkCobordism.MovingSlice
import Canon.Published3.Knot.LinkFamily

/-!
# Two circles that pass each other

Two horizontal unit circles at different heights approach each other until their projections
overlap. Halfway the projections touch, so that the slice of the surface that the circles sweep out
has no regular projection, although the surface is nowhere horizontal.

## Main results

* `Published3.PlaneHomotopy.isInGeneralPosition_approach`: the projections are in general position.
* `Published3.LinkCobordism.exists_passing_circles`: the moving circles and their surface.
-/

open scoped Manifold ContDiff
open Set Diagram

namespace Published3.PlaneHomotopy

/-- The derivative of the distance of the two circles. -/
theorem hasDerivAt_approach (u : ℝ) : HasDerivAt (fun u : ℝ => 3 - 2 * u) (-2) u := by
  simpa using ((hasDerivAt_id' u).const_mul 2).const_sub 3

/-- Two unit circles whose distance shrinks from `3` to `1` are in general position. -/
theorem isInGeneralPosition_approach :
    IsInGeneralPosition fun u => MovingCircles.pair (3 - 2 * u) := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 3 - 2 * u :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hs : ∀ U, IsSmoothOn (fun u => MovingCircles.pair (3 - 2 * u)) U := fun U i => by
    refine ⟨ContDiff.contDiffOn ?_, fun u _ => PlaneCurve.periodic_circleAt _ _⟩
    rw [contDiff_euclidean]
    intro j
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 - 2 * p.1 := hg.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
    fin_cases i <;> fin_cases j
    exacts [contDiff_const.add h2, contDiff_const.add h3, h1.add h2, contDiff_const.add h3]
  refine ⟨hs _, fun e he => ?_⟩
  by_cases h1 : 3 - 2 * e = 2
  · exact Or.inr ⟨⟨by linarith, by linarith⟩, Or.inr (Or.inl ⟨⟨_, Filter.univ_mem, hs _⟩,
      0, 1, 0, _, MovingCircles.isTangencyTime_pair (hasDerivAt_approach e) (by norm_num) h1⟩)⟩
  · exact Or.inl (MovingCircles.isGeneric_pair (by linarith [he.2]) h1)

end Published3.PlaneHomotopy

namespace Published3.LinkCobordism

/-- **Two circles that pass each other.**  The projections of the moving link `F` are in general
position, the slices of the surface `S` are the links of `F`, the slice at the time `1 / 2` has no
regular projection, and no critical point of the time lies on it. -/
theorem exists_passing_circles : ∃ (K₀ K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 2) (S : Knot.LinkCobordism K₀ K₁)
    (F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2),
    PlaneHomotopy.IsInGeneralPosition (fun u i s => vertProj (F.toFun u i s)) ∧
      (∀ u, timeSlice S u = ⋃ i, range (F.toFun u i)) ∧
        ¬ HasRegularProjectionOver S (1 / 2) univ ∧ ∀ x k, ¬ HasMorseIndex S (x, 1 / 2) k := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 3 - 2 * u :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  obtain ⟨G, hG, hGc⟩ := Knot.Link.exists_family_over_circlesAt
    (P := fun u => ![(0, 0), (3 - 2 * u, 0)]) fun i => by
      fin_cases i
      exacts [contDiff_const, hg.prodMk contDiff_const]
  have hc : (fun u i s => vertProj (G u i s)) = fun u => MovingCircles.pair (3 - 2 * u) := by
    funext u i s
    exact hGc u i s
  obtain ⟨hs, S, hS⟩ := exists_timeSlice_eq G hG
  have hS' : timeSlice S (1 / 2) = (G (1 / 2)).carrier := by rw [hS, clock_half]
  have hne : ∀ x ∈ (G (1 / 2)).carrier,
      ∃ w ∈ tangentConeAt ℝ S.carrier (x, 1 / 2), w.2 ≠ 0 := by
    intro x hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    have h := exists_ne_zero_of_family (S := S) (c := fun u s => G (clock u) i s) one_pos (hs i)
      (fun u _ s => by
        rw [sub_zero, mul_one, zero_add, hS]
        exact mem_iUnion.2 ⟨i, s, rfl⟩) (u := 1 / 2) (by constructor <;> norm_num) s
    rw [sub_zero, mul_one, zero_add] at h
    simpa only [clock_half] using h
  refine ⟨_, _, S, ⟨fun u => G (clock u), fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hs i),
    fun u _ => ⟨G (clock u), rfl⟩⟩, ?_, hS, fun hr => ?_, fun x k hk => ?_⟩
  · refine PlaneHomotopy.IsInGeneralPosition.comp_time (c := fun u i s => vertProj (G u i s))
      (σ := clock) ?_ (Knot.contDiff_smoothStep _ _) (fun u _ => clock_mem u)
      fun u _ hu => deriv_clock_ne_zero hu
    rw [hc]
    exact PlaneHomotopy.isInGeneralPosition_approach
  · have h1 := (hasRegularProjectionOver_univ_iff_isGeneric hS' hne).1 hr
    have h2 := congrFun hc (1 / 2) ▸ h1
    have h3 := MovingCircles.isTangencyTime_pair (PlaneHomotopy.hasDerivAt_approach (1 / 2))
      (by norm_num) (by norm_num)
    exact h2.transversal 0 1 0 _ ⟨h3.eq, h3.not_sameParam⟩ h3.planeDet_eq_zero
  · obtain ⟨V, φ, hφ, q, hq, hqx, hcr, -⟩ := hk
    have hxS : (x, 1 / 2) ∈ S.carrier := hqx ▸ hφ.mapsTo hq
    obtain ⟨w, hw, hw0⟩ := hne x (hS' ▸ hxS)
    exact hw0 ((isCriticalPoint_iff_tangent hxS).1 ⟨V, φ, hφ, q, hq, hqx, hcr.2.1⟩ w hw)

end Published3.LinkCobordism
