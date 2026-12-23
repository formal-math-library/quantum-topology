/-
The link of small circles in a row is trivial.
-/
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GraphLinks
import Canon.Lemmas.FurtherProofs.SplitCircles.SphereRowLink

/-!
# The link of the circles in a row is trivial

The great circle and the small circles beside it lie on a hemisphere, so they have a projection
without crossings.

## Main result

* `FurtherProofs.SplitCircles.isotopicB_rowLink`
-/

open scoped Manifold ContDiff
open Set Metric Lasagna.SphereSquare Diagram

noncomputable section

namespace FurtherProofs.SplitCircles

/-- The circles in a row lie on a hemisphere, and the first circle is its boundary. -/
private theorem rowLink_apply {n : ℕ} (i : Fin (n + 1)) (t : ℝ) :
    (rowLink n i t : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      (i = 0 → (rowLink n i t : EuclideanSpace ℝ (Fin 4)) 2 = 0) ∧
        (i ≠ 0 → 0 < (rowLink n i t : EuclideanSpace ℝ (Fin 4)) 2) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : ‖Knot.unknot 0 t‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_three, Knot.unknot, Knot.unknotCurve]
    rw [rowLink_zero, Knot.Link.coe_toSphere_apply_of_norm_eq_one _ h]
    exact ⟨rfl, fun _ => rfl, fun h => (h rfl).elim⟩
  · obtain ⟨c, hc, h⟩ := complexCoords_spherePoint (0, rowPlace j (Complex.exp (t * Complex.I)))
    rw [← rowLink_succ, Circle.exp_zero, Circle.coe_one, mul_one] at h
    refine ⟨congrArg (fun z => z.2.im) h, fun h => (Fin.succ_ne_zero j h).elim, fun _ => ?_⟩
    exact (mul_pos hc (Real.exp_pos _)).trans_eq (congrArg (fun z => z.2.re) h).symm

/-- **The link of the circles in a row is trivial.** -/
theorem isotopicB_rowLink (n : ℕ) : (rowLink n).IsotopicB (Knot.unlink (n + 1)).toSphere := by
  obtain ⟨L, hL, hLc⟩ := Knot.Link.exists_toSphere_eq (rowLink n) fun i t h => by
    have h1 := (rowLink_apply i t).1
    rw [h] at h1
    simp [Knot.spherePole] at h1
  -- the projection from the pole is the flat one
  have hc (i t) : L i t = !₂[(rowLink n i t : EuclideanSpace ℝ (Fin 4)) 0,
      (rowLink n i t : EuclideanSpace ℝ (Fin 4)) 1,
      (rowLink n i t : EuclideanSpace ℝ (Fin 4)) 2] := by
    rw [hLc, Knot.stereoProj, (rowLink_apply i t).1, sub_zero, inv_one, one_smul]
  have hs (i t) : L i t 0 ^ 2 + L i t 1 ^ 2 + L i t 2 ^ 2 = 1 := by
    have h1 := (rowLink_apply i t).1
    have h2 := mem_sphere_zero_iff_norm.1 (rowLink n i t).2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h2
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, h1] at h2
    rw [hc]
    simpa using h2
  have h2 (j : Fin n) (t) : 0 < L j.succ t 2 := by
    rw [hc]
    exact (rowLink_apply j.succ t).2.2 (Fin.succ_ne_zero j)
  let Q : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j : Fin n, range (L j.succ)
  have hQ {i t} (h : L i t ∈ Q) : 0 < L i t 2 := by
    obtain ⟨j, s, e⟩ := mem_iUnion.1 h
    exact e ▸ h2 j s
  rw [← hL]
  refine (SingularCube.isotopicB_unlink_of_graph (H := 0) contDiff_const (Q := Q)
    (isClosed_iUnion_of_finite fun j => (L.isCompact_range_component _).isClosed) ?_
    (fun i t h h0 => L.deriv_ne_zero i t ?_) ?_ ?_).toSphere
  · rintro q hq q' hq' h
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨j', s', rfl⟩ := mem_iUnion.1 hq'
    have e0 : L j.succ s 0 = L j'.succ s' 0 := congrArg (· 0) h
    have e1 : L j.succ s 1 = L j'.succ s' 1 := congrArg (· 1) h
    have e2 := (hs j.succ s).trans (hs j'.succ s').symm
    rw [e0, e1, add_right_inj, sq_eq_sq₀ (h2 j s).le (h2 j' s').le] at e2
    ext k
    fin_cases k
    exacts [e0, e1, e2]
  · have hd (k : Fin 3) : HasDerivAt (fun s => L i s k) (deriv (L i) t k) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    have h1 := ((((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)).unique
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (.of_forall (hs i)))
    have e0 : deriv (L i) t 0 = 0 := congrArg (· 0) h0
    have e1 : deriv (L i) t 1 = 0 := congrArg (· 1) h0
    ext k
    fin_cases k
    exacts [e0, e1, by simpa [e0, e1, (hQ h).ne'] using h1]
  · rintro q hq
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
    exact h2 j s
  · rintro q ⟨hq, hq'⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
    rw [hc]
    refine (rowLink_apply i s).2.1 (by_contra fun h => hq' ?_)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h
    exact mem_iUnion.2 ⟨j, s, rfl⟩

end FurtherProofs.SplitCircles
