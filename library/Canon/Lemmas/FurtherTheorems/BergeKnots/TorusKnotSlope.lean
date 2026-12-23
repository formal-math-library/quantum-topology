/-
The surgery along a tube of a knot that is isotopic to a torus knot.
-/
import Canon.Lemmas.FurtherTheory.SplitTrefoilPair
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FloerLinks.Greene.Recognition.ZeroFraming
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensSurgery
import Canon.Manifold3.OrientedSurgery.Sanity

/-!
# Framings of torus knots that give lens spaces

## Main results

* `FurtherTheorems.BergeKnots.nonempty_homeomorph_lensSpace_of_isotopic`: the framing `p q ± 1` of a
  knot isotopic to `T(p, q)` gives the lens space `L(p q ± 1, p²)`.
-/

open Metric Manifold3 FloerLinks.Greene
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- If a knot isotopic to the torus knot `T(p, q)` has linking number `m = p q ± 1` with the
push-off in a tube, then the surgery with the framing of the tube is the lens space `L(m, p²)`. -/
theorem nonempty_homeomorph_lensSpace_of_isotopic
    {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}
    {h : Int.gcd p q = 1} (hk : k.IsotopicB (Knot.torusKnot p q h)) {U : Knot.Tube k} {m : ℤ}
    (hlk : HasLinking k (fun t => U 0 (t, -Complex.I)) m) (hm : |p * q - m| = 1) (hm0 : m ≠ 0)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 0) (fun _ => 1) oM) :
    Nonempty (M ≃ₜ LensSpace m.natAbs (p ^ 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨T, hz, hT, htw⟩ := exists_zeroFramed_of_hasLinking hM.2.1 hlk
  have hUT : U = T.twist fun _ => m := by
    refine Knot.Tube.ext fun i x => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (htw x.1 x.2).trans ?_
    rw [Knot.Tube.twist_apply]
    push_cast
    rfl
  rw [hUT] at hM
  have hM₀ : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => m) (fun _ => 1)
      oM := by
    first
      | simpa using (Manifold3.isOrientedDehnSurgery_twist_iff _ T (fun _ => m) (fun _ => 0)
          (fun _ => 1) oM).1 hM
      | have e : (T.twist fun _ => m).twist (fun _ => -m) = T := by
          refine Knot.Tube.ext fun i x => ?_
          obtain ⟨t, z⟩ := x
          rw [Knot.Tube.twist_apply, Knot.Tube.twist_apply, ← mul_assoc, ← Complex.exp_add]
          simp
        rw [← e]
        exact IsOrientedDehnSurgery.twist (k := fun _ => -m) (p := fun _ => m)
          (by simpa using hM)
  obtain ⟨ψ, hψ, h0, h1⟩ := hk.exists_diffeomorph_family_sphere
  have ho := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ h0 1
  have hM' := TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery
    (FurtherTheory.SplitTrefoilPair.isOrientedDehnSurgery_mapDiffeo hM₀ ho)
  have key : ∀ {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      K = Knot.torusKnot p q h → ∀ T' : Knot.Tube K, T'.IsZeroFramed →
        T'.PreservesOrientation (Manifold.sphereOrientation 3) →
          IsDehnSurgery T' (fun _ => m) (fun _ => 1) M →
            Nonempty (M ≃ₜ LensSpace m.natAbs (p ^ 2)) := by
    rintro _ rfl T' hz' hT' hM'
    have e := TorusKnotSurgery.nonempty_homeomorph_lensSpace h hz' hT' (by simpa using hm) hm0 hM'
    rwa [one_mul] at e
  exact key (Knot.Link.ext h1) _ ((T.isZeroFramed_mapDiffeo_iff _).2 hz) (hT.mapDiffeo ho) hM'

end FurtherTheorems.BergeKnots

end
