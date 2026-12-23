/-
A meridian added to a link of the 3-sphere.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.TorusKnotSurgery.ZeroFramedSphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.GukovManolescu.TorusPlumbing.MeridianSplit
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.SlamDunk.Step

/-!
# A link of the sphere with a meridian added

To a link of the 3-sphere the meridian of a component is added.  It links that component once and
the others not at all, and every surgery on the link with coefficient `(a c - d) / c` at the
component is one on the longer link with the coefficients `a / 1` and `c / d`.

## Main results

* `Knot.Tube.sphereLinkingNumber_withMeridianLink`
* `Knot.Link.exists_meridian`
* `Manifold3.IsOrientedDehnSurgery.isSurgery_sphere`: integral coefficients.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric (sphere)

variable {n : ℕ}

open FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery

/-- The added meridian links its own component once and the others not at all. -/
theorem Knot.Tube.sphereLinkingNumber_withMeridianLink
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (j i : Fin n) :
    (T.withMeridianLink j).sphereLinkingNumber i.castSucc (Fin.last n) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    let f : Fin 2 ↪ Fin (n + 1) := ⟨![Fin.castSucc i, Fin.last n], fun a b => by
      revert a b
      simp [Fin.forall_fin_two, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last i).ne']⟩
    have hpair : T.meridianPair i = (T.withMeridianLink i).sublink f := by
      refine Knot.Link.ext fun k t => ?_
      revert k
      exact Fin.forall_fin_two.2 ⟨(T.withMeridianLink_castSucc i i t).symm,
        (T.withMeridianLink_last i t).symm⟩
    have h1 := (Knot.Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair _).1 hT i
    rw [hpair, Knot.Link.sphereLinkingNumber_sublink] at h1
    exact h1
  · rw [if_neg hij]
    have hcd : ContDiff ℝ ∞ fun w : ℂ => ((0 : ℝ), w) := contDiff_const.prodMk contDiff_id
    refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc _ _ _ (d := fun w => T j (0, w))
      ((T.contMDiff_self j).comp hcd.contMDiff) (fun t => (T.withMeridianLink_last j t).symm)
      fun w _ => ?_
    rintro ⟨s, hs⟩
    rw [T.withMeridianLink_castSucc, ← T.core] at hs
    exact hij (T.injective hs).1

/-- **Adding a meridian.**  For every component of a link there is a longer link with one more
component that links it once and the others not at all, on which the surgeries on the link may be
done: the coefficient `(a c - d) / c` becomes `a / 1`, with `c / d` on the new component. -/
theorem Knot.Link.exists_meridian (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (j : Fin n) :
    ∃ L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      L'.sublink Fin.castSuccEmb = L ∧
      (∀ i : Fin n, L'.sphereLinkingNumber i.castSucc (Fin.last n) = if i = j then 1 else 0) ∧
      ∀ (M : BordismB.ClosedOrientedManifold 3) (U : Knot.Tube L) (p q : Fin n → ℤ) (a c d : ℤ),
        U.IsZeroFramed → p j = a * c - d → q j = c →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U p q M.orientation →
        ∃ U' : Knot.Tube L', U'.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U'
            (Fin.snoc (Function.update p j a) c) (Fin.snoc (Function.update q j 1) d)
            M.orientation := by
  obtain ⟨T, hT, hTo, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ
    (Set.subset_univ _)
  have h3 : ∀ _ : Fin n, (0 : ℝ) ≤ 3 := fun _ => by norm_num
  refine ⟨(T.squash (fun _ => 3) h3).withMeridianLink j, Knot.Link.ext fun i t =>
    Knot.Tube.withMeridianLink_castSucc _ j i t,
    Knot.Tube.sphereLinkingNumber_withMeridianLink
      (Knot.Tube.squash_preservesOrientation hTo (fun _ => 3) h3) j,
    fun M U p q a c d hU hp hq hM => ?_⟩
  refine (hM.of_isZeroFramed_sphere hU hT hTo).exists_of_isZeroFramed_slamDunk hT j hp hq
    (Knot.Tube.withMeridianLink_castSucc _ j) fun t => ?_
  rw [Knot.Tube.withMeridianLink_last, Knot.Tube.squash_apply, Knot.Tube.radialShrink_three_exp]

/-- **Integral coefficients.**  A surgery on a link of the sphere along zero-framed tubes with
integral coefficients is the surgery on the link with these framings. -/
theorem Manifold3.IsOrientedDehnSurgery.isSurgery_sphere
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L} {p : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p (fun _ => 1) oM)
    (hT : T.IsZeroFramed) : Kirby.IsSurgery ⟨L, p⟩ M oM := by
  obtain ⟨e, g, hg⟩ := Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery h
  refine ⟨inferInstance, T.twist p, fun i => ?_, e, g, hg⟩
  rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation h.2.1,
    (Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair T).1 hT i, zero_add]

end FurtherProofs.RationalSurgery

end
