import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.DehnSurgery.PairPresentation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.TubeTrace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeFraming

/-!
# Coefficients of oriented surgeries

A slope does not care about its direction, and an integral surgery along zero-framed tubes of
the sphere is the surgery of the framed link.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.SlopeFillings.isOrientedDehnSurgery_of_neg`: all pairs may
  be negated.
* `FurtherProofs.DInvariant.FloerTheory.SlopeFillings.isSurgery_toSphere_of_eq_one`: integral
  coefficients.
-/

open Metric

open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.SlopeFillings

open _root_.Manifold3

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q : Fin n → ℤ}

/-- Negating every coefficient pair keeps the surgery: each solid torus is given a half turn. -/
theorem isOrientedDehnSurgery_of_neg {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    (hs : IsOrientedDehnSurgery oY T p q oM) {a b : Fin n → ℤ} (ha : ∀ i, a i = -p i)
    (hb : ∀ i, b i = -q i) : IsOrientedDehnSurgery oY T a b oM := by
  obtain ⟨hM, hT, e, g, r, s, he, hes, hor, hgs, hgo, hcover, hdet, hglue⟩ := hs
  obtain rfl : a = -p := funext ha
  obtain rfl : b = -q := funext hb
  set H := angleChange (-1) 0 0 (-1)
  have hH : ∀ z, H z = (-z.1, conj z.2) := angleChange_neg_one_neg_one
  have hrange : ∀ i, Set.range (g i ∘ H) = Set.range (g i) := fun i =>
    Function.Surjective.range_comp (fun z => ⟨(-z.1, conj z.2), by simp [hH]⟩) (g i)
  refine ⟨hM, hT, e, fun i => g i ∘ H, -r, -s, he, hes, hor,
    fun i => (hgs i).comp H.contDiff.contMDiff, fun i z => ?_, ?_, fun i => ?_,
    fun i y t u θ hy => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hgo i (H z))
      (preservesAt_angleChange (by norm_num) z) ((hgs i).mdifferentiableAt (by simp))
      H.differentiableAt.mdifferentiableAt
  · simpa only [hrange] using hcover
  · simpa only [Pi.neg_apply, neg_mul_neg] using hdet i
  · have hturn : H (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        (-t, Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) := by
      rw [hH, ← Complex.exp_conj]
      simp
    show e y = g i (H _)
    rw [hturn]
    refine hglue i y (-t) u (-θ) (hy.trans (congrArg (T i) ?_))
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, mul_neg]

/-- A surgery of the sphere along zero-framed tubes with all denominators one is the surgery on
the link framed by the numerators. -/
theorem isSurgery_toSphere_of_eq_one {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {T : Knot.Tube L.toSphere}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    (hq : ∀ i, q i = 1) : Kirby.IsSurgery (Knot.IntFramedLink.toSphere ⟨L, p⟩) M oM := by
  rw [show q = fun _ => 1 from funext hq] at hs
  have hlk : ∀ i, ((T.twist p).corePair i).sphereLinkingNumber 0 1 = p i := fun i => by
    rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1,
      (Knot.Tube.isZeroFramed_iff_corePair T).1 hT i, zero_add]
  obtain ⟨φ, g, hg⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
  exact ⟨inferInstance, T.twist p, hlk, φ, g, hg⟩

end FurtherProofs.DInvariant.FloerTheory.SlopeFillings

end
