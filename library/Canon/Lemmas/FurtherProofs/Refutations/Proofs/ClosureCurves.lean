/-
Sutured instanton homology is not independent of the closure if the bundles are arbitrary.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.BallClosures
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Closure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.NonVanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.OddSphereLoop
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.CurveParity
import Canon.MonopoleFloer.SuturedHomology

/-!
# Closures with arbitrary bundles, refuted

The instanton homology of a balanced sutured manifold is defined by a closure `Y`, with its surface
`R̄` of genus `g`, and a line bundle on `Y`.  A wider claim, without the source's conditions,
says that it does not depend on the closure, for every line bundle whose degree on `R̄` is odd.
**This wider claim is false**, even for two bundles on one closure.

**The witness.** Let `M` be the product of the circle and the sphere less a ball, with one suture.
It is a ball with a handle.  In the cylinder `ℝ × Y` over a closure of the ball the slice `0 × Y`
gets a handle over the ball, and becomes a closure `K` of `M` with the same surface.  The circle
through a base point of the auxiliary surface misses `M`.  The bundle dual to it has homology: a
neighbourhood of `K` in the cylinder gives an injective map from the homology of `Y`, which is a
line if `Y` is the product of a surface and the circle.  Now add a circle that runs once through the
handle, inside `M`.  The new bundle has the same degree on `R̄`, but its degree on the sphere across
the handle is odd.  So it has no flat connections, and its homology is zero.

The claim is true if both bundles are dual to circles through base points, as in the proofs of
Kronheimer and Mrowka, or if they have the same class modulo two on `M`:
`InstantonFloer.Admissible.nonempty_linearEquiv_closures`.

## Main results

* `FurtherProofs.exists_closure_subsingleton_homology`: the witness.
* `FurtherProofs.not_nonempty_linearEquiv_closures_of_isOddCurve`: **the wider claim, as we read and formalise it, fails in Lean.**
-/

open scoped Manifold ContDiff
open Set Manifold Module InstantonFloer.Admissible Sutured
open Sutured.Test (ballSutured isBalanced_ballSutured)
open FurtherProofs.InstantonKnot
open FurtherProofs.InstantonKnot.Handle (sutures isBalanced_sutures exists_closure_ball
  exists_closure)
open FurtherProofs.PropertyP (HasDegree)

noncomputable section

namespace FurtherProofs

/-- **The witness**: a closure of the ball with a handle and two odd curves on it.  One gives a
group that is not zero, for all data, the other gives zero. -/
theorem exists_closure_subsingleton_homology :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) K)
      (_ : IsManifold (𝓡 3) ∞ K) (_ : T2Space K) (_ : CompactSpace K)
      (oK : Manifold.Orientation (𝓡 3) K) (C : (sutures ballSutured rfl).Closure oK) (w w' : Set K),
      2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w ∧ IsOddCurve C w' ∧
        (∀ (a : FloerData oK w) (d : OrientationData a), d.suturedHomology C.fibreSurface ≠ ⊥) ∧
          ∀ (a : FloerData oK w') (d : OrientationData a), Subsingleton d.homology := by
  obtain ⟨o₀, ho₀, hσ, ho⟩ := exists_isOfficial
  obtain ⟨F⟩ := (numbers ho₀ hσ ho).nonempty_values
  obtain ⟨Y, _, _, _, _, _, oY, C, w, hg, hn, hw, h0⟩ := exists_closure_ball allLaws
  obtain ⟨e, oK, C', ⟨c, t, b, hc, hc0⟩, hd, hg', hn', hw', E, O, l, hE, hE', hS, hO, hlO, hlE, hdO,
    hEO, hwO⟩ := exists_closure rfl C
  have := connectedSpace_of_isBalanced C isBalanced_ballSutured
  have := connectedSpace_of_isBalanced C' (isBalanced_sutures rfl isBalanced_ballSutured)
  have hp : (fun y => (c (0, y)).2) = fun y : e.slice => y.1.2 := funext fun y => by rw [hc0]
  -- the circle through the handle
  obtain ⟨v, hvO, ⟨u, hu⟩, hv⟩ := exists_subset_forall_isOdd (N := e.slice)
    ⟨hlO.continuous, hlO.periodic, fun _ => mem_univ _⟩ hO hlO.mem
  have hwO' {y : e.slice} (hy : y.1.2 ∈ w) : y ∉ O := fun hy' => hwO w hw y hy' hy
  have hwv : Disjoint ((fun y : e.slice => y.1.2) ⁻¹' w) v :=
    disjoint_left.2 fun y hy hy' => hwO' hy (hvO hy')
  refine ⟨e.slice, _, _, inferInstance, inferInstance, inferInstance, oK, C',
    (fun y => y.1.2) ⁻¹' w, (fun y => y.1.2) ⁻¹' w ∪ v, hg'.ge.trans' hg, hn' hn, hw' w hw,
    ⟨isTransverseCurve_union (hw' w hw).1 ⟨1, fun _ => u, hu.isEmbedding, hu.pairwise_disjoint,
      hu.eq_iUnion, fun k t => ⟨hu.mfderiv_ne_zero k t,
        fun h => absurd h (hdO _ (hvO (hu.mem k _)))⟩⟩ hwv, ?_⟩, fun a d => ?_, fun a d => ?_⟩
  · have h1 : v ∩ C'.surface = ∅ := disjoint_iff_inter_eq_empty.1
      (disjoint_left.2 fun y hy hy' => hdO y (hvO hy) ((C'.dual_eq_one y).2 hy'))
    rw [union_inter_distrib_right, h1, union_empty]
    exact (hw' w hw).isOddCurve.2
  · refine hc.suturedHomology_ne_bot F allOperatorLaws (fun y => ?_) hg' hw.isOddCurve h0
      (fun y hy => ?_) (hw' w hw).isOddCurve (by rw [hp]) d
    · rw [hd, hc0]
    · rw [hc0] at hy
      obtain ⟨A, hA, -⟩ := (hEO y (hwO' hy)).2
      rw [hp]
      exact (funext hA : ⇑A = _) ▸ A.surjective
  · obtain ⟨n, k, h1, h2, h3, h4⟩ := (hw' w hw).1
    have hk : IsCircles ((fun y : e.slice => y.1.2) ⁻¹' w) k := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
    have h5 (i) : HasDegree E (fun t => k i (Circle.exp (2 * Real.pi * t))) 0 := by
      refine ⟨fun _ => 1 / 2, continuous_const, by simp, fun t => ?_⟩
      rw [(hEO _ (hwO' (hk.mem i _))).1, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
    have h6 := (hv hE hlE (by decide)).union hk h5 (by simp) hwv.symm
    exact subsingleton_homology_of_isOdd allLaws.toBasicLaws hE hE' hS (union_comm v _ ▸ h6) d

/-- **A wider claim, without the source's conditions, is false.**  The claim is that of the
library's statement on closures, but for all line bundles of odd degree on the surfaces of the two
closures, given by dual curves. -/
theorem not_nonempty_linearEquiv_closures_of_isOddCurve :
    ¬ ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
      (γ : Sutured.SuturedManifold o) (_ : γ.IsBalanced),
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
        (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
          2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w) ∧
        ∀ (Y Y' : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
          [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
          [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
          [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [CompactSpace Y']
          (oY : Manifold.Orientation (𝓡 3) Y) (oY' : Manifold.Orientation (𝓡 3) Y')
          (C : γ.Closure oY) (C' : γ.Closure oY'),
          2 ≤ C.genus → C.HasNonseparatingCurve → 2 ≤ C'.genus → C'.HasNonseparatingCurve →
            ((∃ w, IsOddCurve C w) ∧
              (∀ w, IsOddCurve C w →
                (∃ a : FloerData oY w, Nonempty (OrientationData a)) ∧
                ∀ (a : FloerData oY w) (d : OrientationData a),
                  FiniteDimensional ℂ ↥(d.suturedHomology C.fibreSurface) ∧
                    d.suturedHomology C.fibreSurface =
                      Module.End.maxGenEigenspace (d.mu C.fibreSurface) (2 * (C.genus : ℂ) - 2)) ∧
              ∀ (w : Set Y) (w' : Set Y'), IsOddCurve C w → IsOddCurve C' w' →
                ∀ (a : FloerData oY w) (a' : FloerData oY' w')
                  (d : OrientationData a) (d' : OrientationData a'),
                  Nonempty (↥(d.suturedHomology C.fibreSurface) ≃ₗ[ℂ]
                    ↥(d'.suturedHomology C'.fibreSurface))) ∧
            ((∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V) ∧
              ∀ V V' : ModuleCat.{0} ℤ, C.IsMonopoleHomology V → C'.IsMonopoleHomology V' →
                Nonempty (V ≃ₗ[ℤ] V')) := by
  intro h
  obtain ⟨K, _, _, _, _, _, oK, C, w, w', hg, hn, hw, hw', h1, h2⟩ :=
    exists_closure_subsingleton_homology
  obtain ⟨⟨-, h3, h4⟩, -⟩ := (h _ (isBalanced_sutures rfl isBalanced_ballSutured)).2 K K oK oK C C
    hg hn hg hn
  obtain ⟨⟨a, ⟨d⟩⟩, -⟩ := h3 w hw.isOddCurve
  obtain ⟨⟨a', ⟨d'⟩⟩, -⟩ := h3 w' hw'
  obtain ⟨f⟩ := h4 w w' hw.isOddCurve hw' a a' d d'
  have := h2 a' d'
  exact h1 a d ((Submodule.subsingleton_iff_eq_bot).1 f.toEquiv.subsingleton)

end FurtherProofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
