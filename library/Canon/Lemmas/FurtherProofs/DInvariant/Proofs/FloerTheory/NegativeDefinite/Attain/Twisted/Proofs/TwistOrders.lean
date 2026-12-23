import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Twist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.TubeRotation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.Inputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeSqueeze

/-!
# The third manifold of a twisted tube

The tube twisted `n` times away from the angle zero is a rotation of the tube, so its surgery with
coefficient `a` is that of the tube with coefficient `a + n`.  When its rational framing is not
negative no homomorphism of the first homology of the complement has values of one sign on the
meridian and the parallel.  So, along a rise of the order of the first homology, the surgery with
coefficient `n + 1` of the tube completes the count of `Spin^c` structures.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.isOrientedDehnSurgery_traceTwist_iff`: the
  coefficients.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.natCard_vectorFieldClass_add_of_twist`: the
  third manifold. -/

open scoped Manifold ContDiff Real

open AlgebraicTopology Manifold3 FurtherProofs.DInvariant.Manifold3 SingularCochain
  SingularSimplex

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- **The surgeries of the twisted tube.** -/
theorem isOrientedDehnSurgery_traceTwist_iff (hT : T.PreservesOrientation oM) (n a : ℤ)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N) :
    IsOrientedDehnSurgery oM (Trace.twist T n) (fun _ => a) (fun _ => 1) oN ↔
      IsOrientedDehnSurgery oM T (fun _ => a + n) (fun _ => 1) oN := by
  obtain ⟨T', -, hv, -, -, hiff⟩ := exists_rotatedTube T hT
    (G := fun t => n * Trace.lateAngle t) (contDiff_const.mul Trace.contDiff_lateAngle) (c := n)
    fun t => by simp only [Trace.lateAngle_add_two_pi]; ring
  have e : Trace.twist T n = T' := Knot.Tube.ext fun i p => by
    rw [Subsingleton.elim i 0]
    exact (hv p.1 p.2).symm
  rw [e]
  exact hiff oN a

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube with a rational framing that is not negative has no homomorphism with values of one
sign on the meridian and the parallel. -/
theorem map_torusClass_mul_nonpos {q : ℚ} (hq : 0 ≤ q)
    (h : ∀ φ ∈ oneCocycles ↥K.complement ℚ, ∀ (y : ↥K.complement) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = T 0 (2 * π * t, 1)) →
      (∀ t : unitInterval, (m t : M) = T 0 (0, Complex.exp (-(2 * π * t) * Complex.I))) →
      φ (ofPath l) = q * φ (ofPath m))
    [PathConnectedSpace K.complement]
    (π₁ : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℤ) :
    π₁ (torusClass T 0 1) * π₁ (torusClass T 1 0) ≤ 0 := by
  let f : Additive (FundamentalGroup K.complement (T.basePoint 0)) →+ ℚ :=
    ((Int.castAddHom ℚ).comp π₁).comp (MonoidHom.toAdditive Abelianization.of)
  have hv : ∀ a b : ℤ, homCochain (T.basePoint 0) f (ofPath (T.torusLoop 0 a b)) =
      π₁ (torusClass T a b) := fun a b =>
    (homCochain_ofPath (T.basePoint 0) f (T.torusLoop 0 a b)).trans
      (conjValue_loop (T.basePoint 0) f _)
  have e := h _ (homCochain_mem_oneCocycles _ f) _ (T.torusLoop 0 0 1) (T.torusLoop 0 (-1) 0)
    (fun t => by rw [T.coe_torusLoop]; simp) fun t => by rw [T.coe_torusLoop]; simp
  have hneg : torusClass T (-1) 0 = -torusClass T 1 0 := by
    rw [torusClass, T.fromPath_torusLoop 0 (-1) 0, zpow_zero, mul_one, zpow_neg_one, map_inv,
      ofMul_inv]
  rw [hv, hv, hneg, map_neg, Int.cast_neg] at e
  suffices hle : ((π₁ (torusClass T 0 1) * π₁ (torusClass T 1 0) : ℤ) : ℚ) ≤ 0 by
    exact_mod_cast hle
  push_cast
  rw [e]
  nlinarith [mul_nonneg hq (mul_self_nonneg ((π₁ (torusClass T 1 0) : ℤ) : ℚ))]

/-- **The third manifold of a twisted tube.** -/
theorem natCard_vectorFieldClass_add_of_twist [CompactSpace M]
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y}
    (hM : IsRationalHomologySphere (𝓡 3) M) (hN : IsRationalHomologySphere (𝓡 3) N)
    (hT : T.PreservesOrientation oM) {n : ℤ} {q : ℚ} (hq : 0 ≤ q)
    (h : ∀ φ ∈ oneCocycles ↥K.complement ℚ, ∀ (y : ↥K.complement) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = Trace.twist T n 0 (2 * π * t, (1 : ℂ))) →
      (∀ t : unitInterval,
        (m t : M) = Trace.twist T n 0 (0, Complex.exp (-(2 * π * t) * Complex.I))) →
      φ (ofPath l) = q * φ (ofPath m))
    (h₀ : IsOrientedDehnSurgery oM (Trace.twist T n) (fun _ => 0) (fun _ => 1) oN)
    (hY : IsOrientedDehnSurgery oM T (fun _ => n + 1) (fun _ => 1) oY)
    (hlt : firstHomologyOrder M < firstHomologyOrder N) :
    IsRationalHomologySphere (𝓡 3) Y ∧
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N) =
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M) +
          Nat.card (Manifold.VectorFieldClass (𝓡 3) Y) := by
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_complement_of_tube (Trace.twist T n))
  exact natCard_vectorFieldClass_add hM hN h₀
    ((isOrientedDehnSurgery_traceTwist_iff hT n 1 oY).2 (by rwa [add_comm (1 : ℤ)])) hlt
    (map_torusClass_mul_nonpos hq h)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
