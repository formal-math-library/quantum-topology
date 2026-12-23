/-
Homomorphisms on the first homology of a link complement with given values on the meridians.
-/
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Links3.Knot.PeripheralClass
import Canon.Published3.Knot.PeripheralClass

/-!
# Homomorphisms with given values on the meridians

The first homology of the complement of a link of the 3-sphere is free on the classes of the
meridians, and these do not depend on the tube.

* `Published3.Multilink.meridian_eq`: the meridians of two tubes have the same class.
* `Published3.Multilink.existsUnique_hom`: the homomorphism with given values on the meridians.
* `Published3.Multilink.greatCircle_eq_zsmul`: the first homology for the great circle.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FundamentalGroup Knot

namespace Published3.Multilink

/-- The class of a curve on the torus of a tube, as the Hurewicz image of its loop. -/
theorem peripheralClass_eq_loop {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    (i : Fin n) (p q : ℤ) :
    peripheralClass T i p q = Hurewicz.loopClass (coeffEquiv.{0} ℤ) (T.basePoint i)
      (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i p q)))) :=
  cycleClass_loop _ _

/-- The meridians of two tubes that preserve the orientation have the same class. -/
theorem meridian_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M n} (T T' : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (i : Fin n) :
    peripheralClass T i 1 0 = peripheralClass T' i 1 0 := by
  obtain ⟨k, γ, hγ, -⟩ := T.exists_path_meridian_parallel T' hT hT' i (T.torusLoop i 1 0)
    (T.torusLoop i 0 1) (T'.torusLoop i 1 0) (T'.torusLoop i 0 1) (T.coe_torusLoop_one_zero i)
    (T.coe_torusLoop_zero_one i) (T'.coe_torusLoop_one_zero i) (T'.coe_torusLoop_zero_one i)
  rw [peripheralClass_eq_loop, peripheralClass_eq_loop, ← hγ]
  exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ γ _

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- For a link of the 3-sphere there is exactly one homomorphism from the first homology of the
complement to the integers with given values `m i` on the meridians of a tube.  Its value on a
longitude of the tube is the sum of the numbers `m i`, each multiplied by a linking number. -/
theorem existsUnique_hom (T : Tube L) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (m : Fin n → ℤ) :
    ∃ φ : (singularChainComplexB ℤ L.complement).homology 1 →+ ℤ,
      (∀ i, φ (peripheralClass T i 1 0) = m i) ∧
      (∀ j, φ (peripheralClass T j 0 1) = ∑ i, m i *
        L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i) ∧
      ∀ ψ : (singularChainComplexB ℤ L.complement).homology 1 →+ ℤ,
        (∀ i, ψ (peripheralClass T i 1 0) = m i) → ψ = φ := by
  obtain ⟨e, he, he'⟩ := exists_addEquiv_complement_sphere T hT
  simp only [← peripheralClass_eq_loop] at he he'
  let s : (Fin n → ℤ) →+ ℤ := (Fintype.linearCombination ℤ m).toAddMonoidHom
  have hs (v : Fin n → ℤ) : s v = ∑ i, m i * v i :=
    (Fintype.linearCombination_apply ℤ m v).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  refine ⟨s.comp e.toAddMonoidHom, fun i => ?_, fun j => ?_, fun ψ hψ => ?_⟩
  · show s (e _) = _
    rw [he, hs]
    simp [Pi.single_apply]
  · show s (e _) = _
    rw [he', hs]
  · have key : ψ.comp e.symm.toAddMonoidHom = s := by
      refine AddMonoidHom.toIntLinearMap_injective (LinearMap.pi_ext' fun i =>
        LinearMap.ext_ring ?_)
      show ψ (e.symm (Pi.single i 1)) = s (Pi.single i 1)
      rw [← he i, e.symm_apply_apply, hψ, he i, hs]
      simp [Pi.single_apply]
    refine AddMonoidHom.ext fun x => ?_
    rw [← key]
    exact congrArg ψ (e.symm_apply_apply x).symm

/-- For the great circle every curve on the torus of a tube is a multiple of the meridian. -/
theorem greatCircle_eq_zsmul (k p q : ℤ) : peripheralClass (SphereTube.tube k) 0 p q =
    (p + k * q) • peripheralClass (SphereTube.tube k) 0 1 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_greatCircle_complement
  have hval (p q : ℤ) : e (peripheralClass (SphereTube.tube k) 0 p q) = p + k * q := by
    rw [peripheralClass_eq_loop, he]
    exact congrArg Multiplicative.toAdd (SphereTube.groupEquiv_tubeLoop k p q _ fun _ => rfl)
  exact e.injective (by rw [map_zsmul, hval, hval]; simp)

end Published3.Multilink
