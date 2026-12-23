/-
Linking numbers of the curves carried by zero-framed tubes of knots of the 3-sphere.
-/
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.TubeLinking

/-!
# Linking numbers inside a tube of the 3-sphere

Two zero-framed tubes of knots of the 3-sphere that preserve orientation carry one family of
curves of the solid torus to links with the same linking numbers: each tube is moved to a positive
tube of a knot of `ℝ³`, where `Knot.Tube.linkingIntegral_apply_eq` compares them.

## Main results

* `Knot.Tube.sphereLinkingNumber_eq_of_tubes`
-/

open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace Knot.Tube

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
  {c : Fin n → ℝ → ℝ × ℂ}

/-- A zero-framed positive tube of a knot of the sphere can be exchanged for one of a knot of
space that carries the same curves to an isotopic link. -/
theorem exists_euclidean_carried (T : Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hc : ∀ i, ContDiff ℝ ∞ (c i))
    {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hS : ∀ i s, S i s = T 0 (c i s)) :
    ∃ (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (A : Tube M)
      (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      0 < A.coreFrameDet 0 ∧ linkingIntegral (M 0) (fun s => A 0 (s, 1)) = 0 ∧
      (∀ i s, C i s = A 0 (c i s)) ∧ C.toSphere.IsotopicB S := by
  obtain ⟨M, hM⟩ := K.exists_isotopic_toSphere
  obtain ⟨A, hA, hA0⟩ := Tube.exists_zeroFramed_positive M
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hM.exists_diffeomorph_family_sphere
  obtain ⟨C, hC⟩ := T.exists_link_of_link hc hS A
  refine ⟨M, A, C, hA, ?_, hC, ?_⟩
  · rw [show (M 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => A 0 (t, 0) from
      funext fun t => (A.core 0 t).symm]
    exact hA0
  have h1 : S.IsotopicB (S.mapDiffeo (ψ 1)) :=
    Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
  obtain ⟨T₁, hT₁, hz, ho⟩ : ∃ T₁ : Tube M.toSphere,
      (∀ p, T₁ 0 p = ψ 1 (T 0 p)) ∧ T₁.IsZeroFramed ∧
        T₁.PreservesOrientation (Manifold.sphereOrientation 3) := by
    have e : K.mapDiffeo (ψ 1) = M.toSphere := Link.ext hψ1
    have := (T.isZeroFramed_mapDiffeo_iff (ψ 1)).2 hT
    have := hT'.mapDiffeo
      ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1)
    rw [← e]
    exact ⟨T.mapDiffeo (ψ 1), fun p => rfl, by assumption, by assumption⟩
  exact (T₁.isotopicB_of_family A.toSphere 0 (hz 0) ((A.isZeroFramed_toSphere_iff.2 hA0) 0) ho
    (A.preservesOrientation_toSphere_iff.2 hA) hc (D := C.toSphere) (D' := S.mapDiffeo (ψ 1))
    (fun i s => congrArg stereoInv (hC i s))
    fun i s => by rw [Link.mapDiffeo_apply, hS, hT₁]).trans h1.symm

/-- **Linking numbers inside zero-framed tubes do not depend on the tube.** -/
theorem sphereLinkingNumber_eq_of_tubes (T : Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (U : Tube K')
    (hU : U.IsZeroFramed) (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hc : ∀ i, ContDiff ℝ ∞ (c i))
    {S S' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hS : ∀ i s, S i s = T 0 (c i s)) (hS' : ∀ i s, S' i s = U 0 (c i s)) {i j : Fin n}
    (hij : i ≠ j) :
    S.sphereLinkingNumber i j = S'.sphereLinkingNumber i j := by
  obtain ⟨M, A, C, hA, hA0, hC, hCS⟩ := T.exists_euclidean_carried hT hT' hc hS
  obtain ⟨M', B, C', hB, hB0, hC', hCS'⟩ := U.exists_euclidean_carried hU hU' hc hS'
  rw [← hCS.sphereLinkingNumber_eq, ← hCS'.sphereLinkingNumber_eq,
    Link.sphereLinkingNumber_toSphere, Link.sphereLinkingNumber_toSphere,
    Link.linkingNumber_of_ne _ hij, Link.linkingNumber_of_ne _ hij,
    linkingIntegral_apply_eq A B hA hB hA0 hB0 hc hC hC' hij]

end Knot.Tube

end
