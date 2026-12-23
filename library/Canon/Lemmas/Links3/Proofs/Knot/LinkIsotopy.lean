/-
Smooth ambient isotopy of links of period one agrees with ambient isotopy of oriented links.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.TameLink
import Canon.Lemmas.Checks.Proofs.OrientedLinkEquivalence
import Canon.Lemmas.Knot.OrientedAmbientStereographic
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Isotopy of links of period one and ambient isotopy of oriented links

`Canon.Link.IsIsotopic` asks for a smooth ambient isotopy of `ℝ³` that carries one smooth link to
the other, components unnumbered and directions kept.  The official
`Knot.OrientedLinkAmbientIsotopic` asks only for a homeomorphism isotopic to the identity.  For
smooth links the two agree: an isotopy by homeomorphisms extends over the point at infinity, and
smooth links of the 3-sphere that correspond under an orientation-preserving homeomorphism are
smoothly isotopic.

## Main results

* `Published3.Links.orientedLinkAmbientIsotopic_iff_equivalent`: for smooth links of `ℝ³`, ambient
  isotopy by homeomorphisms is smooth isotopy up to the numbering of the components.
* `Published3.Links.isIsotopic_iff_orientedLinkAmbientIsotopic`: the two notions of the title agree.
-/

noncomputable section

open scoped Manifold
open Real Set Knot

namespace Published3.Links

/-- An ambient isotopy of `ℝ³` by homeomorphisms that carries one smooth link to another, with the
directions of the components, makes their images in the 3-sphere equivalent. -/
theorem orientedLinkEquivalent_toSphere {n : ℕ} {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : OrientedLinkAmbientIsotopic K.toFun K'.toFun) :
    OrientedLinkEquivalent K.toSphere K'.toSphere := by
  obtain ⟨g, σ, θ, ⟨F⟩, hθ, h⟩ := h
  have hF : ∀ t, IsHomeomorph fun x => F (t, x) := fun t => F.prop' t
  obtain ⟨H, hH, hHx, hHP⟩ := exists_sphereFamily_of_euclidean
    (fun t => (hF t).homeomorph _) F.continuous
  refine ⟨H 1, σ, θ, preservesSphereOrientation_of_isotopicB_refl
    ⟨⟨⟨⟨fun p => H p.1 p.2, hH⟩, fun x => ?_, fun x => rfl⟩, fun t => (H t).isHomeomorph⟩⟩, hθ,
    fun i t => ?_⟩
  · change H 0 x = x
    by_cases hx : x = spherePole
    · rw [hx, hHP]
    · obtain ⟨y, rfl⟩ : x ∈ range stereoInv := by
        rw [range_stereoInv_eq_compl_pole]; exact hx
      rw [hHx]
      exact congrArg stereoInv (F.apply_zero y)
  · change H 1 (stereoInv (K i t)) = stereoInv (K' (σ i) (θ i t))
    rw [hHx]
    exact congrArg stereoInv ((F.apply_one _).trans (h i t))

/-- A smooth ambient isotopy of links of period one gives an ambient isotopy of oriented links. -/
theorem orientedLinkAmbientIsotopic_of_isIsotopic {n : ℕ}
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : K.toPeriodOne.IsIsotopic K'.toPeriodOne) :
    OrientedLinkAmbientIsotopic K.toFun K'.toFun := by
  obtain ⟨(e : Fin n ≃ Fin n), ψ, r, H⟩ := h
  have hp : (0 : ℝ) < 2 * π := by positivity
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := fun u =>
    { toFun := ψ.toFun u
      invFun := ψ.invFun u
      left_inv := ψ.left_inv u
      right_inv := ψ.right_inv u
      continuous_toFun := ψ.smooth.continuous.comp (by fun_prop : Continuous fun x => (u, x))
      continuous_invFun := ψ.smooth_inv.continuous.comp (by fun_prop : Continuous fun x => (u, x)) }
  let s : ℝ ≃o ℝ := OrderIso.mulLeft₀ (2 * π) hp
  refine ⟨Φ 1, e, fun i => s.symm.trans ((r i).toOrderIso.trans s),
    ⟨⟨⟨⟨fun p => Φ p.1 p.2, ψ.smooth.continuous.comp (by fun_prop :
      Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin 3) => ((p.1 : ℝ), p.2))⟩,
      fun x => ψ.map_zero x, fun x => rfl⟩, fun t => (Φ t).isHomeomorph⟩⟩, fun i t => ?_,
    fun i t => ?_⟩
  · change 2 * π * (r i).toFun ((2 * π)⁻¹ * (t + 2 * π)) =
      2 * π * (r i).toFun ((2 * π)⁻¹ * t) + 2 * π
    rw [mul_add, inv_mul_cancel₀ hp.ne', (r i).map_add_one, mul_add, mul_one]
  · have h1 : ψ.toFun 1 (K i (2 * π * ((2 * π)⁻¹ * t))) =
      K' (e i) (2 * π * (r i).toFun ((2 * π)⁻¹ * t)) := H i ((2 * π)⁻¹ * t)
    rwa [mul_inv_cancel_left₀ hp.ne'] at h1

/-- For smooth links of `ℝ³`, ambient isotopy of oriented links by homeomorphisms is smooth isotopy
up to the numbering of the components. -/
theorem orientedLinkAmbientIsotopic_iff_equivalent {n : ℕ}
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    OrientedLinkAmbientIsotopic K.toFun K'.toFun ↔ K.Equivalent K' :=
  ⟨fun h => Link.equivalent_toSphere_iff.1
    (Checks.OrientedLinkEquivalence.orientedLinkEquivalent_iff_equivalent.mp
      (orientedLinkEquivalent_toSphere h)),
    fun h => orientedLinkAmbientIsotopic_of_isIsotopic
      (Link.isIsotopic_toPeriodOne_iff_equivalent.2 h)⟩

/-- **Isotopy of links of period one is ambient isotopy of oriented links.**  Two smooth links `L`,
`L'` of `ℝ³`, with components of period one, are isotopic in the sense of `Canon.Link.IsIsotopic`
exactly when they have equally many components and these, as closed curves of period `2π`, are
ambient isotopic as oriented links. -/
theorem isIsotopic_iff_orientedLinkAmbientIsotopic {L L' : Canon.Link} :
    L.IsIsotopic L' ↔ ∃ h : L.numComponents = L'.numComponents,
      OrientedLinkAmbientIsotopic (fun i t => L.curve i ((2 * π)⁻¹ * t))
        (fun i t => L'.curve (Fin.cast h i) ((2 * π)⁻¹ * t)) := by
  have key : ∀ h : L.numComponents = L'.numComponents,
      OrientedLinkAmbientIsotopic (fun i t => L.curve i ((2 * π)⁻¹ * t))
        (fun i t => L'.curve (Fin.cast h i) ((2 * π)⁻¹ * t)) ↔ L.IsIsotopic L' := fun h => by
    have h1 : (Link.ofPeriodOne L' (finCongr h)).toPeriodOne.IsIsotopic L' :=
      Canon.Link.isIsotopic_of_curve_eq (Equiv.refl _) (finCongr h) fun i => funext fun t =>
        congrArg (L'.curve _) (inv_mul_cancel_left₀ (by positivity : 2 * π ≠ 0) t)
    have h2 := (orientedLinkAmbientIsotopic_iff_equivalent
      (K := Link.ofPeriodOne L (Equiv.refl _)) (K' := Link.ofPeriodOne L' (finCongr h))).trans
      Link.isIsotopic_toPeriodOne_iff_equivalent.symm
    rw [Link.toPeriodOne_ofPeriodOne] at h2
    exact h2.trans ⟨fun h => h.trans h1, fun h => h.trans h1.symm⟩
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => (key h).1 h'⟩
  obtain ⟨e, -⟩ := id h
  exact ⟨Fin.equiv_iff_eq.1 ⟨e⟩, (key _).2 h⟩

end Published3.Links

end
