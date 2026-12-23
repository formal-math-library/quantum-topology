import Canon.Lemmas.Links3.Proofs.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Published3.Knot.LinkingHom

/-!
# The linking homomorphism, computed by solid angles

The homomorphism `Canon.Link.angleHom` from the group of a link counts how often the solid angles of
the components turn along a loop.  Its loops run in the 3-sphere, off a link of period one.  The
official linking homomorphism `Published3.linkingHom` is defined on loops in `ℝ³`, off a link of
period `2π`.  On loops in `ℝ³` the two homomorphisms agree, and these loops represent every element
of the group of the link in the sphere.

## Main results

* `Published3.Links.angleHom_map_complementInSphere`: the two homomorphisms agree.
* `Published3.Links.surjective_map_complementInSphere`: every element comes from a loop in `ℝ³`.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published3.Links

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The complement of a link in `ℝ³` is the complement of its form of period one. -/
def complementPeriodOne : L.complement ≃ₜ L.toPeriodOne.complement :=
  Homeomorph.setCongr (congrArg (·ᶜ) L.image_toPeriodOne.symm)

/-- The complement of a link in `ℝ³` as a part of the complement in the 3-sphere of its form of
period one. -/
def complementInSphere : C(L.complement, ↥(L.toPeriodOne.sphereImage)ᶜ) :=
  L.toPeriodOne.complementMap.comp (complementPeriodOne L : C(L.complement, _))

/-- **The linking homomorphisms agree**: on the class of a loop in `ℝ³` the homomorphism
`Canon.Link.angleHom` of a link has the value of the official linking homomorphism
`Published3.linkingHom`.  Every link of period one is `L.toPeriodOne` for some `L`, and at every
other base point of the sphere `Canon.Link.angleHom` has the same values on conjugate loops, by
`Canon.Link.angleHom_conj`. -/
theorem angleHom_map_complementInSphere (x : L.complement)
    (g : FundamentalGroup L.complement x) :
    L.toPeriodOne.angleHom (complementInSphere L x)
      (FundamentalGroup.map (complementInSphere L) x g) = linkingHom L x g := by
  refine DFunLike.congr_fun (f := (L.toPeriodOne.angleHom (complementInSphere L x)).comp
    (FundamentalGroup.map (complementInSphere L) x))
    ((existsUnique_isLinkingHom L x).unique (fun γ ℓ hγ hp hℓ => ?_)
      (existsUnique_isLinkingHom L x).choose_spec.1) g
  have hmem : ∀ t, γ t ∈ L.complement := fun t => by
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    have h := (ℓ ⟨s / (2 * Real.pi), div_nonneg hs0 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 hs1.le⟩).2
    rw [hℓ] at h
    rw [hs]
    convert h using 2
    field_simp
  have hdis (i : Fin n) :
      Canon.AreDisjointLoops (fun s => γ (2 * Real.pi * s)) (L.toPeriodOne.curve i) :=
    ⟨(hγ.of_le (by simp)).comp (contDiff_const.mul contDiff_id),
      (L.toPeriodOne.smooth i).of_le (by simp),
      fun s => by simpa only [mul_add, mul_one] using hp _,
      L.toPeriodOne.periodic i,
      fun s t h => (L.mem_complement _).1 (hmem (2 * Real.pi * s)) i (2 * Real.pi * t) h.symm⟩
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  refine (L.toPeriodOne.isLinkingHom_angleHom (complementPeriodOne L x) _ hdis
    (ℓ.map (complementPeriodOne L).continuous) hℓ i).trans ?_
  exact (Canon.linkingNumber_comm (hdis i)).symm.trans (lk_eq_linkingNumber (hdis i).symm).symm

/-- Every element of the group of the link in the 3-sphere is the class of a loop in `ℝ³`. -/
theorem surjective_map_complementInSphere (x : L.complement) :
    Function.Surjective (FundamentalGroup.map (complementInSphere L) x) := by
  intro g
  obtain ⟨γ, hγ, p, hp, rfl⟩ :=
    L.toPeriodOne.exists_contDiff_loop_class (complementPeriodOne L x) g
  exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (p.map (complementPeriodOne L).symm.continuous)), rfl⟩

end Published3.Links
