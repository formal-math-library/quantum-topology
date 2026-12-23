import Canon.Bridge.Proofs.Knot.WirtingerLabels
import Canon.Lemmas.Links3.Proofs.Knot.LinkingNumber
import Canon.Published3.Knot.LinkingHom

/-!
# The linking homomorphism of a link

For links of period one the linking homomorphism is a homomorphism of the group of the link in the
3-sphere, officially it is one of the group of the complement in `ℝ³`.  The two groups are
isomorphic, and a homomorphism is the linking homomorphism of the one exactly when its restriction
is that of the other.

## Main results

* `Published3.Links.LinkingHomPredicate.bijective_groupMap`
* `Published3.Links.LinkingHomPredicate.isLinkingHom_iff`
* `Published3.Links.LinkingHomPredicate.linkingHom_eq`
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Real

namespace Published3.Links.LinkingHomPredicate

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (y : L.complement)

/-- The map from the group of a link of `ℝ³` to that of its image in the 3-sphere. -/
def groupMap : FundamentalGroup L.complement y →* Canon.knotGroup L.toPeriodOne.sphereImage
    (L.toPeriodOne.complementMap (L.complementPeriodOne.symm y)) :=
  (FundamentalGroup.map L.toPeriodOne.complementMap (L.complementPeriodOne.symm y)).comp
    (FundamentalGroup.map
      (L.complementPeriodOne.symm : C(L.complement, ↥L.toPeriodOne.complement)) y)

/-- The two groups of a link are isomorphic. -/
theorem bijective_groupMap : Function.Bijective (groupMap L y) :=
  (L.toPeriodOne.bijective_map_complementMap _).comp
    (FundamentalGroup.map_homeomorph_bijective L.complementPeriodOne.symm y)

/-- The angles of a link of period one restrict to its official linking homomorphism. -/
theorem isLinkingHom_comp {φ : Canon.knotGroup L.toPeriodOne.sphereImage
      (L.toPeriodOne.complementMap (L.complementPeriodOne.symm y)) →* Multiplicative (Fin n → ℤ)}
    (hφ : L.toPeriodOne.IsLinkingHom (L.complementPeriodOne.symm y) φ) :
    IsLinkingHom (φ.comp (groupMap L y)) := by
  intro γ ℓ hγ hp hℓ
  have hne : ∀ i s t, γ s ≠ L i t := fun i s t h => by
    obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos s
    have h1 := hℓ ⟨u / (2 * π), div_nonneg hu0 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 hu1.le⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ← hu, h] at h1
    exact (L.mem_complement _).1 (ℓ _).2 i t h1.symm
  have hD : ∀ i, Canon.AreDisjointLoops (fun t => γ (2 * π * t)) (L.toPeriodOne.curve i) :=
    fun i => Knot.areDisjointLoops_comp_two_pi (hγ.of_le (by exact_mod_cast le_top))
      ((L.contDiff i).of_le ENat.LEInfty.out) hp (L.periodic i) (hne i)
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  refine (hφ _ hD (ℓ.map L.complementPeriodOne.symm.continuous) hℓ i).trans ?_
  rw [← Canon.linkingNumber_comm (hD i)]
  exact (lk_eq_linkingNumber (hD i).symm).symm

/-- **Linking homomorphisms.** A homomorphism of the group of a link is a linking homomorphism
exactly when its restriction to the complement in `ℝ³` is one officially. -/
theorem isLinkingHom_iff (φ : Canon.knotGroup L.toPeriodOne.sphereImage
      (L.toPeriodOne.complementMap (L.complementPeriodOne.symm y)) →* Multiplicative (Fin n → ℤ)) :
    L.toPeriodOne.IsLinkingHom (L.complementPeriodOne.symm y) φ ↔
      IsLinkingHom (φ.comp (groupMap L y)) := by
  refine ⟨isLinkingHom_comp L y, fun h => ?_⟩
  have h0 := L.toPeriodOne.isLinkingHom_angleHom (L.complementPeriodOne.symm y)
  have h1 := (existsUnique_isLinkingHom L y).unique h (isLinkingHom_comp L y h0)
  have h2 : φ = L.toPeriodOne.angleHom
      (L.toPeriodOne.complementMap (L.complementPeriodOne.symm y)) := by
    refine MonoidHom.ext fun a => ?_
    obtain ⟨b, rfl⟩ := (bijective_groupMap L y).2 a
    exact DFunLike.congr_fun h1 b
  rwa [h2]

/-- The official linking homomorphism is the turn of the solid angles of the components. -/
theorem linkingHom_eq : linkingHom L y = (L.toPeriodOne.angleHom
    (L.toPeriodOne.complementMap (L.complementPeriodOne.symm y))).comp (groupMap L y) :=
  (existsUnique_isLinkingHom L y).unique (existsUnique_isLinkingHom L y).choose_spec.1
    (isLinkingHom_comp L y (L.toPeriodOne.isLinkingHom_angleHom _))

end Published3.Links.LinkingHomPredicate
