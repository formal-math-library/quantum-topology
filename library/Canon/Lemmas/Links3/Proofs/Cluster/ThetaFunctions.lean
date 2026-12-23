import Canon.FockGoncharov.DonaldsonThomas.Proofs.GroupAction
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Seeds

/-!
# Theta functions and the group acting on framed local systems

The proof on cluster Donaldson–Thomas transformations writes the theta function of an exponent as a
Laurent polynomial of its own, and the action of mapping classes, Weyl groups and the involution as
a relation over all fields. Both are the official notions.

## Main results

* `Published3.Links.isThetaFunction_iff_eq_thetaPoly`
* `Published3.Links.groupImage_iff`
-/

open Cluster Matrix GarsideBaxter GarsideBaxter.DonaldsonThomas

namespace Published3.Links

section Theta

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}

/-- If the theta function of `p` is finite, its Laurent polynomial has its coefficients at the
exponents of the degrees and no others. -/
private theorem thetaPoly_apply {p : J ⊕ J → ℤ}
    (hfin : (Function.support (thetaCoeff η ex p)).Finite) :
    (∀ ν, thetaPoly η ex p (p + wallExponent (prinMatrix η ex) ν) = thetaCoeff η ex p ν) ∧
      ∀ a, (∀ ν, a ≠ p + wallExponent (prinMatrix η ex) ν) → thetaPoly η ex p a = 0 := by
  have hs : (Function.support fun ν : exIndices ex →₀ ℕ =>
      Finsupp.single (p + wallExponent (prinMatrix η ex) ν) (thetaCoeff η ex p ν)).Finite :=
    hfin.subset fun ν hν h0 => hν (by simp [h0])
  refine ⟨fun ν => ?_, fun a ha => ?_⟩ <;>
    rw [thetaPoly, finsum_eq_sum _ hs, Finsupp.finsetSum_apply]
  · rw [Finset.sum_eq_single ν, Finsupp.single_eq_same]
    · exact fun μ _ hμ => Finsupp.single_eq_of_ne fun h =>
        hμ (wallExponent_principal_injective _ _ (add_left_cancel h.symm))
    · intro h
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
      rw [h, Finsupp.zero_apply]
  · exact Finset.sum_eq_zero fun ν _ => Finsupp.single_eq_of_ne (ha ν)

/-- In the positive chamber the official theta function has the coefficients of the proof's one at
the exponents of the degrees, and no others. -/
private theorem multiplierTheta_apply (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {𝔇 : ScatteringDiagram (prinMatrix η ex) ℚ} (hD : 𝔇.IsClusterDiagram fun _ => 1)
    {Q : J ⊕ J → ℝ} (hQ : Q ∈ interior (positiveChamber (exIndices ex)))
    (hli : LinearIndependent ℚ Q) (p : J ⊕ J → ℤ) :
    (∀ ν, 𝔇.multiplierTheta (fun _ => 1) Q p (p + wallExponent (prinMatrix η ex) ν) =
        thetaCoeff η ex p ν) ∧
      ∀ a, (∀ ν, a ≠ p + wallExponent (prinMatrix η ex) ν) →
        𝔇.multiplierTheta (fun _ => 1) Q p a = 0 := by
  refine ⟨fun ν => ?_, fun a ha => ?_⟩
  · rw [multiplierTheta_add_wallExponent hD (wallExponent_principal_injective _ _)
      (isGenericOn_zero_of_linearIndependent hli) (isMultiplierExponent_one p)]
    exact lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η _ _) hD
      (isGenericOn_zero_of_linearIndependent hli) (pos_of_mem_interior_positiveChamber hQ hli)
      (fun _ _ => rfl) ν
  · by_contra hne
    obtain ⟨ν, h⟩ := (hD.exists_nat_multiplierTheta hD.skew Q (isMultiplierExponent_one p) a).2 hne
    exact ha ν h

/-- **Theta functions.** A Laurent polynomial `θ` is the official theta function of the exponent `p`
exactly when the seed is skew-symmetric at the exchangeable indices, the theta function of `p` has
finitely many terms, and `θ` is the Laurent polynomial of the proof. -/
theorem isThetaFunction_iff_eq_thetaPoly {p : J ⊕ J → ℤ} {θ : (J ⊕ J → ℤ) →₀ ℚ} :
    IsThetaFunction η ex p θ ↔ (∀ i ∈ ex, ∀ j, η i j = -η j i) ∧
      (Function.support (thetaCoeff η ex p)).Finite ∧ θ = thetaPoly η ex p := by
  constructor
  · rintro ⟨hη, ⟨𝔇, hD⟩, h⟩
    obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber ex
    obtain ⟨h1, h2⟩ := multiplierTheta_apply hη hD hQ hli p
    simp only [h 𝔇 hD Q hQ hli] at h1 h2
    have hfin : (Function.support (thetaCoeff η ex p)).Finite := by
      refine (θ.hasFiniteSupport.preimage (f := fun ν => p + wallExponent (prinMatrix η ex) ν)
        fun ν _ μ _ hνμ => wallExponent_principal_injective _ _ (add_left_cancel hνμ)).subset ?_
      intro ν hν
      rwa [Set.mem_preimage, Function.mem_support, h1 ν]
    obtain ⟨h3, h4⟩ := thetaPoly_apply hfin
    refine ⟨hη, hfin, Finsupp.ext fun a => ?_⟩
    by_cases ha : ∃ ν, a = p + wallExponent (prinMatrix η ex) ν
    · obtain ⟨ν, rfl⟩ := ha
      rw [h1, h3]
    · rw [h2 a (not_exists.1 ha), h4 a (not_exists.1 ha)]
  · rintro ⟨hη, hfin, rfl⟩
    refine ⟨hη, exists_diagram_prinMatrix hη, fun 𝔇 hD Q hQ hli a => ?_⟩
    obtain ⟨h1, h2⟩ := multiplierTheta_apply hη hD hQ hli p
    obtain ⟨h3, h4⟩ := thetaPoly_apply hfin
    by_cases ha : ∃ ν, a = p + wallExponent (prinMatrix η ex) ν
    · obtain ⟨ν, rfl⟩ := ha
      rw [h1, h3]
    · rw [h2 a (not_exists.1 ha), h4 a (not_exists.1 ha)]

end Theta

open FockGoncharov

universe u

/-- **The group acting on framed local systems.** The action of an element of the group in the
proof, taken over a field `K`, is the official one. -/
theorem groupImage_iff {M : Type u} [TopologicalSpace M] {P : Finset M} {m : ℕ} (h : M ≃ₜ M)
    (hh : ∀ p, h p ∈ P ↔ p ∈ P) (w : P → Equiv.Perm (Fin m)) (dual : Bool) (K : Type) [Field K]
    (L L' : FramedLocalSystem K m P) :
    groupImage h hh w dual K L L' ↔ IsGroupImage h hh w dual L L' :=
  Iff.rfl

end Published3.Links
