/-
Invariant holomorphic vector fields vanish at monomial representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Twist
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherProofs.LaszloRigidity.HeisenbergPoint
import Canon.Lemmas.FurtherProofs.LaszloRigidity.TorusField
import Canon.Lemmas.FurtherProofs.LaszloRigidity.TorusPoints

/-!
# Invariant vector fields at monomial representations

All irreducible representations that rotate the coordinate lines by the exponent sum of one
generator lie on one torus, up to twists.  A holomorphic vector field that is invariant under the
twists is constant along it and vanishes at a point with many symmetries, so it vanishes at all
these representations.

## Main results

* `LaszloRigidity.apply_toModuli_eq_of_isMonomial`: invariant functions.
* `LaszloRigidity.apply_toModuli_eq_zero_of_isMonomial`: invariant vector fields.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}

/-- The torus starts at the base point. -/
theorem torusTuple_zero (σ : RelatorGroup g →* Equiv.Perm (Fin n))
    (ρ₀ : IrreducibleRep g n d) : torusTuple ρ₀ (0 : permutedForms ι σ) = tuple ρ₀ :=
  funext fun y => Subtype.ext (Matrix.ext fun i j => by
    rw [torusTuple_apply, formPhase_zero, ofReal_zero, zero_mul, exp_zero, one_mul])

variable [NeZero n] {x : Fin g × Fin 2}

/-- **Invariant functions are constant on the monomial representations** when they are holomorphic
along the torus. -/
theorem apply_toModuli_eq_of_isMonomial {V F : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hc : IsProperCocompact ι) (hg : 2 ≤ g) (hgn : ¬(g = 2 ∧ n = 2)) {ρ₀ : IrreducibleRep g n d}
    (hρ₀ : IsMonomial ρ₀ (rotationHom n x)) (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom n x))
    {φ : irreducibleModuli g n d → F} (hφ : ∀ χ m, φ (twistModuli χ m) = φ m)
    (hφd : ∀ a, IsIrreducible (torusTuple ρ₀ (form a)) →
      DifferentiableAt ℂ (fun b => φ (torusRep ρ₀ (form b)).toModuli) a)
    {ρ : IrreducibleRep g n d} (hρ : IsMonomial ρ (rotationHom n x)) :
    φ ρ.toModuli = φ ρ₀.toModuli := by
  obtain ⟨c, h0⟩ := exists_eq_const_torus hc hg hgn hρ₀ form hφd fun a l hl ha _ => by
    obtain ⟨χ, κ, hκ, h1⟩ := exists_torusRep_add_eq hρ₀ hl ha
    rw [map_add, h1, toModuli_conjugate, toModuli_twistRep, hφ]
  obtain ⟨q, χ, κ, hκ, hq, h1⟩ := exists_torusRep_eq hc hρ₀ hρ
  have h2 := h0 (form.symm q) (by rwa [LinearEquiv.apply_symm_apply])
  have h3 := h0 0 (by
    rw [map_zero, torusTuple_zero]
    exact isIrreducible_tuple ρ₀)
  rw [LinearEquiv.apply_symm_apply, h1, toModuli_conjugate, toModuli_twistRep, hφ] at h2
  rw [map_zero, torusRep_eq hρ₀ (torusTuple_zero _ ρ₀).symm] at h3
  exact h2.trans h3.symm

/-- **Invariant holomorphic vector fields vanish at the monomial representations**, unless the genus
and the rank are two. -/
theorem apply_toModuli_eq_zero_of_isMonomial (Q : QuantumModuli g n d) (hgn : ¬(g = 2 ∧ n = 2))
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {ρ : IrreducibleRep g n d} (hρ : IsMonomial ρ (rotationHom n x))
    {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hXh : letI := Q.charted
      IsHolomorphicField (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X)
    (hX : letI := Q.charted
      ∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m)) :
    X ρ.toModuli = 0 := by
  let := Q.charted
  have := Q.isManifold
  have hA : IsModuliAtlas g n d := Q.smooth_iff
  have hg := Q.two_le_genus
  obtain ⟨ι, hι, hc⟩ := exists_surfaceHom hg hh
  have := finiteDimensional_permutedForms (σ := rotationHom n x) hc
  obtain ⟨ρ₀, k, χ₀, hρ₀, hk, hcomm⟩ := exists_conjugate_twistRep_eq d hg x
  set form := (Module.finBasis ℂ (permutedForms ι (rotationHom n x))).equivFun.symm
  obtain ⟨w, hw⟩ := exists_eq_const_torusField hA hg hh hgn hρ₀ form hι hc
    (J := fun m => (Q.complexStructureData h hh m).1) (fun m => (Q.complexStructureData h hh m).2)
    (fun m => HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh m) hXh hX
  -- the form is zero, since it is scalar at the base point
  have hw0 : ∀ z ∈ upperHalfPlaneSet, diagonal ((form w).1 z) = 0 := fun z hz => by
    have h1 := hw 0 (by
      rw [map_zero, torusTuple_zero]
      exact isIrreducible_tuple ρ₀)
    rw [map_zero, torusRep_eq hρ₀ (torusTuple_zero _ ρ₀).symm] at h1
    have h2 := eqOn_conjugate_of_invariant hA hg hh hX hk.symm h1 h1 (differentiableOn_diagonal _)
      (differentiableOn_diagonal _) hz
    beta_reduce at h2
    obtain ⟨μ, hμ⟩ := hcomm _ (show k.1 * diagonal ((form w).1 z) = diagonal ((form w).1 z) * k.1 by
      nth_rw 2 [h2]
      rw [mul_assoc, su_star_mul, mul_one])
    have h3 := (trace_diagonal ((form w).1 z)).trans ((form w).2.2.1 z)
    rw [hμ, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h3
    rw [hμ, (mul_eq_zero.1 h3).resolve_right (NeZero.ne _), zero_smul]
  obtain ⟨q, χ, κ, hκ, hq, h1⟩ := exists_torusRep_eq hc hρ₀ hρ
  have h2 := hw (form.symm q) (by rwa [LinearEquiv.apply_symm_apply])
  rw [LinearEquiv.apply_symm_apply, h1, toModuli_conjugate, toModuli_twistRep] at h2
  have h3 : X (twistModuli χ ρ.toModuli) = 0 := (h2.eq hg hh (h2.sub h2) fun z hz => by
    simp only [hw0 z hz, sub_self]).trans (sub_self _)
  have h4 := hX (-χ) (twistModuli χ ρ.toModuli)
  rwa [h3, map_zero, twistModuli_add, neg_add_cancel, twistModuli_zero, eq_comm] at h4

end LaszloRigidity

end
