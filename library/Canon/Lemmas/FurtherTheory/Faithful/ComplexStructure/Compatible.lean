/-
The complex structures on the irreducible locus are compatible with the symplectic form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Rotation

/-!
# Compatible complex structures

The rotation of the harmonic classes at a point of the irreducible locus is an isometry of the
symplectic form `Ω`, and `Ω(v, J v)` is positive for every tangent vector `v ≠ 0`: together they
are a Hermitian structure on the tangent space.

## Main results

* `FurtherTheory.Faithful.symplecticForm_rotation`
* `FurtherTheory.Faithful.symplecticForm_rotation_pos`
-/

open Matrix FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The complex structure of a point of Teichmüller space is unique. -/
theorem isRotationBy_unique {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {pair : E → E → Prop} {J J' : E →L[ℝ] E} (hJ : IsRotationBy pair J)
    (hJ' : IsRotationBy pair J') : J = J' := by
  ext v
  obtain ⟨w, hw⟩ := hJ.2.1 v
  rw [hJ.2.2 v w hw, hJ'.2.2 v w hw]

/-- The value of a bilinear form on the images of two vectors under a map. -/
theorem form_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : E →L[ℝ] E →L[ℝ] ℝ} {F : E → E} {a b a' b' x y : E} (ha : F a = a') (hb : F b = b')
    (hx : a = x) (hy : b = y) : Ω (F x) (F y) = Ω a' b' := by
  rw [← hx, ← hy, ha, hb]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- The two-form `Ω` on the irreducible locus is the multiple by `C` of the pairing of Atiyah and
Bott. -/
def IsAtiyahBottForm (C : ℝ) (Ω : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ) :
    Prop :=
  ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
    (h : γ 0 = γ' 0), Ω (γ 0).toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ)) =
        C * atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm)

section

variable {ρ : IrreducibleRep g n d}
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
  {C : ℝ} {Ω : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ} (hΩ : IsAtiyahBottForm C Ω)

include hL hΩ

/-- The two-form on the classes of two tangent cocycles. -/
theorem IsAtiyahBottForm.apply_tangentMap (c c' : ρ.tangentCocycles) :
    Ω ρ.toModuli (L c) (L c') = C * atiyahBottPairing c c' := by
  obtain ⟨γ, hγ, h0, hv⟩ := exists_curve ρ c
  obtain ⟨γ', hγ', h0', hv'⟩ := exists_curve ρ c'
  subst h0
  have h := hΩ γ γ' hγ hγ' h0'.symm
  rw [hL.mfderiv_eq γ hγ rfl, hL.mfderiv_eq γ' hγ' h0'] at h
  rwa [show hγ.velocityCocycle rfl = c from Subtype.ext hv,
    show hγ'.velocityCocycle h0' = c' from Subtype.ext hv'] at h

/-- **The rotation of the harmonic classes is an isometry of the symplectic form.** -/
theorem symplecticForm_rotation (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {J}
    (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Ω ρ.toModuli (J v) (J w) = Ω ρ.toModuli v w := by
  have hiff := isHarmonicPair_iff hL hh
  obtain ⟨v', hv⟩ := hJ.2.1 v
  obtain ⟨w', hw⟩ := hJ.2.1 w
  rw [hJ.2.2 _ _ hv, hJ.2.2 _ _ hw]
  rw [hiff] at hv hw
  obtain ⟨c, c₁, ⟨f, hf, hc, hc₁⟩, rfl, rfl⟩ := hv
  obtain ⟨c', c₁', ⟨f', hf', hc', hc₁'⟩, rfl, rfl⟩ := hw
  rw [hΩ.apply_tangentMap hL, hΩ.apply_tangentMap hL,
    atiyahBottPairing_negStar hg hh hf hf' hc hc₁ hc' hc₁']

/-- **The symplectic form is positive on every complex line.** -/
theorem symplecticForm_rotation_pos (hg : 2 ≤ g) (hC : 0 < C)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {J}
    (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    {v : EuclideanSpace ℝ (Fin (moduliDim g n))} (hv0 : v ≠ 0) :
    0 < Ω ρ.toModuli v (J v) := by
  obtain ⟨v', hv⟩ := hJ.2.1 v
  rw [hJ.2.2 _ _ hv]
  rw [isHarmonicPair_iff hL hh] at hv
  obtain ⟨c, c₁, ⟨f, hf, hc, hc₁⟩, rfl, rfl⟩ := hv
  rw [hΩ.apply_tangentMap hL]
  refine mul_pos hC (atiyahBottPairing_harmonicPeriod_pos hg hh hf hc hc₁ ?_)
  by_contra! hz
  refine hv0 ((congrArg L (tangentCocycles_ext (c' := 0) fun x => ?_)).trans (map_zero L))
  rw [hc, harmonicPeriod_congr hh _ (hf.const_smul ((0 : ℝ) : ℂ))
    (fun z hz' => by simp [hz ⟨z, hz'⟩]), harmonicPeriod_smul hh hf]
  simp

end

end FurtherTheory.Faithful
