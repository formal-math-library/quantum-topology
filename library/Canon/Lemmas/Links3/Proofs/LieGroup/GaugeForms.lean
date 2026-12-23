/-
The forms `g⁻¹ dg` and `dh h⁻¹` of maps of the half-space to `SL(2, ℂ)` as Maurer–Cartan forms.
-/
import Canon.Lemmas.Links3.Proofs.LieGroup.UnitsForms
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.Density

/-!
# The Maurer–Cartan forms of maps of hyperbolic space

A map `g` of hyperbolic space to `SL(2, ℂ)` is read in the coordinates `(z, t)` of the half-space.
`VolumeConjecture.Expansion.leftForm`, `VolumeConjecture.Expansion.rightMap` and
`VolumeConjecture.Expansion.familyForm` are the Maurer–Cartan forms along such a map, or a family of
such maps, to the group of invertible matrices.

## Main results

* `Published3.Links.GaugeForms.leftForm_eq_pullbackMaurerCartan`
* `Published3.Links.GaugeForms.rightMap_eq_pullbackRightMaurerCartan`
* `Published3.Links.GaugeForms.familyForm_eq_pullbackMaurerCartan`
-/

open Filter Topology Matrix VolumeConjecture.Expansion Hyperbolic
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace Published3.Links.GaugeForms

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → Fin 2 → Fin 2 → ℂ}
  {k : E → (Matrix (Fin 2) (Fin 2) ℂ)ˣ} {x : E}

/-- The derivative of a matrix-valued map is read off the entries. -/
theorem fderiv_val_eq (h : ∀ᶠ y in 𝓝 x, (k y : Matrix (Fin 2) (Fin 2) ℂ) = of (F y)) (v : E) :
    fderiv ℝ (fun y => (k y : Matrix (Fin 2) (Fin 2) ℂ)) x v = of (fderiv ℝ F x v) := by
  let e : (Fin 2 → Fin 2 → ℂ) ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact congrArg (fun L : E →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    ((Filter.EventuallyEq.fderiv_eq h).trans e.comp_fderiv)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The inverse of a matrix of determinant one is its adjugate. -/
theorem inv_val_eq (h : (k x : Matrix (Fin 2) (Fin 2) ℂ) = of (F x)) (hd : (of (F x)).det = 1) :
    (((k x)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) = (of (F x)).adjugate := by
  exact Units.inv_eq_of_mul_eq_one_right (by rw [h, mul_adjugate, hd, one_smul])

/-- The form `k⁻¹ dk` in entries. -/
theorem adjugate_mul_fderiv_eq (h : ∀ᶠ y in 𝓝 x, (k y : Matrix (Fin 2) (Fin 2) ℂ) = of (F y))
    (hd : (of (F x)).det = 1) (v : E) : (of (F x)).adjugate * of (fderiv ℝ F x v) =
      pullbackMaurerCartan 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k x ![v] := by
  refine Eq.trans ?_ (UnitsForms.pullbackMaurerCartan_eq_mul_fderiv k x v).symm
  rw [inv_val_eq h.self_of_nhds hd, fderiv_val_eq h]

/-- The form `dk k⁻¹` in entries. -/
theorem fderiv_mul_adjugate_eq (h : ∀ᶠ y in 𝓝 x, (k y : Matrix (Fin 2) (Fin 2) ℂ) = of (F y))
    (hd : (of (F x)).det = 1) (v : E) : of (fderiv ℝ F x v) * (of (F x)).adjugate =
      pullbackRightMaurerCartan 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k x ![v] := by
  refine Eq.trans ?_ (UnitsForms.pullbackRightMaurerCartan_eq_fderiv_mul k x v).symm
  rw [inv_val_eq h.self_of_nhds hd, fderiv_val_eq h]

end Entries

/-- The entries of a map of hyperbolic space to `SL(2, ℂ)` in the coordinates of the half-space. -/
theorem of_gaugeEntries (g : UpperHalfSpace → SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    of (gaugeEntries g y) = g (UpperHalfSpace.mk y.1 y.2 hy) := by
  ext i j
  simp [gaugeEntries, hy]

variable {g : UpperHalfSpace → SL(2, ℂ)} {k : ℂ × ℝ → (Matrix (Fin 2) (Fin 2) ℂ)ˣ}

/-- **The form `g⁻¹ dg`** of a map `g` of hyperbolic space to `SL(2, ℂ)`, for a map `k` with the
same values on the half-space. -/
theorem leftForm_eq_pullbackMaurerCartan
    (hk : ∀ p : UpperHalfSpace, (k (p.z, p.t) : Matrix (Fin 2) (Fin 2) ℂ) = g p)
    {x : ℂ × ℝ} (hx : 0 < x.2) (v : ℂ × ℝ) :
    leftForm g x v =
      pullbackMaurerCartan 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k x ![v] := by
  refine adjugate_mul_fderiv_eq ?_ ?_ v
  · filter_upwards [isOpen_upperHalf.mem_nhds hx] with y hy
    exact (hk _).trans (of_gaugeEntries g hy).symm
  · rw [of_gaugeEntries g hx]
    exact (g _).2

/-- **The form `dg g⁻¹`** of a map `g` of hyperbolic space to `SL(2, ℂ)`, for a map `k` with the
same values on the half-space. -/
theorem rightMap_eq_pullbackRightMaurerCartan
    (hk : ∀ p : UpperHalfSpace, (k (p.z, p.t) : Matrix (Fin 2) (Fin 2) ℂ) = g p)
    {x : ℂ × ℝ} (hx : 0 < x.2) (v : ℂ × ℝ) :
    of (rightMap g x v) =
      pullbackRightMaurerCartan 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k x ![v] := by
  refine fderiv_mul_adjugate_eq (F := gaugeEntries g) ?_ ?_ v
  · filter_upwards [isOpen_upperHalf.mem_nhds hx] with y hy
    exact (hk _).trans (of_gaugeEntries g hy).symm
  · rw [of_gaugeEntries g hx]
    exact (g _).2

/-- **The form `g⁻¹ dg` of a family** of maps of hyperbolic space to `SL(2, ℂ)`, on the vectors
along hyperbolic space. -/
theorem familyForm_eq_pullbackMaurerCartan {G : ℝ → UpperHalfSpace → SL(2, ℂ)}
    {k : ℝ × ℂ × ℝ → (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    (hk : ∀ s (p : UpperHalfSpace), (k (s, p.z, p.t) : Matrix (Fin 2) (Fin 2) ℂ) = G s p)
    {x : ℝ × ℂ × ℝ} (hx : 0 < x.2.2) (v : ℂ × ℝ) :
    of (familyForm G x v) =
      pullbackMaurerCartan 𝓘(ℝ, ℝ × ℂ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) k x ![(0, v)] := by
  refine adjugate_mul_fderiv_eq (F := familyEntries G) ?_ ?_ (0, v)
  · filter_upwards [(isOpen_upperHalf.preimage continuous_snd).mem_nhds hx] with y hy
    exact (hk _ _).trans (of_gaugeEntries (G y.1) hy).symm
  · rw [familyEntries, of_gaugeEntries (G x.1) hx]
    exact (G _ _).2

end Published3.Links.GaugeForms
