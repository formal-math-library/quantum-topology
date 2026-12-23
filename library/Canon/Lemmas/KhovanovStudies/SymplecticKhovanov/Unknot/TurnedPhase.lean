/-
The squared phase of a sphere of Hermitian matrices that is turned by a number of modulus one.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Phase

/-!
# The phase of a turned sphere

A number `ζ` of modulus one carries the fibres of the slice of one arc to fibres, and the sphere
of Hermitian matrices to a Lagrangian sphere.  On moved vectors the form of the new fibre is `ζ`
times the old one, so the squared phase is multiplied by `ζ²`.

## Main results

* `KhovanovStudies.SymplecticKhovanov.hasSquaredPhase_image`.
* `KhovanovStudies.SymplecticKhovanov.hasSquaredPhase_turned`.
-/

open Set EmbeddedKahler SymplecticKhovanov
open scoped InnerProductSpace ComplexConjugate

namespace KhovanovStudies.SymplecticKhovanov

section Image

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The tangent spaces of the image under a linear isomorphism. -/
theorem tangent_image (e : E ≃L[ℝ] E) (S : Set E) (y : E) :
    tangent (e '' S) (e y) = (tangent S y).map (e : E →ₗ[ℝ] E) := by
  refine le_antisymm (Submodule.span_le.2 fun v hv => ⟨e.symm v, Submodule.subset_span ?_,
    e.apply_symm_apply v⟩) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun v hv =>
      Submodule.subset_span (e.hasFDerivWithinAt.mapsTo_tangent_cone hv)))
  have h := (e.symm.hasFDerivWithinAt (s := e '' S) (x := e y)).mapsTo_tangent_cone hv
  rwa [e.symm_apply_apply, ← image_comp, e.symm_comp_self, image_id] at h

/-- A linear isomorphism that multiplies the values of a form by `w` multiplies the squared phases
by `w²`. -/
theorem hasSquaredPhase_image {d : ℕ} {η η' : E [⋀^Fin d]→ₗ[ℂ] ℂ} (e : E ≃L[ℝ] E) {S : Set E}
    {y : E} {z w : Circle} (h : HasSquaredPhase η (tangent S y) z)
    (hη : ∀ v : Fin d → E, (∀ i, v i ∈ tangent S y) → η' (fun i => e (v i)) = w * η v) :
    HasSquaredPhase η' (tangent (e '' S) (e y)) (w ^ 2 * z) := by
  obtain ⟨b, hb, hz⟩ := h
  rw [tangent_image]
  have h1 := hη (fun i => b i) fun i => (b i).2
  refine ⟨b.map (e.toLinearEquiv.submoduleMap (tangent S y)), ?_, ?_⟩
  · simpa using h1.trans_ne (mul_ne_zero w.coe_ne_zero hb)
  · have h2 : (fun i => ((b.map (e.toLinearEquiv.submoduleMap (tangent S y)) i :
        (tangent S y).map (e : E →ₗ[ℝ] E)) : E)) = fun i => e (b i) := funext fun i => by simp
    rw [h2, h1, Circle.coe_mul, Circle.coe_pow, hz, norm_mul, Circle.norm_coe, one_mul]
    ring

end Image

theorem fderiv_adjointQuotient_smul (ζ : ℂ) (y v : Slice 1) :
    fderiv ℂ (adjointQuotient 1) (ζ • y) v = ζ • fderiv ℂ (adjointQuotient 1) y v := by
  rw [fderiv_adjointQuotient_one, fderiv_adjointQuotient_one, adjointMap_smul, smul_inner_slice,
    Complex.conj_conj]
  ext
  simp

/-- The forms of the fibres along a line through the origin. -/
theorem fibreVolume_smul {ζ : ℂ} (hζ : ζ ≠ 0) {y : Slice 1} {v : Fin (2 * 1) → Slice 1}
    (hv : ∀ i, ⟪adjointMap y, v i⟫_ℂ = 0) :
    fibreVolume 1 (ζ • y) v = ζ⁻¹ * fibreVolume 1 y v := by
  have h0 : Function.Surjective (fderiv ℂ (adjointQuotient 1) (ζ • y)) ↔
      Function.Surjective (fderiv ℂ (adjointQuotient 1) y) := by
    refine ⟨fun h w => ?_, fun h w => ?_⟩
    · obtain ⟨x, rfl⟩ := h w
      exact ⟨ζ • x, by rw [fderiv_adjointQuotient_smul, map_smul]⟩
    · obtain ⟨x, hx⟩ := h w
      exact ⟨ζ⁻¹ • x, by rw [fderiv_adjointQuotient_smul, map_smul, hx, smul_inv_smul₀ hζ]⟩
  by_cases h : Function.Surjective (fderiv ℂ (adjointQuotient 1) y)
  · rw [fibreVolume, fibreVolume, dif_pos h, dif_pos (h0.2 h)]
    let w : Fin (2 * 1 - 1) → Slice 1 := fun k => (h (Pi.single k 1)).choose
    have hw : ∀ k, fderiv ℂ (adjointQuotient 1) y (w k) = Pi.single k 1 := fun k =>
      (h (Pi.single k 1)).choose_spec
    have h1 := FurtherTheory.SymplecticKhovanov.det_append_eq sliceBasis (v := v)
      (A := (fderiv ℂ (adjointQuotient 1) (ζ • y) : Slice 1 →ₗ[ℂ] Fin (2 * 1 - 1) → ℂ))
      (w' := fun k => ζ⁻¹ • w k)
      (fun i => by
        rw [ContinuousLinearMap.coe_coe, fderiv_adjointQuotient_smul, fderiv_adjointQuotient_one,
          hv, neg_zero]
        exact smul_zero ζ)
      (fun k => (h0.2 h (Pi.single k 1)).choose_spec)
      fun k => by
        rw [ContinuousLinearMap.coe_coe, fderiv_adjointQuotient_smul, map_smul, hw,
          smul_inv_smul₀ hζ]
    have h2 : Fin.append v (fun k => ζ⁻¹ • w k) =
        fun k => Fin.append (fun _ => 1) (fun _ => ζ⁻¹) k • Fin.append v w k := funext fun k =>
      Fin.addCases (fun i => by simp) (fun i => by simp) k
    rw [h2, sliceBasis.det.map_smul_univ, Fin.prod_univ_add] at h1
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.add_one_sub_one, pow_one] at h1
    exact h1
  · simp [fibreVolume, h, h0]

/-- **Turning multiplies the squared phase by `ζ²`.** -/
theorem hasSquaredPhase_turned {r : ℝ} (hr : 0 < r) {y : Slice 1}
    (hy : y ∈ realSphere (E := Slice 1) adjointMap r) {z : Circle}
    (h : HasSquaredPhase (fibreVolume 1 y) (tangent (realSphere (E := Slice 1) adjointMap r) y) z)
    (ζ : Circle) : HasSquaredPhase (fibreVolume 1 (ζ • y))
      (tangent ((fun x => ζ • x) '' realSphere (E := Slice 1) adjointMap r) (ζ • y))
      (ζ ^ 2 * z) := by
  refine hasSquaredPhase_image (ContinuousLinearEquiv.smulLeft ζ) h fun v hv => ?_
  have h1 : ∀ i, ⟪adjointMap y, v i⟫_ℂ = 0 := fun i => by
    have h2 := hv i
    rw [tangent_realSphere hr hy] at h2
    rw [hy.1, h2.2]
  have h2 := (fibreVolume 1 (ζ • y)).map_smul_univ (fun _ => (ζ : ℂ)) v
  have h3 := fibreVolume_smul ζ.coe_ne_zero h1
  rw [← Circle.smul_def] at h3
  rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  exact h2.trans (by field_simp)

end KhovanovStudies.SymplecticKhovanov
