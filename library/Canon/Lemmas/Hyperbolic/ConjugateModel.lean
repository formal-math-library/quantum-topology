/-
The orbit space of a conjugate of the group of a complete hyperbolic structure, and a conjugate
of the congruence subgroup of level `2 + i` of the Picard group that is another group.
-/
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.Hyperbolic.Rigidity.ConjVolume

/-!
# Conjugate groups and their orbit spaces

If `Γ` is the group of a complete hyperbolic structure and `g` is an isometry of hyperbolic
3-space, then the conjugate `g Γ g⁻¹` acts freely and properly discontinuously, so that its orbit
space carries a complete hyperbolic structure, of the same volume.

## Main definitions and results

* `Hyperbolic.CompleteStructure.conjugate`: the complete hyperbolic structure on the orbit space
  of the conjugate group.
* `Hyperbolic.Picard.halve`: the dilation `(z, t) ↦ (z / 2, t / 2)` of hyperbolic 3-space.
* `Hyperbolic.Picard.map_conj_halve_isomGamma_ne`: the conjugate by this dilation of the
  congruence subgroup of level `2 + i` of the Picard group is not the congruence subgroup, since
  it contains the translation by `1 + i / 2`.
-/

open Matrix Complex

namespace Hyperbolic

open UpperHalfSpace

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The complete hyperbolic structure on the orbit space of hyperbolic 3-space by the conjugate
`g Γ g⁻¹` of the group `Γ` of a complete hyperbolic structure by an isometry `g`. -/
noncomputable def conjugate (S : CompleteStructure X) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    CompleteStructure
      (MulAction.orbitRel.Quotient (S.Γ.map (MulAut.conj g).toMonoidHom) UpperHalfSpace) where
  Γ := S.Γ.map (MulAut.conj g).toMonoidHom
  free := by
    rintro _ ⟨γ, hγ, rfl⟩ p hp
    have h2 : g (γ (g⁻¹ p)) = p := hp
    have h1 : γ (g⁻¹ p) = g⁻¹ p := by
      have := congrArg (g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) h2
      rwa [IsometryEquiv.inv_apply_self] at this
    rw [S.free γ hγ _ h1, map_one]
  properlyDiscontinuous := by
    intro c r
    refine ((S.properlyDiscontinuous (g⁻¹ c) r).image (MulAut.conj g)).subset ?_
    rintro _ ⟨⟨γ, hγ, rfl⟩, _, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨γ, ⟨hγ, γ (g⁻¹ x), ⟨g⁻¹ x, ?_, rfl⟩, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall] at hx ⊢
      rwa [(g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace).dist_eq]
    · rw [Metric.mem_closedBall] at hy ⊢
      rw [← g.dist_eq, IsometryEquiv.apply_inv_self]
      exact hy
  homeomorph := Homeomorph.refl _

/-- The group of the structure on the orbit space of a conjugate group. -/
theorem conjugate_Γ (S : CompleteStructure X) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (S.conjugate g).Γ = S.Γ.map (MulAut.conj g).toMonoidHom :=
  rfl

/-- The orbit space of a conjugate group has the volume of the orbit space of the group. -/
theorem conjugate_volume (S : CompleteStructure X) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (S.conjugate g).volume = S.volume :=
  volume_eq_of_Γ_eq_map_conj S (S.conjugate g) g rfl

end CompleteStructure

namespace Picard

/-- The dilation `(z, t) ↦ (z / 2, t / 2)` of hyperbolic 3-space, an isometry. -/
noncomputable def halve : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  (moebius (dilationMatrix 2 two_pos))⁻¹

/-- The conjugate of the translation by `b` by the dilation `(z, t) ↦ (z / 2, t / 2)` is the
translation by `b / 2`. -/
theorem halve_mul_translation_mul_inv (b : ℂ) :
    halve * translation b * halve⁻¹ = translation (b / 2) := by
  apply IsometryEquiv.ext
  intro p
  have h : translation b (moebius (dilationMatrix 2 two_pos) p) =
      moebius (dilationMatrix 2 two_pos) (translation (b / 2) p) := by
    rw [moebius_apply, moebius_apply, translation_dilationMatrix_smul]
    congr 1
  show (moebius (dilationMatrix 2 two_pos))⁻¹
    (translation b ((moebius (dilationMatrix 2 two_pos))⁻¹⁻¹ p)) = translation (b / 2) p
  rw [inv_inv, h, IsometryEquiv.inv_apply_self]

/-- The translation by `2 + i` is in the congruence subgroup of level `2 + i`. -/
theorem translation_two_add_I_mem_isomGamma : translation (2 + I) ∈ isomGamma := by
  have h : transl ⟨2, 1⟩ ∈ Gamma := by
    rw [mem_Gamma_iff_dvd]
    refine ⟨?_, dvd_refl _, dvd_zero _, ?_⟩
    · show (⟨2, 1⟩ : GaussianInt) ∣ 1 - 1
      rw [sub_self]
      exact dvd_zero _
    · show (⟨2, 1⟩ : GaussianInt) ∣ 1 - 1
      rw [sub_self]
      exact dvd_zero _
  have h2 := moebius_toSL_mem_isomGamma h
  rw [moebius_toSL_transl] at h2
  have e : GaussianInt.toComplex ⟨2, 1⟩ = 2 + I := by
    rw [GaussianInt.toComplex_def']
    push_cast
    ring
  rwa [e] at h2

/-- The translation by `1 + i / 2` is not in the congruence subgroup of level `2 + i`: the
matrices of that group have Gaussian integers as entries. -/
theorem translation_half_not_mem_isomGamma : translation ((2 + I) / 2) ∉ isomGamma := by
  rintro ⟨A, -, hA⟩
  have hA' : moebius (toSL A) = translation ((2 + I) / 2) := hA
  have h1 : moebius ((translationMatrix ((2 + I) / 2))⁻¹ * toSL A) = 1 := by
    rw [map_mul, map_inv, moebius_translationMatrix, hA', inv_mul_cancel]
  have key : ∀ s : ℂ, s = 1 ∨ s = -1 → toSL A 0 1 = s * ((2 + I) / 2) → False := by
    intro s hs h
    have him := congrArg Complex.im h
    rw [toSL_apply, ← GaussianInt.intCast_im] at him
    rcases hs with rfl | rfl
    · have h3 : (2 : ℝ) * ((A 0 1).im : ℝ) = 1 := by
        rw [him]
        simp
      have h4 : 2 * (A 0 1).im = 1 := by exact_mod_cast h3
      omega
    · have h3 : (2 : ℝ) * ((A 0 1).im : ℝ) = -1 := by
        rw [him]
        simp
      have h4 : 2 * (A 0 1).im = -1 := by exact_mod_cast h3
      omega
  rcases (moebius_eq_one_iff _).1 h1 with h | h
  · have h2 : toSL A = translationMatrix ((2 + I) / 2) := (inv_mul_eq_one.1 h).symm
    refine key 1 (Or.inl rfl) ?_
    rw [h2, one_mul]
    rfl
  · have h2 : toSL A = -translationMatrix ((2 + I) / 2) := by
      have h3 := congrArg (fun Y => translationMatrix ((2 + I) / 2) * Y) h
      simp only [mul_inv_cancel_left, mul_neg, mul_one] at h3
      exact h3
    refine key (-1) (Or.inr rfl) ?_
    rw [h2]
    show (-(translationMatrix ((2 + I) / 2) : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = _
    rw [Matrix.neg_apply, neg_one_mul]
    rfl

/-- The conjugate of the congruence subgroup of level `2 + i` of the Picard group by the dilation
`(z, t) ↦ (z / 2, t / 2)` is not the congruence subgroup: it contains the translation by
`1 + i / 2`. -/
theorem map_conj_halve_isomGamma_ne :
    isomGamma.map (MulAut.conj halve).toMonoidHom ≠ isomGamma := by
  intro h
  apply translation_half_not_mem_isomGamma
  rw [← h]
  exact ⟨translation (2 + I), translation_two_add_I_mem_isomGamma,
    halve_mul_translation_mul_inv (2 + I)⟩

end Picard

end Hyperbolic
