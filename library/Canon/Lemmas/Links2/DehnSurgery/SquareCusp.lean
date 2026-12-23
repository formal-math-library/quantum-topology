/-
The cusp with a square cross-section and its deformations.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.Hyperbolic.CuspDeformationPaths
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.TubeReverse

/-!
# The deformations of the square cusp

The square cusp is the quotient of hyperbolic 3-space by the translations by the Gaussian integers.
Its complete structure has a deformation for every complex number `w`, for which the translations by
`1` and `i` have the complex lengths `w` and `w i`.
-/

noncomputable section

namespace Published2.DehnSurgery

open Hyperbolic DevelopingPair

/-- The numbers `1` and `i` are linearly independent over `ℝ`. -/
theorem linearIndependent_one_I : LinearIndependent ℝ ![1, Complex.I] :=
  LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

/-- The square cusp: the quotient of hyperbolic 3-space by the translations by `m + n i`. -/
abbrev squareCusp := cuspModel 1 Complex.I linearIndependent_one_I

/-- The translation by `1`. -/
def meridian : squareCusp.Γ :=
  ⟨translation 1, Subgroup.subset_closure (Set.mem_insert _ _)⟩

/-- The translation by `i`. -/
def longitude : squareCusp.Γ :=
  ⟨translation Complex.I, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

/-- The meridian and the longitude generate the group of the cusp. -/
theorem isCuspGenerators : squareCusp.IsCuspGenerators meridian longitude :=
  ⟨1, 1, Complex.I, linearIndependent_one_I, fun p => by
    rw [one_smul, one_smul]; exact translation_apply 1 p, fun p => by
    rw [one_smul, one_smul]; exact translation_apply Complex.I p, fun _ hγ _ => hγ⟩

/-- The group of the square cusp consists of translations. -/
theorem exists_apply_eq (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hγ : γ ∈ squareCusp.Γ) :
    ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos := by
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  exact ⟨_, fun p => translation_apply _ p⟩

/-- The deformation of the square cusp in which the meridian has the complex length `w`. -/
def deformation (w : ℂ) : DevelopingPair squareCusp.homeomorph :=
  cuspDeformation exists_apply_eq w

/-- The deformation with the parameter zero is the complete structure. -/
theorem deformation_zero : deformation 0 = squareCusp.developingPair :=
  cuspDeformation_zero exists_apply_eq

/-- The deformation depends continuously on the parameter. -/
theorem continuous_deformation : Continuous deformation :=
  continuous_cuspDeformation exists_apply_eq

/-- The complete structure of the square cusp has a cusp. -/
theorem isCuspEnd : squareCusp.developingPair.IsCuspEnd meridian longitude :=
  ⟨1, 1, 1, {p | 1 < p.t}, horoball_one.le, horoball_one.ge,
    image_setOf_one_lt_t_of_shift (translation_apply 1),
    image_setOf_one_lt_t_of_shift (translation_apply Complex.I), Function.injective_id.injOn,
    (Set.image_id _).trans horoball_one.symm⟩

/-- The linear map with the value `w (x + y i)` at `(x, y)`. -/
def length (w : ℂ) : ℝ × ℝ →ₗ[ℝ] ℂ :=
  LinearMap.mulLeft ℝ w ∘ₗ Complex.equivRealProdLm.symm.toLinearMap

/-- The value of the length at the element `a + b i`. -/
theorem length_apply (w : ℂ) (x y : ℝ) : length w (x, y) = w * (x + y * Complex.I) :=
  congrArg (w * ·) (Complex.mk_eq_add_mul_I x y)

/-- The complex lengths of the deformation. -/
theorem isComplexLength_deformation (w : ℂ) :
    (deformation w).IsComplexLength meridian longitude (affineMatrix 0 (-1 / w)) (length w) := by
  refine ⟨isCuspGenerators, ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · refine Or.inl ⟨LinearMap.ext fun v => zero_mul _, ?_⟩
    rw [deformation_zero]
    exact isCuspEnd
  · obtain ⟨-, ζ, -, -, hc, he, hs⟩ := exists_lift_cuspDeformation exists_apply_eq hw
    refine Or.inr ⟨?_, 1, ζ, ?_, ?_, hc.continuousOn, fun p _ => he p, fun a b => ?_⟩
    · by_contra! h
      have h1 := cuspDeformation_hol exists_apply_eq w meridian (translation_apply 1)
      have h2 := cuspDeformation_hol exists_apply_eq w longitude (translation_apply Complex.I)
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1
        (exp_eq_one_of_moebius_cuspHolMatrix_eq_one (h1.symm.trans h.1))
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
        (exp_eq_one_of_moebius_cuspHolMatrix_eq_one (h2.symm.trans h.2))
      refine hw (Complex.ext ?_ ?_)
      · simpa using congrArg Complex.re hm
      · simpa using congrArg Complex.re hn
    · rw [horoball_one]
      exact image_setOf_one_lt_t_of_shift (translation_apply 1)
    · rw [horoball_one]
      exact image_setOf_one_lt_t_of_shift (translation_apply Complex.I)
    · have h := hs (meridian ^ a * longitude ^ b) _
        (zpow_mul_zpow_apply_of_shift (translation_apply 1) (translation_apply Complex.I) a b)
      rw [mul_one] at h
      simp only [length_apply]
      exact ⟨h.1, fun p _ => h.2 p⟩

/-- The deformations with the parameters `w` and `-w` have the same complex lengths, for the two
directions of the axis. -/
theorem exists_isComplexLength_deformation_neg (w : ℂ) :
    ∃ g L, (deformation (-w)).IsComplexLength meridian longitude g L ∧ L (1, 0) = w := by
  obtain ⟨hg, ⟨h0, hc⟩ | ⟨hne, k, ζ, hm, hl, hc, he, hs⟩⟩ := isComplexLength_deformation (-w)
  · have h1 := congrArg (fun L => L (1, 0)) h0
    refine ⟨1, 0, ⟨hg, Or.inl ⟨rfl, hc⟩⟩, ?_⟩
    simpa [length_apply, eq_comm] using h1
  · obtain ⟨ζ', hc', he', hs'⟩ := exists_continuousOn_log_mul_inversionMatrix hc he
    refine ⟨_, -length (-w), ⟨hg, Or.inr ⟨hne, k, ζ', hm, hl, hc', he', fun a b => ?_⟩⟩, ?_⟩
    · have h := hs' (meridian ^ a * longitude ^ b) _ (hs a b).1
      exact ⟨h.1, fun p hp => h.2 p ((hs a b).2 p hp)⟩
    · simp [length_apply]

end Published2.DehnSurgery

end
