/-
The regular pair of the spheres over the two half circles.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Steps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.AngleDegree
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.End
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.ConstantDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.KahlerForm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.GradedSpheres
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.HolomorphicDiscs

/-!
# The pair of the two spheres

The graded spheres over the two halves of the unit circle meet transversely in the two diagonal
matrices, in the degrees zero and two.  For the complex structure all holomorphic discs between them
are cut out, so they are a regular pair.

## Main results

* `SeidelSmith.exists_isLensPair`: the graded spheres.
* `SeidelSmith.IsLensPair.isSpherePair`: the regular pair.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer Metric Set
open SymplecticKhovanov
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeidelSmith

/-- The two spheres meet in the diagonal matrices. -/
theorem mem_hermitianSphere_of_mem_lens {y : Slice 1} (h₀ : y ∈ lens (-1) '' hermitianSphere)
    (h₁ : y ∈ lens 1 '' hermitianSphere) : y ∈ hermitianSphere ∧ entry 0 1 y = 0 := by
  obtain ⟨h2, h3, h4, h5⟩ := (mem_image_lens_iff (by norm_num)).1 h₀
  have h6 := ((mem_image_lens_iff (one_pow 2)).1 h₁).2.2.1
  have h7 : (entry 0 0 y).im = 0 := by linarith
  have h8 : entry 0 0 y ^ 2 = 1 := by
    have h9 : entry 0 0 y = (entry 0 0 y).re := Complex.ext rfl (by simpa using h7)
    rw [h9, Complex.norm_real, Real.norm_eq_abs] at h3
    have h10 : (entry 0 0 y).re ^ 2 = 1 := by rw [← sq_abs, h3, one_pow]
    rw [h9]
    exact_mod_cast h10
  rw [h8, sub_self, mul_eq_zero, ← norm_eq_zero, ← norm_eq_zero (a := entry 1 0 y), ← h5, or_self,
    norm_eq_zero] at h2
  rw [h2, norm_zero, eq_comm, norm_eq_zero] at h5
  exact ⟨⟨(mem_fibre_one_iff.2 (by rw [h2, h8]; simp)),
    mirror_one_eq_iff.2 ⟨by simp [h2, h5], h7⟩⟩, h2⟩

/-- The graded spheres over the two half circles, for the grading of the sphere of Hermitian
matrices. -/
structure IsLensPair (C A B : GradedSubmanifold 1) : Prop where
  carrier_eq : C.carrier = hermitianSphere
  carrier_fst : A.carrier = lens (-1) '' hermitianSphere
  carrier_snd : B.carrier = lens 1 '' hermitianSphere
  grading_fst : ∀ y ∈ hermitianSphere, entry 0 1 y = 0 →
    A.grading y = C.grading y + (entry 0 0 y).re / 2
  grading_snd : ∀ y ∈ hermitianSphere, entry 0 1 y = 0 →
    B.grading y = C.grading y - (entry 0 0 y).re / 2

/-- The degree of the two diagonal matrices. -/
def poleDegree (y : Slice 1) : ℤ := open Classical in if entry 0 0 y = 1 then 0 else 2

variable {C A B : GradedSubmanifold 1} {y : Slice 1}

/-- **The degrees** of the two diagonal matrices. -/
theorem IsLensPair.hasMaslovDegree (h : IsLensPair C A B) (h₀ : y ∈ A.carrier)
    (h₁ : y ∈ B.carrier) :
    HasMaslovDegree (fibre 1 fun k => (symmetricPoints 1 k : ℂ)) y (tangent A.carrier y)
      (A.grading y) (tangent B.carrier y) (B.grading y) (poleDegree y) := by
  rw [h.carrier_fst] at h₀
  rw [h.carrier_snd] at h₁
  obtain ⟨hy, h0⟩ := mem_hermitianSphere_of_mem_lens h₀ h₁
  have hC := C.isExactPath
  rw [h.carrier_eq] at hC
  obtain ⟨e, he, h1, h2⟩ := exists_orthonormal_tangent
    (exists_restrictScalars_eq_tangent le_rfl hy.1) hC hy
  rw [h.carrier_fst, h.carrier_snd, tangent_image_lens hC hy h0 _ h2,
    tangent_image_lens hC hy h0 _ h2,
    h.grading_fst y hy h0, h.grading_snd y hy h0]
  have h3 : (Circle.exp (Real.pi / 4) : ℂ) = Complex.I * Circle.exp (-(Real.pi / 4)) := by
    have h4 : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
      rw [Circle.coe_exp]
      exact_mod_cast Complex.exp_pi_div_two_mul_I
    rw [← h4, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    ring
  obtain ⟨-, h4, h5⟩ := entry_of_diagonal hy h0
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h5) with h6 | h6
  · refine hasMaslovDegree_of_turned he h1 (.inr ?_) ?_
    · rw [h6, Real.arctan_neg, Real.arctan_one, mul_div_cancel₀ _ Real.pi_ne_zero,
        mul_div_cancel₀ _ Real.pi_ne_zero, one_mul, one_mul, neg_neg, h3, ← mul_assoc,
        Complex.I_mul_I, neg_one_mul, neg_neg]
    · rw [poleDegree, if_pos (by rw [h4, h6, Complex.ofReal_one]), h6]
      push_cast
      ring
  · refine hasMaslovDegree_of_turned he h1 (.inl ?_) ?_
    · rw [h6, Real.arctan_neg, Real.arctan_one, mul_div_cancel₀ _ Real.pi_ne_zero,
        mul_div_cancel₀ _ Real.pi_ne_zero, neg_one_mul, neg_one_mul, neg_neg, h3]
    · rw [poleDegree, if_neg fun h => ?_, h6]
      · push_cast
        ring
      · rw [h, Complex.one_re] at h6
        norm_num at h6

/-- The graded spheres over the two half circles have the class of the nested matching. -/
theorem exists_isLensPair (hC : C.carrier = hermitianSphere) :
    ∃ A B, IsLensPair C A B ∧ Carries 1 C A ∧ Carries 1 C B := by
  obtain ⟨A, hA, h₀, h₀'⟩ := exists_carries_lens hC (-1)
  obtain ⟨B, hB, h₁, h₁'⟩ := exists_carries_lens hC 1
  refine ⟨A, B, ⟨hC, h₀, h₁, fun y hy h0 => ?_, fun y hy h0 => ?_⟩, hA, hB⟩
  · rw [h₀' y hy h0, Real.arctan_neg, Real.arctan_one]
    field_simp
    ring
  · rw [h₁' y hy h0, Real.arctan_one]
    field_simp
    ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M] {ι : M → Slice 1}

/-- **The regular pair** of the spheres over the two half circles. -/
theorem IsLensPair.isSpherePair (h : IsLensPair C A B) (hι : IsKahlerEmbedding (d := 2 * 1) ι)
    (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ)) :
    IsSpherePair 1 (fibreVolume 1) A.carrier A.grading B.carrier B.grading ι
      (complexStructurePath (d := 2 * 1) M) (poleDegree ∘ ι) := by
  have hμ : Injective fun k => (symmetricPoints 1 k : ℂ) :=
    Complex.ofReal_injective.comp (strictMono_symmetricPoints 1).injective
  have h₀ := isGradedLagrangian_of_isExactPath A.isExactPath A.isGrading
  have h₁ := isGradedLagrangian_of_isExactPath B.isExactPath B.isGrading
  have hη := isVolumeFormOn_fibre le_rfl hμ
  rw [← hr] at h₀ h₁ hη
  have hM : ∀ x, ι x ∈ A.carrier → ι x ∈ B.carrier → HasMaslovDegree (range ι) (ι x)
      (tangent A.carrier (ι x)) (A.grading (ι x)) (tangent B.carrier (ι x)) (B.grading (ι x))
        ((poleDegree ∘ ι) x) := fun x hx₀ hx₁ => by
    rw [hr]
    exact h.hasMaslovDegree hx₀ hx₁
  have hF := isFloerPath_complexStructurePath hι
  have ht : ∀ y ∈ A.carrier ∩ B.carrier, tangent A.carrier y ⊓ tangent B.carrier y = ⊥ :=
    fun y hy => by
      obtain ⟨d, e, α, he, h1, h2, h3, h4, h5⟩ := h.hasMaslovDegree hy.1 hy.2
      exact HasAngleDegree.inf_eq_bot ⟨d, e, α, he.linearIndependent, h1, h2, h3, h4, h5⟩
  refine ⟨⟨hι, rfl, ⟨∅, isCompact_empty, hF.1, fun s hs p v => (hF.2.1 s hs p v v).2,
    fun _ _ _ _ => rfl⟩, ht, ?_, hM⟩, rfl, hη, h₀, h₁, A.isSpherePower, B.isSpherePower⟩
  have hT := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 ht
  have hJT := isTamedPath_of_isFloerPath hι hF h₀.2.2.1 h₁.2.2.1
  have hν := isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 h₁.2.2.2.2
  have hdeg := fun x (hx : x ∈ ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier) =>
    exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hx (hM x hx.1 hx.2)
  rw [h.carrier_fst, h.carrier_snd] at hT hJT hν ⊢
  rw [h.carrier_fst, h.carrier_snd] at hdeg
  intro x hx y hy φ u hu
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨-, hw, rfl, hh⟩ := id hu
  have hD : IsDiscBetween _ _ _ x y u := ⟨hx, hy, hw, hh⟩
  have : T2Space M := hι.1.isEmbedding.t2Space
  have hux : (ι ∘ diskExtension u) (-Complex.I) = ι x := congrArg ι
    ((diskExtension_apply u ⟨-Complex.I, by simp⟩).trans (hw.1 _ rfl))
  have huy : (ι ∘ diskExtension u) Complex.I = ι y := congrArg ι
    ((diskExtension_apply u ⟨Complex.I, by simp⟩).trans (hw.2.1 _ rfl))
  rcases (isLensDisc_comp hι hr hD).eq_or_exists with hc | ⟨h2, h3, t, ht1, hut⟩
  · obtain rfl : x = y :=
      hι.1.isEmbedding.injective (hux.symm.trans ((hc _ (by simp)).trans huy))
    have hu' : u = ContinuousMap.const _ x := ContinuousMap.ext fun z => hι.1.isEmbedding.injective
      ((congrArg ι (diskExtension_apply u z).symm).trans ((hc z z.2).trans huy))
    exact hT.exists_isCutOutWithIndex hJT hF.1 hx hy hu hp hp'
      (hu' ▸ hT.isRegularDisc_const hJT hx hp hp')
  · obtain ⟨Φ, Ψ, U, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJT (3 : ℝ≥0∞) hx hy hw hh
    obtain ⟨hr', -⟩ := hT.linearisation_eq hJT hp hp' hD hΦ hξ
    obtain ⟨hm, hl⟩ := hT.isLinearization_section hJT hp hp' hD hΦ hξ
    refine ⟨2, hT.isCutOutWithIndex_of_independent hJT hF.1 hν hdeg hx hy hr' hm hl ?_ fun ξ hξ =>
      not_linearIndependent_of_operator_eq_zero hι hr hF.1 hD hr' hm hl ht1 hut hξ⟩
    rw [hux] at h2
    rw [huy] at h3
    have h4 : poleDegree (ι x) = 2 := if_neg (by rw [h2]; norm_num)
    have h5 : poleDegree (ι y) = 0 := if_pos h3
    rw [comp_apply, comp_apply, h4, h5]
    rfl

end SeidelSmith
