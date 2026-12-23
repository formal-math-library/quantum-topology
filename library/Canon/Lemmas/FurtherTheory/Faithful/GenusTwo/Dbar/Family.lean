/-
Smooth families of factors of automorphy for cocompact groups, with a smooth family of cut-offs.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Average
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Stability

/-!
# Smooth families of factors of automorphy

The groups and the factors are defined for the parameters in a subset `R` of a vector space; their
matrices and factors extend to smooth functions near `R`.  In this way one statement gives the
smooth dependence along every family and the continuity on `R`.

## Main definitions

* `FurtherTheory.Faithful.IsFactorFamily`

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.exists_cutoff`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type*}
  [NormedRing A] [NormedAlgebra ℂ A]

/-- A family of cocompact groups of transformations with factors of automorphy, parametrised by a
set `R`, such that the transformations and the factors extend to smooth functions near `x₀`. -/
structure IsFactorFamily (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ)) (m : Γ → E → ℂ → ℂ)
    (j : Γ → E → ℂ → A) : Prop where
  mem : x₀ ∈ R
  isProperCocompact : IsProperCocompact (ι x₀)
  continuousWithinAt : ∀ γ i k, ContinuousWithinAt (fun x => ι x γ i k) R x₀
  contDiffAt_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    ContDiffAt ℝ ∞ (Function.uncurry (m γ)) (x₀, z)
  contDiffAt_factor : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    ContDiffAt ℝ ∞ (Function.uncurry (j γ)) (x₀, z)
  eq_moebius : ∀ x ∈ R, ∀ γ, ∀ z ∈ upperHalfPlaneSet, m γ x z = moebius (ι x γ) z
  isFactor : ∀ x ∈ R, IsFactor (ι x) fun γ => j γ x
  differentiableOn : ∀ x ∈ R, ∀ γ, DifferentiableOn ℂ (j γ x) upperHalfPlaneSet

variable {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A}

namespace IsFactorFamily

/-- Near the base point only finitely many elements move a compact set to meet another one. -/
theorem exists_finset (h : IsFactorFamily R x₀ ι m j) {K L : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ upperHalfPlaneSet) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ K, ∀ γ, moebius (ι x γ) z ∈ L → γ ∈ S := by
  obtain ⟨S, hS⟩ := exists_finset_moebius (q₀ := (⟨x₀, h.mem⟩ : R)) (ι := fun x : R => ι x)
    h.isProperCocompact (fun γ i k => continuousWithinAt_iff_continuousAt_domRestrict _ h.mem |>.1
      (h.continuousWithinAt γ i k)) hK hKU hL hLU
  exact ⟨S, (eventually_nhds_subtype_iff R ⟨x₀, h.mem⟩ fun x =>
    ∀ z ∈ K, ∀ γ, moebius (ι x γ) z ∈ L → γ ∈ S).1 hS⟩

/-- Near the base point the groups are proper and cocompact, uniformly. -/
theorem exists_isCompact (h : IsFactorFamily R x₀ ι m j) : ∃ M : Set ℂ, IsCompact M ∧
    M ⊆ upperHalfPlaneSet ∧ ∀ᶠ x in 𝓝[R] x₀, IsProperCocompact (ι x) ∧
      ∀ z ∈ upperHalfPlaneSet, ∃ γ, moebius (ι x γ) z ∈ M := by
  obtain ⟨M, hM, hMU, hM'⟩ := exists_isCompact_moebius (q₀ := (⟨x₀, h.mem⟩ : R))
    (ι := fun x : R => ι x) h.isProperCocompact
    fun γ i k => continuousWithinAt_iff_continuousAt_domRestrict _ h.mem |>.1
      (h.continuousWithinAt γ i k)
  exact ⟨M, hM, hMU, (eventually_nhds_subtype_iff R ⟨x₀, h.mem⟩ fun x => IsProperCocompact (ι x) ∧
    ∀ z ∈ upperHalfPlaneSet, ∃ γ, moebius (ι x γ) z ∈ M).1 hM'⟩

end IsFactorFamily

/-- The factors for the coefficients of `dz̄` in a family. -/
def barFamily (m : Γ → E → ℂ → ℂ) (j : Γ → E → ℂ → A) (γ : Γ) (x : E) (z : ℂ) : A :=
  conj (fderiv ℝ (m γ x) z 1) • j γ x z

namespace IsFactorFamily

/-- The factors for the coefficients of `dz̄` are smooth in the family. -/
theorem contDiffAt_barFamily (h : IsFactorFamily R x₀ ι m j) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (Function.uncurry (barFamily m j γ)) (x₀, z) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E × ℂ => fderiv ℝ (m γ p.1) p.2 1) (x₀, z) := by
    have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (p : E × ℂ) => m γ p.1) ((x₀, z), z) :=
      (h.contDiffAt_moebius γ z hz).comp ((x₀, z), z) (f := fun q : (E × ℂ) × ℂ => (q.1.1, q.2))
        (by fun_prop)
    exact (h2.fderiv (g := Prod.snd) contDiffAt_snd le_rfl).clm_apply contDiffAt_const
  exact (conjCLE.contDiff.contDiffAt.comp _ h1).smul (h.contDiffAt_factor γ z hz)

/-- On the parameter set they are the factors for the coefficients of `dz̄`. -/
theorem barFamily_eq (h : IsFactorFamily R x₀ ι m j) {x : E} (hx : x ∈ R) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    barFamily m j γ x z = barFactor (ι x) (fun γ => j γ x) γ z := by
  have h1 : m γ x =ᶠ[𝓝 z] moebius (ι x γ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact h.eq_moebius x hx γ w hw
  rw [barFamily, barFactor, h1.fderiv_eq, (differentiableAt_moebius _ hz).fderiv_restrictScalars ℝ]
  rfl

/-- **A smooth family of cut-offs**: functions with support in one compact set, with translates
summing to one. -/
theorem exists_cutoff (h : IsFactorFamily R x₀ ι m j) : ∃ (χ : E → ℂ → ℂ) (K : Set ℂ),
    IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧ (∀ x, ∀ z ∉ K, χ x z = 0) ∧
      (∀ z, ContDiffAt ℝ ∞ (Function.uncurry χ) (x₀, z)) ∧
      ∀ᶠ x in 𝓝[R] x₀, ContDiff ℝ ∞ (χ x) ∧
        ∀ z ∈ upperHalfPlaneSet, ∑ᶠ γ, χ x (moebius (ι x γ) z) = 1 := by
  obtain ⟨M, hM, hMU, hcov⟩ := h.exists_isCompact
  obtain ⟨K, hK, hMK, hKU⟩ := exists_compact_between hM isOpen_upperHalfPlaneSet hMU
  obtain ⟨θ, hθs, hθ, hθr⟩ := (isOpen_interior (s := K)).exists_contDiff_support_eq (n := ⊤)
  have hθ0 : ∀ w, 0 ≤ θ w := fun w => (hθr ⟨w, rfl⟩).1
  have hθK : ∀ w, w ∉ K → θ w = 0 := fun w hw => by
    by_contra hn
    exact hw (interior_subset (hθs ▸ hn))
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hK hKU
  -- the sum of the translates
  let Θ : E → ℂ → ℝ := fun x z => ∑ γ ∈ S, θ (m γ x z)
  have hΘ : ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ K, Θ x z = ∑ᶠ γ, θ (moebius (ι x γ) z) ∧ 0 < Θ x z := by
    filter_upwards [hS, hcov, self_mem_nhdsWithin] with x hx hx' hxR z hz
    have e : Θ x z = ∑ γ ∈ S, θ (moebius (ι x γ) z) :=
      Finset.sum_congr rfl fun γ _ => by rw [h.eq_moebius x hxR γ z (hKU hz)]
    refine ⟨e.trans (finsum_eq_sum_of_support_subset _ fun γ hγ => hx z hz γ
      (by_contra fun hn => hγ (hθK _ hn))).symm, ?_⟩
    obtain ⟨γ, hγ⟩ := hx'.2 z (hKU hz)
    have hne : θ (moebius (ι x γ) z) ≠ 0 := by
      rw [← Function.mem_support, hθs]; exact hMK hγ
    rw [e]
    exact Finset.sum_pos' (fun δ _ => hθ0 _) ⟨γ, hx z hz γ (by_contra fun hn => hne (hθK _ hn)),
      lt_of_le_of_ne (hθ0 _) hne.symm⟩
  refine ⟨fun x z => ((θ z / Θ x z : ℝ) : ℂ), K, hK, hKU, fun x z hz => by simp [hθK z hz],
    fun z => ofRealCLM.contDiff.contDiffAt.comp _ ?_, ?_⟩
  · by_cases hz : z ∈ K
    · refine (hθ.contDiffAt.comp (x₀, z) contDiffAt_snd).div (ContDiffAt.sum fun γ _ => ?_)
        (hΘ.self_of_nhdsWithin h.mem z hz).2.ne'
      exact hθ.contDiffAt.comp (x₀, z) (h.contDiffAt_moebius γ z (hKU hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds hz)] with q hq
      show θ q.2 / Θ q.1 q.2 = 0
      rw [hθK q.2 hq, zero_div]
  · filter_upwards [hΘ, hcov, self_mem_nhdsWithin] with x hx hx' hxR
    refine ⟨ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun z => ?_), fun z hz => ?_⟩
    · by_cases hz : z ∈ K
      · refine hθ.contDiffAt.div (ContDiffAt.sum fun γ _ => hθ.contDiffAt.comp z ?_) (hx z hz).2.ne'
        have hn := isOpen_upperHalfPlaneSet.mem_nhds (hKU hz)
        exact ((contDiffOn_moebius _).contDiffAt hn).congr_of_eventuallyEq
          (eventually_of_mem hn (h.eq_moebius x hxR γ))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
        show θ w / Θ x w = 0
        rw [hθK w hw, zero_div]
    · have hc : ∀ δ, moebius (ι x δ) z ∈ K →
          Θ x (moebius (ι x δ) z) = ∑ᶠ γ, θ (moebius (ι x γ) z) := fun δ hδ =>
        (hx _ hδ).1.trans (finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => by
          rw [map_mul, moebius_mul _ _ hz])
      obtain ⟨δ, hδ⟩ := hx'.2 z hz
      have hδK := interior_subset (hMK hδ)
      have hne : ∑ᶠ γ, θ (moebius (ι x γ) z) ≠ 0 := hc δ hδK ▸ (hx _ hδK).2.ne'
      have e : ∀ γ, θ (moebius (ι x γ) z) / Θ x (moebius (ι x γ) z) =
          θ (moebius (ι x γ) z) * (∑ᶠ γ, θ (moebius (ι x γ) z))⁻¹ := fun γ => by
        by_cases hγ : moebius (ι x γ) z ∈ K
        · rw [hc γ hγ, div_eq_mul_inv]
        · rw [hθK _ hγ, zero_div, zero_mul]
      have h1 : ∑ᶠ γ, θ (moebius (ι x γ) z) / Θ x (moebius (ι x γ) z) = 1 := by
        rw [finsum_congr e, ← finsum_mul, mul_inv_cancel₀ hne]
      have hfin : (Function.support fun γ =>
          θ (moebius (ι x γ) z) / Θ x (moebius (ι x γ) z)).Finite := by
        by_contra hn
        rw [finsum_of_infinite_support hn] at h1
        exact zero_ne_one h1
      exact (ofRealHom.toAddMonoidHom.map_finsum hfin).symm.trans (by rw [h1]; exact ofReal_one)

end IsFactorFamily

end FurtherTheory.Faithful

end
