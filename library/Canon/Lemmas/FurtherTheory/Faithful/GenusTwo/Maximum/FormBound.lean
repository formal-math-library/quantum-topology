/-
A bound for the one-forms of twisted holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.PairingBound
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Curvature

/-!
# A bound for the one-forms of twisted holomorphic forms

A field of twisted holomorphic forms is a one-form on the irreducible locus.  Its value on the
velocity of a curve of representations is at most a constant times the size of the twisted form on a
compact set of the half-plane times the speed of the curve, with one constant for all irreducible
representations.

## Main result

* `FurtherTheory.Faithful.exists_formAlong_le`
-/

open Complex Filter FlatConnection MeasureTheory QuantumRep.SUn Set Topology
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

variable (n d) in
/-- **Sections with small derivatives** for the tangent cocycles of all irreducible
representations. -/
theorem exists_isAffineSection_le (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ upperHalfPlaneSet) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ρ : IrreducibleRep g n d) (c : ρ.tangentCocycles), ∃ p,
        IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) p ∧
          ∀ z ∈ K, ‖toVec (dzbar p z)‖ ≤ C * ∑ x, ‖toVec (c.1 (FreeGroup.of x))‖ := by
  obtain ⟨S, C, hC, hS⟩ := exists_isAffineEquivariant_le
    (V := EuclideanSpace ℂ (Fin n × Fin n)) (isProperCocompact_markingHom hg hh) hK hKU
  choose N hN hSN using exists_norm_cocycle_le (V := EuclideanSpace ℂ (Fin n × Fin n))
    (PresentedGroup.closure_range_of {FreeGroup.mk (surfaceWord g)})
  refine ⟨C * ∑ γ ∈ S, N γ, mul_nonneg hC (Finset.sum_nonneg fun γ _ => hN γ), fun ρ c => ?_⟩
  obtain ⟨p, hp, hps, hpK⟩ := hS (adjointRep ρ) _ (surfaceCocycle_mul c)
  have hc : ∀ x, surfaceCocycle c.1 (PresentedGroup.of x) = toVec (c.1 (FreeGroup.of x)) :=
    fun x => surfaceCocycle_mk c _
  refine ⟨fun z => matCLM n (p z), ⟨((matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn hps,
    fun x z hz => ?_⟩, fun z hz => ?_⟩
  · have h1 := hp (PresentedGroup.of x) z hz
    obtain ⟨A, hA⟩ := toVec.surjective (p z)
    rw [hc, ← hA, show (PresentedGroup.of x : RelatorGroup g) = PresentedGroup.mk _ (FreeGroup.of x)
      from rfl, adjointRep_mk, ← map_add] at h1
    beta_reduce
    rw [← markingHom_of hg hh, ← hA]
    exact congrArg toVec.symm h1
  · have h1 := (dz_clm (matCLM n) ((hps.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (hKU hz)))).2
    rw [h1, show toVec (matCLM n (dzbar p z)) = dzbar p z from toVec.apply_symm_apply _, mul_assoc]
    refine (hpK z hz).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun γ _ => ?_
    simpa only [hc] using hSN γ (adjointRep ρ) _ (surfaceCocycle_mul c)

/-- **One-forms of small twisted holomorphic forms are small**, with one constant for all
irreducible representations. -/
theorem exists_formAlong_le (Q : QuantumModuli g n d) (hh : IsTeichmullerPoint h) :
    ∃ (K : Set ℂ) (C : ℝ), IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧ 0 ≤ C ∧
      ∀ {O : Set (irreducibleModuli g n d)} {b : IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
        {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ},
        IsHiggsForm Q h O b β → ∀ {F : ℝ → IrreducibleRep g n d} {t : ℝ},
          (∀ᶠ s in 𝓝 t, IsSmoothFamilyAt 𝓘(ℝ, ℝ) F s) → (F t).toModuli ∈ O →
          ∀ M, (∀ z ∈ K, ‖b (F t) z‖ ≤ M) → ‖formAlong Q β F t 1‖ ≤
            C * M * ∑ x, ‖toVec (variation (fun s => holonomyHom (F s)) t 1 (FreeGroup.of x))‖ := by
  have hg := Q.two_le_genus
  obtain ⟨χ, hχ⟩ := exists_isCutoff (isProperCocompact_markingHom hg hh)
  obtain ⟨C, hC, hCK⟩ := exists_isAffineSection_le n d hg hh hχ.hasCompactSupport.isCompact
    hχ.tsupport_subset
  have hχi : Integrable χ := hχ.contDiff.continuous.integrable_of_hasCompactSupport
    hχ.hasCompactSupport
  have hχ0 : 0 ≤ ∫ z, χ z := integral_nonneg hχ.nonneg
  refine ⟨tsupport χ, π⁻¹ * (∫ z, χ z) * ‖traceDual n‖ * C, hχ.hasCompactSupport.isCompact,
    hχ.tsupport_subset, by positivity, fun {O b β} hβ {F t} hF hO M hM => ?_⟩
  obtain ⟨p, hp, hpK⟩ := hCK (F t) ⟨_, variation_mem_tangentCocycles hF 1⟩
  set N := ∑ x, ‖toVec (variation (fun s => holonomyHom (F s)) t 1 (FreeGroup.of x))‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [hβ.formAlong_eq hh hF hO hχ hp, RCLike.norm_conj, higgsPairing, norm_mul, norm_inv,
    Complex.norm_of_nonneg Real.pi_pos.le]
  have h1 : ‖∫ z, χ z • (b (F t) z * dzbar p z).trace‖ ≤
      ∫ z, χ z * (‖traceDual n‖ * M * (C * N)) := by
    refine norm_integral_le_of_norm_le (hχi.mul_const _) (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg z)]
    by_cases hz : z ∈ tsupport χ
    · refine mul_le_mul_of_nonneg_left ?_ (hχ.nonneg z)
      rw [← traceDual_toVec]
      refine ((traceDual n).le_opNorm₂ _ _).trans ?_
      have h2 := hM z hz
      have h3 := hpK z hz
      have h4 := (norm_nonneg _).trans h2
      gcongr
      exact h3
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [integral_mul_const] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring

end FurtherTheory.Faithful

end
