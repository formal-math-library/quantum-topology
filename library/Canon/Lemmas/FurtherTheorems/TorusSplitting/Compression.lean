/-
Compressions of observables to the projection below a gap, under near and far perturbations.
-/
import Canon.Lemmas.LatticeDynamics.Generator
import Canon.Lemmas.FurtherTheorems.TorusSplitting.WindowGenerator

/-!
# Compressions below a gap along a segment of Hamiltonians

Let a perturbation keep a gap. If it lies in a star subalgebra whose elements have scalar
compressions to the projection below the gap, they keep scalar compressions. If instead its evolved
images nearly commute with an observable for a long time, a vanishing compression of the observable
stays small.

* `FurtherTheorems.TorusSplitting.exists_subalgebra_compression`: an algebra with scalar compressions,
  from commuting terms and a local algebra.
* `FurtherTheorems.TorusSplitting.exists_compression_of_near`: perturbations in such an algebra.
* `FurtherTheorems.TorusSplitting.norm_compression_le_of_far`: perturbations far from an observable.
-/

open LatticeDynamics MeasureTheory Set
open scoped NNReal

namespace FurtherTheorems.TorusSplitting

variable {A : Type*} [CStarAlgebra A]

/-- The elements that, together with their adjoints, carry the multiples of `p` by elements of `B`
to such multiples. -/
def idealizer (B : StarSubalgebra ℂ A) (p : A) : StarSubalgebra ℂ A where
  carrier := {X | (∀ Y ∈ B, ∃ Y' ∈ B, X * Y * p = Y' * p) ∧
    ∀ Y ∈ B, ∃ Y' ∈ B, star X * Y * p = Y' * p}
  mul_mem' := by
    have key : ∀ X X' : A, (∀ Y ∈ B, ∃ Y' ∈ B, X * Y * p = Y' * p) →
        (∀ Y ∈ B, ∃ Y' ∈ B, X' * Y * p = Y' * p) →
        ∀ Y ∈ B, ∃ Y' ∈ B, X * X' * Y * p = Y' * p := fun X X' h h' Y hY => by
      obtain ⟨Y₁, hY₁, e₁⟩ := h' Y hY
      obtain ⟨Y₂, hY₂, e₂⟩ := h Y₁ hY₁
      exact ⟨Y₂, hY₂, by rw [← e₂, mul_assoc X, mul_assoc X, e₁, ← mul_assoc]⟩
    exact fun {X X'} h h' => ⟨key X X' h.1 h'.1, by rw [star_mul]; exact key _ _ h'.2 h.2⟩
  add_mem' := by
    have key : ∀ X X' : A, (∀ Y ∈ B, ∃ Y' ∈ B, X * Y * p = Y' * p) →
        (∀ Y ∈ B, ∃ Y' ∈ B, X' * Y * p = Y' * p) →
        ∀ Y ∈ B, ∃ Y' ∈ B, (X + X') * Y * p = Y' * p := fun X X' h h' Y hY => by
      obtain ⟨Y₁, hY₁, e₁⟩ := h Y hY
      obtain ⟨Y₂, hY₂, e₂⟩ := h' Y hY
      exact ⟨Y₁ + Y₂, add_mem hY₁ hY₂, by rw [add_mul, add_mul, add_mul, e₁, e₂]⟩
    exact fun {X X'} h h' => ⟨key X X' h.1 h'.1, by rw [star_add]; exact key _ _ h.2 h'.2⟩
  algebraMap_mem' c := by
    have key : ∀ c : ℂ, ∀ Y ∈ B, ∃ Y' ∈ B, algebraMap ℂ A c * Y * p = Y' * p := fun c Y hY =>
      ⟨_, mul_mem (algebraMap_mem B c) hY, rfl⟩
    exact ⟨key c, by rw [← algebraMap_star_comm]; exact key _⟩
  star_mem' := fun {X} h => ⟨h.2, by rw [star_star]; exact h.1⟩

/-- The algebra `B` carries its multiples of `p` to such multiples. -/
theorem le_idealizer (B : StarSubalgebra ℂ A) (p : A) : B ≤ idealizer B p := fun _ hX =>
  ⟨fun _ hY => ⟨_, mul_mem hX hY, rfl⟩, fun _ hY => ⟨_, mul_mem (star_mem hX) hY, rfl⟩⟩

/-- Commuting self-adjoint elements `q i` with `q i * p = 0` and a local algebra that has scalar
compressions to `p` lie in one algebra with scalar compressions to `p`. -/
theorem exists_subalgebra_compression {V ι : Type*} {P : Finset V → StarSubalgebra ℂ A}
    (hmono : Monotone P) (hcomm : ∀ ⦃S T : Finset V⦄, Disjoint S T → ∀ a ∈ P S, ∀ b ∈ P T,
      Commute a b) {q : ι → A} (hq : ∀ i, IsSelfAdjoint (q i)) (hc : ∀ i j, Commute (q i) (q j))
    {S : ι → Finset V} (hqS : ∀ i, q i ∈ P (S i)) {p : A} (hqp : ∀ i, q i * p = 0)
    {C C' : Finset V} (hCC' : C ⊆ C') (hS : ∀ i, ¬Disjoint (S i) C → S i ⊆ C')
    (hp : ∀ a ∈ P C', ∃ c : ℂ, p * a * p = c • p) :
    ∃ K : StarSubalgebra ℂ A, P C ≤ K ∧ (∀ i, q i ∈ K) ∧ ∀ X ∈ K, ∃ c : ℂ, p * X * p = c • p := by
  set B : StarSubalgebra ℂ A :=
    P C' ⊓ StarSubalgebra.centralizer ℂ (q '' {i | Disjoint (S i) C}) with hB
  have hmem : ∀ a, a ∈ B ↔ a ∈ P C' ∧ ∀ i, Disjoint (S i) C → Commute (q i) a := fun a => by
    simp only [hB, StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff, Set.forall_mem_image,
      Set.mem_ofPred_eq, (hq _).star_eq, and_self]
    rfl
  refine ⟨idealizer B p, fun a ha => le_idealizer B p ((hmem a).2 ⟨hmono hCC' ha,
    fun i hi => hcomm hi _ (hqS i) _ ha⟩), fun i => ?_, fun X hX => ?_⟩
  · by_cases hi : Disjoint (S i) C
    · have h0 : ∀ Y ∈ B, ∃ Y' ∈ B, q i * Y * p = Y' * p := fun Y hY =>
        ⟨0, zero_mem _, by rw [(((hmem Y).1 hY).2 i hi).eq, mul_assoc, hqp, mul_zero, zero_mul]⟩
      exact ⟨h0, by rwa [(hq i).star_eq]⟩
    · exact le_idealizer B p ((hmem _).2 ⟨hmono (hS i hi) (hqS i), fun j _ => hc j i⟩)
  · obtain ⟨Y, hY, e⟩ := hX.1 1 (one_mem B)
    rw [mul_one] at e
    obtain ⟨c, hc⟩ := hp Y ((hmem Y).1 hY).1
    exact ⟨c, by rw [mul_assoc, e, ← mul_assoc, hc]⟩

variable [FiniteDimensional ℂ A] {W μ : ℝ → ℝ} {γ : ℝ} {H₀ F O : A}

/-- **Near perturbations keep compressions scalar.** Along a gapped segment in a star subalgebra
all of whose elements have scalar compressions below the gap at the start, they have scalar
compressions below the gap at the end. -/
theorem exists_compression_of_near {K : StarSubalgebra ℂ A} (hγ : 0 < γ)
    (h₀ : IsSelfAdjoint H₀) (hFsa : IsSelfAdjoint F) (h₀K : H₀ ∈ K) (hFK : F ∈ K)
    (hμ : ContinuousOn μ (Icc 0 1))
    (hgap : ∀ r ∈ Icc (0 : ℝ) 1, spectrum ℝ (H₀ + r • F) ∩ Ioo (μ r) (μ r + γ) = ∅)
    (h : ∀ X ∈ K, ∃ c : ℂ, gapProjection H₀ (μ 0) * X * gapProjection H₀ (μ 0) =
      c • gapProjection H₀ (μ 0)) {X : A} (hX : X ∈ K) :
    ∃ c : ℂ, gapProjection (H₀ + F) (μ 1) * X * gapProjection (H₀ + F) (μ 1) =
      c • gapProjection (H₀ + F) (μ 1) := by
  obtain ⟨W, hW, -, -, -, hF⟩ := exists_odd_filter_fourier_eq_neg_I_div hγ
  have hK : IsClosed (K : Set A) := K.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  let _ : CStarAlgebra K := StarSubalgebra.cstarAlgebra K
  have hclamp : Continuous fun r : ℝ => max 0 (min r 1) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hsegK : ∀ r : ℝ, H₀ + r • F ∈ K := fun r =>
    add_mem h₀K (by rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ hFK)
  have hDK : ∀ r, segmentGenerator W H₀ F r ∈ K := fun r =>
    smearedEvolution_mem hK hW (isSelfAdjoint_segment h₀ hFsa _) (hsegK _) hFK
  have hDc : Continuous (segmentGenerator W H₀ F) :=
    continuous_smearedEvolution hW (continuous_const.add (hclamp.smul continuous_const))
      (fun r => isSelfAdjoint_segment h₀ hFsa _) continuous_const
  set D : ℝ → K := fun r => ⟨segmentGenerator W H₀ F r, hDK r⟩
  obtain ⟨V, hV0, hVu, hV⟩ := exists_unitary_solution (D := D) (C := ((∫ t, |W t|) * ‖F‖).toNNReal)
    (hDc.subtype_mk hDK) (fun r => Subtype.ext (isSelfAdjoint_segmentGenerator W h₀ hFsa r))
    fun r => (norm_smearedEvolution_le hW (isSelfAdjoint_segment h₀ hFsa _) F).trans
      (Real.le_coe_toNNReal _)
  have hU : ∀ r, HasDerivAt (fun r => (V r : A))
      (generatorField (segmentGenerator W H₀ F) r (V r)) r := fun r =>
    hasDerivAt_map_propagator K.subtype (D := D) rfl (hV r)
  have hUu : ∀ r, (V r : A) ∈ unitary A := fun r => Unitary.map_mem K.subtype (hVu r)
  have hgen : ∀ r ∈ Icc (0 : ℝ) 1,
      smearedEvolution W (H₀ + r • F) F = segmentGenerator W H₀ F r := fun r hr => by
    rw [segmentGenerator, min_eq_left hr.2, max_eq_right hr.1]
  have hline : ∀ r, HasDerivAt (fun r : ℝ => H₀ + r • F) F r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const F).const_add H₀
  have key := spectralFlow_conj_gapProjection (H := fun r => H₀ + r • F) (H' := fun _ => F)
    (U := fun r => (V r : A)) hW hγ hF (fun r _ => isSelfAdjoint_segment h₀ hFsa r)
    (fun _ _ => hFsa) (fun r _ => finite_spectrum_real _) hgap hμ
    (fun r _ => (hline r).hasDerivWithinAt) (fun r _ => hUu r)
    (fun r hr => (hU r).hasDerivWithinAt.congr_deriv (by simp only [generatorField, hgen r hr]))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [hV0, OneMemClass.coe_one, star_one, mul_one, zero_smul, add_zero, one_smul] at key
  set P₀ := gapProjection H₀ (μ 0)
  set P₁ := gapProjection (H₀ + F) (μ 1)
  set U : A := ((V 1 : K) : A)
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem (hUu 1)
  have hP₁ : P₁ = U * P₀ * star U := by rw [← key, mul_assoc, hUU, mul_one]
  obtain ⟨c, hc⟩ := h (star U * X * U) (mul_mem (mul_mem (star_mem (V 1).2) hX) (V 1).2)
  refine ⟨c, ?_⟩
  calc P₁ * X * P₁ = U * (P₀ * (star U * X * U) * P₀) * star U := by
        rw [hP₁]
        simp only [mul_assoc]
    _ = c • P₁ := by rw [hc, hP₁, mul_smul_comm, smul_mul_assoc]

/-- **Far perturbations keep small compressions small.** If the perturbation `F` keeps a gap and
the generators of its spectral flow with bounded time nearly commute with `O`, the compression of
`O` below the gap stays small. -/
theorem norm_compression_le_of_far (hW : Integrable W) (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    (h₀ : IsSelfAdjoint H₀) (hFsa : IsSelfAdjoint F) (hμ : ContinuousOn μ (Icc 0 1))
    (hgap : ∀ r ∈ Icc (0 : ℝ) 1, spectrum ℝ (H₀ + r • F) ∩ Ioo (μ r) (μ r + γ) = ∅)
    {a : ℝ} (ha : 0 < a) (n : ℕ) {g : ℝ}
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, ‖windowGenerator a (H₀ + r • F) n F * O -
      O * windowGenerator a (H₀ + r • F) n F‖ ≤ g)
    (h0 : gapProjection H₀ (μ 0) * O * gapProjection H₀ (μ 0) = 0) :
    ‖gapProjection (H₀ + F) (μ 1) * O * gapProjection (H₀ + F) (μ 1)‖ ≤
      g + 4 * ((2 * (∫ t, |W t|) / a) ^ n * ((∫ t, |W t|) * ‖F‖)) * ‖O‖ := by
  set ε := (2 * (∫ t, |W t|) / a) ^ n * ((∫ t, |W t|) * ‖F‖) with hε
  have hsa : ∀ r : ℝ, IsSelfAdjoint (H₀ + r • F) := isSelfAdjoint_segment h₀ hFsa
  set D : ℝ → A := fun r => windowGenerator a (H₀ + r • F) n F with hD
  have hDsa : ∀ r, IsSelfAdjoint (D r) := fun r => isSelfAdjoint_windowGenerator a (hsa r) n hFsa
  have hDc : Continuous D := continuous_windowGenerator a
    (continuous_const.add (continuous_id.smul continuous_const)) hsa n continuous_const
  have hDb : ∀ r, ‖D r‖ ≤ ((n * a * ‖F‖).toNNReal : ℝ≥0) := fun r =>
    (norm_map_windowGenerator_le ha (hsa r) (ContinuousLinearMap.id ℝ A) n
      fun t _ => norm_heisenberg_le (hsa r) t F).trans (Real.le_coe_toNNReal _)
  obtain ⟨U, hU0, hUu, hU⟩ := exists_unitary_solution hDc hDsa hDb
  set P : ℝ → A := fun r => gapProjection (H₀ + r • F) (μ r) with hP
  set E : ℝ → A := fun r => Complex.I • (P r * (smearedEvolution W (H₀ + r • F) F - D r) -
    (smearedEvolution W (H₀ + r • F) F - D r) * P r) with hE
  have hPsa : ∀ r, IsSelfAdjoint (P r) := fun r => cfc_predicate _ _
  have hPn : ∀ r, ‖P r‖ ≤ 1 := fun r => norm_cfc_indicator_le _ _
  have hline : ∀ r, HasDerivAt (fun r : ℝ => H₀ + r • F) F r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const F).const_add H₀
  have hP' : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P
      (Complex.I • (P r * D r - D r * P r) + E r) (Icc 0 1) r := fun r hr => by
    refine (hasDerivWithinAt_gapProjection (H := fun r => H₀ + r • F) (H' := fun _ => F) hW hγ hF hr
      (fun t _ => hsa t) hFsa (fun t _ => finite_spectrum_real _) hgap (hμ r hr)
      (hline r).hasDerivWithinAt).congr_deriv ?_
    simp only [hE, hP, mul_sub, sub_mul, smul_sub]
    abel
  have hEn : ∀ r ∈ Icc (0 : ℝ) 1, ‖E r‖ ≤ 2 * ε := fun r hr => by
    have h1 := norm_block_windowGenerator_sub_le hW hγ hF (hsa r) (finite_spectrum_real _)
      (hgap r hr) ha n F
    set Δ := smearedEvolution W (H₀ + r • F) F - D r with hΔ
    have hΔsa : IsSelfAdjoint Δ := (isSelfAdjoint_smearedEvolution W (hsa r) hFsa).sub (hDsa r)
    have h2 : P r * Δ - Δ * P r = P r * Δ * (1 - P r) - star (P r * Δ * (1 - P r)) := by
      rw [star_mul, star_mul, star_sub, star_one, (hPsa r).star_eq, hΔsa.star_eq]
      noncomm_ring
    rw [hE]
    dsimp only
    rw [← hΔ, h2, norm_smul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star, two_mul]
    exact add_le_add h1 h1
  set f : ℝ → A := fun r => star (U r) * (P r * O * P r) * U r with hf
  set Z : ℝ → A := fun r => Complex.I • (P r * (D r * O - O * D r) * P r) +
    (E r * O * P r + P r * O * E r) with hZ
  have hf' : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (star (U r) * Z r * U r) (Icc 0 1) r :=
    fun r hr => by
    refine (((hU r).hasDerivWithinAt.star.mul (((hP' r hr).mul_const O).mul (hP' r hr))).mul
      (hU r).hasDerivWithinAt).congr_deriv ?_
    rw [star_generatorField hDsa]
    simp only [hZ, generatorField, Pi.mul_apply, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc,
      smul_sub, add_mul, mul_add, mul_sub, sub_mul]
    abel
  have hZn : ∀ r ∈ Icc (0 : ℝ) 1, ‖Z r‖ ≤ g + 4 * ε * ‖O‖ := fun r hr => by
    have h1 : ‖P r * (D r * O - O * D r) * P r‖ ≤ g := by
      refine norm_mul₃_le.trans ?_
      calc ‖P r‖ * ‖D r * O - O * D r‖ * ‖P r‖ ≤ 1 * ‖D r * O - O * D r‖ * 1 := by
            gcongr <;> exact hPn r
        _ ≤ g := by rw [one_mul, mul_one]; exact hg r hr
    have h2 : ‖E r * O * P r‖ ≤ 2 * ε * ‖O‖ := by
      refine norm_mul₃_le.trans ?_
      calc ‖E r‖ * ‖O‖ * ‖P r‖ ≤ 2 * ε * ‖O‖ * 1 := by
            gcongr
            exacts [hEn r hr, hPn r]
        _ = 2 * ε * ‖O‖ := mul_one _
    have h3 : ‖P r * O * E r‖ ≤ 2 * ε * ‖O‖ := by
      refine norm_mul₃_le.trans ?_
      calc ‖P r‖ * ‖O‖ * ‖E r‖ ≤ 1 * ‖O‖ * (2 * ε) := by
            gcongr
            exacts [hPn r, hEn r hr]
        _ = 2 * ε * ‖O‖ := by ring
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith [norm_add_le (E r * O * P r) (P r * O * E r)]
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' hf'
    (fun r hr => (norm_star_mul_mul_le (hUu r) _).trans (hZn r (Ico_subset_Icc_self hr))) 1
    (right_mem_Icc.2 zero_le_one)
  have hf0 : f 0 = 0 := by
    simp only [hf, hP, zero_smul, add_zero, h0, mul_zero, zero_mul]
  rw [hf0, sub_zero, sub_zero, mul_one] at h1
  simp only [hf] at h1
  rw [CStarRing.norm_mul_mem_unitary _ (hUu 1),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hUu 1))] at h1
  simpa only [hP, one_smul] using h1

end FurtherTheorems.TorusSplitting
