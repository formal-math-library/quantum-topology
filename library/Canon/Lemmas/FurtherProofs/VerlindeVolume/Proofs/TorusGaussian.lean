/-
The Gaussian integral over the torus as a product over the simple factors.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Gaussian
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.TraceForm
import Canon.Lemmas.FurtherProofs.VerlindeVolume.SigmaIntegral
import Canon.Lemmas.FurtherProofs.VerlindeVolume.TorusSide

/-!
# The Gaussian integral over the torus

For a compact simply connected group of matrices with known trace form on the simple coroots the
Gaussian integral against the squares of the roots is a product of those of the simple factors.

## Main results

* `FurtherProofs.VerlindeVolume.integral_torus_gaussian`
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup MeasureTheory Finset
open KTheory KTheory.ConjugationTwisting
open scoped Matrix Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherProofs.VerlindeVolume

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

/-- The points of the torus are matrices of the group. -/
theorem exists_torusMap (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) :
    ∃ a : ((Σ j, I j) → ℝ) → K, ∀ y, toMatrix K (a y) = NormedSpace.exp (∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H))) := by
  classical
  obtain ⟨B, σ, hB, hpt⟩ := h.exists_isFactorFrame hG
  have hmem : ∀ y : (Σ j, I j) → ℝ, ∃ g : K, toMatrix K g = NormedSpace.exp (∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H))) := fun y => by
    obtain ⟨g, hg, hge⟩ := hB.toIsCompactFrame.torusDir_mem y 1
    refine ⟨⟨g, hg⟩, hge.trans ?_⟩
    rw [one_smul]
    exact hpt y
  choose a ha using hmem
  exact ⟨a, ha⟩

omit [Fintype n] [DecidableEq n] in
/-- A direction of the torus. -/
theorem torusCLM_apply (e : (Σ j, I j) ≃ ↥b.support) (y : (Σ j, I j) → ℝ) :
    torusCLM φ e y = ∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H)) := by
  simp [torusCLM]

/-- The trace form on the directions of the torus. -/
theorem traceNorm_torusCLM (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) {t : J → ℝ}
    (hsame : ∀ j l i, matrixForm φ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L)
      (((rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H) : L) =
        ((t j * ((C j).cartan l i / (C j).d i) : ℝ) : ℂ))
    (hother : ∀ j j' l i, j ≠ j' →
      matrixForm φ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L)
        (((rootSystem H).coroot (e ⟨j', i⟩ : H.root) : H) : L) = 0) (y : (Σ j, I j) → ℝ) :
    traceNorm (torusCLM φ e y) = ∑ j, 4 * π ^ 2 * t j *
      (C j).realForm (fun i => y ⟨j, i⟩ / (C j).d i) fun i => y ⟨j, i⟩ / (C j).d i := by
  classical
  obtain ⟨a, ha⟩ := exists_torusMap hG h
  set v : L := ∑ p, (y p : ℂ) • (((rootSystem H).coroot (e p : H.root) : H) : L) with hv
  have hX : torusCLM φ e y = (2 * π * Complex.I : ℂ) • φ v := by
    rw [torusCLM_apply, hv, map_sum, smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [map_smul]
    rw [smul_comm, Complex.coe_smul]
  have hskew : (torusCLM φ e y).conjTranspose = -torusCLM φ e y := by
    refine Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun s => ?_
    have h1 := ha (s • y)
    rw [← torusCLM_apply, map_smul] at h1
    rw [← h1]
    exact (a (s • y)).1.2
  have h1 := matrixForm_self_eq v hX hskew
  have h2 : matrixForm φ v v = ((∑ j, t j *
      (C j).realForm (fun i => y ⟨j, i⟩ / (C j).d i) fun i => y ⟨j, i⟩ / (C j).d i : ℝ) : ℂ) := by
    have hrow : ∀ (j : J) (l : I j),
        matrixForm φ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L) v =
          ((t j * ∑ i, (C j).cartan l i / (C j).d i * y ⟨j, i⟩ : ℝ) : ℂ) := fun j l => by
      rw [hv, map_sum, Fintype.sum_sigma, sum_eq_single j (fun j' _ hne => sum_eq_zero fun i _ => by
        rw [map_smul, hother j j' l i hne.symm, smul_zero]) (fun hj => absurd (mem_univ j) hj),
        mul_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, hsame, smul_eq_mul]
      push_cast
      ring
    have hv' : matrixForm φ v v = ∑ p : Σ j, I j, (y p : ℂ) *
        matrixForm φ (((rootSystem H).coroot (e p : H.root) : H) : L) v := by
      conv_lhs => arg 2; rw [hv]
      rw [map_sum]
      exact sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, matrixForm_comm]
    rw [hv', Fintype.sum_sigma, Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [CartanDatum.realForm_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply, CartanDatum.pairing,
      mul_sum, hrow, Complex.ofReal_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    have hd : ((C j).d l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((C j).d_pos l).ne'
    push_cast
    field_simp
  rw [h2, Complex.ofReal_inj, eq_div_iff (by positivity)] at h1
  rw [← h1, sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- **The Gaussian integral over the torus** is the product of those of the simple factors. -/
theorem integral_torus_gaussian [∀ j, DecidableEq (I j)]
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) {t : J → ℝ} (ht : ∀ j, 0 < t j)
    (hsame : ∀ j l i, matrixForm φ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L)
      (((rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H) : L) =
        ((t j * ((C j).cartan l i / (C j).d i) : ℝ) : ℂ))
    (hother : ∀ j j' l i, j ≠ j' →
      matrixForm φ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L)
        (((rootSystem H).coroot (e ⟨j', i⟩ : H.root) : H) : L) = 0) :
    ∫ y : (Σ j, I j) → ℝ, Real.exp (-traceNorm (torusCLM φ e y)) *
        ∏ j, (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
          2 * π * ∑ i, ((C j).toWeight β i : ℝ) * y ⟨j, i⟩) ^ 2 =
      ∏ j, ((2 * π) ^ (2 * (C j).positiveRoots.ncard) * ((Nat.card (C j).weylGroup : ℝ) *
        (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset, ((C j).form β (C j).rho : ℝ)) *
        (√(2 * π) ^ Fintype.card (I j) * √((∏ i, ((C j).d i : ℝ)) / ((C j).cartan.det : ℝ)) /
          √(2 * (4 * π ^ 2 * t j)) ^ (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard)))) := by
  classical
  have hN : ∀ j, (h.isFiniteType j).finite_positiveRoots.toFinset.card =
      (C j).positiveRoots.ncard := fun j =>
    (Set.ncard_eq_toFinset_card _ (h.isFiniteType j).finite_positiveRoots).symm
  let f : ∀ j, (I j → ℝ) → ℝ := fun j x => (2 * π) ^ (2 * (C j).positiveRoots.ncard) *
    (Real.exp (-(4 * π ^ 2 * t j *
        (C j).realForm (fun i => x i / (C j).d i) fun i => x i / (C j).d i)) *
      (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
        ∑ i, ((C j).toWeight β i : ℝ) * x i) ^ 2)
  have hf : ∀ y : (Σ j, I j) → ℝ, Real.exp (-traceNorm (torusCLM φ e y)) *
        ∏ j, (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
          2 * π * ∑ i, ((C j).toWeight β i : ℝ) * y ⟨j, i⟩) ^ 2 =
      ∏ j, f j fun i => y ⟨j, i⟩ := fun y => by
    rw [traceNorm_torusCLM hG h hsame hother, ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [f]
    rw [prod_mul_distrib, prod_const, hN, mul_pow, ← pow_mul, mul_comm (C j).positiveRoots.ncard 2]
    ring
  simp only [hf]
  rw [integral_sigma_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [integral_const_mul,
    integral_gaussian_mul_sq_prod_roots (h.isFiniteType j) (by have := ht j; positivity)]

end FurtherProofs.VerlindeVolume

end
