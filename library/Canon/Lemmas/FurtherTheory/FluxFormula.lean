/-
The averaged currents of finitely many terms on a ground vector.
-/
import Canon.Lemmas.FurtherTheory.FilterIndependence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Averaged currents of finitely many terms

Finitely many terms have an energy `H` in one finite volume, and the algebra of that volume splits
into parts of definite energy.  With a bulk gap, the average of `i [H, q]` against a filter takes a
ground vector to minus the part of `q` of the ground vector orthogonal to the ground vectors.

* `FurtherTheory.exists_realParts`: the parts.
* `FurtherTheory.averagedCurrent_apply`: the average on a ground vector.
-/

open Filter Topology MeasureTheory ComplexOrder InnerProductSpace
open Quantum.Lattice

namespace FurtherTheory

/-- Over a finite-dimensional space an operator is a sum of parts of real energy for a self-adjoint
one. -/
theorem exists_realParts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {h : E →L[ℂ] E} (hh : IsSelfAdjoint h)
    (a : E →L[ℂ] E) : ∃ (m : ℕ) (ν : Fin m × Fin m → ℝ) (x : Fin m × Fin m → (E →L[ℂ] E)),
      a = ∑ k, x k ∧ ∀ k, h * x k - x k * h = (ν k : ℂ) • x k := by
  have hsym : (h : E →ₗ[ℂ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hh
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ E = _)
  let ev := hsym.eigenvalues (rfl : Module.finrank ℂ E = _)
  have hb : ∀ i, h (b i) = (ev i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  refine ⟨_, fun k => ev k.1 - ev k.2,
    fun k => ⟪b k.1, a (b k.2)⟫_ℂ • rankOne ℂ (b k.1) (b k.2), ?_, fun k => ?_⟩
  · ext v
    conv_lhs => rw [← b.sum_repr' v, map_sum]
    rw [sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← b.sum_repr' (a (b j)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, rankOne_apply]
    rw [smul_comm]
  · ext v
    have hl : ⟪b k.2, h v⟫_ℂ = (ev k.2 : ℂ) * ⟪b k.2, v⟫_ℂ := by
      rw [← ContinuousLinearMap.coe_coe, ← hsym, ContinuousLinearMap.coe_coe, hb, inner_smul_left,
        Complex.conj_ofReal]
    simp only [sub_apply, smul_apply,
      mul_apply_eq_comp, rankOne_apply, map_smul, hb, hl, Complex.ofReal_sub]
    module

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}

/-- **The averaged current on a ground vector.** It is orthogonal to the ground vectors, and with
`q Ω` it gives a ground vector. -/
theorem averagedCurrent_apply {U : Finset (Finset V)} (hU : ∀ Z, Z ∉ U → Φ Z = 0)
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}
    (hψ : HasBulkGap ι Φ ψ γ) {W : ℝ → ℝ} (hW : IsGapFilter γ W) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (π : A →⋆ₐ[ℂ] (F →L[ℂ] F)) {Ω : F} (hΩ : ∀ a, ψ a = ⟪Ω, π a Ω⟫_ℂ) {H : A}
    (hH : H = ∑ Z ∈ U, ι Z (Φ Z)) {e : ℝ} (he : π H Ω = (e : ℂ) • Ω)
    {Y : Finset V} (hUY : ∀ Z ∈ U, Z ⊆ Y) (q : VolumeOp d Y) :
    let T := π H - (e : ℂ) • 1
    let J := π (filteredEvolution τ W (Complex.I • (H * ι Y q - ι Y q * H)))
    T (J Ω + π (ι Y q) Ω) = 0 ∧ ∀ v, T v = 0 → ⟪v, J Ω⟫_ℂ = 0 := by
  classical
  intro T J
  have hι := hτ.isQuasiLocalAlgebra
  set h := ∑ Z ∈ U.attach, includeOp (hUY _ Z.2) (Φ Z) with hhdef
  have hh : ι Y h = H := by
    rw [hH, hhdef, map_sum, ← Finset.sum_attach U fun Z => ι Z (Φ Z)]
    exact Finset.sum_congr rfl fun Z _ => hι.apply_includeOp _ _
  have hhsa : IsSelfAdjoint h := by
    have h1 : star (ι Y h) = ι Y h := by
      rw [hh, hH, star_sum]
      exact Finset.sum_congr rfl fun Z _ => ((hτ.isSelfAdjoint Z).map (ι Z)).star_eq
    exact (hι.injective Y ((map_star (ι Y) h).trans h1) : star h = h)
  have hHsa : IsSelfAdjoint H := hh ▸ hhsa.map (ι Y)
  have hTsa : star T = T := by
    simp only [T, star_sub, star_smul, star_one, ← map_star, hHsa.star_eq, Complex.star_def,
      Complex.conj_ofReal]
  have hTsym : ∀ v w, ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ := fun v w => by
    conv_lhs => rw [← hTsa, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hHΛ : ∀ Λ, Y ⊆ Λ → ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ) = H := fun Λ hΛ => by
    rw [hι.apply_volumeHamiltonian, hH]
    exact (Finset.sum_subset (fun Z hZ => Finset.mem_powerset.2 ((hUY Z hZ).trans hΛ))
      fun Z _ hZ => by rw [hU Z hZ, map_zero]).symm
  obtain ⟨m, ν, x, hsum, hν⟩ := exists_realParts hhsa q
  have hνA : ∀ k, H * ι Y (x k) - ι Y (x k) * H = (ν k : ℂ) • ι Y (x k) := fun k => by
    rw [← hh, ← map_mul, ← map_mul, ← map_sub, hν, map_smul]
  set z : Fin m × Fin m → F := fun k => π (ι Y (x k)) Ω with hzdef
  have hTz : ∀ k, T (z k) = (ν k : ℂ) • z k := fun k => by
    have h1 := congrArg (fun y => π y Ω) (hνA k)
    simp only [map_sub, map_mul, map_smul, sub_apply, mul_apply_eq_comp,
      smul_apply, he] at h1
    rw [← h1]
    simp [T, hzdef]
  have hτx : ∀ k t, τ t (ι Y (x k)) = Complex.exp (Complex.I * t * ν k) • ι Y (x k) := fun k t =>
    tendsto_nhds_unique (hτ.tendsto t Y (x k)) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop Y).mono fun Λ hΛ => by
        beta_reduce
        rw [hHΛ Λ hΛ, conj_exp_of_commutator (hνA k)]))
  set F₁ : ℝ → ℂ := fun ω => ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) with hF₁
  have hJ : J Ω = ∑ k, (Complex.I * ν k * F₁ (ν k)) • z k := by
    have h1 : Complex.I • (H * ι Y q - ι Y q * H) =
        ∑ k, (Complex.I * ν k) • ι Y (x k) := by
      rw [hsum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hνA k, smul_smul]
    have h2 : filteredEvolution τ W (Complex.I • (H * ι Y q - ι Y q * H)) =
        ∑ k, (Complex.I * ν k * F₁ (ν k)) • ι Y (x k) := by
      simp only [filteredEvolution, h1, map_sum, map_smul, hτx, Finset.smul_sum, smul_smul]
      have hi : ∀ k, Integrable fun t : ℝ =>
          (W t : ℂ) * (Complex.I * ν k * Complex.exp (Complex.I * t * ν k)) := fun k =>
        hW.integrable.ofReal.mul_bdd (c := |ν k|) (by fun_prop)
          (.of_forall fun t => le_of_eq (by simp [Complex.norm_exp]))
      rw [integral_finsetSum _ fun k _ => (hi k).smul_const _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_smul_const, hF₁, ← integral_const_mul]
      congr 2 with t
      rw [mul_comm Complex.I (t : ℂ)]
      ring_nf
    simp only [J, h2, map_sum, map_smul, sum_apply,
      smul_apply, hzdef]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [hJ, hsum, map_sum, map_sum, sum_apply, ← Finset.sum_add_distrib,
      map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_add, map_smul, show π (ι Y (x k)) Ω = z k from rfl, hTz, smul_smul, ← add_smul]
    by_cases hbig : γ ≤ |ν k|
    · rw [hF₁]
      simp only [hW.transform _ hbig]
      have h0 : (ν k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
        (abs_pos.1 (hψ.pos.trans_le hbig))
      field_simp
      simp
    by_cases h0 : ν k = 0
    · simp [h0]
    -- nothing of the ground vector lies inside the gap
    have hcom : Tendsto (fun Λ => ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ) * ι Y (x k) -
        ι Y (x k) * ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) atTop
        (𝓝 ((ν k : ℂ) • ι Y (x k))) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop Y).mono fun Λ hΛ => by
        beta_reduce
        rw [hHΛ Λ hΛ, hνA k])
    have hgap := hψ.mul_re_le Y (x k) _ hcom
    obtain ⟨b, hb, hb0⟩ := hψ.isGroundState.nonneg Y (x k)
    rw [tendsto_nhds_unique hb hcom] at hb0
    have hz : ψ (star (ι Y (x k)) * ι Y (x k)) = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hΩ, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp [hzdef]
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, map_smul, hz, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at hgap hb0
    rw [Complex.zero_le_real] at hb0
    suffices z k = 0 by rw [this, smul_zero]
    by_contra hne
    have hpos : 0 < ‖z k‖ ^ 2 := by positivity
    have hν0 : 0 < ν k := lt_of_le_of_ne (nonneg_of_mul_nonneg_left hb0 hpos) (Ne.symm h0)
    rw [abs_of_pos hν0, not_le] at hbig
    nlinarith [mul_lt_mul_of_pos_right hbig (mul_pos hν0 hpos)]
  · rw [hJ, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : (ν k : ℂ) * ⟪v, z k⟫_ℂ = 0 := by
      rw [← inner_smul_right, ← hTz, ← hTsym, hv, inner_zero_left]
    rw [inner_smul_right]
    linear_combination Complex.I * F₁ (ν k) * this

end FurtherTheory
