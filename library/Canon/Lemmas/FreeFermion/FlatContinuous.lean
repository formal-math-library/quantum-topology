import Canon.Lemmas.FreeFermion.Flatten
import Mathlib.Topology.Ultrafilter

/-!
# Continuity of the sign of an invertible Hermitian matrix

The sign `J` of an invertible Hermitian matrix `A` is the only Hermitian involution that commutes
with `A` such that `A * J` is nonnegative; as these conditions are closed and Hermitian involutions
form a compact set, the sign is continuous.

## Main results

* `FreeFermion.continuous_flat_comp`: the sign of a continuous family is continuous.
-/

namespace FreeFermion

open Matrix Polynomial Filter
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The product of an invertible Hermitian matrix with its sign is positive. -/
theorem pos_mul_flat {A : Matrix n n ℂ} (hA : A.IsHermitian) (hu : IsUnit A) {v : n → ℂ}
    (hv : v ≠ 0) : 0 < (star v ⬝ᵥ ((A * flat A) *ᵥ v)).re := by
  classical
  set B := A * flat A
  have hB : B.IsHermitian :=
    (hA.commute_iff (isHermitian_flat hA)).1 (flat_commute A).symm
  have hBu : IsUnit B := hu.mul (isUnit_flat hA hu)
  have he : B = aeval A (X * specPoly Real.sign A.finite_real_spectrum.toFinset) := by
    rw [map_mul, aeval_X]; rfl
  let p := specPoly Real.sign (B.finite_real_spectrum.toFinset ∪
    A.finite_real_spectrum.toFinset.image fun x => x * Real.sign x)
  have hone : flat B = 1 := by
    rw [flat_eq_aeval hB (p := p) fun x hx => eval_specPoly _ (Finset.mem_union_left _
      (B.finite_real_spectrum.mem_toFinset.2 hx)), he, ← aeval_comp,
      ← map_one (aeval (R := ℝ) A)]
    refine aeval_eq_aeval_of_spectrum hA fun x hx => ?_
    rw [eval_comp, eval_mul, eval_X, eval_one,
      eval_specPoly _ (A.finite_real_spectrum.mem_toFinset.2 hx)]
    have hp : p.eval (x * Real.sign x) = Real.sign (x * Real.sign x) :=
      eval_specPoly _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨x, A.finite_real_spectrum.mem_toFinset.2 hx, rfl⟩))
    rw [hp]
    rcases (ne_zero_of_mem_spectrum hu hx).lt_or_gt with h | h
    · rw [Real.sign_of_neg h]; exact Real.sign_of_pos (by linarith)
    · rw [Real.sign_of_pos h, mul_one, Real.sign_of_pos h]
  exact pos_of_flat_mulVec_eq hB hBu hv (by rw [hone, one_mulVec])

/-- The sign is characterised by commuting with the matrix and making the product nonnegative. -/
theorem eq_flat_of_commute {A J : Matrix n n ℂ} (hA : A.IsHermitian) (hu : IsUnit A)
    (hJ2 : J * J = 1) (hc : J * A = A * J)
    (hpos : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ ((A * J) *ᵥ v)).re) : J = flat A := by
  have hJF : J * flat A = flat A * J := aeval_intertwine hc _
  refine Matrix.ext_of_mulVec_single fun i => ?_
  set u : n → ℂ := Pi.single i 1
  by_contra hne
  -- on `w` the two signs are opposite
  set w := J *ᵥ u - flat A *ᵥ u with hw
  have hJw : J *ᵥ w = -(flat A *ᵥ w) := by
    rw [hw, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      hJ2, flat_mul_flat hA hu, hJF]
    abel
  have h := pos_mul_flat hA hu (sub_ne_zero.2 hne : w ≠ 0)
  have h' := hpos w
  rw [← mulVec_mulVec, hJw, mulVec_neg, dotProduct_neg, Complex.neg_re, mulVec_mulVec] at h'
  linarith

/-- The entries of a Hermitian involution are bounded by one. -/
theorem norm_apply_le_one {J : Matrix n n ℂ} (hh : J.IsHermitian) (h2 : J * J = 1) (i j : n) :
    ‖J i j‖ ≤ 1 := by
  have h1 : (J * Jᴴ) i i = 1 := by rw [hh.eq, h2, one_apply_eq]
  have hsum : ∑ k, Complex.normSq (J i k) = 1 := by
    have := congrArg Complex.re h1
    simpa [mul_apply, Complex.mul_conj] using this
  have hle : Complex.normSq (J i j) ≤ 1 := hsum ▸
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (J i k)) (Finset.mem_univ j)
  rw [Complex.normSq_eq_norm_sq] at hle
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith) |> le_of_abs_le

/-- The sign is continuous on invertible Hermitian matrices. -/
theorem tendsto_flat {A : Matrix n n ℂ} (hA : A.IsHermitian) (hu : IsUnit A) :
    Tendsto flat (𝓝[{B | B.IsHermitian ∧ IsUnit B}] A) (𝓝 (flat A)) := by
  have hs : IsCompact {M : n → n → ℂ | ∀ i j, ‖M i j‖ ≤ 1} := by
    have e : {M : n → n → ℂ | ∀ i j, ‖M i j‖ ≤ 1} =
        Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => Metric.closedBall (0 : ℂ) 1 := by
      ext M; simp [Set.mem_pi]
    exact e ▸ isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.tendsto_nhds_of_unique_mapClusterPt (X := Matrix n n ℂ)
    (s := {M : Matrix n n ℂ | ∀ i j, ‖M i j‖ ≤ 1}) hs
    (eventually_nhdsWithin_of_forall fun B hB i j =>
      norm_apply_le_one (isHermitian_flat hB.1) (flat_mul_flat hB.1 hB.2) i j)
    fun J _ hJ => ?_
  obtain ⟨U, hU, hUJ⟩ := mapClusterPt_iff_ultrafilter.1 hJ
  have hid : Tendsto id (U : Filter (Matrix n n ℂ)) (𝓝 A) := hU.trans nhdsWithin_le_nhds
  have hev : ∀ᶠ B in (U : Filter (Matrix n n ℂ)), B.IsHermitian ∧ IsUnit B :=
    hU eventually_mem_nhdsWithin
  have hmul : ∀ {f g : Matrix n n ℂ → Matrix n n ℂ} {a b : Matrix n n ℂ},
      Tendsto f U (𝓝 a) → Tendsto g U (𝓝 b) → Tendsto (fun B => f B * g B) U (𝓝 (a * b)) :=
    fun hf hg => hf.mul hg
  refine eq_flat_of_commute hA hu ?_ ?_ fun v => ?_
  · exact tendsto_nhds_unique (hmul hUJ hUJ)
      (tendsto_const_nhds.congr' (hev.mono fun B hB => (flat_mul_flat hB.1 hB.2).symm))
  · exact tendsto_nhds_unique (hmul hUJ hid)
      ((hmul hid hUJ).congr' (hev.mono fun B _ => (flat_commute B).symm))
  · have hc : Continuous fun M : Matrix n n ℂ => (star v ⬝ᵥ (M *ᵥ v)).re := by fun_prop
    refine ge_of_tendsto ((hc.tendsto _).comp (hmul hid hUJ)) (hev.mono fun B hB => ?_)
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (pos_mul_flat hB.1 hB.2 hv).le

/-- The sign of a continuous family of invertible Hermitian matrices is continuous. -/
theorem continuous_flat_comp {X : Type*} [TopologicalSpace X] {H : X → Matrix n n ℂ}
    (hc : Continuous H) (hh : ∀ x, (H x).IsHermitian) (hu : ∀ x, IsUnit (H x)) :
    Continuous fun x => flat (H x) :=
  continuous_iff_continuousAt.2 fun x => (tendsto_flat (hh x) (hu x)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto x, Eventually.of_forall fun y => ⟨hh y, hu y⟩⟩)

end FreeFermion
