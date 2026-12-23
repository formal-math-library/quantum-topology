/-
Maps of the projective plane which multiply the coordinates by positive numbers.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneChart

/-!
# Monomial maps of the projective plane

The homogeneous coordinates of a point of the projective plane are permuted and multiplied by
positive numbers.  If the numbers depend on the point, the maps of this kind are those which keep
the phases of the coordinates; such a map is determined by the parts of the coordinates in the
squared length.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.monomial`: the map, with the logarithms of the factors.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.contMDiff_monomial`: the map is smooth, with its factors.
* `FurtherProofs.InstantonKnot.Circuit.monomial_eq_of_share_eq`: it is determined by the parts.
-/

open scoped Manifold ContDiff ComplexConjugate
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- The point with the homogeneous coordinates `exp (r j) * x (e j)`. -/
def monomial (e : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) (p : ProjectivePlane) : ProjectivePlane :=
  Projectivization.lift (fun v : { v : Fin 3 → ℂ // v ≠ 0 } =>
    mk ⟨fun j => (Real.exp (r j) : ℂ) * v.1 (e j), fun h => v.2 (funext fun j => by
      simpa using congrFun h (e.symm j))⟩)
    (fun a b c h => mk_eq_mk_iff.2 ⟨c, funext fun j => by
      simp only [Pi.smul_apply, smul_eq_mul, h]
      ring⟩) p

variable {e e' : Equiv.Perm (Fin 3)} {r r' : Fin 3 → ℝ} {p : ProjectivePlane}

theorem monomial_monomial :
    monomial e r (monomial e' r' p) = monomial (e.trans e') (fun j => r j + r' (e j)) p := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  refine congrArg mk (Subtype.ext (funext fun j => ?_))
  simp only [Equiv.trans_apply, Real.exp_add, Complex.ofReal_mul]
  ring

theorem monomial_refl : monomial (Equiv.refl _) (fun _ => 0) p = p := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  exact congrArg mk (Subtype.ext (funext fun j => by simp))

theorem pairing_monomial (i j : Fin 3) : pairing (monomial e r p) (i, j) =
    (Real.exp (r i) * Real.exp (r j) : ℝ) * pairing p (e i, e j) /
      (∑ l, Real.exp (r l) ^ 2 * share (e l) p : ℝ) := by
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  have h1 : pairing (monomial e r (mk ⟨x, hx⟩)) (i, j) = Real.exp (r i) * x (e i) *
      conj (Real.exp (r j) * x (e j)) / ∑ l, Real.exp (r l) * x (e l) *
        conj (Real.exp (r l) * x (e l)) := rfl
  have h2 : ∑ l, (Real.exp (r l) : ℂ) * x (e l) * conj (Real.exp (r l) * x (e l)) =
      (∑ l, Real.exp (r l) ^ 2 * share (e l) (mk ⟨x, hx⟩) : ℝ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [share_mk hx h, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, ← Complex.mul_conj,
      map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [h1, h2, pairing_mk hx h, map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem share_monomial (j : Fin 3) : share j (monomial e r p) =
    Real.exp (r j) ^ 2 * share (e j) p / ∑ l, Real.exp (r l) ^ 2 * share (e l) p := by
  rw [share, pairing_monomial, Complex.div_ofReal_re, Complex.re_ofReal_mul, sq]
  rfl

theorem sum_exp_mul_share_pos (e : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) (p : ProjectivePlane) :
    0 < ∑ l, Real.exp (r l) ^ 2 * share (e l) p := by
  refine (Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (share_nonneg _ p)).lt_of_ne'
    fun h => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (sq_nonneg _) (share_nonneg _ p)] at h
  have h1 : ∑ l, share (e l) p = 1 := (Equiv.sum_comp e fun l => share l p).trans (sum_share p)
  refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun l hl => ?_))
  exact (mul_eq_zero.1 (h l hl)).resolve_left (by positivity)

/-- A coordinate of the image vanishes where that of the point does. -/
theorem share_monomial_eq_zero_iff {j : Fin 3} :
    share j (monomial e r p) = 0 ↔ share (e j) p = 0 := by
  rw [share_monomial, div_eq_zero_iff, or_iff_left (sum_exp_mul_share_pos e r p).ne',
    mul_eq_zero_iff_left (by positivity)]

/-- **The parts of the coordinates determine the point** among those with the same phases. -/
theorem monomial_eq_of_share_eq
    (h : ∀ j, share j (monomial e r p) = share j (monomial e r' p)) :
    monomial e r p = monomial e r' p := by
  have h0 := sum_exp_mul_share_pos e r p
  have h0' := sum_exp_mul_share_pos e r' p
  simp only [share_monomial] at h
  set S := ∑ l, Real.exp (r l) ^ 2 * share (e l) p
  set S' := ∑ l, Real.exp (r' l) ^ 2 * share (e l) p
  obtain ⟨x, hx, rfl, h1⟩ := exists_unit p
  refine mk_eq_mk_iff.2 ⟨(√(S / S') : ℝ), funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (x (e j)) 0 with h2 | h2
  · rw [h2, mul_zero, mul_zero, mul_zero]
  · have h3 : share (e j) (mk ⟨x, hx⟩) ≠ 0 := by
      rw [share_mk hx h1]
      positivity
    have h4 : Real.exp (r j) ^ 2 = S / S' * Real.exp (r' j) ^ 2 := by
      have h5 := h j
      field_simp at h5 ⊢
      linarith
    have h5 : Real.exp (r j) = √(S / S') * Real.exp (r' j) := by
      rw [← Real.sqrt_sq (Real.exp_pos (r j)).le, h4, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [h5]
    push_cast
    ring

theorem monomial_chartInv (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    monomial e r (chartInv i x) = chartInv (e.symm i) (toR4
      (Real.exp (r ((e.symm i).succAbove 0) - r (e.symm i)) •
          vec i (toR4.symm x) (e ((e.symm i).succAbove 0)),
        Real.exp (r ((e.symm i).succAbove 1) - r (e.symm i)) •
          vec i (toR4.symm x) (e ((e.symm i).succAbove 1)))) := by
  refine mk_eq_mk_iff.2 ⟨(Real.exp (r (e.symm i)) : ℂ), funext fun j => ?_⟩
  simp only [ContinuousLinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  rcases Fin.eq_self_or_eq_succAbove (e.symm i) j with rfl | ⟨l, rfl⟩
  · rw [vec_self, mul_one, Equiv.apply_symm_apply, vec_self, mul_one]
  · rw [vec_succAbove]
    have h1 (s : ℝ) (z : ℂ) : (Real.exp (r (e.symm i)) : ℂ) * (Real.exp (s - r (e.symm i)) • z) =
        Real.exp s * z := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_sub_cancel]
    fin_cases l
    exacts [h1 _ _, h1 _ _]

/-- **The map is smooth**, with its factors. -/
theorem contMDiff_monomial (e : Equiv.Perm (Fin 3)) :
    ContMDiff (𝓘(ℝ, Fin 3 → ℝ).prod (𝓡 4)) (𝓡 4) ∞
      fun q : (Fin 3 → ℝ) × ProjectivePlane => monomial e q.1 q.2 := by
  rintro ⟨r₀, p₀⟩
  obtain ⟨i, hi⟩ := exists_mem_affine p₀
  let G : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun q => toR4
    (Real.exp (q.1 ((e.symm i).succAbove 0) - q.1 (e.symm i)) •
        vec i (toR4.symm q.2) (e ((e.symm i).succAbove 0)),
      Real.exp (q.1 ((e.symm i).succAbove 1) - q.1 (e.symm i)) •
        vec i (toR4.symm q.2) (e ((e.symm i).succAbove 1)))
  have hG : ContDiff ℝ ∞ G := by
    refine toR4.contDiff.comp ?_
    have h1 (j : Fin 3) : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 4) =>
        Real.exp (q.1 j - q.1 (e.symm i)) • vec i (toR4.symm q.2) (e j) :=
      (Real.contDiff_exp.comp (((contDiff_apply ℝ ℝ j).comp contDiff_fst).sub
        ((contDiff_apply ℝ ℝ _).comp contDiff_fst))).smul
          (((contDiff_vec i (e j)).restrict_scalars ℝ).comp (toR4.symm.contDiff.comp contDiff_snd))
    exact (h1 _).prodMk (h1 _)
  have hcoord : ContMDiffAt (𝓘(ℝ, Fin 3 → ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : (Fin 3 → ℝ) × ProjectivePlane => chartFun i q.2) (r₀, p₀) :=
    ContMDiffAt.comp (g := chartFun i) (f := Prod.snd) (r₀, p₀) (contMDiffAt_chartFun hi)
      contMDiffAt_snd
  have h : ContMDiffAt (𝓘(ℝ, Fin 3 → ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : (Fin 3 → ℝ) × ProjectivePlane =>
        chartInv (e.symm i) (G (q.1, chartFun i q.2))) (r₀, p₀) :=
    ((contMDiff_chartInv _).comp hG.contMDiff).contMDiffAt.comp (r₀, p₀)
      (contMDiffAt_fst.prodMk_space hcoord)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_affine i).preimage continuous_snd).mem_nhds hi] with q hq
  conv_lhs => rw [← chartInv_chartFun hq, monomial_chartInv]

/-- The map with constant factors. -/
def monomialDiffeomorph (e : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) :
    ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane where
  toFun := monomial e r
  invFun := monomial e.symm fun j => -r (e.symm j)
  left_inv p := by
    rw [monomial_monomial]
    simp only [neg_add_cancel, Equiv.symm_trans_self]
    exact monomial_refl
  right_inv p := by
    rw [monomial_monomial]
    simp only [Equiv.symm_apply_apply, add_neg_cancel, Equiv.self_trans_symm]
    exact monomial_refl
  contMDiff_toFun := (contMDiff_monomial e).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_monomial e.symm).comp (contMDiff_const.prodMk contMDiff_id)

@[simp]
theorem monomialDiffeomorph_apply : monomialDiffeomorph e r p = monomial e r p := rfl

end FurtherProofs.InstantonKnot.Circuit
