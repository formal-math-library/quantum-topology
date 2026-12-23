/-
A Morse height of the model one-handlebody without critical points of index above one.
-/
import Canon.Lemmas.HandleCalculus.Model.Shrink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A Morse height of the model

The logarithm of the profile is superharmonic in the planar domain: each of its factors is a
quadratic polynomial whose logarithm is. So at a critical point of the height, perturbed by a small
linear function, the second derivative is positive on a space of dimension three. A generic small
linear function, switched off near the boundary, therefore makes the height a Morse function with
critical points of index at most one.

## Main results

* `HandleCalculus.Model.exists_morse_height`.
-/

open Set Filter Topology Module
open scoped ContDiff

noncomputable section

namespace HandleCalculus.Model

open Surface.StandardModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The first two derivatives of a product of quadratic polynomials. -/
private theorem exists_deriv_prod_quadratic {ι : Type*} [Fintype ι] (c d s : ι → ℝ)
    (hc : ∀ j, c j ≠ 0) :
    ∃ F' : ℝ → ℝ, (∀ᶠ t in 𝓝 0,
        HasDerivAt (fun t => ∏ j, (c j + d j * t + s j * t ^ 2)) (F' t) t) ∧
      F' 0 = (∏ j, c j) * ∑ j, d j / c j ∧
      HasDerivAt F' ((∏ j, c j) *
        ((∑ j, d j / c j) ^ 2 + ∑ j, (2 * s j / c j - (d j / c j) ^ 2))) 0 := by
  classical
  set f : ι → ℝ → ℝ := fun j t => c j + d j * t + s j * t ^ 2 with hf
  have hd : ∀ j t, HasDerivAt (f j) (d j + 2 * s j * t) t := fun j t => by
    have h := (((hasDerivAt_id' t).const_mul (d j)).const_add (c j)).add
      ((hasDerivAt_pow 2 t).const_mul (s j))
    refine h.congr_deriv ?_
    ring
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, f j t ≠ 0 := eventually_all.2 fun j =>
    (hd j 0).continuousAt.eventually_ne (by simpa [hf] using hc j)
  have hF : ∀ t, (∀ j, f j t ≠ 0) → HasDerivAt (fun t => ∏ j, f j t)
      ((∏ j, f j t) * ∑ j, (d j + 2 * s j * t) / f j t) t := fun t ht => by
    refine (HasDerivAt.fun_finsetProd fun j _ => hd j t).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => f j t) hj, smul_eq_mul]
    field_simp [ht j]
  refine ⟨fun t => (∏ j, f j t) * ∑ j, (d j + 2 * s j * t) / f j t, hne.mono hF,
    by simp [hf], ?_⟩
  have h0 : ∀ j, f j 0 = c j := fun j => by simp [hf]
  have hsum : HasDerivAt (fun t => ∑ j, (d j + 2 * s j * t) / f j t)
      (∑ j, (2 * s j / c j - (d j / c j) ^ 2)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hnum : HasDerivAt (fun t : ℝ => d j + 2 * s j * t) (2 * s j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * s j)).const_add (d j)
    refine (hnum.div (hd j 0) ((h0 j).trans_ne (hc j))).congr_deriv ?_
    rw [h0]
    field_simp [hc j]
    ring
  refine ((hF 0 fun j => (h0 j).trans_ne (hc j)).mul hsum).congr_deriv ?_
  simp only [h0, mul_zero, add_zero]
  ring

/-- The second derivatives of the profile along the two axes at a point where it is positive add
up to less than the square of its differential allows. -/
private theorem exists_deriv_profile {k : ℕ} {x y : ℝ} (h : 0 < profile k x y) :
    ∃ (F G : ℝ → ℝ) (a b A B : ℝ),
      (∀ᶠ t in 𝓝 0, HasDerivAt (fun t => profile k (x + t) y) (F t) t) ∧ F 0 = a ∧
      HasDerivAt F A 0 ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt (fun t => profile k x (y + t)) (G t) t) ∧ G 0 = b ∧
      HasDerivAt G B 0 ∧
      profile k x y * (A + B) ≤ a ^ 2 + b ^ 2 - 4 * profile k x y ^ 2 := by
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 h.le
  set c : Option (Fin k) → ℝ := fun j => j.elim (1 - x ^ 2 - y ^ 2) fun i => hole k i x y with hcdef
  have hP : profile k x y = ∏ j, c j := by
    rw [Fintype.prod_option, profile_eq]
    rfl
  have hc : ∀ j, c j ≠ 0 := fun j h0 => h.ne' (hP.trans (Finset.prod_eq_zero (Finset.mem_univ j) h0))
  have hcpos : ∀ j, 0 < c j := by
    rintro (_ | i)
    · exact hu.lt_of_ne (hc none).symm
    · exact (hholes i).lt_of_ne (hc (some i)).symm
  set s : Option (Fin k) → ℝ := fun j => j.elim (-1) fun _ => 1
  set dx : Option (Fin k) → ℝ :=
    fun j => j.elim (-2 * x) fun i => 2 * (x - (-1 + (2 * (i : ℝ) + 1) / k))
  set dy : Option (Fin k) → ℝ := fun j => j.elim (-2 * y) fun _ => 2 * y
  obtain ⟨F, hF, hF0, hF'⟩ := exists_deriv_prod_quadratic c dx s hc
  obtain ⟨G, hG, hG0, hG'⟩ := exists_deriv_prod_quadratic c dy s hc
  have hx : (fun t => profile k (x + t) y) = fun t => ∏ j, (c j + dx j * t + s j * t ^ 2) := by
    funext t
    rw [Fintype.prod_option, profile_eq]
    congr 1
    · simp only [c, dx, s, Option.elim_none]; ring
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [c, dx, s, Option.elim_some, hole]; ring
  have hy : (fun t => profile k x (y + t)) = fun t => ∏ j, (c j + dy j * t + s j * t ^ 2) := by
    funext t
    rw [Fintype.prod_option, profile_eq]
    congr 1
    · simp only [c, dy, s, Option.elim_none]; ring
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [c, dy, s, Option.elim_some, hole]; ring
  refine ⟨F, G, _, _, _, _, hx ▸ hF, hF0, hF', hy ▸ hG, hG0, hG', ?_⟩
  -- each term of the Laplacian of the logarithm is negative, that of the disc at most `-4`
  set S : Option (Fin k) → ℝ := fun j =>
    (2 * s j / c j - (dx j / c j) ^ 2) + (2 * s j / c j - (dy j / c j) ^ 2) with hS
  have hsome : ∀ i, S (some i) ≤ 0 := fun i => by
    have e : S (some i) * c (some i) ^ 2 = -4 * (1 / (3 * (k : ℝ))) ^ 2 := by
      simp only [hS, s, dx, dy, Option.elim_some]
      field_simp [hc (some i)]
      simp only [c, Option.elim_some, hole]
      ring
    nlinarith [sq_nonneg (1 / (3 * (k : ℝ))), pow_pos (hcpos (some i)) 2]
  have hnone : S none ≤ -4 := by
    have h1 : c none ≤ 1 := by simp only [c, Option.elim_none]; nlinarith [sq_nonneg x, sq_nonneg y]
    have h2 : 1 ≤ 1 / c none := (one_le_div (hcpos none)).2 h1
    have e : S none = -4 * (1 / c none) - (dx none / c none) ^ 2 - (dy none / c none) ^ 2 := by
      simp only [hS, s, Option.elim_none]; ring
    nlinarith [sq_nonneg (dx none / c none), sq_nonneg (dy none / c none)]
  have hsum : ∑ j, (2 * s j / c j - (dx j / c j) ^ 2) + ∑ j, (2 * s j / c j - (dy j / c j) ^ 2) ≤
      -4 := by
    rw [← Finset.sum_add_distrib, Fintype.sum_option]
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hsome i]
  rw [hP]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg (∏ j, c j))]

/-- The derivative of the height in the four directions. -/
private theorem hasDerivAt_height_line {k : ℕ} (q v : E4) {P : ℝ → ℝ} {t P' : ℝ}
    (hP : ∀ t, profile k ((q + t • v) 0) ((q + t • v) 1) = P t) (h : HasDerivAt P P' t) :
    HasDerivAt (fun t => height k (q + t • v))
      (2 * (q 2 + t * v 2) * v 2 + 2 * (q 3 + t * v 3) * v 3 - P') t := by
  have hl : ∀ i : Fin 4, HasDerivAt (fun t => (q 2 + t * v i)) (v i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (q 2)
  have h2 : HasDerivAt (fun t => (q 2 + t * v 2) ^ 2) (2 * (q 2 + t * v 2) * v 2) t :=
    ((hl 2).pow 2).congr_deriv (by simp)
  have h3 : HasDerivAt (fun t => (q 3 + t * v 3) ^ 2) (2 * (q 3 + t * v 3) * v 3) t :=
    ((((hasDerivAt_id t).mul_const (v 3)).const_add (q 3)).pow 2).congr_deriv (by simp)
  refine ((h2.add h3).sub h).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [height, ← hP s]

/-- At a critical point of the height less a small linear function the second derivative is
positive on a space of dimension three. -/
private theorem exists_pos_subspace {k : ℕ} {q : E4} (hP : 0 < profile k (q 0) (q 1))
    (hsmall : fderiv ℝ (height k) q (EuclideanSpace.single 0 1) ^ 2 +
      fderiv ℝ (height k) q (EuclideanSpace.single 1 1) ^ 2 < 4 * profile k (q 0) (q 1) ^ 2) :
    ∃ P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4, ∀ x, x ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (height k)) q (P x) (P x) := by
  obtain ⟨F, G, a, b, A, B, hF, hF0, hF', hG, hG0, hG', hle⟩ := exists_deriv_profile hP
  set e : Fin 4 → E4 := fun i => EuclideanSpace.single i 1
  have hdiff := (contDiff_height k).differentiable (by simp)
  have hline : ∀ v : E4, ∀ t : ℝ,
      HasDerivAt (fun t => height k (q + t • v)) (fderiv ℝ (height k) (q + t • v) v) t := fun v t =>
    (hdiff _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add q)
  -- the first derivatives
  have ha : fderiv ℝ (height k) q (e 0) = -a := by
    have h := (hasDerivAt_height_line q (e 0) (P := fun t => profile k (q 0 + t) (q 1))
      (fun t => by simp [e]) hF.self_of_nhds).unique (hline (e 0) 0)
    simpa [e, hF0] using h.symm
  have hb : fderiv ℝ (height k) q (e 1) = -b := by
    have h := (hasDerivAt_height_line q (e 1) (P := fun t => profile k (q 0) (q 1 + t))
      (fun t => by simp [e]) hG.self_of_nhds).unique (hline (e 1) 0)
    simpa [e, hG0] using h.symm
  have hneg : A + B < 0 := by
    simp only [e] at ha hb
    rw [ha, hb] at hsmall
    nlinarith
  -- the second derivative along a line in the last two coordinates and one of the first
  obtain ⟨i, C, K, hC, hi, hK, hK'⟩ : ∃ (i : Fin 4) (C : ℝ) (K : ℝ → ℝ), C < 0 ∧
      ((e i) 2 = 0 ∧ (e i) 3 = 0) ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt (fun t => profile k ((q + t • e i) 0) ((q + t • e i) 1)) (K t) t) ∧
      HasDerivAt K C 0 := by
    rcases lt_or_ge A 0 with hA | hA
    · exact ⟨0, A, F, hA, by simp [e], by simpa [e] using hF, hF'⟩
    · exact ⟨1, B, G, by linarith, by simp [e], by simpa [e] using hG, hG'⟩
  refine ⟨{ toFun := fun x => x 0 • e i + x 1 • e 2 + x 2 • e 3
            map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
            map_smul' := fun r x => by simp [smul_add, smul_smul] }, fun x hx => ?_⟩
  show 0 < fderiv ℝ (fderiv ℝ (height k)) q (x 0 • e i + x 1 • e 2 + x 2 • e 3)
    (x 0 • e i + x 1 • e 2 + x 2 • e 3)
  set v : E4 := x 0 • e i + x 1 • e 2 + x 2 • e 3 with hv
  obtain ⟨hv0, hv1, hv2, hv3⟩ : v 0 = x 0 * (e i) 0 ∧ v 1 = x 0 * (e i) 1 ∧ v 2 = x 1 ∧ v 3 = x 2 :=
    ⟨by simp [hv, e], by simp [hv, e], by rw [hv]; simp [hi.1]; simp [e],
      by rw [hv]; simp [hi.2]; simp [e]⟩
  have hx0 : Tendsto (fun t : ℝ => t * x 0) (𝓝 0) (𝓝 0) :=
    (continuous_id.mul continuous_const).tendsto' 0 0 (by simp)
  have hev : (fun t => fderiv ℝ (height k) (q + t • v) v) =ᶠ[𝓝 0] fun t =>
      2 * (q 2 + t * v 2) * v 2 + 2 * (q 3 + t * v 3) * v 3 - K (t * x 0) * x 0 := by
    filter_upwards [hx0.eventually hK] with t ht
    refine (hline v t).unique (hasDerivAt_height_line q v (P := fun t =>
      profile k ((q + (t * x 0) • e i) 0) ((q + (t * x 0) • e i) 1)) (fun s => ?_) ?_)
    · simp [hv0, hv1, mul_assoc]
    · simpa [Function.comp_def] using ht.comp t ((hasDerivAt_id t).mul_const (x 0))
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ (height k) (q + t • v) v)
      (fderiv ℝ (fderiv ℝ (height k)) q v v) 0 := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (height k)) q :=
      (((contDiff_height k).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
        (by simp)) q
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q) (by simp)
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h)
  have h2 : HasDerivAt (fun t =>
      2 * (q 2 + t * v 2) * v 2 + 2 * (q 3 + t * v 3) * v 3 - K (t * x 0) * x 0)
      (2 * x 1 ^ 2 + 2 * x 2 ^ 2 - C * x 0 ^ 2) 0 := by
    have l : ∀ j : Fin 4, HasDerivAt (fun t => 2 * (q j + t * v j) * v j) (2 * v j * v j) 0 :=
      fun j => by
        simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (q j)).const_mul
          2).mul_const (v j)
    have l' : HasDerivAt (fun t => K (t * x 0) * x 0) (C * x 0 * x 0) 0 := by
      have h := (hK'.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).mul_const (x 0)) (by simp))
      simpa [Function.comp_def] using h.mul_const (x 0)
    refine (((l 2).add (l 3)).sub l').congr_deriv ?_
    rw [hv2, hv3]
    ring
  rw [h1.unique (h2.congr_of_eventuallyEq hev)]
  have hpos : 0 < x 0 ^ 2 ∨ 0 < x 1 ^ 2 ∨ 0 < x 2 ^ 2 := by
    by_contra! h0
    refine hx (PiLp.ext fun j => ?_)
    fin_cases j <;> simp <;> exact pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by first | exact h0.1 | exact h0.2.1 | exact h0.2.2) (sq_nonneg _))
  rcases hpos with h | h | h <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- **A Morse height.**  A function agrees with the height near the boundary of the model, and
its critical points in the model are inside, non-degenerate, with second derivatives positive on
spaces of dimension three. -/
theorem exists_morse_height (k : ℕ) :
    ∃ h : E4 → ℝ, ContDiff ℝ ∞ h ∧ (∀ᶠ q in 𝓝ˢ {q | height k q = 0}, h q = height k q) ∧
      ∀ q ∈ Trisection.model k, fderiv ℝ h q = 0 → height k q < 0 ∧
        Function.Injective (fderiv ℝ (fderiv ℝ h) q) ∧
        ∃ P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4, ∀ x, x ≠ 0 →
          0 < fderiv ℝ (fderiv ℝ h) q (P x) (P x) := by
  obtain ⟨η₀, hη₀, hreg⟩ := exists_regular_band k
  set η := η₀ / 3 with hη
  have hη0 : 0 < η := by positivity
  set ψ : ℝ → ℝ := fun s => Real.smoothTransition ((-η - s) / η) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η)
  have hψ1 : ∀ s ≤ -(2 * η), ψ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη0).2 (by linarith))
  have hψ0 : ∀ s, -η ≤ s → ψ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le)
  let e : E4 ≃L[ℝ] (E4 →L[ℝ] ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [← (LinearMap.toContinuousLinearMap : (E4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E4 →L[ℝ] ℝ).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E4)).symm)
  set J : E4 × E4 → ℝ := fun p => height k p.2 - ψ (height k p.2) * e p.1 p.2 with hJ
  have hJs : ContDiff ℝ ∞ J := ((contDiff_height k).comp contDiff_snd).sub
    ((hψs.comp ((contDiff_height k).comp contDiff_snd)).mul
      ((e.contDiff.comp contDiff_fst).clm_apply contDiff_snd))
  have hpart : ∀ p : E4 × E4,
      fderiv ℝ (fun q => J (p.1, q)) p.2 = (fderiv ℝ J p).comp (ContinuousLinearMap.inr ℝ E4 E4) :=
    fun p => HasFDerivAt.fderiv (f := fun q => J (p.1, q))
      ((hJs.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2))
  -- in a band the perturbed height stays regular, and the perturbation is small on the axes
  set Q : Set E4 := Trisection.model k ∩ {q | -η₀ ≤ height k q}
  have hQ : IsCompact Q := (isCompact_model k).inter_right
    (isClosed_le continuous_const (continuous_height k))
  have hband : ∀ᶠ a in 𝓝 (0 : E4), ∀ q ∈ Q, fderiv ℝ (fun q => J (a, q)) q ≠ 0 := by
    refine hQ.eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : Continuous fun p : E4 × E4 => fderiv ℝ (fun q => J (p.1, q)) p.2 := by
      simp only [hpart]
      exact (hJs.continuous_fderiv (by simp)).clm_comp continuous_const
    refine hc.continuousAt.eventually_ne ?_
    show fderiv ℝ (fun x => J ((0 : E4), x)) q ≠ 0
    rw [show (fun x => J ((0 : E4), x)) = height k from funext fun x => by simp [hJ]]
    exact hreg q hq.2 (mem_model_iff.1 hq.1)
  have hsmall : ∀ᶠ a in 𝓝 (0 : E4), e a (EuclideanSpace.single 0 1) ^ 2 +
      e a (EuclideanSpace.single 1 1) ^ 2 < 4 * (2 * η) ^ 2 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually (eventually_lt_nhds (by positivity))
  -- a regular value of the differential near zero
  set G : E4 → E4 := fun q => e.symm (fderiv ℝ (height k) q) with hG
  have hd : Differentiable ℝ (fderiv ℝ (height k)) :=
    ((contDiff_height k).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp)
  have hnull : MeasureTheory.volume (G '' {q | (fderiv ℝ G q).det = 0}) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (fun q _ => (e.symm.differentiableAt.comp q (hd q)).hasFDerivAt.hasFDerivWithinAt)
      fun q hq => hq
  obtain ⟨a, ⟨hab, has⟩, haG⟩ : ∃ a, ((∀ q ∈ Q, fderiv ℝ (fun q => J (a, q)) q ≠ 0) ∧
      e a (EuclideanSpace.single 0 1) ^ 2 + e a (EuclideanSpace.single 1 1) ^ 2 < 4 * (2 * η) ^ 2) ∧
      a ∉ G '' {q | (fderiv ℝ G q).det = 0} := by
    by_contra! hcon
    exact (MeasureTheory.Measure.measure_pos_of_mem_nhds MeasureTheory.volume
      (mem_of_superset (hband.and hsmall) hcon)).ne' hnull
  refine ⟨fun q => J (a, q), hJs.comp (contDiff_prodMk_right a), ?_, fun q hq h0 => ?_⟩
  · refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    filter_upwards [(continuous_height k).continuousAt.eventually
      (Ioi_mem_nhds (show -η < height k q by rw [show height k q = 0 from hq]; linarith))] with z hz
    simp [hJ, hψ0 _ (le_of_lt hz)]
  have hle := mem_model_iff.1 hq
  have hdeep : height k q < -η₀ := not_le.1 fun h => hab q ⟨hq, h⟩ h0
  have hev : (fun z => J (a, z)) =ᶠ[𝓝 q] fun z => height k z - e a z := by
    filter_upwards [(continuous_height k).continuousAt.eventually
      (Iio_mem_nhds (show height k q < -(2 * η) by linarith))] with z hz
    simp [hJ, hψ1 _ (le_of_lt hz)]
  have hfd : ∀ z, fderiv ℝ (fun z => height k z - e a z) z = fderiv ℝ (height k) z - e a := fun z =>
    (((contDiff_height k).differentiable (by simp) z).hasFDerivAt.sub (e a).hasFDerivAt).fderiv
  have hcrit : fderiv ℝ (height k) q = e a := by
    rw [hev.fderiv_eq, hfd] at h0
    exact sub_eq_zero.1 h0
  have h2 : fderiv ℝ (fderiv ℝ fun z => J (a, z)) q = fderiv ℝ (fderiv ℝ (height k)) q := by
    rw [hev.fderiv.fderiv_eq, show fderiv ℝ (fun z => height k z - e a z) =
      fun z => fderiv ℝ (height k) z - e a from funext hfd, fderiv_sub_const]
  refine ⟨hdeep.trans (by linarith), ?_, ?_⟩
  · have hdet : (fderiv ℝ G q).det ≠ 0 := fun hdet =>
      haG ⟨q, hdet, show G q = a by simp [hG, hcrit]⟩
    have hinj : Function.Injective (fderiv ℝ G q) :=
      (LinearMap.equivOfDetNeZero _ hdet).injective
    rw [hG, fderiv_fun_comp q e.symm.differentiableAt (hd q), e.symm.fderiv] at hinj
    rw [h2]
    exact fun u v huv => hinj (congrArg e.symm huv)
  · rw [h2]
    have hP : 2 * η < profile k (q 0) (q 1) := by
      have := hdeep
      unfold height at this
      nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
    refine exists_pos_subspace (by linarith) (hcrit ▸ has.trans ?_)
    nlinarith

end HandleCalculus.Model

end
