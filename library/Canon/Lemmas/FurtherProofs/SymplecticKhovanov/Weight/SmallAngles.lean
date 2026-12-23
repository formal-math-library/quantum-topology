/-
The degree of a common point of a Lagrangian and a small push of it.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Angles between nearby planes

The degree of a common point of two graded Lagrangians is read off from the angles between their
tangent planes.  If the second plane is a small push of the first one, all angles are near `0` or
`π`, and the quadratic form of the push tells how many are near `π`.

## Main results

* `SymplecticKhovanov.abs_sum_angles_sub_finrank_le`: the sum of the angles.
* `SymplecticKhovanov.eventually_eq_finrank`: the degree is the index of the quadratic form.
-/

open Set Filter Function Module EmbeddedKahler HigherBord
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The norm in an orthonormal basis. -/
theorem norm_sq_sum_smul {e : Fin d → E} (he : Orthonormal ℂ e) (c : Fin d → ℂ) :
    ‖∑ j, c j • e j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  have h := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j, c j • e j)).symm.trans
    (he.inner_sum c c Finset.univ)
  refine Complex.ofReal_injective ?_
  push_cast
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- The symplectic form in an orthonormal basis. -/
theorem symplecticForm_sum_smul {e : Fin d → E} (he : Orthonormal ℂ e) (x : Fin d → ℝ)
    (c : Fin d → ℂ) :
    symplecticForm (∑ j, x j • e j) (∑ j, c j • e j) = ∑ j, x j * (c j).im := by
  have h : ∀ j, x j • e j = (x j : ℂ) • e j := fun j => (Complex.coe_smul _ _).symm
  rw [symplecticForm, Finset.sum_congr rfl fun j _ => h j, he.inner_sum _ c Finset.univ,
    Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Complex.conj_ofReal, Complex.im_ofReal_mul]

/-- A vector of a small dimension vanishes in few coordinates. -/
theorem exists_mem_forall_eq_zero {e : Fin d → E} (he : LinearIndependent ℝ e) {N : Submodule ℝ E}
    (hN : N ≤ Submodule.span ℝ (range e)) {s : Finset (Fin d)} (hs : s.card < finrank ℝ N) :
    ∃ x : Fin d → ℝ, (∀ j ∈ s, x j = 0) ∧ ∑ j, x j • e j ∈ N ∧ ∑ j, x j • e j ≠ 0 := by
  let b : Basis (Fin d) ℝ (Submodule.span ℝ (range e)) := Basis.span he
  let f : N →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun j => b.coord j ∘ₗ Submodule.inclusion hN
  have : FiniteDimensional ℝ (Submodule.span ℝ (range e)) := Module.Finite.of_basis b
  have : FiniteDimensional ℝ N := Submodule.finiteDimensional_of_le hN
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ LinearMap.ker f, v ≠ 0 :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hs))
  have hsum : ∑ j, b.repr (Submodule.inclusion hN v) j • e j = v := by
    have h := congrArg Subtype.val (b.sum_repr (Submodule.inclusion hN v))
    simpa [b, Basis.span_apply] using h
  exact ⟨b.repr (Submodule.inclusion hN v), fun j hj => congrFun hv ⟨j, hj⟩, hsum ▸ v.2,
    hsum ▸ fun h => hv0 (Subtype.ext h)⟩

/-- **The angles between nearby planes.** A map `A` that moves the vectors of one plane little sends
them to a second plane, which is the first one turned by the angles `π α j`. If the symplectic form
of `v` and `A v` is negative on `P` and positive on `N`, as many angles are near `π` as `P` has
dimensions, and the others are near `0`. -/
theorem abs_sum_angles_sub_finrank_le {e : Fin d → E} (he : Orthonormal ℂ e) {α : Fin d → ℝ}
    (hα : ∀ j, α j ∈ Ioo (0 : ℝ) 1) {A : E → E} {ε : ℝ}
    (hA : ∀ v ∈ Submodule.span ℝ (range e),
      A v ∈ Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j))
    (hAε : ∀ v ∈ Submodule.span ℝ (range e), ‖A v - v‖ ≤ ε * ‖v‖)
    {P N : Submodule ℝ E} (hP : P ≤ Submodule.span ℝ (range e))
    (hN : N ≤ Submodule.span ℝ (range e)) (hd : finrank ℝ P + finrank ℝ N = d)
    (hPA : ∀ v ∈ P, v ≠ 0 → symplecticForm v (A v) < -(ε * ‖v‖) ^ 2)
    (hNA : ∀ v ∈ N, v ≠ 0 → (ε * ‖v‖) ^ 2 < symplecticForm v (A v)) :
    |∑ j, α j - finrank ℝ P| ≤ d * ε := by
  have heR : LinearIndependent ℝ e := he.linearIndependent.restrict_scalars' ℝ
  -- the coordinates of `A v`
  have key : ∀ x : Fin d → ℝ, ∃ y : Fin d → ℝ,
      symplecticForm (∑ j, x j • e j) (A (∑ j, x j • e j)) =
        ∑ j, x j * (y j * Real.sin (Real.pi * α j)) ∧
      ∑ j, ((x j * Real.sin (Real.pi * α j)) ^ 2 + (y j - x j * Real.cos (Real.pi * α j)) ^ 2) ≤
        (ε * ‖∑ j, x j • e j‖) ^ 2 := fun x => by
    have hv : ∑ j, x j • e j ∈ Submodule.span ℝ (range e) :=
      Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
    obtain ⟨y, hy⟩ := Submodule.mem_span_range_iff_exists_fun (R := ℝ).1 (hA _ hv)
    have hy' : A (∑ j, x j • e j) = ∑ j, (y j * Complex.exp (Real.pi * α j * Complex.I)) • e j := by
      rw [← hy]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.coe_smul, smul_smul, Circle.coe_exp]
      push_cast
      rfl
    have hre : ∀ j, (Complex.exp (Real.pi * α j * Complex.I)).re = Real.cos (Real.pi * α j) :=
      fun j => by rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : ∀ j, (Complex.exp (Real.pi * α j * Complex.I)).im = Real.sin (Real.pi * α j) :=
      fun j => by rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
    refine ⟨y, ?_, ?_⟩
    · rw [hy', symplecticForm_sum_smul he]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.im_ofReal_mul, him]
    · refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) (hAε _ hv) 2)
      have hx : ∀ j, x j • e j = (x j : ℂ) • e j := fun j => (Complex.coe_smul _ _).symm
      rw [hy', Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hx j, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => (sub_smul _ _ (e j)).symm,
        norm_sq_sum_smul he]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, hre, him, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination (x j ^ 2 - y j ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * α j)
  have hsin : ∀ j, 0 < Real.sin (Real.pi * α j) := fun j =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hα j).1)
      ((mul_lt_mul_of_pos_left (hα j).2 Real.pi_pos).trans_eq (mul_one _))
  let s : Finset (Fin d) := Finset.univ.filter fun j => 0 < Real.cos (Real.pi * α j)
  -- the dimensions
  have hs : finrank ℝ N ≤ s.card := by
    by_contra! h
    obtain ⟨x, hx, hxN, hx0⟩ := exists_mem_forall_eq_zero heR hN h
    obtain ⟨y, h1, h2⟩ := key x
    refine (hNA _ hxN hx0).not_ge (h1.trans_le (le_trans (Finset.sum_le_sum fun j _ => ?_) h2))
    by_cases hj : j ∈ s
    · rw [hx j hj]
      nlinarith
    · have hc : Real.cos (Real.pi * α j) ≤ 0 := not_lt.1 fun h => hj (by simp [s, h])
      have h3 := mul_nonneg (mul_nonneg (hsin j).le (neg_nonneg.2 hc)) (sq_nonneg (x j))
      nlinarith [sq_nonneg (x j * Real.sin (Real.pi * α j) -
        (y j - x j * Real.cos (Real.pi * α j)))]
  have hs' : finrank ℝ P ≤ sᶜ.card := by
    by_contra! h
    obtain ⟨x, hx, hxP, hx0⟩ := exists_mem_forall_eq_zero heR hP h
    obtain ⟨y, h1, h2⟩ := key x
    refine (hPA _ hxP hx0).not_ge (le_trans (neg_le_neg h2) (le_trans ?_ h1.ge))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ s
    · have hc : 0 < Real.cos (Real.pi * α j) := by simpa [s] using hj
      have h3 := mul_nonneg (mul_nonneg (hsin j).le hc.le) (sq_nonneg (x j))
      nlinarith [sq_nonneg (x j * Real.sin (Real.pi * α j) +
        (y j - x j * Real.cos (Real.pi * α j)))]
    · rw [hx j (Finset.mem_compl.2 hj)]
      nlinarith
  have hcard : finrank ℝ P = sᶜ.card := by
    have h := s.card_compl_add_card
    rw [Fintype.card_fin] at h
    omega
  -- the angles
  have hε : ∀ j, |α j - if j ∈ s then 0 else 1| ≤ ε := fun j => by
    obtain ⟨y, -, h⟩ := key (Pi.single j 1)
    have h1 : ∑ i, (Pi.single j (1 : ℝ) : Fin d → ℝ) i • e i = e j := by
      simp [Pi.single_apply, ite_smul]
    have h0 : 0 ≤ ε := by
      simpa [he.1 j] using (norm_nonneg _).trans (hAε _ (Submodule.subset_span (mem_range_self j)))
    have h2 : Real.sin (Real.pi * α j) ≤ ε := by
      rw [h1, he.1 j, mul_one] at h
      refine (sq_le_sq₀ (hsin j).le h0).1 (le_trans ?_ (le_trans (Finset.single_le_sum
        (f := fun i => ((Pi.single j (1 : ℝ) : Fin d → ℝ) i * Real.sin (Real.pi * α i)) ^ 2 +
          (y i - (Pi.single j (1 : ℝ) : Fin d → ℝ) i * Real.cos (Real.pi * α i)) ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ j)) h))
      simpa using sq_nonneg _
    have h3 := Real.pi_pos
    have h4 := hα j
    split_ifs with hj
    · have hc : 0 < Real.cos (Real.pi * α j) := by simpa [s] using hj
      have h5 : Real.pi * α j ≤ Real.pi / 2 := by
        by_contra! h6
        exact hc.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h6.le (by nlinarith [h4.2]))
      have h7 := Real.mul_le_sin (mul_pos h3 h4.1).le h5
      rw [sub_zero, abs_of_pos h4.1]
      have h8 : 2 / Real.pi * (Real.pi * α j) = 2 * α j := by field_simp
      linarith [h4.1]
    · have hc : ¬0 < Real.cos (Real.pi * α j) := fun h => hj (by simp [s, h])
      have h5 : Real.pi - Real.pi * α j ≤ Real.pi / 2 := by
        by_contra! h6
        exact hc (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [h4.1], by linarith⟩)
      have h7 := Real.mul_le_sin (by nlinarith [h4.2]) h5
      rw [Real.sin_pi_sub] at h7
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h4.2)]
      have h8 : 2 / Real.pi * (Real.pi - Real.pi * α j) = 2 * (1 - α j) := by field_simp
      linarith [h4.2]
  have hsum : (sᶜ.card : ℝ) = ∑ j, if j ∈ s then (0 : ℝ) else 1 := by
    simp [← Finset.mem_compl, ← ite_not (_ ∈ s)]
  rw [hcard, hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hε j).trans ?_)
  simp


/-- A quadratic function that is positive on a subspace is bounded below there. -/
theorem exists_pos_mul_sq_le [FiniteDimensional ℂ E] {P : Submodule ℝ E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v ∈ P, v ≠ 0 → 0 < B v v) : ∃ c > 0, ∀ v ∈ P, c * ‖v‖ ^ 2 ≤ B v v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact (Metric.sphere (0 : E) 1 ∩ P) :=
    (isCompact_sphere 0 1).inter_right P.closed_of_finiteDimensional
  have hcont : Continuous fun v => B v v := by fun_prop
  obtain ⟨c, hc, h⟩ := hK.exists_forall_le' (f := fun v => B v v) hcont.continuousOn (a := 0)
    fun v hv => hB v hv.2 (ne_zero_of_mem_unit_sphere (⟨v, hv.1⟩ : Metric.sphere (0 : E) 1))
  refine ⟨c, hc, fun v hv => ?_⟩
  by_cases h0 : v = 0
  · simp [h0]
  have h1 : 0 < ‖v‖ := norm_pos_iff.2 h0
  have h2 := h (‖v‖⁻¹ • v) ⟨by simp [norm_smul, h1.ne'], P.smul_mem _ hv⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at h2
  rw [← mul_assoc, ← mul_inv, ← sq] at h2
  rwa [← le_div_iff₀ (by positivity), div_eq_inv_mul]

/-- **The degree is the index.** -/
theorem eventually_eq_finrank [FiniteDimensional ℂ E] {A : ℝ → E →L[ℝ] E} {S : E →L[ℝ] E}
    (hA : ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, ‖A t v - v - t • S v‖ ≤ ε * |t| * ‖v‖)
    {T P N : Submodule ℝ E} (hP : P ≤ T) (hN : N ≤ T)
    (hd : finrank ℝ P + finrank ℝ N = finrank ℝ T)
    (hPS : ∀ v ∈ P, v ≠ 0 → 0 < symplecticForm (S v) v)
    (hNS : ∀ v ∈ N, v ≠ 0 → symplecticForm (S v) v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (Y : Set E) (y : E) (Λ : Submodule ℝ E) (a b : ℝ) (k : ℤ),
      (∀ v ∈ T, A t v ∈ Λ) → |b - a| < 1 / 2 → HasMaslovDegree Y y T a Λ b k →
        k = finrank ℝ N := by
  set n := finrank ℝ T
  let B : E →L[ℝ] E →L[ℝ] ℝ := (SeidelSmith.imInner E).comp S
  obtain ⟨c, hc, hcP⟩ := exists_pos_mul_sq_le (B := B) (P := P) hPS
  obtain ⟨c', hc', hcN⟩ := exists_pos_mul_sq_le (B := -B) (P := N) fun v hv h =>
    neg_pos.2 (hNS v hv h)
  set C := ‖S‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have h1 := (hA (min 1 (min (c / 2) (c' / 2))) (by positivity)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * C ^ 2 < min (c / 2) (c' / 2) ∧ n * (C * t) < 1 / 2 :=
    ((Continuous.tendsto' (by fun_prop : Continuous fun t : ℝ => t * C ^ 2) 0 0
      (by simp)).eventually (gt_mem_nhds (by positivity))).and ((Continuous.tendsto'
        (by fun_prop : Continuous fun t : ℝ => n * (C * t)) 0 0 (by simp)).eventually
          (gt_mem_nhds (by positivity))) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t h1 h2 ht Y y Λ a b k hΛ hab hk
  rw [mem_Ioi] at ht
  obtain ⟨d, e, α, he, -, hα, rfl, rfl, hk⟩ := hk
  have hnd : n = d := by
    rw [show n = finrank ℝ (Submodule.span ℝ (range e)) from rfl,
      finrank_span_eq_card (he.linearIndependent.restrict_scalars' ℝ), Fintype.card_fin]
  have h3 : ∀ v, ‖A t v - v‖ ≤ C * t * ‖v‖ := fun v => by
    have h4 := norm_le_norm_add_norm_sub' (A t v - v) (t • S v)
    rw [norm_smul, Real.norm_of_nonneg ht.le] at h4
    have h5 := h1 v
    rw [abs_of_pos ht] at h5
    have h6 := mul_le_mul_of_nonneg_left (S.le_opNorm v) ht.le
    have h7 : min 1 (min (c / 2) (c' / 2)) * t * ‖v‖ ≤ 1 * t * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
        (norm_nonneg v)
    rw [hC]
    linarith
  have h4 : ∀ v, |symplecticForm v (A t v) + t * B v v| ≤ min (c / 2) (c' / 2) * t * ‖v‖ ^ 2 :=
    fun v => by
      have h5 : symplecticForm v (A t v) + t * B v v =
          SeidelSmith.imInner E v (A t v - v - t • S v) := by
        have h6 : (⟪v, S v⟫_ℂ).im = -(⟪S v, v⟫_ℂ).im := by rw [← inner_conj_symm, Complex.conj_im]
        have h7 : (⟪v, v⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) v
        simp only [map_sub, map_smul, smul_eq_mul, SeidelSmith.imInner_apply, symplecticForm, h7,
          h6]
        show _ + t * (⟪S v, v⟫_ℂ).im = _
        ring
      rw [h5, SeidelSmith.imInner_apply]
      refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have h8 := h1 v
      rw [abs_of_pos ht] at h8
      have h9 : min 1 (min (c / 2) (c' / 2)) * t * ‖v‖ ≤ min (c / 2) (c' / 2) * t * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
          (norm_nonneg v)
      calc ‖v‖ * ‖A t v - v - t • S v‖ ≤ ‖v‖ * (min (c / 2) (c' / 2) * t * ‖v‖) := by
            gcongr; exact h8.trans h9
        _ = _ := by ring
  have h5 := abs_sum_angles_sub_finrank_le he hα (A := A t) hΛ (fun v _ => h3 v) hP hN
    (hd.trans hnd) (fun v hv h0 => ?_) fun v hv h0 => ?_
  · have h6 : (finrank ℝ P : ℝ) + finrank ℝ N = d := by exact_mod_cast hd.trans hnd
    have h7 : |(k : ℝ) - finrank ℝ N| < 1 := by
      have h8 : (k : ℝ) - finrank ℝ N = (b - a) - (∑ j, α j - finrank ℝ P) := by
        rw [hk, ← h6]
        ring
      rw [h8]
      refine (abs_sub _ _).trans_lt ?_
      have h9 := h2.2
      rw [hnd] at h9
      linarith
    have h8 : |k - (finrank ℝ N : ℤ)| < 1 := by exact_mod_cast h7
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h8)
  · have h6 := (abs_le.1 (h4 v)).2
    have h7 := mul_le_mul_of_nonneg_left (hcP v hv) ht.le
    have h8 : 0 < t * ‖v‖ ^ 2 := by positivity
    have h9 := mul_lt_mul_of_pos_right (h2.1.trans_le (min_le_left _ _)) h8
    have h10 := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (c' / 2)) h8.le
    nlinarith
  · have h6 := (abs_le.1 (h4 v)).1
    have h7 := mul_le_mul_of_nonneg_left (hcN v hv) ht.le
    have h8 : 0 < t * ‖v‖ ^ 2 := by positivity
    have h9 := mul_lt_mul_of_pos_right (h2.1.trans_le (min_le_right _ _)) h8
    have h10 := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (c' / 2)) h8.le
    rw [show (-B) v v = -B v v from rfl] at h7
    nlinarith

end SymplecticKhovanov
