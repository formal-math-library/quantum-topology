/-
An even function with a given set of dimension one below its critical points.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenFunction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MorseBelow

/-!
# Even functions above a set of dimension one

An even function on a submanifold over planes is changed far out, where it becomes half the square
of the distance in the planes, and moved so that a given compact set of dimension one lies below all
critical points except the minimum.

## Main results

* `SymplecticKhovanov.HasEvenFunction.exists_exact`: the function far out.
* `SymplecticKhovanov.HasEvenFunction.exists_below`: the function above a set of dimension one.
-/

open Set Filter Function Module Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ}
  {V G B : Set (PlaneSpace E N)}

/-- Half the square of the distance in the planes. -/
theorem contDiff_planeNormSq : ContDiff ℝ ∞ fun q : PlaneSpace E N => ‖q.snd‖ ^ 2 / 2 :=
  ((WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff.norm_sq ℝ).div_const 2

theorem fderiv_planeNormSq (p : PlaneSpace E N) (k : Fin N) :
    fderiv ℝ (fun q : PlaneSpace E N => ‖q.snd‖ ^ 2 / 2) p (planePoint 0 (Pi.single k (p.snd k))) =
      ‖p.snd k‖ ^ 2 := by
  have h1 := ((WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt (x := p)).norm_sq.mul_const
    (2⁻¹ : ℝ)
  have h2 : (fun q : PlaneSpace E N => ‖q.snd‖ ^ 2 / 2) = fun q =>
      ‖WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N)) q‖ ^ 2 * 2⁻¹ :=
    funext fun q => div_eq_mul_inv _ _
  rw [h2, h1.fderiv]
  have h3 : ⟪(p.snd : EuclideanSpace ℂ (Fin N)), EuclideanSpace.single k (p.snd k)⟫_ℝ =
      ‖p.snd k‖ ^ 2 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp
  change (2⁻¹ : ℝ) *
    (2 • ⟪(p.snd : EuclideanSpace ℂ (Fin N)), EuclideanSpace.single k (p.snd k)⟫_ℝ) = _
  rw [h3, two_smul]
  ring

/-- Far out the even function can be half the square of the distance. -/
theorem HasEvenFunction.exists_exact (h : HasEvenFunction V) {r : ℝ} (hV : IsConical V r) :
    ∃ f P i, IsEvenMorseOn V f P i ∧
      ∃ R, ∀ p : PlaneSpace E N, R ≤ ‖p.snd‖ → f p = ‖p.snd‖ ^ 2 / 2 := by
  obtain ⟨f, P, i, hf, r₁, C, hC⟩ := h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 b.contDiff).2.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set q : PlaneSpace E N → ℝ := fun q => ‖q.snd‖ ^ 2 / 2 with hq
  set ρ := max |r| |r₁| + 1 with hρ
  obtain ⟨S, hS⟩ := (hf.finite.image q).bddAbove
  obtain ⟨L, hL0, hLS, hLρ, hLC⟩ : ∃ L : ℝ, 0 < L ∧ S < L ∧ N * ρ ^ 2 / 2 < L ∧ M * |C| < L :=
    ((eventually_gt_atTop 0).and ((eventually_gt_atTop S).and ((eventually_gt_atTop _).and
      (eventually_gt_atTop _)))).exists
  let g : PlaneSpace E N → ℝ := fun p => q p + b (L⁻¹ * q p) * (f p - q p)
  have hqs : ContDiff ℝ ∞ q := contDiff_planeNormSq
  have hg : ContDiff ℝ ∞ g :=
    hqs.add ((b.contDiff.comp (contDiff_const.mul hqs)).mul (hf.contDiff.sub hqs))
  have hgf : ∀ p, q p < L → g =ᶠ[𝓝 p] f := fun p hp => by
    filter_upwards [hqs.continuous.continuousAt.eventually_lt_const hp] with y hy
    have h1 : b (L⁻¹ * q y) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_eq_div]
      exact (div_le_one hL0).2 hy.le)
    change q y + b (L⁻¹ * q y) * (f y - q y) = f y
    rw [h1, one_mul, add_sub_cancel]
  have hPL : ∀ p ∈ P, q p < L := fun p hp => (hS (mem_image_of_mem q hp)).trans_lt hLS
  refine ⟨g, P, i, ⟨⟨hg, hf.finite, hf.subset, fun y hy h => ?_, fun p hp => ?_, fun p hp => ?_⟩,
    hf.even, hf.existsUnique⟩, 2 * √L, fun p hp => ?_⟩
  · rcases lt_or_ge (q y) L with h1 | h1
    · rw [(hgf y h1).fderiv_eq] at h
      exact hf.mem_of_forall y hy h
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, ρ < ‖y.snd k‖ := by
        by_contra! h2
        have h3 : ‖y.snd‖ ^ 2 ≤ N * ρ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine (Finset.sum_le_card_nsmul _ _ (ρ ^ 2) fun k _ => ?_).trans_eq (by simp)
          exact pow_le_pow_left₀ (norm_nonneg _) (h2 k) 2
        have h4 : q y ≤ N * ρ ^ 2 / 2 := div_le_div_of_nonneg_right h3 two_pos.le
        linarith
      have hkr : r < ‖y.snd k‖ := by linarith [le_max_left |r| |r₁|, le_abs_self r]
      have hkr₁ : r₁ < ‖y.snd k‖ := by linarith [le_max_right |r| |r₁|, le_abs_self r₁]
      have hk0 : 0 < ‖y.snd k‖ := by linarith [le_max_left |r| |r₁|, abs_nonneg r]
      have h2 := h _ (planePoint_single_mem_tangentConeAt hV hy hkr)
      have h3 := (hC y hy).2 k hkr₁.le
      have h4 := fderiv_planeNormSq y k
      have h5 : HasFDerivAt q (fderiv ℝ q y) y := (hqs.differentiable (by simp) y).hasFDerivAt
      have h6 : HasFDerivAt f (fderiv ℝ f y) y :=
        (hf.contDiff.differentiable (by simp) y).hasFDerivAt
      have h7 := ((b.contDiff (n := 1)).differentiable (by simp)
        (L⁻¹ * q y)).hasDerivAt.comp_hasFDerivAt y (h5.const_mul L⁻¹)
      have h8 : fderiv ℝ g y = _ := (h5.add (h7.mul (h6.sub h5))).fderiv
      rw [h8] at h2
      simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, h3] at h2
      have h9 : fderiv ℝ q y (planePoint 0 (Pi.single k (y.snd k))) = ‖y.snd k‖ ^ 2 := h4
      rw [h9, sub_self, mul_zero, zero_add] at h2
      have h10 : |(f y - q y) * deriv b (L⁻¹ * q y)| < L := by
        rw [abs_mul, mul_comm]
        exact (mul_le_mul (hM _) ((hC y hy).1.trans (le_abs_self C)) (abs_nonneg _)
          hM0).trans_lt hLC
      have h11 : ‖y.snd k‖ ^ 2 * (L + (f y - q y) * deriv b (L⁻¹ * q y)) = 0 := by
        have h12 : ‖y.snd k‖ ^ 2 * (L + (f y - q y) * deriv b (L⁻¹ * q y)) = L * (‖y.snd k‖ ^ 2 +
            (f y - q y) * (deriv b (L⁻¹ * q y) * (L⁻¹ * ‖y.snd k‖ ^ 2))) := by
          field_simp
        rw [h12]
        exact mul_eq_zero_of_right L h2
      have h12 := (mul_eq_zero.1 h11).resolve_left (by positivity)
      linarith [neg_abs_le ((f y - q y) * deriv b (L⁻¹ * q y))]
  · rw [(hgf p (hPL p hp)).fderiv_eq, hf.fderiv_eq_zero p hp]
  · rw [(hgf p (hPL p hp)).fderiv.fderiv_eq]
    exact hf.hasIndex p hp
  · have h1 : b (L⁻¹ * q p) = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      change 2 ≤ L⁻¹ * (‖p.snd‖ ^ 2 / 2)
      rw [inv_mul_eq_div]
      rw [le_div_iff₀ hL0, le_div_iff₀ two_pos]
      have h2 := pow_le_pow_left₀ (by positivity) hp 2
      rw [mul_pow, Real.sq_sqrt hL0.le] at h2
      linarith)
    change q p + b (L⁻¹ * q p) * (f p - q p) = _
    rw [h1, zero_mul, add_zero]

/-- **An even function with a given set of dimension one below its critical points**, except the
minimum, which avoids a given thin set. -/
theorem HasEvenFunction.exists_below [FiniteDimensional ℂ E] (h : HasEvenFunction V) {m : ℕ}
    (hVm : HigherBord.IsSubmanifold m V) (hm : 2 ≤ m) (hVc : IsClosed V)
    (hVb : Bornology.IsBounded (WithLp.fst '' V)) {r : ℝ} (hV : IsConical V r)
    (hGV : G ⊆ V) (hG : IsCompact G)
    {γ : ℕ → ℝ → PlaneSpace E N} (hγ : ∀ j, ContDiff ℝ 1 (γ j)) (hGγ : G ⊆ ⋃ j, range (γ j))
    (hB : V ⊆ closure (V \ B)) :
    ∃ f P i, IsMorseOn V f P i ∧ (∀ p ∈ P, Even (i p)) ∧
      (∃ e ∈ P, e ∉ B ∧ i e = 0 ∧ ∀ p ∈ P, i p = 0 → p = e) ∧
        (∀ y ∈ G, ∀ p ∈ P, i p ≠ 0 → f y < f p) ∧
          ∃ R, ∀ p : PlaneSpace E N, R ≤ ‖p.snd‖ → f p = ‖p.snd‖ ^ 2 / 2 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace (PlaneSpace E N) := FiniteDimensional.proper ℝ _
  obtain ⟨f, P, i, ⟨hf, hi, e, ⟨he, he0⟩, he'⟩, R, hR⟩ := h.exists_exact hV
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hVb
  have hK : ∀ c, ∃ K ⊆ V, IsCompact K ∧ ∀ y ∈ V, f y ≤ c → y ∈ K := fun c => by
    refine ⟨V ∩ {y | f y ≤ c}, inter_subset_left, Metric.isCompact_of_isClosed_isBounded
      (hVc.inter (isClosed_le hf.contDiff.continuous continuous_const))
      (isBounded_iff_forall_norm_le.2 ⟨√(C ^ 2 + max (R ^ 2) (2 * c)), fun y hy => ?_⟩),
      fun y hy h => ⟨hy, h⟩⟩
    refine Real.le_sqrt_of_sq_le ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hC _ (mem_image_of_mem _ hy.1)) 2) ?_
    rcases le_total R ‖y.snd‖ with h1 | h1
    · have h2 : f y ≤ c := hy.2
      rw [hR y h1] at h2
      exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  obtain ⟨h, h', hh, hG', hB'⟩ := hf.exists_below hVm hm hK (fun p hp h1 => by
    have h2 := hi p hp
    rw [h1] at h2
    exact absurd h2 (by decide)) he (fun p hp h1 => he' p ⟨hp, h1⟩) hGV hG hγ hGγ hB
  have h1 := hf.image hh.contDiff_inv hh.contDiff fun y _ => hh.rightInverse y
  have h2 : h' '' V = V := Subset.antisymm hh.mapsTo_inv.image_subset fun y hy =>
    ⟨h y, hh.mapsTo hy, hh.leftInverse y⟩
  rw [h2] at h1
  obtain ⟨K, -, hKc, hK'⟩ := hh.exists_isCompact
  obtain ⟨S, hS⟩ := hKc.isBounded.exists_norm_le
  refine ⟨_, _, _, h1, ?_, ⟨h' e, mem_image_of_mem h' he, hB', ?_, ?_⟩, ?_, max R (S + 1),
    fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [comp_apply, hh.rightInverse]
    exact hi p hp
  · rw [comp_apply, hh.rightInverse, he0]
  · rintro _ ⟨p, hp, rfl⟩ h3
    rw [comp_apply, hh.rightInverse] at h3
    rw [he' p ⟨hp, h3⟩]
  · rintro y hy _ ⟨p, hp, rfl⟩ h3
    rw [comp_apply, hh.rightInverse] at h3
    rw [comp_apply, comp_apply, hh.rightInverse]
    exact hG' y hy p hp h3
  · have h3 : p ∉ K := fun h4 => by
      have h5 : ‖p.snd‖ ≤ ‖p‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      linarith [hS p h4, le_max_right R (S + 1)]
    rw [comp_apply, hK' p h3]
    exact hR p ((le_max_left _ _).trans hp)

end SymplecticKhovanov
