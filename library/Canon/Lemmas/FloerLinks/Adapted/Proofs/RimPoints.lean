/-
The points where a link is over a rim and segments near a rim.
-/
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimLift
import Canon.Lemmas.FloerLinks.Adapted.RimSides

/-!
# Points on a rim

A link that crosses a rim transversally is over finitely many points of it, and a segment that
reaches the rim only at ends comes near it only at these, at most quadratically in the distance.

## Main results

* `FloerLinks.Adapted.CrossesRim.finite_rimPoints`: finitely many points over the rim.
* `FloerLinks.Adapted.exists_rimBound`: the bound for finitely many segments.
-/

open Set Filter Topology FoamCat
open AffineMap (lineMap)
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

/-- A point of the rim has an angle. -/
theorem exists_angle {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ}
    (hx : discFun c r x = 0) : ∃ θ, circlePlanePoint c r θ = x := by
  set z : ℂ := ⟨x.1 - c.1, x.2 - c.2⟩ with hz
  have hn : ‖z‖ = r := by
    rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) hr.le,
      Complex.normSq_apply]
    simp only [discFun] at hx
    show (x.1 - c.1) * (x.1 - c.1) + (x.2 - c.2) * (x.2 - c.2) = r ^ 2
    linarith
  have hz0 : z ≠ 0 := fun h => hr.ne' (by rw [← hn, h, norm_zero])
  refine ⟨z.arg, Prod.ext ?_ ?_⟩
  · rw [circlePlanePoint, Complex.cos_arg hz0, hn, mul_div_cancel₀ _ hr.ne']
    exact add_sub_cancel _ _
  · rw [circlePlanePoint, Complex.sin_arg, hn, mul_div_cancel₀ _ hr.ne']
    exact add_sub_cancel _ _

/-- Only finitely many points of the rim are under the link. -/
theorem CrossesRim.finite_rimPoints {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {c : ℝ × ℝ}
    {r : ℝ} (hL : CrossesRim L c r) :
    {x | ∃ i t, planeProj (L i t) = x ∧ discFun c r x = 0}.Finite := by
  have key : ∀ i, {t ∈ Icc 0 (2 * Real.pi) | rimFun L c r i t = 0}.Finite := fun i => by
    by_contra hinf
    obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun x hx => hx.1
    have h0 : rimFun L c r i t = 0 := (isClosed_Icc.inter
      (isClosed_eq (differentiable_rimFun i).continuous continuous_const)).closure_subset
        (mem_closure_iff_clusterPt.2 hacc.clusterPt) |>.2
    have hev := (differentiable_rimFun (L := L) (c := c) (r := r) i t).hasDerivAt.eventually_ne
      (c := 0) (hL.deriv_ne h0)
    obtain ⟨x, hx1, hx2⟩ := (accPt_iff_frequently.1 hacc).and_eventually
      (eventually_nhdsWithin_iff.1 hev) |>.exists
    exact hx2 hx1.1 hx1.2.2
  refine ((finite_iUnion fun i => (key i).image fun t => planeProj (L i t))).subset ?_
  rintro x ⟨i, t, rfl, h0⟩
  refine mem_iUnion.2 ⟨i, toIcoMod Real.two_pi_pos 0 t, ?_, ?_⟩
  · have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at hmem
    refine ⟨Ico_subset_Icc_self hmem, ?_⟩
    rw [rimFun, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, (L.periodic i).sub_int_mul_eq]
    exact h0
  · show planeProj (L i (toIcoMod Real.two_pi_pos 0 t)) = _
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, (L.periodic i).sub_int_mul_eq]

/-- A quadratic that vanishes at `0` and nowhere between `0` and `1` or at `1` dominates the
square. -/
theorem exists_mul_sq_le {B C : ℝ} (hC : C ≠ 0) (hz : ∀ t ∈ Ioc (0 : ℝ) 1, B + C * t ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ε * t ^ 2 ≤ |B * t + C * t ^ 2| := by
  rcases eq_or_ne B 0 with rfl | hB
  · exact ⟨|C|, abs_pos.2 hC, fun t _ => by
      rw [zero_mul, zero_add, abs_mul, abs_of_nonneg (sq_nonneg t)]⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) (f := fun t => |B + C * t|) (by fun_prop)
  refine ⟨|B + C * x|, abs_pos.2 ?_, fun t ht => ?_⟩
  · rcases hx.1.eq_or_lt with rfl | h
    · simpa using hB
    · exact hz x ⟨h, hx.2⟩
  · calc |B + C * x| * t ^ 2 ≤ |B + C * t| * t :=
          mul_le_mul (hmin ht) (by nlinarith [ht.1, ht.2]) (sq_nonneg t) (abs_nonneg _)
      _ = |B * t + C * t ^ 2| := by
          rw [← abs_of_nonneg ht.1, ← abs_mul]
          simp only [abs_of_nonneg ht.1]
          ring_nf

/-- A quadratic without zeros inside the unit interval is bounded below on it by a constant or,
from an end where it vanishes, by the square of the distance. -/
theorem exists_quadratic_bound {A B C : ℝ} (hC : C ≠ 0)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, A + B * t + C * t ^ 2 ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ε ≤ |A + B * t + C * t ^ 2| ∨
      A = 0 ∧ ε * t ^ 2 ≤ |A + B * t + C * t ^ 2| ∨
      A + B + C = 0 ∧ ε * (1 - t) ^ 2 ≤ |A + B * t + C * t ^ 2| := by
  by_cases h0 : A = 0 <;> by_cases h1 : A + B + C = 0
  · subst h0
    obtain rfl : B = -C := by linarith
    refine ⟨|C| / 2, half_pos (abs_pos.2 hC), fun t ⟨ht0, ht1⟩ => ?_⟩
    have e : |0 + -C * t + C * t ^ 2| = |C| * (t * (1 - t)) := by
      rw [show 0 + -C * t + C * t ^ 2 = -(C * (t * (1 - t))) by ring, abs_neg, abs_mul,
        abs_of_nonneg (mul_nonneg ht0 (by linarith))]
    rcases le_total t (1 / 2) with ht | ht
    · refine .inr (.inl ⟨rfl, ?_⟩)
      rw [e, div_mul_eq_mul_div, div_le_iff₀ two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    · refine .inr (.inr ⟨h1, ?_⟩)
      rw [e, div_mul_eq_mul_div, div_le_iff₀ two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  · subst h0
    obtain ⟨ε, hε, h⟩ := exists_mul_sq_le (B := B) hC fun t ht h => by
      rcases ht.2.eq_or_lt with rfl | ht'
      · exact h1 (by linarith)
      · exact hz t ⟨ht.1, ht'⟩ (by linear_combination t * h)
    exact ⟨ε, hε, fun t ht => .inr (.inl ⟨rfl, by simpa using h t ht⟩)⟩
  · obtain ⟨ε, hε, h⟩ := exists_mul_sq_le (B := -B - 2 * C) hC fun t ht h => by
      rcases ht.2.eq_or_lt with rfl | ht'
      · exact h0 (by linarith)
      · exact hz (1 - t) ⟨by linarith, by linarith [ht.1]⟩ (by linear_combination t * h + h1)
    refine ⟨ε, hε, fun t ht => .inr (.inr ⟨h1, (h (1 - t) ⟨?_, ?_⟩).trans_eq ?_⟩)⟩
    · linarith [ht.2]
    · linarith [ht.1]
    · congr 1
      linear_combination -h1
  · obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 zero_le_one) (f := fun t => |A + B * t + C * t ^ 2|) (by fun_prop)
    refine ⟨_, abs_pos.2 ?_, fun t ht => .inl (hmin ht)⟩
    rcases hx.1.eq_or_lt with rfl | hlo
    · simpa using h0
    rcases hx.2.eq_or_lt with rfl | hhi
    · simpa using h1
    · exact hz x ⟨hlo, hhi⟩

/-- Segments that reach a rim only at ends come near it at most quadratically in the distance from
such ends. -/
theorem exists_rimBound {κ : Type*} [Finite κ] {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (p q : κ → ℝ × ℝ) (hne : ∀ f, p f ≠ q f)
    (hend : ∀ f, ∀ t ∈ Ioo (0 : ℝ) 1, discFun o ρ (lineMap (p f) (q f) t) ≠ 0) :
    ∃ ε > 0, ∀ f, ∀ z ∈ segment ℝ (p f) (q f),
      ε ≤ |ρ - √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)| ∨ ∃ w ∈ ({p f, q f} : Set (ℝ × ℝ)),
        discFun o ρ w = 0 ∧ ε * ‖z - w‖ ^ 2 ≤ |ρ - √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)| := by
  classical
  let R : ℝ × ℝ → ℝ := fun z => √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)
  -- one bound on each segment
  have key : ∀ f, ∃ ε > 0, ∀ z ∈ segment ℝ (p f) (q f), ε ≤ |ρ - R z| ∨
      ∃ w ∈ ({p f, q f} : Set (ℝ × ℝ)), discFun o ρ w = 0 ∧ ε * ‖z - w‖ ^ 2 ≤ |ρ - R z| := by
    intro f
    set A := discFun o ρ (p f) with hA
    set C := ((q f).1 - (p f).1) ^ 2 + ((q f).2 - (p f).2) ^ 2 with hCdef
    set B := discFun o ρ (q f) - A - C with hB
    have hg : ∀ t : ℝ, discFun o ρ (lineMap (p f) (q f) t) = A + B * t + C * t ^ 2 := fun t => by
      simp only [hA, hB, hCdef, discFun, AffineMap.lineMap_apply_module, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hC : C ≠ 0 := fun h => hne f (by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      exact Prod.ext (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h1)).symm
        (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)).symm)
    obtain ⟨ε, hε, hb⟩ := exists_quadratic_bound hC fun t ht h => hend f t ht ((hg t).trans h)
    obtain ⟨z₀, -, hmax⟩ :=
      (segment_eq_image_lineMap ℝ (p f) (q f) ▸ isCompact_Icc.image
        AffineMap.lineMap_continuous : IsCompact (segment ℝ (p f) (q f))).exists_isMaxOn
        ⟨_, left_mem_segment ℝ _ _⟩ (f := R) (by fun_prop)
    set M := ρ + R z₀
    have hM : 0 < M := by positivity
    set V := ‖q f - p f‖ ^ 2 + 1
    have hV : 0 < V := by positivity
    refine ⟨ε / (M * V), by positivity, fun z hz => ?_⟩
    have hzR : R z ≤ R z₀ := hmax hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    set z := lineMap (p f) (q f) t with hzdef
    have hsq : R z ^ 2 = (z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2 := Real.sq_sqrt (by positivity)
    have hgap : |A + B * t + C * t ^ 2| ≤ |ρ - R z| * M := by
      rw [← hg, ← hzdef,
        show discFun o ρ z = (R z - ρ) * (R z + ρ) by rw [discFun, ← hsq]; ring,
        abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hρ.le)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hsmall : ∀ {x : ℝ}, x * V ≤ |A + B * t + C * t ^ 2| * V →
        x / M ≤ |ρ - R z| := fun {x} hx => by
      rw [div_le_iff₀ hM]
      exact (le_of_mul_le_mul_right hx hV).trans hgap
    have hdist : ‖z - p f‖ ^ 2 ≤ t ^ 2 * V ∧ ‖z - q f‖ ^ 2 ≤ (1 - t) ^ 2 * V := by
      rw [hzdef, AffineMap.lineMap_apply_module', add_sub_cancel_right,
        show t • (q f - p f) + p f - q f = (t - 1) • (q f - p f) by module, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        show (t - 1) ^ 2 = (1 - t) ^ 2 by ring]
      exact ⟨mul_le_mul_of_nonneg_left (by simp [V]) (sq_nonneg _),
        mul_le_mul_of_nonneg_left (by simp [V]) (sq_nonneg _)⟩
    have hdiv : ∀ x : ℝ, ε / (M * V) * x = ε * (x / V) / M := fun x => by field_simp
    have hV1 : 1 ≤ V := le_add_of_nonneg_left (sq_nonneg _)
    rcases hb t ht with h | ⟨h0, h⟩ | ⟨h1, h⟩
    · refine .inl ?_
      rw [← mul_one (ε / (M * V)), hdiv]
      refine hsmall ?_
      rw [mul_assoc, div_mul_cancel₀ _ hV.ne', mul_one]
      exact h.trans (le_mul_of_one_le_right (abs_nonneg _) hV1)
    · refine .inr ⟨p f, .inl rfl, h0, ?_⟩
      rw [hdiv]
      refine hsmall ?_
      rw [mul_assoc, div_mul_cancel₀ _ hV.ne']
      calc ε * ‖z - p f‖ ^ 2 ≤ ε * (t ^ 2 * V) := mul_le_mul_of_nonneg_left hdist.1 hε.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h hV.le
    · refine .inr ⟨q f, .inr rfl, by linarith [hB], ?_⟩
      rw [hdiv]
      refine hsmall ?_
      rw [mul_assoc, div_mul_cancel₀ _ hV.ne']
      calc ε * ‖z - q f‖ ^ 2 ≤ ε * ((1 - t) ^ 2 * V) :=
            mul_le_mul_of_nonneg_left hdist.2 hε.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h hV.le
  choose ε hε hb using key
  obtain ⟨δ, hδ, hle⟩ := Knot.exists_pos_forall_le_of_finite ε hε
  exact ⟨δ, hδ, fun f z hz => (hb f z hz).imp (hle f).trans fun ⟨w, hw, h0, h⟩ =>
    ⟨w, hw, h0, (mul_le_mul_of_nonneg_right (hle f) (sq_nonneg _)).trans h⟩⟩

end FloerLinks.Adapted

end
