import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.ArcBound
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.DualMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RisenParts

/-!
# Rises of generators in one part

When two indices with the dual circle of `j` in place are in one part, they are joined by angles
on the circles whose increases add up to zero for each map to the circle.  The map of
`exists_dualMap` reads the turns between the two angles on the dual circle from these; as the
ends have bounded levels this number is bounded, whatever the number of turns of the winding.
Moving both angles by one number of turns keeps the increase, and the segments of the lower
circles up to the wound circle carry the angles to those of rises whose levels differ by it
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_dual_span_bound`: the
  span on the dual circle.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_mem_part_of_erase`: one
  part above. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- **The span on the dual circle is bounded.**  Angles between points of levels at most `B` whose
increases add up to zero for each map to the circle have a bounded span on the translate of a dual
circle, whatever the number of turns. -/
theorem exists_dual_span_bound (j : Fin k) (B : ℕ) :
    ∃ M : ℝ, ∀ A : Finset (Fin k), j ∉ A → ∀ n h, F.IsWinding n h →
      ∀ sa ea sb eb : Fin d → ℝ,
      (∀ q, F.IsBoundedPoint A n h B (F.family A n h q (Circle.exp (sb q))) ∧
        F.IsBoundedPoint A n h B (F.family A n h q (Circle.exp (eb q)))) →
      (∀ (u : C(X, Circle)) (Ha Hb : Fin d → ℝ → ℝ), (∀ q, IsCircleLift u (F.lower q) (Ha q)) →
        (∀ q, IsCircleLift u (F.family A n h q) (Hb q)) →
        ∑ q, (Ha q (ea q) - Ha q (sa q)) + ∑ q, (Hb q (eb q) - Hb q (sb q)) = 0) →
      |eb (F.idx j) - sb (F.idx j)| ≤ M := by
  classical
  obtain ⟨δ₀, hδpos, hδ₀⟩ := F.exists_isWinding 0
  have hw₀ := hδ₀ 0 fun q =>
    ⟨contDiff_const, fun _ => rfl, fun r => ⟨by simp [hδpos.le], by simp [hδpos.le]⟩⟩
  obtain ⟨f, hf1, hfd⟩ := F.exists_dualMap j
  choose M hM using fun A q => F.exists_family_angleChange_bound f A hw₀ q B
  refine ⟨∑ A, |∑ q, M A q|, fun A hj n h hw sa ea sb eb hbd hsum =>
    le_trans ?_ (Finset.single_le_sum (f := fun A => |∑ q, M A q|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ A))⟩
  refine le_trans ?_ (le_abs_self _)
  have hh := hw.isSmallTranslate
  have hcont : ∀ q, Continuous (h q) := fun q => (hh.contDiff q).continuous
  choose H hH using fun q => exists_isCircleLift f ((hh.isCurveFamily A).continuous q)
  set D : Fin d → ℤ := fun q => if q = F.idx j ∧ j ∉ A then 1 else 0
  have hdeg : ∀ q, Circle.degree (f.comp ⟨F.family A 0 0 q,
      (hw₀.isAttachingFamily A).isCurveFamily.continuous q⟩) = D q := fun q => by
    obtain ⟨G, hG⟩ := exists_isCircleLift f ((hw₀.isAttachingFamily A).isCurveFamily.continuous q)
    exact Circle.degree_eq_of_lift (f := f.comp ⟨F.family A 0 0 q, _⟩) hG.1 hG.2 (t := 0)
      (hfd A 0 0 (fun _ => continuous_const) (fun _ _ => rfl) q G hG 0)
  -- on each circle the increase is the degree times the span, up to the bound
  have hkey : ∀ q, |H q (eb q) - H q (sb q) - D q * (eb q - sb q)| ≤ M A q := fun q => by
    obtain ⟨r, hr⟩ : ∃ r : ℤ, |eb q + r * (2 * π) - sb q| ≤ 2 * π := by
      obtain ⟨r, hr₁, hr₂⟩ := exists_add_mem_Ico (eb q - sb q)
      exact ⟨r, abs_le.2 ⟨by linarith [Real.two_pi_pos], by linarith⟩⟩
    have hexp : Circle.exp (eb q + r * (2 * π)) = Circle.exp (eb q) := by
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have hb := hM A q n h hw (sb q) (eb q + r * (2 * π))
      fun _ => ⟨hr, (hbd q).1, by rw [hexp]; exact (hbd q).2⟩
    rw [angleChange_curvePath_eq f _ (hH q).1 (fun v => by rw [← Circle.coe_exp, (hH q).2]) _ _,
      hdeg, IsCircleLift.add_int_mul (n := D q) (hfd A n h hcont hh.periodic q (H q) (hH q))
        (eb q) r] at hb
    refine le_of_eq_of_le (congrArg abs ?_) hb
    push_cast
    ring
  have h0 := hsum f (fun _ => 0) H (fun q => isCircleLift_zero (hf1 q)) hH
  simp only [Pi.zero_apply, sub_self, Finset.sum_const_zero, zero_add] at h0
  have hspan : ∑ q, (D q : ℝ) * (eb q - sb q) = eb (F.idx j) - sb (F.idx j) := by
    rw [Finset.sum_eq_single (F.idx j) (fun q _ hq => by simp [D, hq])
      (fun hn => absurd (Finset.mem_univ _) hn)]
    simp [D, hj]
  have htot := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hkey q)
  rw [Finset.sum_sub_distrib, h0, hspan, zero_sub, abs_neg] at htot
  exact htot

/-- **Generators in one part rise to generators in one part.**  For two indices with the dual
circle in place, in one part and of levels at most `B`, there is a bounded `r` such that the rises
to levels `l` and `l + r` are in one part. -/
theorem exists_mem_part_of_erase (B : ℕ) :
    ∃ E : ℕ, ∀ n h (hw : F.IsWinding n h) (hd : 0 < d) (A : Finset (Fin k)) (j : Fin k), j ∈ A →
      ∀ (c : F.GeneratorIndex A n) (c' e' : F.GeneratorIndex (A.erase j) n) (x : ℝ) (l : ℤ),
      F.IsRiseOf j c c' x l →
      (∀ q, F.IsBoundedPoint (A.erase j) n h B
        (F.crossingPoint (A.erase j) n h q (c'.1.2 q))) →
      (∀ q, F.IsBoundedPoint (A.erase j) n h B
        (F.crossingPoint (A.erase j) n h q (e'.1.2 q))) →
      hw.isSmallTranslate.generatorEquiv hd (A.erase j) (hw.isPreconnected _) F.z (hw.z_notMem _)
          e' ∈
        part _ (hw.isSmallTranslate.generatorEquiv hd (A.erase j) (hw.isPreconnected _) F.z
          (hw.z_notMem _) c') →
      ∃ r : ℤ, |r| ≤ E ∧ ∀ (e : F.GeneratorIndex A n) (y : ℝ), F.IsRiseOf j e e' y (l + r) →
        hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) e ∈
          part _ (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z
            (hw.z_notMem A) c) := by
  classical
  choose M hM using fun j => F.exists_dual_span_bound j B
  refine ⟨⌈(∑ j, |M j|) / (2 * π)⌉₊ + 1, fun n h hw hd A j hj c c' e' x l hc hcb heb' hpart => ?_⟩
  have hh := hw.isSmallTranslate
  obtain ⟨sa, ea, sb, eb, hsa, hea, hsb, heb, hsum⟩ := (hw.mem_part_iff_angles hd c' e').1 hpart
  obtain ⟨hx, hxa, hl⟩ := IsRiseOf.mem F hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := hc
  obtain ⟨y₀, hy₀, hy₀I, -⟩ := F.exists_straight_of_erase e'
  have hstr : ∀ (z : ℝ) (q : ℤ),
      F.family (A.erase j) n h (F.idx j) (Circle.exp (z + q * (2 * π))) =
        F.crossingPoint (A.erase j) n h (F.idx j) (.straight z) := fun z q => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, F.family_exp _ n (hh.periodic _)]
    rfl
  have hinj' := (hh.isCurveFamily (A.erase j)).injective (F.idx j)
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 (hinj' ((heb (F.idx j)).trans
    ((congrArg _ hc₄).trans (hstr x 0).symm)))
  obtain ⟨p', hp'⟩ := Circle.exp_eq_exp.1 (hinj' ((hsb (F.idx j)).trans
    ((congrArg _ hy₀).trans (hstr y₀ 0).symm)))
  simp only [Int.cast_zero, zero_mul, add_zero] at hp hp'
  refine ⟨p' - p, ?_, fun e y he => ?_⟩
  · -- the number of turns
    have h₁ := (hM j (A.erase j) (Finset.notMem_erase j A) n h hw sa ea sb eb
      (fun q => ⟨by rw [hsb]; exact heb' q, by rw [heb]; exact hcb q⟩) hsum).trans
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
    rw [hp, hp'] at h₁
    have h₂ := abs_le.1 h₁
    have hS : (∑ j, |M j|) ≤ ⌈(∑ j, |M j|) / (2 * π)⌉₊ * (2 * π) :=
      (div_le_iff₀ Real.two_pi_pos).1 (Nat.le_ceil _)
    have h₃ : |((p' : ℝ) - p)| * (2 * π) ≤
        ((⌈(∑ j, |M j|) / (2 * π)⌉₊ : ℝ) + 1) * (2 * π) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
      exact abs_le.2 ⟨by linarith [h₂.2, hx.1, hx.2, hy₀I.1, hy₀I.2],
        by linarith [h₂.1, hx.1, hx.2, hy₀I.1, hy₀I.2]⟩
    have h₄ := le_of_mul_le_mul_right h₃ Real.two_pi_pos
    exact_mod_cast h₄
  -- the two rises
  obtain ⟨hy, hya, hm⟩ := IsRiseOf.mem F he
  obtain ⟨he₁, he₂, he₃, he₄⟩ := he
  obtain rfl : y₀ = y := by
    have := hy₀.symm.trans he₄
    cases this
    rfl
  obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A j hj
  obtain ⟨ht, hσt⟩ := hh.crossingHeight_spec (P := .rise) hx
    (by simpa [pieceLevel] using hxa) hl
  obtain ⟨hs, hσs⟩ := hh.crossingHeight_spec (P := .rise) hy
    (by simpa [pieceLevel] using hya) hm
  set t := F.crossingHeight n h j .rise x l with ht_def
  set s := F.crossingHeight n h j .rise y₀ (l + (p' - p)) with hs_def
  have hout : ∀ r ∈ Piece.rise.heights, r ∈ outerHeights ∧ r ∈ Ioo (-1 : ℝ) (-1 / 2) :=
    fun r hr => by
      obtain ⟨h₁, h₂⟩ := hr
      simp only [Piece.lo, Piece.hi] at h₁ h₂
      exact ⟨mem_outerHeights ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hρexp : ∀ {r : ℝ} {z : ℝ} {q : ℤ}, r ∈ outerHeights →
      F.windAngle n h j r = z + q * (2 * π) →
      F.family A n h (F.idx j) (Circle.exp (ρ r)) = F.dual j (z, r) := fun {r z q} hr hσ => by
    rw [hρ.apply_exp r hr, hσ, (F.isBand_dual j).periodic_int]
  have hpt : F.crossingPoint A n h (F.idx j) (c.1.2 (F.idx j)) = F.dual j (x, t) := by
    rw [hc₃]; rfl
  have hps : F.crossingPoint A n h (F.idx j) (e.1.2 (F.idx j)) = F.dual j (y₀, s) := by
    rw [he₃]; rfl
  have hdual : ∀ z, F.crossingPoint (A.erase j) n h (F.idx j) (.straight z) =
      F.dual j (z, F.dualHeight h j z) := fun z => by
    rw [crossingPoint, F.windBand_of_notMem n (Finset.notMem_erase j A)]
    rfl
  obtain ⟨θ, hθ, hθΦ⟩ := F.exists_radius_angle hxa (hh.dualHeight_mem (j := j) x) (hout _ ht).2
    (θ := sa (c.1.1 (F.idx j))) (by rw [hc₁, hsa, hc₄, hdual])
  obtain ⟨φ, hφ, hφΦ⟩ := F.exists_radius_angle hya (hh.dualHeight_mem (j := j) y₀) (hout _ hs).2
    (θ := ea (e.1.1 (F.idx j))) (by rw [he₁, hea, he₄, hdual])
  refine (hw.mem_part_iff_angles hd c e).2
    ⟨update sa (c.1.1 (F.idx j)) θ, update ea (e.1.1 (F.idx j)) φ,
      update sb (F.idx j) (ρ s), update eb (F.idx j) (ρ t),
      fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun u Ha Hb hHa hHb => ?_⟩
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hθ, hpt]
    · rw [update_of_ne fun e => hq (c.1.1.injective e), hc₁, hsa, F.crossingPoint_erase hq,
        hc₂ q hq]
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hφ, hps]
    · rw [update_of_ne fun e' => hq (e.1.1.injective e'), he₁, hea, F.crossingPoint_erase hq,
        he₂ q hq]
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hρexp (hout _ hs).1 hσs, hps]
    · rw [update_of_ne hq, ← F.family_erase hq, hsb, F.crossingPoint_erase hq, he₂ q hq]
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hρexp (hout _ ht).1 hσt, hpt]
    · rw [update_of_ne hq, ← F.family_erase hq, heb, F.crossingPoint_erase hq, hc₂ q hq]
  -- the total increase
  obtain ⟨G, hG⟩ := exists_isCircleLift u ((hh.isCurveFamily (A.erase j)).continuous (F.idx j))
  have hHb' : ∀ q, IsCircleLift u (F.family (A.erase j) n h q) (update Hb (F.idx j) G q) :=
    fun q => by
      rcases eq_or_ne q (F.idx j) with rfl | hq
      · rwa [update_self]
      · rw [update_of_ne hq, F.family_erase hq]
        exact hHb q
  have hold := hsum u Ha (update Hb (F.idx j) G) hHa hHb'
  obtain ⟨Φ₀, ⟨-, hΦ₀⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (u.comp ⟨F.dual j, (F.isBand_dual j).contMDiff.continuous⟩) 0
    (Complex.arg (u (F.dual j 0) : ℂ)) (Circle.exp_arg _)
  have hΦu : ∀ r, Circle.exp (Φ₀ r) = u (F.dual j r) := fun r => congrFun hΦ₀ r
  obtain ⟨K, hK⟩ := hh.exists_rise_const Φ₀.continuous hΦu hρ (hHb (F.idx j)) hG
  have k₁ := hK x t l (hout _ ht).1 hσt
  have k₂ := hK y₀ s (l + (p' - p)) (hout _ hs).1 hσs
  have k₃ := hθΦ u _ _ (hHa (c.1.1 (F.idx j))) Φ₀.continuous hΦu
  have k₄ := hφΦ u _ _ (hHa (e.1.1 (F.idx j))) Φ₀.continuous hΦu
  let δ : ℤ := Circle.degree (u.comp
    ⟨F.family (A.erase j) n h (F.idx j), (hh.isCurveFamily (A.erase j)).continuous (F.idx j)⟩)
  have hGp : ∀ (v : ℝ) (r : ℤ), G (v + r * (2 * π)) = G v + r * δ * (2 * π) := fun v r =>
    Circle.lift_add_int_mul (f := u.comp ⟨F.family (A.erase j) n h (F.idx j), _⟩) hG.1 hG.2 v r
  have hlow : ∀ a, Ha a (update ea (e.1.1 (F.idx j)) φ a) -
        Ha a (update sa (c.1.1 (F.idx j)) θ a) = (Ha a (ea a) - Ha a (sa a)) +
        ((if a = e.1.1 (F.idx j) then Ha a φ - Ha a (ea a) else 0) -
          if a = c.1.1 (F.idx j) then Ha a θ - Ha a (sa a) else 0) := fun a => by
    simp only [update_apply]
    split_ifs <;> ring
  have hupp : ∀ q, Hb q (update eb (F.idx j) (ρ t) q) - Hb q (update sb (F.idx j) (ρ s) q) =
      (update Hb (F.idx j) G q (eb q) - update Hb (F.idx j) G q (sb q)) +
        if q = F.idx j then Hb q (ρ t) - Hb q (ρ s) - (G (eb q) - G (sb q)) else 0 := fun q => by
    rcases eq_or_ne q (F.idx j) with rfl | hq
    · simp only [update_self, ite_true]; ring
    · simp [hq]
  rw [Finset.sum_congr rfl fun a _ => hlow a, Finset.sum_congr rfl fun q _ => hupp q]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hold ⊢
  rw [hp, hp', hGp, hGp]
  simp only [hGp] at k₁ k₂
  push_cast at k₁ k₂
  linear_combination hold + k₁ - k₂ - k₃ + k₄

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
