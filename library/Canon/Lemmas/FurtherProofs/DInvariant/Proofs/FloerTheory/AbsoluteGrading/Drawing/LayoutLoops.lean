import Canon.Lemmas.FloerTheory.AbsoluteGrading.Drawing.LineLoops
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.CrossingLassos

/-!
# The lassos generate

The plane less the open discs of a layout retracts on the plane less the widened discs by pushing
each widened disc out on its rim along the radii, so the two have the same loops.  In the larger
plane every loop of the smaller one has room round it, hence is a product of spans from a point of
the line, and such a span is a product of lassos.  The turns round the centre of a disc count its
lasso once and the other lassos not at all.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.retract`: the retraction.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.bijective_map_widen`: the two
  planes have the same loops.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.closure_lassos`: the lassos
  generate.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_turnsHom`: the turns round
  a centre. -/

noncomputable section

open Set FloerAnalysis HeegaardFloer.CurveFamily FundamentalGroup

open FloerAnalysis.Increment (increment)

open scoped Manifold ContDiff unitInterval Real

open Path.Homotopic (Quotient)

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open LinePlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S} {D : Set S}
  {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

/-- The vector that carries a point of a widened disc out to its rim, along the radius. -/
def outward (w : ↥(holedPlane L.centre L.radius)) : ℂ :=
  ∑ q, ((max 0 (L.wide q - ‖(w : ℂ) - L.centre q‖) / ‖(w : ℂ) - L.centre q‖ : ℝ) : ℂ) *
    ((w : ℂ) - L.centre q)

/-- It depends continuously on the point. -/
theorem continuous_outward : Continuous L.outward :=
  continuous_finsetSum _ fun q _ => (Complex.continuous_ofReal.comp ((Continuous.div (by fun_prop)
    (by fun_prop) fun w => ((L.radius_pos q).trans_le (w.2 q)).ne'))).mul (by fun_prop)

/-- Points off the widened discs stay. -/
theorem outward_eq_zero {w : ↥(holedPlane L.centre L.radius)} (h : (w : ℂ) ∈ L.widePlane) :
    L.outward w = 0 :=
  Finset.sum_eq_zero fun q _ => by simp [max_eq_left (sub_nonpos.2 (h q))]

/-- **Part of the way out keeps off the discs, all of it off the widened discs.** -/
theorem le_norm_add_outward (w : ↥(holedPlane L.centre L.radius)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (p : Fin (n * 2)) :
    (1 - s) * L.radius p + s * L.wide p ≤ ‖(w : ℂ) + s * L.outward w - L.centre p‖ := by
  have hrw : L.radius p ≤ L.wide p := by unfold wide; linarith [L.gap_pos]
  by_cases h : (w : ℂ) ∈ L.widePlane
  · rw [L.outward_eq_zero h, mul_zero, add_zero]
    nlinarith [h p, hs.1, hs.2]
  obtain ⟨q, hq⟩ : ∃ q, ‖(w : ℂ) - L.centre q‖ < L.wide q := by
    simpa [widePlane, holedPlane] using h
  set d := ‖(w : ℂ) - L.centre q‖ with hd
  have hd0 : 0 < d := (L.radius_pos q).trans_le (w.2 q)
  have hout : L.outward w = (((L.wide q - d) / d : ℝ) : ℂ) * ((w : ℂ) - L.centre q) := by
    rw [outward, Finset.sum_eq_single q (fun p _ hp => ?_) (by simp),
      max_eq_right (by linarith)]
    have h₁ := L.separated_gap hp
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (L.centre p) (w : ℂ) (L.centre q)
    rw [norm_sub_rev (L.centre p) (w : ℂ)] at h₂
    have h₃ : L.wide p ≤ ‖(w : ℂ) - L.centre p‖ := by
      unfold wide at hq ⊢; linarith
    simp [max_eq_left (sub_nonpos.2 h₃)]
  have hk : 0 ≤ 1 + s * ((L.wide q - d) / d) :=
    add_nonneg zero_le_one (mul_nonneg hs.1 (div_nonneg (by linarith) hd0.le))
  have hnorm : ‖(w : ℂ) + s * L.outward w - L.centre q‖ = (1 - s) * d + s * L.wide q := by
    rw [hout, show (w : ℂ) + s * ((((L.wide q - d) / d : ℝ) : ℂ) * ((w : ℂ) - L.centre q)) -
        L.centre q = ((1 + s * ((L.wide q - d) / d) : ℝ) : ℂ) * ((w : ℂ) - L.centre q) by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk, ← hd, add_mul,
      mul_assoc, div_mul_cancel₀ _ hd0.ne']
    ring
  rcases eq_or_ne p q with rfl | hp
  · rw [hnorm]
    nlinarith [w.2 p, hs.2]
  · have h₁ := L.separated_gap hp
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (L.centre p)
      ((w : ℂ) + s * L.outward w) (L.centre q)
    rw [norm_sub_rev (L.centre p) ((w : ℂ) + s * L.outward w), hnorm] at h₂
    unfold wide at hq h₂ hrw ⊢
    nlinarith [hs.1, hs.2]

/-- **The retraction** on the plane less the widened discs. -/
def retract : C(↥(holedPlane L.centre L.radius), ↥L.widePlane) :=
  ⟨fun w => ⟨(w : ℂ) + L.outward w, fun p => by
      simpa using L.le_norm_add_outward w (s := 1) (by simp) p⟩,
    (continuous_subtype_val.add L.continuous_outward).subtype_mk _⟩

/-- It is the identity on the plane less the widened discs. -/
theorem retract_widen (w : ↥L.widePlane) : L.retract (L.widen w) = w :=
  Subtype.ext (by
    show (w : ℂ) + L.outward (L.widen w) = w
    rw [L.outward_eq_zero (w := L.widen w) w.2, add_zero])

variable [NeZero n]

/-- **The plane less the open discs has the loops of the plane less the widened discs.** -/
theorem bijective_map_widen :
    Function.Bijective (FundamentalGroup.map L.widen (L.summit : ↥L.widePlane)) := by
  have hb : L.retract (L.widen (L.summit : ↥L.widePlane)) = (L.summit : ↥L.widePlane) :=
    L.retract_widen _
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · induction x using Path.Homotopic.Quotient.ind with | mk l => ?_
    induction y using Path.Homotopic.Quotient.ind with | mk m => ?_
    have h' : (l.map L.widen.continuous).Homotopic (m.map L.widen.continuous) :=
      Path.Homotopic.Quotient.eq.1 h
    have hl : ∀ l : Path (L.summit : ↥L.widePlane) L.summit,
        ((l.map L.widen.continuous).map L.retract.continuous).cast hb.symm hb.symm = l :=
      fun l => Path.ext (funext fun t => L.retract_widen (l t))
    refine Path.Homotopic.Quotient.eq.2 ?_
    rw [← hl l, ← hl m]
    exact (h'.map L.retract).pathCast hb.symm hb.symm
  · induction x using Path.Homotopic.Quotient.ind with | mk l => ?_
    let m : Path (L.summit : ↥L.widePlane) L.summit :=
      (l.map L.retract.continuous).cast hb.symm hb.symm
    refine ⟨fromPath (Path.Homotopic.Quotient.mk m), ?_⟩
    show Path.Homotopic.Quotient.mk (m.map L.widen.continuous) = Path.Homotopic.Quotient.mk l
    refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ⟨
      { toFun := fun st => ⟨(l st.2 : ℂ) + ((st.1 : ℝ) : ℂ) * L.outward (l st.2), fun p =>
          le_trans (by
            have : L.radius p ≤ L.wide p := by unfold wide; linarith [L.gap_pos]
            nlinarith [st.1.2.1]) (L.le_norm_add_outward (l st.2) st.1.2 p)⟩
        continuous_toFun := Continuous.subtype_mk ((continuous_subtype_val.comp
          (l.continuous.comp continuous_snd)).add ((Complex.continuous_ofReal.comp
            (continuous_subtype_val.comp continuous_fst)).mul
              (L.continuous_outward.comp (l.continuous.comp continuous_snd)))) _
        map_zero_left := fun t => Subtype.ext (by simp)
        map_one_left := fun t => Subtype.ext (by
          show (l t : ℂ) + ((1 : ℝ) : ℂ) * L.outward (l t) = (l t : ℂ) + L.outward (l t)
          rw [Complex.ofReal_one, one_mul])
        prop' := fun s t ht => Subtype.ext ?_ }⟩)
    have he : l t = L.widen (L.summit : ↥L.widePlane) := by
      rcases ht with rfl | rfl
      exacts [l.source, l.target]
    show (l t : ℂ) + _ * L.outward (l t) = (l t : ℂ)
    rw [he, L.outward_eq_zero (w := L.widen (L.summit : ↥L.widePlane))
      (L.summit : ↥L.widePlane).2, mul_zero, add_zero]

/-- A span from far left is a product of the spans of the rims. -/
theorem span_farLeft_mem (u : Axis L.centre L.radius) :
    span L.centre_im L.closedSummit (pushAxis L.widen (fun _ => rfl) L.farLeft) u ∈
      (Subgroup.closure (range L.lasso)).map
        (FundamentalGroup.map L.widen (L.summit : ↥L.widePlane)) := by
  classical
  have key : ∀ (k : ℕ) (u : Axis L.centre L.radius),
      (Finset.univ.filter fun q => (L.centre q).re < (u.1 : ℂ).re).card = k →
      span L.centre_im L.closedSummit (pushAxis L.widen (fun _ => rfl) L.farLeft) u ∈
        (Subgroup.closure (range L.lasso)).map
          (FundamentalGroup.map L.widen (L.summit : ↥L.widePlane)) := by
    intro k
    induction k using Nat.strong_induction_on with | _ k ih => ?_
    intro u hk
    set base := pushAxis L.widen (fun _ => rfl) L.farLeft
    have hoff : ∀ q, L.radius q ≤ |(u.1 : ℂ).re - (L.centre q).re| := fun q => by
      refine (u.1.2 q).trans_eq ?_
      rw [show (u.1 : ℂ) - L.centre q = (((u.1 : ℂ).re - (L.centre q).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [u.2, L.centre_im]), Complex.norm_real, Real.norm_eq_abs]
    have hright : ∀ q, (u.1 : ℂ).re ≤ (L.centre q).re →
        (u.1 : ℂ).re ≤ (L.centre q).re - L.radius q := fun q hq => by
      have h := hoff q
      rw [abs_of_nonpos (by linarith)] at h
      linarith
    rcases (Finset.univ.filter fun q => (L.centre q).re < (u.1 : ℂ).re).eq_empty_or_nonempty with
      he | hne
    · have hu : ∀ q, (u.1 : ℂ).re ≤ (L.centre q).re - L.radius q := fun q => hright q (by
        simpa using Finset.filter_eq_empty_iff.1 he (Finset.mem_univ q))
      have hbase : ∀ q, (base.1 : ℂ).re ≤ (L.centre q).re - L.radius q := fun q => by
        show ((-L.outer : ℝ) : ℂ).re ≤ _
        have h₁ := L.wide_add_lt_outer q
        have h₂ := abs_le.1 (Complex.abs_re_le_norm (L.centre q))
        unfold wide at h₁
        rw [Complex.ofReal_re]
        linarith [L.gap_pos]
      rcases le_total (base.1 : ℂ).re (u.1 : ℂ).re with h | h
      · rw [L.closedSpan_eq_one h fun q => .inr (hu q)]
        exact one_mem _
      · have e := span_mul_span L.centre_im L.closedSummit base u base
        rw [span_self, L.closedSpan_eq_one h fun q => .inr (hbase q), one_mul] at e
        rw [e]
        exact one_mem _
    · obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ (fun q => (L.centre q).re) hne
      rw [Finset.mem_filter] at hq
      set u' := L.rimEnd q (-L.radius q) (by rw [abs_neg, abs_of_pos (L.radius_pos q)])
      set v := L.rimEnd q (L.radius q) (abs_of_pos (L.radius_pos q))
      have hu' : (u'.1 : ℂ).re = (L.centre q).re - L.radius q := by simp [u', rimEnd, sub_eq_add_neg]
      have hv : (v.1 : ℂ).re = (L.centre q).re + L.radius q := by simp [v, rimEnd]
      have hqu : (L.centre q).re + L.radius q ≤ (u.1 : ℂ).re := by
        have h := hoff q
        rw [abs_of_pos (sub_pos.2 hq.2)] at h
        linarith
      have hgap : span L.centre_im L.closedSummit v u = 1 := by
        refine L.closedSpan_eq_one (hv.trans_le hqu) fun p => ?_
        rcases lt_or_ge (L.centre p).re (u.1 : ℂ).re with hp | hp
        · refine .inl ?_
          rw [hv]
          rcases (hmax p (by simp [hp])).lt_or_eq with h | h
          · have := L.wide_lt h
            unfold wide at this
            linarith [L.gap_pos, L.radius_pos q]
          · obtain rfl := L.eq_of_re_eq h
            exact le_rfl
        · exact .inr (hright p hp)
      have hlt : (Finset.univ.filter fun p => (L.centre p).re < (u'.1 : ℂ).re).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          linarith [L.radius_pos q]
        · have := hsub (Finset.mem_filter.2 hq)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          linarith [L.radius_pos q]
      rw [← span_mul_span L.centre_im L.closedSummit base v u, hgap, one_mul,
        ← span_mul_span L.centre_im L.closedSummit base u' v]
      refine mul_mem ?_ (ih _ hlt u' rfl)
      rw [← L.widen_lasso q]
      exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (mem_range_self q))
  exact key _ u rfl

/-- **The lassos generate.** -/
theorem closure_lassos : Subgroup.closure (range L.lasso) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← Subgroup.mem_map_iff_mem L.bijective_map_widen.1]
  induction x using Path.Homotopic.Quotient.ind with | mk l => ?_
  refine (Subgroup.closure_le _).2 (range_subset_iff.2 L.span_farLeft_mem)
    (mem_closure_span L.centre_im L.closedSummit _ (l.map L.widen.continuous) L.gap_pos
      fun t w hw q => ?_)
  have h₁ : L.wide q ≤ ‖(l t : ℂ) - L.centre q‖ := (l t).2 q
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (l t : ℂ) w (L.centre q)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw
  unfold wide at h₁
  change ‖((l t : ℂ)) - w‖ < L.gap at hw
  linarith

/-- **The turns round a centre** count the lasso of its disc once and the others not at all. -/
theorem exists_turnsHom (q : Fin (n * 2)) :
    ∃ χ : FundamentalGroup ↥(holedPlane L.centre L.radius)
        (L.closedSummit : ↥(holedPlane L.centre L.radius)) →* Multiplicative ℤ,
      (∀ l : Path (L.closedSummit : ↥(holedPlane L.centre L.radius)) L.closedSummit,
        ((χ (fromPath (Path.Homotopic.Quotient.mk l))).toAdd : ℝ) * (2 * π) =
          (increment (fun t => ((l.extend t : ↥(holedPlane L.centre L.radius)) : ℂ) - L.centre q)
            0 1).im) ∧
      ∀ p, χ (FundamentalGroup.map L.widen L.summit (L.lasso p)) =
        Multiplicative.ofAdd (if p = q then 1 else 0) := by
  obtain ⟨χ, hturns, hspan⟩ := exists_turnsHom_span L.centre_im L.closedSummit (c := L.centre q)
    (fun w hw e => by have := hw q; rw [e, sub_self, norm_zero] at this; linarith [L.radius_pos q])
    (L.centre_im q)
  refine ⟨χ, hturns, fun p => Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) ?_)⟩
  rw [toAdd_ofAdd]
  refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
  rw [L.widen_lasso, hspan]
  have hpos : ∀ x : ℝ, 0 < x → Complex.arg (Complex.I * (x : ℂ)) = π / 2 ∧
      Complex.arg (-Complex.I * (x : ℂ)) = -(π / 2) := fun x hx => by
    simp only [mul_comm _ (x : ℂ), Complex.arg_real_mul _ hx, Complex.arg_I, Complex.arg_neg_I,
      and_self]
  have hneg : ∀ x : ℝ, x < 0 → Complex.arg (Complex.I * (x : ℂ)) = -(π / 2) ∧
      Complex.arg (-Complex.I * (x : ℂ)) = π / 2 := fun x hx => by
    have h := hpos (-x) (neg_pos.2 hx)
    push_cast at h
    simp only [neg_mul, mul_neg, neg_neg] at h ⊢
    exact ⟨h.2, h.1⟩
  have hval : ∀ (s : ℝ) (hs : |s| = L.radius p),
      ((L.rimEnd p s hs).1 : ℂ) - L.centre q = (((L.centre p).re - (L.centre q).re + s : ℝ) : ℂ) :=
    fun s hs => Complex.ext (by simp [rimEnd]; ring) (by simp [rimEnd, L.centre_im])
  rw [hval, hval]
  have hr := L.radius_pos p
  rcases lt_trichotomy (L.centre p).re (L.centre q).re with h | h | h
  · have hw := L.wide_lt h
    unfold wide at hw
    have hy : (L.centre p).re - (L.centre q).re + L.radius p < 0 := by
      linarith [L.gap_pos, L.radius_pos q]
    obtain ⟨e₁, e₂⟩ := hneg _ hy
    obtain ⟨e₃, e₄⟩ := hneg ((L.centre p).re - (L.centre q).re + -L.radius p) (by linarith)
    rw [e₁, e₂, e₃, e₄, if_neg fun e => by rw [e] at h; exact lt_irrefl _ h]
    simp
  · obtain rfl := L.eq_of_re_eq h
    obtain ⟨e₁, e₂⟩ := hneg ((L.centre p).re - (L.centre p).re + -L.radius p) (by linarith)
    obtain ⟨e₃, e₄⟩ := hpos ((L.centre p).re - (L.centre p).re + L.radius p) (by linarith)
    rw [e₁, e₂, e₃, e₄, if_pos rfl]
    simp
    ring
  · have hw := L.wide_lt h
    unfold wide at hw
    have hy : 0 < (L.centre p).re - (L.centre q).re + -L.radius p := by
      linarith [L.gap_pos, L.radius_pos q]
    obtain ⟨e₁, e₂⟩ := hpos _ hy
    obtain ⟨e₃, e₄⟩ := hpos ((L.centre p).re - (L.centre q).re + L.radius p) (by linarith)
    rw [e₁, e₂, e₃, e₄, if_neg fun e => by rw [e] at h; exact lt_irrefl _ h]
    simp

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout
