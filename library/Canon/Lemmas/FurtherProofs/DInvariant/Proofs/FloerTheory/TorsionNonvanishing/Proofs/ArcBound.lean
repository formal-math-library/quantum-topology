import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcFunction
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcWindings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic

/-!
# The arcs between points of bounded levels are short

Let a function jump across the circles of a winding along arcs.  For a map of the surface to the
circle the increases of its angle along the arcs sum to zero, and along a circle the increase is
the degree times the span up to a constant.  For a circle in a fixed band the constant is that of
the band; for a wound circle the winding adds the degree of the dual circle times the change of
the level, so the constant is that of the band and of a bound of the levels of the ends.  Thus,
if the arcs on the wound circles are at most one turn, every integral functional of the spans
given by a map to the circle is bounded, whatever the number of turns.  Only the zero combination
of the circles without the wound ones is null, so these functionals determine the spans.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_bound_of_trivial_kernel`: bounded
  values of integral functionals without common zeros bound a vector.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_span_bound`: the spans
  are bounded. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

/-- **Integral functionals without common zeros bound a vector.**  If only zero is annihilated
by all rows `w i`, then bounds on the values of the rows at a real vector bound its entries. -/
theorem exists_bound_of_trivial_kernel {P I : Type*} [Fintype P] [DecidableEq P] (w : I → P → ℤ)
    (hw : ∀ z : P → ℤ, (∀ i, ∑ p, z p * w i p = 0) → ∀ p, z p = 0) (N : I → ℝ) :
    ∃ L : ℝ, ∀ x : P → ℝ, (∀ i, |∑ p, (w i p : ℝ) * x p| ≤ N i) → ∀ p, |x p| ≤ L := by
  set v : I → P → ℚ := fun i p => (w i p : ℚ)
  have htop : Submodule.span ℚ (range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hfv⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ
      fun p => f (Pi.single p 1)
    choose z hz using fun p => hb p (Finset.mem_univ p)
    replace hz : ∀ p, (z p : ℚ) = (b : ℤ) * f (Pi.single p 1) := fun p => by
      simpa [zsmul_eq_mul] using hz p
    have hker := hw z fun i => by
      have hfi : f (v i) = 0 := (Submodule.mem_bot ℚ).1
        (hfv ▸ Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self i)))
      rw [← (Finset.univ_sum_single (v i)), map_sum] at hfi
      have : (∑ p, (z p : ℚ) * (w i p : ℚ)) = (b : ℤ) * ∑ p, f (Pi.single p (v i p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hz, show (Pi.single p (v i p) : P → ℚ) = v i p • Pi.single p (1 : ℚ) by
          rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
        simp only [v]
        ring
      rw [hfi, mul_zero] at this
      exact_mod_cast this
    refine hf (LinearMap.pi_ext fun p r => ?_)
    have h0 : f (Pi.single p (1 : ℚ)) = 0 := by
      have := hz p
      rw [hker p, Int.cast_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left
        (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b))
    rw [show (Pi.single p r : P → ℚ) = r • Pi.single p (1 : ℚ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, h0, smul_zero, LinearMap.zero_apply]
  have hmem : ∀ p, ∃ c : I →₀ ℚ, (c.sum fun i a => a • v i) = Pi.single p 1 := fun p =>
    Finsupp.mem_span_range_iff_exists_finsupp.1 (htop ▸ Submodule.mem_top)
  choose c hc using hmem
  set T : P → ℝ := fun p => ∑ i ∈ (c p).support, |(c p i : ℝ)| * N i
  refine ⟨∑ p, |T p|, fun x hx p => ?_⟩
  have hexp : ∑ i ∈ (c p).support, (c p i : ℝ) * ∑ q, (w i q : ℝ) * x q = x p := by
    have hq : ∀ q, ∑ i ∈ (c p).support, (c p i : ℝ) * (w i q : ℝ) = if q = p then 1 else 0 := by
      intro q
      have h := congrFun (hc p) q
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, v]
        at h
      have := congrArg (fun r : ℚ => (r : ℝ)) h
      push_cast at this
      rw [this]
      split_ifs <;> simp
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hq]
  calc |x p| ≤ T p := by
        rw [← hexp]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ ≤ |T p| := le_abs_self _
    _ ≤ ∑ q, |T q| := Finset.single_le_sum (fun q _ => abs_nonneg (T q)) (Finset.mem_univ p)

/-- A continuous map of the plane to the circle has a continuous argument. -/
theorem exists_planeArgument {φ : ℝ × ℝ → Circle} (hφ : Continuous φ) :
    ∃ U : ℝ × ℝ → ℝ, Continuous U ∧ ∀ q, Circle.exp (U q) = φ q := by
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (φ 0)
  obtain ⟨U, ⟨-, hU⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨φ, hφ⟩ : C(ℝ × ℝ, Circle)) 0 t₀ ht₀
  exact ⟨U, U.continuous, fun q => congrFun hU q⟩

/-- On a periodic map of the plane an argument grows with the angle by an integral slope, up to a
bound on the closed strip. -/
theorem exists_stripArgument {X : Type*} [TopologicalSpace X] (u : C(X, Circle)) {G : ℝ × ℝ → X}
    (hG : Continuous G) (hper : ∀ s t, G (s + 2 * π, t) = G (s, t)) :
    ∃ (U : ℝ × ℝ → ℝ) (e : ℤ) (M : ℝ), Continuous U ∧ (∀ q, Circle.exp (U q) = u (G q)) ∧
      (∀ s t, U (s + 2 * π, t) = U (s, t) + e * (2 * π)) ∧
      ∀ q q' : ℝ × ℝ, |q.2| ≤ 1 → |q'.2| ≤ 1 → |U q - U q' - e * (q.1 - q'.1)| ≤ M := by
  obtain ⟨U, hU, hUe⟩ := exists_planeArgument (u.continuous.comp hG)
  have hexp : ∀ q : ℝ × ℝ, Circle.exp (U (q.1 + 2 * π, q.2)) = Circle.exp (U q) := fun q => by
    rw [hUe, hUe]
    exact congrArg u (hper q.1 q.2)
  obtain ⟨e, he⟩ := Circle.exp_eq_exp.1 (hexp 0)
  have hstep : ∀ s t, U (s + 2 * π, t) = U (s, t) + e * (2 * π) := fun s t => by
    have h := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn
      (g₁ := fun q : ℝ × ℝ => U (q.1 + 2 * π, q.2) - U q) (g₂ := fun _ => (e : ℝ) * (2 * π))
      isPreconnected_univ (by fun_prop) continuousOn_const
      (fun q _ => by simp [Circle.exp_sub, hexp q]) (mem_univ 0) (by linarith)
      (mem_univ (s, t))
    simp only at h
    linarith
  set W : ℝ × ℝ → ℝ := fun q => U q - e * q.1
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := W) (by fun_prop : Continuous W).continuousOn
  have hW : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → |W q| ≤ C := fun q hq => by
    obtain ⟨s, hs, he'⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun r => W (r, q.2))
      (c := 2 * π) (fun r => by simp only [W]; rw [hstep]; ring) Real.two_pi_pos q.1
    have := hC (s, q.2) ⟨Ico_subset_Icc_self hs, abs_le.1 hq⟩
    rw [Real.norm_eq_abs, ← he'] at this
    exact this
  refine ⟨U, e, C + C, hU, hUe, hstep, fun q q' hq hq' => ?_⟩
  rw [show U q - U q' - e * (q.1 - q'.1) = W q - W q' by simp only [W]; ring]
  exact (abs_sub _ _).trans (add_le_add (hW q hq) (hW q' hq'))

/-- **Along the graphs in one band the angle grows by the degree times the span**, up to one
bound. -/
theorem exists_graph_angleChange_bound {X : Type*} [TopologicalSpace X] (u : C(X, Circle))
    {G : ℝ × ℝ → X} (hG : Continuous G) (hper : ∀ s t, G (s + 2 * π, t) = G (s, t)) :
    ∃ M : ℝ, ∀ (c : C(Circle, X)) (f : ℝ → ℝ), Continuous f → Periodic f (2 * π) →
      (∀ θ, |f θ| ≤ 1) → (∀ θ, c (Circle.exp θ) = G (θ, f θ)) → ∀ s t,
        |angleChange u (curvePath c c.continuous s t) -
          Circle.degree (u.comp c) * (t - s)| ≤ M := by
  obtain ⟨U, e, M, hU, hUe, hstep, hM⟩ := exists_stripArgument u hG hper
  refine ⟨M, fun c f hf hfp hf1 hc s t => ?_⟩
  have hϑ : Continuous fun θ => U (θ, f θ) := hU.comp (continuous_id.prodMk hf)
  have he : ∀ θ, Circle.exp (U (θ, f θ)) = u (c (Circle.exp θ)) := fun θ => by rw [hUe, hc]
  have hdeg : Circle.degree (u.comp c) = e :=
    Circle.degree_eq_of_lift (f := u.comp c) hϑ he (t := 0) (by simp only [hfp 0, hstep])
  rw [angleChange_curvePath_eq u c.continuous hϑ
    (fun θ => by rw [← Circle.coe_exp, he θ]) s t, hdeg]
  exact hM (t, f t) (s, f s) (hf1 t) (hf1 s)

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- **Along a wound circle the angle is bounded** between two ends of bounded level within one
turn. -/
theorem exists_wound_angleChange_bound (u : C(X, Circle)) (i : Fin k) (B : ℕ) :
    ∃ N : ℝ, ∀ (n : ℤ) (h : Fin d → ℝ → ℝ), F.IsSmallTranslate n h → ∀ A : Finset (Fin k),
      i ∈ A → ∀ (hc : Continuous (F.family A n h (F.idx i))) (s t : ℝ), |t - s| ≤ 2 * π →
      F.IsBoundedPoint A n h B (F.family A n h (F.idx i) (Circle.exp s)) →
      F.IsBoundedPoint A n h B (F.family A n h (F.idx i) (Circle.exp t)) →
      |angleChange u (curvePath (F.family A n h (F.idx i)) hc s t)| ≤ N := by
  have := F.isOfType.t2Space
  have hb := F.isBand_band (F.idx i)
  have hd := F.isBand_dual i
  obtain ⟨U, e, M, hU, hUe, -, hM⟩ :=
    exists_stripArgument u hb.contMDiff.continuous hb.periodic
  obtain ⟨V, e', M', hV, hVe, -, hM'⟩ :=
    exists_stripArgument u hd.contMDiff.continuous hd.periodic
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' 0 0 (by simp) (by simp))
  refine ⟨M + |(e : ℝ)| * (2 * π) + 2 * (M' + |(e' : ℝ)| * (2 * π * B)),
    fun n h hh A hi hc s t hst hs ht => ?_⟩
  set f := h (F.idx i)
  have hf : Continuous f := (hh.contDiff _).continuous
  -- the twist in progress
  have hσ : ∀ r : ℝ, IsShift (19 / 20) fun y => r * turnShift n y := fun r =>
    ⟨by norm_num, contDiff_const.mul (isShift_turnShift n).contDiff, fun y hy => ⟨0, by
      rcases le_abs'.1 hy with h' | h'
      · simp [turnShift, turns_of_le (n := n) (by linarith : y ≤ -19 / 20)]
      · simp [turnShift, turns_of_ge (n := n) (by linarith : (17 : ℝ) / 20 ≤ y)]⟩⟩
  set Γ : ℝ × ℝ → X := fun w =>
    bandShift (F.dual i) (fun y => w.1 * turnShift n y) (F.band (F.idx i) (w.2, f w.2))
  have hΓ : Continuous Γ := (hd.contMDiff_bandShift_prod (σ := fun r y => r * turnShift n y)
    (contDiff_fst.mul ((isShift_turnShift n).contDiff.comp contDiff_snd)) hσ).continuous.comp
      (continuous_fst.prodMk (hb.contMDiff.continuous.comp
        (continuous_snd.prodMk (hf.comp continuous_snd))))
  obtain ⟨K, hK, hKe⟩ := exists_planeArgument (u.continuous.comp hΓ)
  have hend : ∀ θ, Γ (1, θ) = F.family A n h (F.idx i) (Circle.exp θ) := fun θ => by
    rw [F.family_exp A n (hh.periodic _), F.windBand_of_mem n hi, comp_apply, twist]
    simp only [Γ, one_mul]
    rfl
  have hstart : ∀ a b, K (0, b) - U (b, f b) = K (0, a) - U (a, f a) := fun a b =>
    sub_eq_sub_of_exp_eq (P := fun θ => K (0, θ)) (Q := fun θ => U (θ, f θ)) isPreconnected_univ
      (by fun_prop) (by fun_prop) (fun θ _ => by
        rw [hKe, hUe]
        simp only [comp_apply, Γ, zero_mul]
        rw [show bandShift (F.dual i) (fun _ => (0 : ℝ)) = id from funext fun x =>
          F.bandShift_zero i x]
        rfl) trivial trivial
  -- the winding adds the change of level
  have hadd : ∀ θ, F.IsBoundedPoint A n h B (F.family A n h (F.idx i) (Circle.exp θ)) →
      |K (1, θ) - K (0, θ)| ≤ M' + |(e' : ℝ)| * (2 * π * B) := by
    intro θ hθ
    have hKθ : ContinuousOn (fun r => K (r, θ)) univ := by fun_prop
    by_cases hout : ∀ q : ℝ × ℝ, |q.2| < 19 / 20 → F.dual i q ≠ F.band (F.idx i) (θ, f θ)
    · have h := sub_eq_sub_of_exp_eq (P := fun r => K (r, θ)) (Q := fun _ => K (0, θ))
        isPreconnected_univ hKθ continuousOn_const (fun r _ => by
          rw [hKe, hKe]
          simp only [comp_apply, Γ]
          rw [hd.bandShift_eq_self (hσ r) hout, hd.bandShift_eq_self (hσ 0) hout])
        (mem_univ 0) (mem_univ 1)
      simp only [sub_self] at h
      rw [h, abs_zero]
      positivity
    · push Not at hout
      obtain ⟨⟨x, y⟩, hy, hq⟩ := hout
      simp only at hy
      have hy1 : |y| < 1 := hy.trans (by norm_num)
      have hdiff := sub_eq_sub_of_exp_eq (P := fun r => K (r, θ))
        (Q := fun r => V (x + r * turnShift n y, y)) isPreconnected_univ hKθ (by fun_prop)
        (fun r _ => by
          rw [hKe, hVe]
          simp only [comp_apply, Γ]
          rw [← hq, hd.bandShift_apply _ (p := (x, y)) hy1])
        (mem_univ 0) (mem_univ 1)
      simp only [one_mul, zero_mul, add_zero] at hdiff
      obtain ⟨l, hl⟩ := hh.eq_radius i (x, y) (hy.trans (by norm_num))
        ⟨Circle.exp θ, (Manifold.circleDescent_exp (hb.periodic_graph (hh.periodic _)) θ).trans
          hq.symm⟩
      simp only at hl
      have hlev : |FloerTheory.TorsionNonvanishing.turns n y| ≤ B := hθ i hi y (hy.trans
          (by norm_num)) (by
        rw [F.family_exp A n (hh.periodic _), F.windBand_of_mem n hi, comp_apply]
        change F.twist n i (F.band (F.idx i) (θ, f θ)) = _
        rw [← hq, F.twist_dual n i (q := (x, y)) hy1]
        simp only [hl]
        rw [show F.translateRadius h i y + l * (2 * π) + turnShift n y =
          F.windAngle n h i y + l * (2 * π) by rw [windAngle]; ring, hd.periodic_int])
      have hv := hM' (x + turnShift n y, y) (x, y) hy1.le hy1.le
      rw [show K (1, θ) - K (0, θ) = V (x + turnShift n y, y) - V (x, y) by linarith]
      calc |V (x + turnShift n y, y) - V (x, y)|
          ≤ |V (x + turnShift n y, y) - V (x, y) - e' * (x + turnShift n y - x)| +
              |(e' : ℝ) * (x + turnShift n y - x)| := by
            exact (congrArg abs (sub_add_cancel _ _).symm).trans_le (abs_add_le _ _)
        _ ≤ M' + |(e' : ℝ)| * (2 * π * B) := by
            refine add_le_add hv ?_
            rw [abs_mul, add_sub_cancel_left, turnShift, abs_mul,
              abs_of_pos Real.two_pi_pos]
            gcongr
  rw [angleChange_curvePath_eq u hc (hK.comp (continuous_const.prodMk continuous_id))
    (fun θ => by rw [comp_apply, id, ← Circle.coe_exp, hKe, comp_apply, hend]) s t]
  simp only [comp_apply, id]
  have h₁ := abs_le.1 (hM (t, f t) (s, f s) (hh.abs_lt _ t).le (hh.abs_lt _ s).le)
  have h₂ : |(e : ℝ) * (t - s)| ≤ |(e : ℝ)| * (2 * π) :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hst (abs_nonneg _))
  have h₂' := abs_le.1 h₂
  have h₃ := abs_le.1 (hadd t ht)
  have h₄ := abs_le.1 (hadd s hs)
  have h₅ := hstart s t
  exact abs_le.2 ⟨by linarith [h₁.1, h₂'.1, h₃.1, h₄.2], by linarith [h₁.2, h₂'.2, h₃.2, h₄.1]⟩

/-- The angle along a circle of a winding grows by the degree times the span, up to one bound for
all numbers of turns, where on the wound circles the span is at most one turn and the levels of
the ends are bounded. -/
theorem exists_family_angleChange_bound (u : C(X, Circle)) (A : Finset (Fin k))
    (hw₀ : F.IsWinding 0 0) (j : Fin d) (B : ℕ) :
    ∃ M : ℝ, ∀ (n : ℤ) (h : Fin d → ℝ → ℝ) (hw : F.IsWinding n h) (s t : ℝ),
      ((∃ i ∈ A, F.idx i = j) → |t - s| ≤ 2 * π ∧
        F.IsBoundedPoint A n h B (F.family A n h j (Circle.exp s)) ∧
        F.IsBoundedPoint A n h B (F.family A n h j (Circle.exp t))) →
      |angleChange u (curvePath (F.family A n h j)
          ((hw.isAttachingFamily A).isCurveFamily.continuous j) s t) -
        (Circle.degree (u.comp ⟨F.family A 0 0 j,
          (hw₀.isAttachingFamily A).isCurveFamily.continuous j⟩) : ℝ) * (t - s)| ≤ M := by
  have := F.isOfType.compactSpace
  set D := Circle.degree (u.comp ⟨F.family A 0 0 j,
    (hw₀.isAttachingFamily A).isCurveFamily.continuous j⟩)
  by_cases hj : ∃ i ∈ A, F.idx i = j
  · obtain ⟨i, hi, rfl⟩ := hj
    obtain ⟨N, hN⟩ := F.exists_wound_angleChange_bound u i B
    refine ⟨N + |(D : ℝ)| * (2 * π), fun n h hw s t hst => ?_⟩
    obtain ⟨hsp, hs, ht⟩ := hst ⟨i, hi, rfl⟩
    refine (abs_sub _ _).trans (add_le_add (hN n h hw.isSmallTranslate A hi _ s t hsp hs ht) ?_)
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hsp (abs_nonneg _))
  · have hb := F.isBand_windBand A 0 j
    obtain ⟨M, hM⟩ := exists_graph_angleChange_bound u hb.contMDiff.continuous hb.periodic
    refine ⟨M, fun n h hw s t _ => ?_⟩
    push Not at hj
    have hc := (hw.isAttachingFamily A).isCurveFamily.continuous j
    have hh := hw.isSmallTranslate
    have := hM ⟨F.family A n h j, hc⟩ (h j) (hh.contDiff j).continuous (hh.periodic j)
      (fun θ => (hh.abs_lt j θ).le) (fun θ => by
        rw [← F.windBand_eq_zero_of_forall_ne (n := n) hj]
        exact F.family_exp A n (hh.periodic j) θ) s t
    rw [hw.degree_family A u j hc] at this
    exact this

/-- **The spans are bounded.**  If a function jumps across the circles of a winding along arcs
between points of levels at most `B`, those on the wound circles of at most one turn, then all
the arcs have spans below a bound that does not depend on the number of turns. -/
theorem exists_span_bound (B : ℕ) :
    ∃ L : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb L', F.IsArcFunction (F.family A n h) g sa ta sb tb L' →
      (∀ i ∈ A, |tb (F.idx i) - sb (F.idx i)| ≤ 2 * π) →
      (∀ j, F.IsBoundedPoint A n h B (F.family A n h j (Circle.exp (sb j))) ∧
        F.IsBoundedPoint A n h B (F.family A n h j (Circle.exp (tb j)))) →
      ∀ j, |ta j - sa j| ≤ L ∧ |tb j - sb j| ≤ L := by
  classical
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨δ₀, hδpos, hδ₀⟩ := F.exists_isWinding 0
  have h₀ : IsFlatTranslate δ₀ (0 : Fin d → ℝ → ℝ) := fun j =>
    ⟨contDiff_const, fun _ => rfl, fun r => ⟨by simp [hδpos.le], by simp [hδpos.le]⟩⟩
  have hw₀ := hδ₀ 0 h₀
  have ha : IsAttachingFamily F.lower F.z := F.isAttachingFamily_lower F.z_notMem_lower
  suffices hA : ∀ A : Finset (Fin k), ∃ L : ℝ, ∀ n h, F.IsWinding n h →
      ∀ g sa ta sb tb L', F.IsArcFunction (F.family A n h) g sa ta sb tb L' →
      (∀ i ∈ A, |tb (F.idx i) - sb (F.idx i)| ≤ 2 * π) →
      (∀ j, F.IsBoundedPoint A n h B (F.family A n h j (Circle.exp (sb j))) ∧
        F.IsBoundedPoint A n h B (F.family A n h j (Circle.exp (tb j)))) →
      ∀ p : Fin d ⊕ Fin d, |Sum.elim (fun j => ta j - sa j) (fun j => tb j - sb j) p| ≤ L by
    choose L hL using hA
    refine ⟨∑ A, |L A|, Eventually.of_forall fun δ n h _ hw A g sa ta sb tb L' hg hsp hbd j => ?_⟩
    have hle : ∀ x : ℝ, x ≤ L A → x ≤ ∑ A, |L A| := fun x hx => hx.trans
      ((le_abs_self _).trans (Finset.single_le_sum (fun A _ => abs_nonneg (L A))
        (Finset.mem_univ A)))
    exact ⟨hle _ (hL A n h hw g sa ta sb tb L' hg hsp hbd (.inl j)),
      hle _ (hL A n h hw g sa ta sb tb L' hg hsp hbd (.inr j))⟩
  intro A
  -- the rows: the degrees of the maps to the circle, and the wound spans themselves
  set w : C(X, Circle) ⊕ {j // ∃ i ∈ A, F.idx i = j} → Fin d ⊕ Fin d → ℤ := Sum.elim
    (fun u => Sum.elim
      (fun j => Circle.degree (u.comp ⟨F.lower j, ha.isCurveFamily.continuous j⟩))
      (fun j => Circle.degree (u.comp ⟨F.family A 0 0 j,
        (hw₀.isAttachingFamily A).isCurveFamily.continuous j⟩)))
    (fun j => Pi.single (Sum.inr j.1) 1)
  have hker : ∀ z : Fin d ⊕ Fin d → ℤ, (∀ i, ∑ p, z p * w i p = 0) → ∀ p, z p = 0 := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := hw₀.eq_zero_of_null (A := A) (a' := fun j => z (.inl j))
      (b' := fun j => z (.inr j))
      (fun u => by simpa [w, Fintype.sum_sum_type] using hz (.inl u))
      fun i hi => by simpa [w, Pi.single_apply] using hz (.inr ⟨F.idx i, i, hi, rfl⟩)
    rintro (j | j)
    exacts [h₁ j, h₂ j]
  have hlow : ∀ (u : C(X, Circle)) (j : Fin d), ∃ M : ℝ, ∀ s t,
      |angleChange u (curvePath (F.lower j) (ha.isCurveFamily.continuous j) s t) -
        (Circle.degree (u.comp ⟨F.lower j, ha.isCurveFamily.continuous j⟩) : ℝ) * (t - s)| ≤ M :=
    fun u j => by
      obtain ⟨M, hM⟩ := exists_graph_angleChange_bound u (G := fun q => F.lower j (Circle.exp q.1))
        ((ha.isCurveFamily.continuous j).comp (Circle.exp.continuous.comp continuous_fst))
        fun s t => by simp only [Circle.exp_add_two_pi]
      exact ⟨M, hM ⟨_, ha.isCurveFamily.continuous j⟩ 0 continuous_const (fun _ => rfl)
        (fun _ => by simp) fun _ => rfl⟩
  choose Ma hMa using hlow
  choose Mb hMb using fun u j => F.exists_family_angleChange_bound u A hw₀ j B
  obtain ⟨L, hL⟩ := exists_bound_of_trivial_kernel w hker
    (Sum.elim (fun u => ∑ j, Ma u j + ∑ j, Mb u j) fun _ => 2 * π)
  refine ⟨L, fun n h hw g sa ta sb tb L' hg hsp hbd => hL _ ?_⟩
  rintro (u | ⟨j, i, hi, rfl⟩)
  swap
  · simpa [w, Pi.single_apply] using hsp i hi
  have hb := (hw.isAttachingFamily A).isCurveFamily
  have hzero := sum_curvePath_eq_zero_of_jumps ha.isCurveFamily hb
    (hw.isSmallTranslate.crosses_lower_family A) (f := g) (fun p hp => ?_)
    (fun j θ hθ => hg.hasJump_lower j θ (by simpa [circleSet] using hθ))
    (fun j θ hθ => hg.hasJump_upper j θ (by simpa [circleSet] using hθ))
    (isPathInvariant_angleChange u)
  swap
  · exact HS.eventually_eq_of_components
      ((DomainBoundary.isClosed_curves ha.isCurveFamily).union (DomainBoundary.isClosed_curves hb))
      hg.eq_of_mem_component hp
  have hea := fun j => abs_le.1 (hMa u j (sa j) (ta j))
  have heb := fun j => abs_le.1 (hMb u j n h hw (sb j) (tb j) fun ⟨i, hi, hij⟩ =>
    ⟨hij ▸ hsp i hi, hbd j⟩)
  simp only [w, Sum.elim_inl, Fintype.sum_sum_type, Sum.elim_inr]
  have hsa₁ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hea j).1
  have hsa₂ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hea j).2
  have hsb₁ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (heb j).1
  have hsb₂ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (heb j).2
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsa₁ hsa₂ hsb₁ hsb₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing
