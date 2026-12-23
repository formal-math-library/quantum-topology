/-
Two systems of curves that differ on arcs inside a round disc.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.MoveCrossings
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact

/-!
# Curves that differ on arcs in a disc

The plane pictures of a Reidemeister move before and after are two systems of closed curves.  A
closed round disc meets both in the same finitely many arcs, only their end points being on the
circle, where the curves may touch it; outside the open arcs the two systems agree.

## Main definitions

* `FloerLinks.MoveStep.IsArcPair`: two such systems.
* `FloerLinks.MoveStep.EntersTransversally`: an arc enters the disc transversally.
* `FloerLinks.MoveStep.IsSimpleAt`: a parameter is no double point of either system.

## Main results

* `FloerLinks.MoveStep.IsArcPair.neg`: the two systems run backwards.
* `FloerLinks.MoveStep.exists_dist_le_imp_near`: near a simple point there are only near
  parameters.
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

open Diagram (SameParam)
open Diagram.PlaneDiagram (OnArc InArc)

namespace FloerLinks.MoveStep

variable {n : ℕ} {κ : Type*}

/-- The point `(j, u)` lies on one of the closed arcs. -/
def OnArcs (I : κ → Fin n) (lo hi : κ → ℝ) (j : Fin n) (u : ℝ) : Prop :=
  ∃ q, OnArc (I q) (lo q) (hi q) j u

/-- The point `(j, u)` lies on one of the open arcs. -/
def InArcs (I : κ → Fin n) (lo hi : κ → ℝ) (j : Fin n) (u : ℝ) : Prop :=
  ∃ q, InArc (I q) (lo q) (hi q) j u

/-- The parameter `(i, s)` is a double point of neither system. -/
def IsSimpleAt (f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (s : ℝ) : Prop :=
  ∀ e j u, f e j u = f e i s → SameParam j i u s

/-- Two systems of smooth closed curves meet the closed disc in the same arcs, with only the end
points on the circle, and agree outside the open arcs. -/
structure IsArcPair (f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ
    (Fin 2)) (r : ℝ) (I : κ → Fin n)
    (lo hi : κ → ℝ) : Prop where
  contDiff : ∀ e i, ContDiff ℝ ∞ (f e i)
  periodic : ∀ e i, Function.Periodic (f e i) (2 * Real.pi)
  deriv_ne : ∀ e i u, deriv (f e i) u ≠ 0
  pos : 0 < r
  lt : ∀ q, lo q < hi q
  short : ∀ q, hi q < lo q + 2 * Real.pi
  closed_iff : ∀ e j u, dist (f e j u) c ≤ r ↔ OnArcs I lo hi j u
  open_iff : ∀ e j u, dist (f e j u) c < r ↔ InArcs I lo hi j u
  agree : ∀ j u, ¬ InArcs I lo hi j u → f 0 j u = f 1 j u
  lo_simple : ∀ q, IsSimpleAt f (I q) (lo q)
  hi_simple : ∀ q, IsSimpleAt f (I q) (hi q)
  disjoint : ∀ q q' j u, OnArc (I q) (lo q) (hi q) j u → OnArc (I q') (lo q') (hi q') j u → q = q'

/-- The curve `γ` comes into the disc transversally at the time `a`. -/
def EntersTransversally (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (a : ℝ) : Prop :=
  ⟪γ a - c, deriv γ a⟫ < 0

/-- A point of the circles off a closed arc has a neighbourhood off it. -/
theorem eventually_not_onArc {i j : Fin n} {a b u : ℝ} (h : ¬ OnArc i a b j u) :
    ∀ᶠ v in 𝓝 u, ¬ OnArc i a b j v := by
  by_cases hij : j = i
  swap
  · exact .of_forall fun v hv => hij hv.1
  have hfin : {k : ℤ | ∃ v ∈ Icc (u - 1) (u + 1), v + k * (2 * Real.pi) ∈ Icc a b}.Finite := by
    refine (finite_Icc ⌊(a - u - 1) / (2 * Real.pi)⌋ ⌈(b - u + 1) / (2 * Real.pi)⌉).subset ?_
    rintro k ⟨v, hv, hk⟩
    refine ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩
    · have : (a - u - 1) / (2 * Real.pi) ≤ k := by
        rw [div_le_iff₀ (by positivity)]; linarith [hv.2, hk.1]
      exact lt_add_of_le_of_pos this zero_lt_one
    · have : (k : ℝ) ≤ (b - u + 1) / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]; linarith [hv.1, hk.2]
      linarith
  have hk : ∀ k ∈ {k : ℤ | ∃ v ∈ Icc (u - 1) (u + 1), v + k * (2 * Real.pi) ∈ Icc a b},
      ∀ᶠ v in 𝓝 u, v + k * (2 * Real.pi) ∉ Icc a b := fun k _ =>
    ((continuous_add_const ((k : ℝ) * (2 * Real.pi))).continuousAt (x := u)).eventually
      (isClosed_Icc.isOpen_compl.mem_nhds fun hk => h ⟨hij, k, hk⟩)
  filter_upwards [(eventually_all_finite hfin).2 hk,
    Icc_mem_nhds (show u - 1 < u from sub_lt_self _ zero_lt_one)
        (show u < u + 1 from lt_add_of_pos_right _
        zero_lt_one)] with v hv hv1
  rintro ⟨-, k, hvk⟩
  exact hv k ⟨v, hv1, hvk⟩ hvk

/-- A point on the circle on the way into a ball has a velocity that does not point outwards. -/
theorem inner_deriv_nonpos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    {r a δ : ℝ} (hγ : DifferentiableAt ℝ γ a)
    (hδ : 0 < δ) (hon : dist (γ a) c = r) (hin : ∀ u ∈ Ioc a (a + δ), dist (γ u) c ≤ r) :
    ⟪γ a - c, deriv γ a⟫ ≤ 0 := by
  have hd : HasDerivAt (fun u => ‖γ u - c‖ ^ 2) (2 * ⟪γ a - c, deriv γ a⟫) a :=
    (hγ.hasDerivAt.sub_const c).norm_sq
  have hev : ∀ᶠ u in 𝓝[>] a, slope (fun u => ‖γ u - c‖ ^ 2) a u ≤ 0 := by
    filter_upwards [Ioc_mem_nhdsGT (show a < a + δ by linarith)] with u hu
    rw [slope_def_field]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (sub_nonneg.2 hu.1.le)
    gcongr
    rw [← dist_eq_norm, ← dist_eq_norm, hon]
    exact hin u hu
  have ht : Tendsto (slope (fun u => ‖γ u - c‖ ^ 2) a) (𝓝[>] a)
      (𝓝 (2 * ⟪γ a - c, deriv γ a⟫)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono a fun u hu => ne_of_gt hu)
  have := le_of_tendsto ht hev
  linarith

/-- Near a simple point of a closed curve of a system there are only near parameters. -/
theorem exists_dist_le_imp_near {f : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ∀ j, Continuous
    (f j))
    (hper : ∀ j, Function.Periodic (f j) (2 * Real.pi)) {i : Fin n} {a δ : ℝ} (hδ : 0 < δ)
    (hsimple : ∀ j u, f j u = f i a → SameParam j i u a) :
    ∃ ρ > 0, ∀ j u, dist (f j u) (f i a) ≤ ρ →
      j = i ∧ ∃ k : ℤ, |u + k * (2 * Real.pi) - a| < δ := by
  have hK : ∀ j, IsCompact (Icc (a - Real.pi) (a + Real.pi) \
      {u | j = i ∧ ∃ k : ℤ, |u + k * (2 * Real.pi) - a| < δ}) := fun j => by
    refine isCompact_Icc.diff ?_
    by_cases hj : j = i
    · simp only [hj, true_and, ofPred_exists]
      exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
    · simp only [hj, false_and, ofPred_false, isOpen_empty]
  have hpos : ∀ j, ∃ ρ > 0, ∀ u ∈ Icc (a - Real.pi) (a + Real.pi) \
      {u | j = i ∧ ∃ k : ℤ, |u + k * (2 * Real.pi) - a| < δ}, ρ < dist (f j u) (f i a) := fun j => by
    have hp : ∀ u ∈ Icc (a - Real.pi) (a + Real.pi) \
        {u | j = i ∧ ∃ k : ℤ, |u + k * (2 * Real.pi) - a| < δ}, 0 < dist (f j u) (f i a) := by
      refine fun u hu => dist_pos.2 fun e => ?_
      obtain ⟨hj, k, hk⟩ := hsimple j u e
      refine hu.2 ⟨hj, -k, ?_⟩
      rw [show u + ((-k : ℤ) : ℝ) * (2 * Real.pi) - a = 0 by push_cast; linarith, abs_zero]
      exact hδ
    obtain ⟨c, hc0, hc'⟩ := (hK j).exists_forall_le'
      (((hc j).dist continuous_const).continuousOn) hp
    exact ⟨c / 2, div_pos hc0 zero_lt_two, fun u hu => by linarith [hc' u hu]⟩
  choose ρ hρ hρ' using hpos
  obtain ⟨ρ₀, hρ₀, hle⟩ : ∃ ρ₀ > 0, ∀ j, ρ₀ ≤ ρ j := by
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min ρ
    exact ⟨ρ j₀, hρ j₀, hj₀⟩
  refine ⟨ρ₀, hρ₀, fun j u hu => ?_⟩
  set m := toIcoDiv Real.two_pi_pos (a - Real.pi) u
  have hm : u + ((-m : ℤ) : ℝ) * (2 * Real.pi) ∈ Icc (a - Real.pi) (a + Real.pi) := by
    have h := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos (a - Real.pi) u
    rw [zsmul_eq_mul] at h
    push_cast
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_contra hnot
  have hnot' : u + ((-m : ℤ) : ℝ) * (2 * Real.pi) ∉
      {u | j = i ∧ ∃ k : ℤ, |u + k * (2 * Real.pi) - a| < δ} := by
    rintro ⟨hj, k, hk⟩
    refine hnot ⟨hj, k - m, ?_⟩
    convert hk using 2
    push_cast
    ring
  have h := hρ' j _ ⟨hm, hnot'⟩
  rw [(hper j).int_mul (-m) u] at h
  exact (hle j).not_gt (h.trans_le hu)

namespace IsArcPair

variable {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {I : κ → Fin n} {lo hi : κ → ℝ}
  (h : IsArcPair f c r I lo hi)

include h

/-- The end points are on the circle. -/
theorem dist_lo (e : Fin 2) (q : κ) : dist (f e (I q) (lo q)) c = r := by
  refine le_antisymm ((h.closed_iff e _ _).2
    ⟨q, Diagram.PlaneDiagram.onArc_of_mem ⟨le_rfl, (h.lt q).le⟩⟩)
    (not_lt.1 fun hlt => ?_)
  obtain ⟨q', hq'⟩ := (h.open_iff e _ _).1 hlt
  obtain rfl := h.disjoint q' q _ _ hq'.onArc
    (Diagram.PlaneDiagram.onArc_of_mem ⟨le_rfl, (h.lt q).le⟩)
  exact Diagram.PlaneDiagram.not_inArc_left (h.short q') hq'

/-- The two systems agree at the beginnings of the arcs. -/
theorem apply_lo (e : Fin 2) (q : κ) : f e (I q) (lo q) = f 0 (I q) (lo q) := by
  fin_cases e
  · rfl
  · exact (h.agree _ _ fun hin => ((h.open_iff 0 _ _).2 hin).ne (h.dist_lo 0 q)).symm

/-- Shortly before an arc the curves are outside, shortly after its beginning inside. -/
theorem exists_side [Finite κ] (q : κ) : ∃ δ > 0, (∀ u ∈ Ico (lo q - δ) (lo q),
    ¬ OnArcs I lo hi (I q) u) ∧ lo q + δ < hi q ∧ hi q + δ < lo q + 2 * Real.pi := by
  have h1 : ∀ᶠ u in 𝓝 (lo q), ∀ q', q' ≠ q → ¬ OnArc (I q') (lo q') (hi q') (I q) u := by
    refine eventually_all.2 fun q' => ?_
    by_cases hq' : q' = q
    · exact .of_forall fun u h0 => absurd hq' h0
    · filter_upwards [eventually_not_onArc fun h0 => hq' (h.disjoint q' q _ _ h0
        (Diagram.PlaneDiagram.onArc_of_mem ⟨le_rfl, (h.lt q).le⟩))] with u hu _ using hu
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
  have hpos : 0 < min (hi q - lo q) (lo q + 2 * Real.pi - hi q) :=
    lt_min (sub_pos.2 (h.lt q)) (sub_pos.2 (h.short q))
  refine ⟨min (d / 2) (min (hi q - lo q) (lo q + 2 * Real.pi - hi q) / 2),
    lt_min (by linarith) (div_pos hpos zero_lt_two), ?_, ?_, ?_⟩
  · rintro u ⟨hu1, hu2⟩ ⟨q', hon⟩
    set δ := min (d / 2) (min (hi q - lo q) (lo q + 2 * Real.pi - hi q) / 2)
    have hδd : δ ≤ d / 2 := min_le_left _ _
    have hδs : δ ≤ (lo q + 2 * Real.pi - hi q) / 2 := by
      linarith [min_le_right (d / 2) (min (hi q - lo q) (lo q + 2 * Real.pi - hi q) / 2),
        min_le_right (hi q - lo q) (lo q + 2 * Real.pi - hi q)]
    by_cases hq' : q' = q
    · obtain ⟨-, k, hk1, hk2⟩ := hon
      rw [hq'] at hk1 hk2
      rcases le_or_gt k 0 with hk | hk
      · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) (by positivity)
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith [Real.pi_pos, h.short q]
    · refine hd' ?_ q' hq' hon
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  all_goals
    linarith [min_le_right (d / 2) (min (hi q - lo q) (lo q + 2 * Real.pi - hi q) / 2),
      min_le_left (hi q - lo q) (lo q + 2 * Real.pi - hi q),
      min_le_right (hi q - lo q) (lo q + 2 * Real.pi - hi q)]

/-- At the beginning of an arc both systems have one velocity. -/
theorem deriv_lo [Finite κ] (e : Fin 2) (q : κ) :
    deriv (f e (I q)) (lo q) = deriv (f 0 (I q)) (lo q) := by
  obtain ⟨δ, hδ, hout, -, -⟩ := h.exists_side q
  have heq : EqOn (f e (I q)) (f 0 (I q)) (Icc (lo q - δ) (lo q)) := fun u hu => by
    rcases eq_or_lt_of_le hu.2 with e' | hlt
    · rw [e']; exact h.apply_lo e q
    · fin_cases e
      · rfl
      · refine (h.agree _ _ fun hin => hout u ⟨hu.1, hlt⟩ ?_).symm
        obtain ⟨q', hq'⟩ := hin
        exact ⟨q', hq'.onArc⟩
  have hu := uniqueDiffOn_Icc (show lo q - δ < lo q from sub_lt_self _ hδ) (lo q)
      ⟨sub_le_self _ hδ.le, le_rfl⟩
  have hd : ∀ e, derivWithin (f e (I q)) (Icc (lo q - δ) (lo q)) (lo q) =
      deriv (f e (I q)) (lo q) := fun e =>
    ((h.contDiff e _).differentiable (by simp) _).derivWithin hu
  rw [← hd e, ← hd 0]
  exact derivWithin_congr heq (heq ⟨by linarith, le_rfl⟩)

/-- The systems run backwards. -/
theorem neg : IsArcPair (fun e j u => f e j (-u)) c r I (fun q => -hi q) fun q => -lo q where
  contDiff e i := (h.contDiff e i).comp contDiff_neg
  periodic e i u := by
    show f e i (-(u + 2 * Real.pi)) = f e i (-u)
    rw [neg_add, ← sub_eq_add_neg, (h.periodic e i).sub_eq]
  deriv_ne e i u := by
    rw [deriv_comp_neg]
    exact neg_ne_zero.2 (h.deriv_ne e i _)
  pos := h.pos
  lt q := neg_lt_neg (h.lt q)
  short q := by linarith [h.short q]
  closed_iff e j u := (h.closed_iff e j (-u)).trans
    (exists_congr fun q => Diagram.PlaneDiagram.onArc_neg.symm)
  open_iff e j u := (h.open_iff e j (-u)).trans
    (exists_congr fun q => Diagram.PlaneDiagram.inArc_neg.symm)
  agree j u hu := h.agree j (-u) fun ⟨q, hq⟩ => hu ⟨q, Diagram.PlaneDiagram.inArc_neg.2 hq⟩
  lo_simple q e j u hu := by
    obtain ⟨hj, k, hk⟩ := h.hi_simple q e j (-u) (by simpa using hu)
    exact ⟨hj, -k, by push_cast; linarith⟩
  hi_simple q e j u hu := by
    obtain ⟨hj, k, hk⟩ := h.lo_simple q e j (-u) (by simpa using hu)
    exact ⟨hj, -k, by push_cast; linarith⟩
  disjoint q q' j u h1 h2 := h.disjoint q q' j (-u) (Diagram.PlaneDiagram.onArc_neg.1 h1)
    (Diagram.PlaneDiagram.onArc_neg.1 h2)

end IsArcPair

end FloerLinks.MoveStep

end
