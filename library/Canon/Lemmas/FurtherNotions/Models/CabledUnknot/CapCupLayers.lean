/-
The cobordism that caps a pair of parallels off and bears it anew, continued by strands.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.Stretch
import Canon.Models.StatementNotions.Shapes.LayerDiagrams
import Canon.Models.StatementNotions.Torus.Factors

/-!
# The cobordism `⌣ ∘ ⌢` between identity layers

Near both spheres the arcs of the cobordism stand still over the two places of the pair.  So the
cobordism may be scaled and continued by constant strands at both ends.

## Main results

* `StatementNotions.ofCurves_capCup_straight`: the ends are straight.
* `StatementNotions.exists_capCupLayer`: the cobordism continued.
-/

open scoped Manifold ContDiff Topology
open Lasagna Lasagna.Shape Metric Set

noncomputable section

namespace StatementNotions

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- A curve which stands over the places of two new strands near its ends sweeps them there. -/
theorem arc_eq_pairStrands_union {M : ℝ → ℝ × ℂ} {J : Set ℝ} {a : Bool → Strand (addPair k i)}
    {I : Bool → Set ℝ} {I' : Set ℝ} (hI : Icc (0 : ℝ) 1 = I false ∪ (I' ∪ I true))
    (ha : ∀ e, (a e).1 = i)
    (hnew : ∀ b, (∃ e, a e = b) ↔ b = Strand.newPos k i ∨ b = Strand.newNeg k i)
    (hM : ∀ e, ∀ u ∈ I e, (M u).2 = (a e).point ∧
      ∃ x, 0 < (a e).direction * x ∧ deriv M u = (x, 0))
    (hJ : ∀ e, (fun u => (M u).1) '' I e = J) :
    arc i M (Icc 0 1) = pairStrands k i J ∪ arc i M I' := by
  have hdir := fun e => direction_mul_self (a e)
  ext q
  constructor
  · rintro ⟨u, hu, c, hc, rfl⟩
    obtain ⟨e, hue⟩ | hu' : (∃ e, u ∈ I e) ∨ u ∈ I' := by
      rcases hI.le hu with h | h | h
      exacts [.inl ⟨_, h⟩, .inr h, .inl ⟨_, h⟩]
    · obtain ⟨h1, x, hx, h2⟩ := hM e u hue
      refine .inl ⟨a e, (hnew _).1 ⟨e, rfl⟩, (M u).1, (hJ e).le ⟨u, hue, rfl⟩,
        c * ((a e).direction * x), mul_pos hc hx, ?_⟩
      rw [ha, ← h1, h2, show c * ((a e).direction * x) * (a e).direction =
        c * (((a e).direction * (a e).direction) * x) by ring, hdir, one_mul]
      simp
    · exact .inr ⟨u, hu', c, hc, rfl⟩
  · rintro (⟨b, hb, ρ, hρ, s, hs, rfl⟩ | ⟨u, hu, c, hc, rfl⟩)
    · obtain ⟨e, rfl⟩ := (hnew b).2 hb
      obtain ⟨u, hu, rfl⟩ := (hJ e).ge hρ
      obtain ⟨h1, x, hx, h2⟩ := hM e u hu
      refine ⟨u, hI.ge (by cases e; exacts [.inl hu, .inr (.inr hu)]),
        s / ((a e).direction * x), div_pos hs hx, ?_⟩
      have hx0 : x ≠ 0 := right_ne_zero_of_mul hx.ne'
      have hd0 := (a e).direction_ne_zero
      rw [ha, ← h1, h2]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk.injEq, true_and, and_true]
      field_simp
      rw [sq, hdir]
    · exact ⟨u, hI.ge (.inr (.inl hu)), c, hc, rfl⟩

/-- Near its ends the arc of the pair stands still. -/
theorem pairArc_rest {u : ℝ} :
    (u < 1 / 3 → pairArc k i u = (Strand.newPos k i).point ∧ deriv (pairArc k i) u = 0) ∧
      (2 / 3 < u → pairArc k i u = (Strand.newNeg k i).point ∧ deriv (pairArc k i) u = 0) := by
  have h0 : ∀ v < (1 / 3 : ℝ), pairArc k i v = (Strand.newPos k i).point := fun v hv => by
    rw [pairArc, Real.smoothTransition.zero_of_nonpos (by linarith), (bornArc_ends k i).1]
  have h1 : ∀ v > (2 / 3 : ℝ), pairArc k i v = (Strand.newNeg k i).point := fun v hv => by
    rw [pairArc, Real.smoothTransition.one_of_one_le (by linarith), (bornArc_ends k i).2]
  constructor <;> intro hu
  · refine ⟨h0 u hu, (Filter.EventuallyEq.deriv_eq (f := fun _ => (Strand.newPos k i).point)
      ?_).trans (deriv_const _ _)⟩
    filter_upwards [Iio_mem_nhds hu] with v hv using h0 v hv
  · refine ⟨h1 u hu, (Filter.EventuallyEq.deriv_eq (f := fun _ => (Strand.newNeg k i).point)
      ?_).trans (deriv_const _ _)⟩
    filter_upwards [Ioi_mem_nhds hu] with v hv using h1 v hv

/-- The values of the sine over the ends of the half period. -/
theorem image_sin_ends :
    (fun u : ℝ => Real.sin (Real.pi * u)) '' Icc 0 (1 / 6) = Icc 0 (1 / 2) ∧
      (fun u : ℝ => Real.sin (Real.pi * u)) '' Icc (5 / 6) 1 = Icc 0 (1 / 2) := by
  have h6 : Real.sin (Real.pi * (1 / 6)) = 1 / 2 := by
    rw [mul_one_div, Real.sin_pi_div_six]
  have h1 : (fun u : ℝ => Real.sin (Real.pi * u)) '' Icc 0 (1 / 6) = Icc 0 (1 / 2) := by
    have := ContinuousOn.image_Icc_of_monotoneOn (a := (0 : ℝ)) (b := 1 / 6)
      (f := fun u : ℝ => Real.sin (Real.pi * u)) (by norm_num) (by fun_prop) fun u hu v hv huv =>
        Real.strictMonoOn_sin.monotoneOn ⟨by nlinarith [Real.pi_pos, hu.1], by
          nlinarith [Real.pi_pos, hu.2]⟩ ⟨by nlinarith [Real.pi_pos, hv.1], by
          nlinarith [Real.pi_pos, hv.2]⟩ (by nlinarith [Real.pi_pos])
    simp only [h6, mul_zero, Real.sin_zero] at this
    exact this
  refine ⟨h1, ?_⟩
  have e : (fun u : ℝ => Real.sin (Real.pi * u)) =
      (fun u : ℝ => Real.sin (Real.pi * u)) ∘ fun u => 1 - u := by
    funext u
    simp [mul_sub, Real.sin_pi_sub]
  rw [e, image_comp, image_const_sub_Icc]
  norm_num
  simpa using h1

/-- Between the ends the sine is at least one half. -/
theorem half_le_sin {u : ℝ} (hu : u ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    1 / 2 ≤ Real.sin (Real.pi * u) := by
  have h : ∀ v ∈ Icc (1 / 6 : ℝ) (1 / 2), 1 / 2 ≤ Real.sin (Real.pi * v) := fun v hv => by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos, hv.1], by nlinarith [Real.pi_pos, hv.2]⟩
      (by nlinarith [Real.pi_pos, hv.1])
  rcases le_total u (1 / 2) with h' | h'
  · exact h u ⟨hu.1, h'⟩
  · have := h (1 - u) ⟨by linarith [hu.2], by linarith⟩
    rwa [mul_sub, mul_one, Real.sin_pi_sub] at this

/-- **The ends of the cobordism are straight.** -/
theorem ofCurves_capCup_straight :
    ofCurves (capCupComp k i) (capCupCurve k i) =
      strands (addPair k i) (constPath _) (Icc (1 / 2) (9 / 16)) ∪
        ((strands k (constPath k) (Icc (9 / 16) (7 / 8)) ∪
          (arc i (capCupCurve k i (.inr false)) (Icc (1 / 6) (5 / 6)) ∪
            arc i (bornBack k i) (Icc (1 / 6) (5 / 6)))) ∪
          strands (addPair k i) (constPath _) (Icc (7 / 8) 1)) := by
  have hI : Icc (0 : ℝ) 1 = Icc 0 (1 / 6) ∪ (Icc (1 / 6) (5 / 6) ∪ Icc (5 / 6) 1) := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  obtain ⟨hs0, hs1⟩ := image_sin_ends
  have hcos0 : ∀ u ∈ Icc (0 : ℝ) (1 / 6), 0 < Real.cos (Real.pi * u) := fun u hu =>
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
  have hcos1 : ∀ u ∈ Icc (5 / 6 : ℝ) 1, Real.cos (Real.pi * u) < 0 := fun u hu =>
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hu.2])
  have h1 := arc_eq_pairStrands_union k i (M := capCupCurve k i (.inr false))
    (J := Icc (1 / 2) (9 / 16)) (a := fun e => cond e (Strand.newNeg k i) (Strand.newPos k i))
    (I := fun e => cond e (Icc (5 / 6) 1) (Icc 0 (1 / 6))) (I' := Icc (1 / 6) (5 / 6)) hI
    (fun e => by cases e <;> rfl) (fun b => by simp [eq_comm]) (fun e u hu => ?_) fun e => ?_
  · have h2 := arc_eq_pairStrands_union k i (M := bornBack k i)
      (J := Icc (7 / 8) 1) (a := fun e => cond e (Strand.newPos k i) (Strand.newNeg k i))
      (I := fun e => cond e (Icc (5 / 6) 1) (Icc 0 (1 / 6))) (I' := Icc (1 / 6) (5 / 6)) hI
      (fun e => by cases e <;> rfl) (fun b => by simp [eq_comm, or_comm]) (fun e u hu => ?_)
      fun e => ?_
    · rw [ofCurves_capCup, h1, h2, strands_addPair, strands_addPair,
        ← strands_Icc_union k (show (1 / 2 : ℝ) ≤ 9 / 16 by norm_num)
          (show (9 / 16 : ℝ) ≤ 1 by norm_num),
        ← strands_Icc_union k (show (9 / 16 : ℝ) ≤ 7 / 8 by norm_num)
          (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
      ac_rfl
    · have hd := (hasDerivAt_capCupCurve k i (.inr true) u).deriv
      have hc : Real.cos (Real.pi * (1 - u)) = -Real.cos (Real.pi * u) := by
        rw [mul_sub, mul_one, Real.cos_pi_sub]
      have hπ := Real.pi_pos
      cases e
      · obtain ⟨e1, e2⟩ := (pairArc_rest k i (u := 1 - u)).2 (by linarith [hu.2])
        refine ⟨e1, _, ?_, hd.trans (Prod.ext rfl (by simp [e2]))⟩
        rw [hc]
        simp only [cond_false, (Strand.direction_new k i).2]
        nlinarith [hcos0 u hu]
      · obtain ⟨e1, e2⟩ := (pairArc_rest k i (u := 1 - u)).1 (by linarith [hu.1])
        refine ⟨e1, _, ?_, hd.trans (Prod.ext rfl (by simp [e2]))⟩
        rw [hc]
        simp only [cond_true, (Strand.direction_new k i).1]
        nlinarith [hcos1 u hu]
    · have h : (fun u => (bornBack k i u).1) =
          (fun s => 1 - 1 / 4 * s) ∘ fun u => Real.sin (Real.pi * u) := funext fun u => by
        simp only [bornBack, bornRadius, Function.comp, mul_sub, mul_one, Real.sin_pi_sub]
        ring
      have hb : (fun s : ℝ => 1 - 1 / 4 * s) '' Icc 0 (1 / 2) = Icc (7 / 8) 1 := by
        rw [← Function.comp_def (fun s : ℝ => 1 - s), image_comp,
          image_mul_left_Icc (by norm_num) (by norm_num), image_const_sub_Icc]
        norm_num
      rw [h, image_comp]
      cases e
      exacts [(congrArg _ hs0).trans hb, (congrArg _ hs1).trans hb]
  · have hd := (hasDerivAt_capCupCurve k i (.inr false) u).deriv
    have hπ := Real.pi_pos
    cases e
    · obtain ⟨e1, e2⟩ := (pairArc_rest k i (u := u)).1 (by linarith [hu.2])
      refine ⟨e1, _, ?_, hd.trans (Prod.ext rfl e2)⟩
      simp only [cond_false, (Strand.direction_new k i).1]
      nlinarith [hcos0 u hu]
    · obtain ⟨e1, e2⟩ := (pairArc_rest k i (u := u)).2 (by linarith [hu.1])
      refine ⟨e1, _, ?_, hd.trans (Prod.ext rfl e2)⟩
      simp only [cond_true, (Strand.direction_new k i).2]
      nlinarith [hcos1 u hu]
  · have h : (fun u => (capCupCurve k i (.inr false) u).1) =
        (fun s => 1 / 2 + 1 / 8 * s) ∘ fun u => Real.sin (Real.pi * u) := funext fun u => by
      simp only [capCupCurve, cappedRadius, Function.comp]
      ring
    have hb : (fun s : ℝ => 1 / 2 + 1 / 8 * s) '' Icc 0 (1 / 2) = Icc (1 / 2) (9 / 16) := by
      rw [← Function.comp_def (fun s : ℝ => 1 / 2 + s), image_comp,
        image_mul_left_Icc (by norm_num) (by norm_num), image_const_add_Icc]
      norm_num
    rw [h, image_comp]
    cases e
    exacts [(congrArg _ hs0).trans hb, (congrArg _ hs1).trans hb]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The cobordism `⌣ ∘ ⌢` continued** by constant strands at both ends, and scaled. -/
theorem exists_capCupLayer {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c / 2) (hc1 : c ≤ 1)
    (T : Knot.Tube L) :
    ∃ E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i)),
      (∀ q, (E.ball ()).toFun q = r • q) ∧ E.surface.HasShape T
        (strands (addPair k i) (constPath _) (Icc c 1) ∪
          (scale c (ofCurves (capCupComp k i) (capCupCurve k i)) ∪
            strands (addPair k i) (constPath _) (Icc r (c / 2)))) := by
  refine (isProfile_capCup k i).exists_continued (a := 9 / 16) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num) ?_ (ofCurves_capCup_straight k i) hr hrc hc1 T
  rintro _ (⟨a, ρ, hρ, s, hs, rfl⟩ | ⟨u, hu, s, hs, rfl⟩ | ⟨u, hu, s, hs, rfl⟩)
  · exact hρ
  · have h1 := half_le_sin hu
    have h2 := Real.sin_le_one (Real.pi * u)
    simp only [capCupCurve, cappedRadius, mem_Icc]
    constructor <;> linarith
  · have h1 := half_le_sin hu
    have h2 := Real.sin_le_one (Real.pi * u)
    simp only [bornBack, bornRadius, mem_Icc, mul_sub, mul_one, Real.sin_pi_sub]
    constructor <;> linarith

end StatementNotions

end
