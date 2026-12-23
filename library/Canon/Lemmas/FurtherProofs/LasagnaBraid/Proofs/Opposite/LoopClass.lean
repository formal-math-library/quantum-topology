/-
The class of a loop round the feet of a cap.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.Loop
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.Fit
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.Negative

/-!
# The loop as a full turn

Let the innermost strand directed against the component run along the loop.  Its way back may be
pressed through its own place, which makes it two loops.  The second stays among the strands
directed against the component, so it acts as the identity when their full turns do.  The first
goes once round the innermost strand directed like the component, with the difference of the two
always on one side with that of their full turn, so it has the class of the full turn.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.pressedLoop`: the loop with its way back pressed down.
* `FurtherProofs.LasagnaBraid.Opposite.classMap_loop_eq_neighbourTwist`: the map of the loop.
-/

open Metric Set Function
open Lasagna
open scoped unitInterval

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {l : Fin m}

/-- Where the way back is pressed down. -/
def pressing (u : ℝ) : ℝ :=
  Real.smoothTransition (6 * u - 2) * Real.smoothTransition (4 - 6 * u)

/-- The loop with its imaginary part multiplied by `1 - s` in the middle of its way back. -/
def pressedLoop (X ν δ₀ s u : ℝ) : ℂ :=
  ⟨loopRe X (11 / 20) u, (1 - s * pressing u) *
    (loopPlace X (11 / 20) (fun x => δ₀ * bottomArc ν x) (5 * δ₀) u).im⟩

/-- The pressing is one only at the middle and stops outside the middle third. -/
theorem pressing_mem (u : ℝ) :
    pressing u ∈ Icc (0 : ℝ) 1 ∧ (pressing u = 1 → u = 1 / 2) ∧ (u ≤ 1 / 3 → pressing u = 0) ∧
      (2 / 3 ≤ u → pressing u = 0) := by
  have a := Real.smoothTransition.nonneg (6 * u - 2)
  have b := Real.smoothTransition.le_one (6 * u - 2)
  have c := Real.smoothTransition.nonneg (4 - 6 * u)
  have d := Real.smoothTransition.le_one (4 - 6 * u)
  refine ⟨⟨mul_nonneg a c, mul_le_one₀ b c d⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy u (1 / 2) with g | g | g
    · have := Real.smoothTransition.lt_one_of_lt_one (show 6 * u - 2 < 1 by linarith)
      simp only [pressing] at h
      nlinarith
    · exact g
    · have := Real.smoothTransition.lt_one_of_lt_one (show 4 - 6 * u < 1 by linarith)
      simp only [pressing] at h
      nlinarith
  · rw [pressing, Real.smoothTransition.zero_of_nonpos (show 6 * u - 2 ≤ 0 by linarith), zero_mul]
  · rw [pressing, Real.smoothTransition.zero_of_nonpos (show 4 - 6 * u ≤ 0 by linarith), mul_zero]

/-- The pressed loop depends continuously on stage and time. -/
theorem continuous_pressedLoop (X ν δ₀ : ℝ) :
    Continuous fun q : ℝ × ℝ => pressedLoop X ν δ₀ q.1 q.2 := by
  have hx := (contDiff_loopRe X (11 / 20)).continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have hp : Continuous fun q : ℝ × ℝ => pressing q.2 :=
    (Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_snd).sub
      continuous_const)).mul (Real.smoothTransition.continuous.comp
        (continuous_const.sub (continuous_const.mul continuous_snd)))
  have hy : Continuous fun q : ℝ × ℝ =>
      (loopPlace X (11 / 20) (fun x => δ₀ * bottomArc ν x) (5 * δ₀) q.2).im :=
    (continuous_const.mul ((continuous_bottomArc ν).comp hx)).add
      (continuous_const.mul (contDiff_loopRise.continuous.comp continuous_snd))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (hx.prodMk ((continuous_const.sub (continuous_fst.mul hp)).mul hy))

/-- The pressed loop starts and stops at `-1/2`, and at the last stage passes it. -/
theorem pressedLoop_ends (X ν δ₀ s : ℝ) :
    pressedLoop X ν δ₀ s 0 = -(1 / 2) ∧ pressedLoop X ν δ₀ s 1 = -(1 / 2) ∧
      pressedLoop X ν δ₀ 1 (1 / 2) = -(1 / 2) := by
  have key : ∀ u : ℝ, u ≤ 0 ∨ 1 ≤ u → pressedLoop X ν δ₀ s u = -(1 / 2) := fun u hu => by
    have h := loopPlace_of_le (X₁ := X) (X₂ := 11 / 20) (Q := fun x => δ₀ * bottomArc ν x)
      (by simp [bottomArc]) (5 * δ₀) hu
    have hre : loopRe X (11 / 20) u = -(1 / 2) := by simpa [loopPlace] using congrArg Complex.re h
    apply Complex.ext <;> simp only [pressedLoop, hre, congrArg Complex.im h] <;> norm_num
  refine ⟨key 0 (.inl le_rfl), key 1 (.inr le_rfl), ?_⟩
  have h : pressing (1 / 2) = 1 := by
    rw [pressing, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  have hre : loopRe X (11 / 20) (1 / 2) = -(1 / 2) := by
    have o : ∀ j : ℕ, j ≤ 2 → leg j (1 / 2) = 1 := fun j hj => leg_eq_one (by
      have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      linarith)
    have z : ∀ j : ℕ, 3 ≤ j → leg j (1 / 2) = 0 := fun j hj => leg_eq_zero (by
      have : (3 : ℝ) ≤ j := by exact_mod_cast hj
      linarith)
    rw [loopRe, o 0 (by norm_num), o 2 le_rfl, z 3 le_rfl, z 5 (by norm_num)]
    ring
  apply Complex.ext <;> simp only [pressedLoop, hre, h] <;> norm_num

/-- The strands of a component apart from the two innermost. -/
theorem re_other {hp : 0 < k.1 l} {hn : 0 < k.2 l} {c : Strand k} (hc : c.1 = l)
    (ha : c ≠ innerNeg hn) :
    c.point.re < -(1 / 2) ∨ (c = innerPos hp ∧ c.point.re = 1 / 2) ∨ 11 / 20 < c.point.re := by
  rcases eq_or_ne c (innerPos hp) with rfl | hne
  · exact .inr (.inl ⟨rfl, by rw [point_innerPos, Complex.ofReal_re]⟩)
  rcases others_re hp hn hc hne with h | h
  · exact .inr (.inr h)
  · refine .inl (lt_of_le_of_ne h.2 fun e => ha (Strand.point_injective hc ?_))
    rw [point_innerNeg, ← Strand.ofReal_re_point, e]

variable (hp : 0 < k.1 l) (hn : 0 < k.2 l) {X ν δ₀ : ℝ}

/-- The sizes of a loop round the feet that keeps off the other strands. -/
structure FootSizes (k : (Fin m → ℕ) × (Fin m → ℕ)) (l : Fin m) (X ν δ₀ : ℝ) : Prop where
  /-- The left end is in the disc. -/
  left_mem : X ∈ Ioo (-1 : ℝ) (-(11 / 20))
  /-- The root is among the strands against the component. -/
  root_mem : ν ∈ Ioo (-1 : ℝ) (-(1 / 2))
  /-- The multiple is small. -/
  scale_mem : δ₀ ∈ Ioc (0 : ℝ) ((1 - X ^ 2) / 8)
  /-- No strand is at the left end or at the root. -/
  avoid : ∀ c : Strand k, c.1 = l → c.point.re ≠ X ∧ c.point.re ≠ ν

variable (hs : FootSizes k l X ν δ₀)
include hs

/-- The pressed loop stays in the disc, between the ends of the loop. -/
theorem pressedLoop_mem {s u : ℝ} (h0 : s ∈ Icc (0 : ℝ) 1) :
    ‖pressedLoop X ν δ₀ s u‖ < 1 ∧
      (pressedLoop X ν δ₀ s u).re ∈ Icc X (11 / 20) := by
  obtain ⟨hX, hX'⟩ := hs.left_mem
  obtain ⟨hδ, hδ'⟩ := hs.scale_mem
  obtain ⟨hx, -⟩ := loop_cases (X₁ := X) (X₂ := 11 / 20) (by linarith) (by norm_num) u
  refine ⟨?_, hx⟩
  set x := loopRe X (11 / 20) u
  have hb := abs_bottomArc_le (ν := ν) (x := x) ⟨hs.root_mem.1.le, by linarith [hs.root_mem.2]⟩
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨r0, r1⟩ := loopRise_mem u
  obtain ⟨⟨p0, p1⟩, -⟩ := pressing_mem u
  set y := δ₀ * bottomArc ν x + 5 * δ₀ * loopRise u
  have hy : |(1 - s * pressing u) * y| ≤ 8 * δ₀ := by
    rw [abs_mul]
    have h1 : |1 - s * pressing u| ≤ 1 := abs_le.2 ⟨by nlinarith [h0.1, h0.2], by nlinarith [h0.1]⟩
    have h2 : |y| ≤ 8 * δ₀ := abs_le.2 ⟨by nlinarith [abs_le.1 hb], by nlinarith [abs_le.1 hb]⟩
    calc |1 - s * pressing u| * |y| ≤ 1 * (8 * δ₀) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 8 * δ₀ := one_mul _
  have hx2 : x ^ 2 ≤ X ^ 2 := by nlinarith [hx.1, hx.2]
  have hX2 : X ^ 2 < 1 := by nlinarith
  rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
  show x * x + (1 - s * pressing u) * y * ((1 - s * pressing u) * y) < 1 ^ 2
  have hy2 : ((1 - s * pressing u) * y) ^ 2 ≤ (1 - X ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy.trans (by linarith)) 2
  have hX0 : 0 < X ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hX2) hX0]

include hp in
/-- The pressed loop meets no other strand. -/
theorem pressedLoop_ne {c : Strand k} (hc : c.1 = l) (ha : c ≠ innerNeg hn) {s : ℝ}
    (h0 : s ∈ Icc (0 : ℝ) 1) (u : ℝ) : pressedLoop X ν δ₀ s u ≠ c.point := by
  intro e
  obtain ⟨hX, hX'⟩ := hs.left_mem
  obtain ⟨hδ, -⟩ := hs.scale_mem
  have him : c.point.im = 0 := by rw [← Strand.ofReal_re_point, Complex.ofReal_im]
  obtain ⟨hne1, hne2⟩ := hs.avoid c hc
  have hre := re_other (hp := hp) hc ha
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [pressedLoop] at e1 e2
  rw [him, mul_eq_zero] at e2
  obtain ⟨⟨p0, p1⟩, pu, -⟩ := pressing_mem u
  rcases e2 with g | g
  · have : pressing u = 1 := by nlinarith [h0.1, h0.2]
    rw [pu this] at e1
    have hh : loopRe X (11 / 20) (1 / 2) = -(1 / 2) := by
      simpa [pressedLoop] using congrArg Complex.re (pressedLoop_ends X ν δ₀ 1).2.2
    rcases hre with h | ⟨-, h⟩ | h <;> linarith
  · have e' : loopPlace X (11 / 20) (fun x => δ₀ * bottomArc ν x) (5 * δ₀) u = c.point :=
      Complex.ext e1 (g.trans him.symm)
    obtain ⟨hm, hc'⟩ := loopPlace_cases (by linarith) (by norm_num) e'
    have hlt : c.point.re ∈ Ioo X (11 / 20) := by
      refine ⟨lt_of_le_of_ne hm.1 hne1.symm, lt_of_le_of_ne hm.2 fun h => ?_⟩
      rcases hre with g' | ⟨-, g'⟩ | g' <;> linarith
    have hb : bottomArc ν c.point.re ≠ 0 := by
      refine mul_ne_zero (fun h => ?_) (sub_ne_zero.2 hne2.symm)
      rcases hre with g' | ⟨-, g'⟩ | g' <;> linarith
    have hb3 := abs_le.1 (abs_bottomArc_le (ν := ν) (x := c.point.re)
      ⟨hs.root_mem.1.le, by linarith [hs.root_mem.2]⟩ ⟨by linarith [hlt.1], by linarith [hlt.2]⟩)
    rcases hc' hlt with g' | g' <;> rw [him] at g'
    · exact mul_ne_zero hδ.ne' hb g'.symm
    · nlinarith

omit hs in
/-- Moving one strand off the others gives a configuration. -/
theorem update_point_mem {a : Strand k} {z : ℂ} (h : ‖z‖ < 1)
    (hne : ∀ c : Strand k, c.1 = a.1 → c ≠ a → z ≠ c.point) :
    update Strand.point a z ∈ strandConfigurations k := by
  refine ⟨fun c => ?_, fun c c' hcc e => ?_⟩
  · show ‖update Strand.point a z c‖ < 1
    rcases eq_or_ne c a with rfl | hc
    · rwa [update_self]
    · rw [update_of_ne hc]
      exact norm_point_lt_one c
  · change update Strand.point a z c = update Strand.point a z c' at e
    rcases eq_or_ne c a with hca | hc <;> rcases eq_or_ne c' a with hca' | hc'
    · exact hca.trans hca'.symm
    · rw [hca, update_self, update_of_ne hc'] at e
      exact absurd e (hne c' (hcc.symm.trans (congrArg _ hca)) hc')
    · rw [hca', update_self, update_of_ne hc] at e
      exact absurd e.symm (hne c (hcc.trans (congrArg _ hca')) hc)
    · rw [update_of_ne hc, update_of_ne hc'] at e
      exact Strand.point_injective hcc e

/-- The configuration at the stage `s` and the time `u` of the loop. -/
def pressedConf (s : unitInterval) (u : ℝ) : strandConfigurations k :=
  ⟨update Strand.point (innerNeg hn) (pressedLoop X ν δ₀ s u),
    update_point_mem (pressedLoop_mem hs s.2).1 fun _ hc hne => pressedLoop_ne hp hn hs hc hne s.2 u⟩

/-- With the moving strand at `-1/2` all strands are in place. -/
theorem pressedConf_eq_one {s : unitInterval} {u : ℝ}
    (h : pressedLoop X ν δ₀ s u = -(1 / 2)) :
    pressedConf hp hn hs s u = (1 : CablePerm k).conf := by
  refine Subtype.ext (funext fun c => ?_)
  show update Strand.point (innerNeg hn) _ c = ((1 : CablePerm k).onStrands c).point
  rw [CablePerm.onStrands_one, h, update_apply]
  split_ifs with e
  · rw [e, point_innerNeg]; push_cast; ring
  · rfl

/-- The configurations depend continuously on stage and time. -/
theorem continuous_pressedConf :
    Continuous fun q : unitInterval × ℝ => pressedConf hp hn hs q.1 q.2 :=
  Continuous.subtype_mk (continuous_const.update (innerNeg hn)
    ((continuous_pressedLoop X ν δ₀).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))) _

/-- The loop at the stage `s`. -/
def pressedPath (s : unitInterval) : Path (1 : CablePerm k).conf (1 : CablePerm k).conf where
  toFun u := pressedConf hp hn hs s u
  continuous_toFun := (continuous_pressedConf hp hn hs).comp
    (continuous_const.prodMk continuous_subtype_val)
  source' := pressedConf_eq_one hp hn hs (pressedLoop_ends X ν δ₀ s).1
  target' := pressedConf_eq_one hp hn hs (pressedLoop_ends X ν δ₀ s).2.1

/-- The first half of the pressed loop. -/
def firstHalf : Path (1 : CablePerm k).conf (1 : CablePerm k).conf where
  toFun v := pressedConf hp hn hs 1 ((v : ℝ) / 2)
  continuous_toFun := (continuous_pressedConf hp hn hs).comp
    (f := fun v : unitInterval => ((1 : unitInterval), (v : ℝ) / 2))
    (continuous_const.prodMk (continuous_subtype_val.div_const 2))
  source' := pressedConf_eq_one hp hn hs (s := 1) (u := ((0 : unitInterval) : ℝ) / 2)
    (by simpa using (pressedLoop_ends X ν δ₀ 1).1)
  target' := pressedConf_eq_one hp hn hs (s := 1) (u := ((1 : unitInterval) : ℝ) / 2)
    (by simpa using (pressedLoop_ends X ν δ₀ 1).2.2)

/-- The second half of the pressed loop. -/
def secondHalf : Path (1 : CablePerm k).conf (1 : CablePerm k).conf where
  toFun v := pressedConf hp hn hs 1 ((1 + (v : ℝ)) / 2)
  continuous_toFun := (continuous_pressedConf hp hn hs).comp
    (f := fun v : unitInterval => ((1 : unitInterval), (1 + (v : ℝ)) / 2))
    (continuous_const.prodMk ((continuous_const.add continuous_subtype_val).div_const 2))
  source' := pressedConf_eq_one hp hn hs (s := 1) (u := (1 + ((0 : unitInterval) : ℝ)) / 2)
    (by simpa using (pressedLoop_ends X ν δ₀ 1).2.2)
  target' := pressedConf_eq_one hp hn hs (s := 1) (u := (1 + ((1 : unitInterval) : ℝ)) / 2) (by
    simpa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using (pressedLoop_ends X ν δ₀ 1).2.1)

omit hs in
/-- The rank of the innermost strand against the component. -/
theorem rank_innerNeg : (innerNeg hn : Strand k).rank = k.2 l - 1 := by simp [Strand.rank]

omit hs in
/-- The rank of the innermost strand along the component. -/
theorem rank_innerPos : (innerPos hp : Strand k).rank = k.2 l := by simp [Strand.rank]

omit hs in
/-- The places of the full turn of the two innermost strands. -/
theorem neighbourTwist_apply {i : Fin (k.2 l + k.1 l - 1)} (hi : (i : ℕ) + 1 = k.2 l)
    (u : unitInterval) (c : Strand k) :
    (neighbourTwist l i u).1 c = if c = innerNeg hn then -(circlePlace (2 * u) / 2)
      else if c = innerPos hp then circlePlace (2 * u) / 2 else c.point := by
  have ha : Strand.atRank l (lineFst i) = innerNeg hn := by
    rw [← Strand.atRank_rank (a := innerNeg hn) (l := l) rfl]
    exact congrArg _ (Fin.ext (show (i : ℕ) = (innerNeg hn).rank by rw [rank_innerNeg]; omega))
  have hb : Strand.atRank l (lineSnd i) = innerPos hp := by
    rw [← Strand.atRank_rank (a := innerPos hp) (l := l) rfl]
    exact congrArg _ (Fin.ext (show (i : ℕ) + 1 = (innerPos hp).rank by rw [rank_innerPos]; omega))
  have hxa : componentPlaces (k := k) l (lineFst i) = -(1 / 2) := by
    rw [componentPlaces, ha, point_innerNeg, Complex.ofReal_re]
  have hxb : componentPlaces (k := k) l (lineSnd i) = 1 / 2 := by
    rw [componentPlaces, hb, point_innerPos, Complex.ofReal_re]
  show componentTuple l _ c = _
  by_cases hc : c.1 = l
  · rw [componentTuple, dif_pos hc]
    have hiff : ∀ j, (⟨c.rank, Strand.rank_lt hc⟩ : Fin (k.2 l + k.1 l)) = j ↔
        c = Strand.atRank l j := fun j => ⟨fun e => by rw [← e, Strand.atRank_rank hc],
          fun e => by subst e; exact Fin.ext (Strand.rank_atRank l j)⟩
    split_ifs with g g'
    · rw [(hiff _).2 (g.trans ha.symm), exchangePoint_left, hxa, hxb]
      push_cast; ring
    · rw [(hiff _).2 (g'.trans hb.symm), exchangePoint_right _ (lineFst_ne_lineSnd i), hxa, hxb]
      push_cast; ring
    · rw [exchangePoint_of_ne _ (fun e => g (((hiff _).1 e).trans ha))
        (fun e => g' (((hiff _).1 e).trans hb)), componentPlaces, Strand.atRank_rank hc,
        Strand.ofReal_re_point]
  · rw [componentTuple, dif_neg hc, if_neg fun e => hc (by rw [e]), if_neg fun e => hc (by rw [e])]

omit hs in
/-- The places of the segment between two configurations of the two innermost strands. -/
theorem pair_mem {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hre : z.re ∈ Icc (-(1 / 2) : ℝ) (11 / 20)) (hre' : z'.re ∈ Icc (-(1 / 2) : ℝ) (11 / 20))
    (hne : z ≠ z') :
    (fun c : Strand k => if c = innerNeg hn then z else if c = innerPos hp then z' else c.point) ∈
      strandConfigurations k := by
  have hother : ∀ c : Strand k, c.1 = l → c ≠ innerNeg hn → c ≠ innerPos hp →
      ∀ w : ℂ, w.re ∈ Icc (-(1 / 2) : ℝ) (11 / 20) → w ≠ c.point := by
    intro c hc ha hb w hw e
    rcases re_other (hp := hp) hc ha with h | ⟨h, -⟩ | h
    · rw [e] at hw; linarith [hw.1]
    · exact hb h
    · rw [e] at hw; linarith [hw.2]
  refine ⟨fun c => ?_, fun c c' hcc e => ?_⟩
  · dsimp only
    split_ifs
    exacts [hz, hz', norm_point_lt_one c]
  dsimp only at e
  by_cases g1 : c = innerNeg hn
  · rw [if_pos g1] at e
    by_cases g2 : c' = innerNeg hn
    · exact g1.trans g2.symm
    rw [if_neg g2] at e
    have hcl : c'.1 = l := by rw [← hcc, g1]
    split_ifs at e with g4
    · exact absurd e hne
    · exact absurd e (hother _ hcl g2 g4 _ hre)
  rw [if_neg g1] at e
  by_cases g2 : c' = innerNeg hn
  · rw [if_pos g2] at e
    have hcl : c.1 = l := by rw [hcc, g2]
    split_ifs at e with g3
    · exact absurd e.symm hne
    · exact absurd e.symm (hother _ hcl g1 g3 _ hre)
  rw [if_neg g2] at e
  split_ifs at e with g3 g4 g4
  · exact g3.trans g4.symm
  · exact absurd e (hother _ (by rw [← hcc, g3]) g2 g4 _ hre')
  · exact absurd e.symm (hother _ (by rw [hcc, g4]) g1 g3 _ hre')
  · exact Strand.point_injective hcc e

/-- The first half has the class of the full turn. -/
theorem mk_firstHalf {i : Fin (k.2 l + k.1 l - 1)} (hi : (i : ℕ) + 1 = k.2 l) :
    Path.Homotopic.Quotient.mk (firstHalf hp hn hs) =
      Path.Homotopic.Quotient.mk (neighbourTwist l i) := by
  obtain ⟨hX, hX'⟩ := hs.left_mem
  obtain ⟨hδ, -⟩ := hs.scale_mem
  -- the two places
  let za : ℝ → ℝ → ℂ := fun s v =>
    (1 - s) • pressedLoop X ν δ₀ 1 (v / 2) + s • -(circlePlace (2 * v) / 2)
  let zb : ℝ → ℝ → ℂ := fun s v => (1 - s) • (1 / 2 : ℂ) + s • (circlePlace (2 * v) / 2)
  have hre1 : ∀ v ∈ Icc (0 : ℝ) 1,
      (pressedLoop X ν δ₀ 1 (v / 2)).re ∈ Icc (-(1 / 2) : ℝ) (11 / 20) := by
    intro v hv
    show loopRe X (11 / 20) (v / 2) ∈ _
    have z : ∀ j : ℕ, 3 ≤ j → leg j (v / 2) = 0 := fun j hj => leg_eq_zero (by
      have : (3 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [hv.2])
    have h02 := leg_le (show 0 ≤ 2 by norm_num) (v / 2)
    have m0 := leg_mem 0 (v / 2)
    have m2 := leg_mem 2 (v / 2)
    simp only [loopRe, z 3 le_rfl, z 5 (by norm_num)]
    constructor <;> nlinarith [m0.2, m2.1]
  have hcirc : ∀ v : ℝ, ‖circlePlace (2 * v) / 2‖ = 1 / 2 := fun v => by
    rw [norm_div, norm_circlePlace]; norm_num
  have hcirc' : ∀ v : ℝ, |(circlePlace (2 * v) / 2).re| ≤ 1 / 2 := fun v =>
    (Complex.abs_re_le_norm _).trans_eq (hcirc v)
  have hcis : ∀ v : ℝ, (circlePlace (2 * v)).re = Real.cos (2 * Real.pi * v) ∧
      (circlePlace (2 * v)).im = Real.sin (2 * Real.pi * v) := fun v => by
    rw [circlePlace, show (Real.pi : ℂ) * ((2 * v : ℝ) : ℂ) = ((2 * Real.pi * v : ℝ) : ℂ) by
      push_cast; ring]
    exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  have hmem : ∀ q : unitInterval × unitInterval, (fun c : Strand k =>
      if c = innerNeg hn then za q.1 q.2 else if c = innerPos hp then zb q.1 q.2 else c.point) ∈
      strandConfigurations k := by
    rintro ⟨⟨s, hs0, hs1⟩, ⟨v, hv0, hv1⟩⟩
    dsimp only
    have hr := hre1 v ⟨hv0, hv1⟩
    have hcr := abs_le.1 (hcirc' v)
    simp only [Complex.div_ofNat_re] at hcr
    have hball : ∀ {x y : ℂ}, ‖x‖ < 1 → ‖y‖ < 1 → ‖(1 - s) • x + s • y‖ < 1 := fun {x y} hx hy =>
      mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1) (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy)
        (by linarith) hs0 (by ring))
    refine pair_mem hp hn (hball (pressedLoop_mem hs ⟨zero_le_one, le_rfl⟩).1
        (by rw [norm_neg, hcirc]; norm_num)) (hball (by norm_num) (by rw [hcirc]; norm_num))
      ?_ ?_ fun e => ?_
    · simp only [za, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.neg_re,
        Complex.div_ofNat_re]
      constructor <;> nlinarith [hr.1, hr.2]
    · simp only [zb, Complex.add_re, Complex.smul_re, smul_eq_mul]
      norm_num
      constructor <;> nlinarith
    -- the difference keeps to one side
    have ee : (1 - s) • (pressedLoop X ν δ₀ 1 (v / 2) - 1 / 2) + s • -circlePlace (2 * v) = 0 := by
      rw [show -circlePlace (2 * v) = -(circlePlace (2 * v) / 2) - circlePlace (2 * v) / 2 by ring,
        smul_sub, smul_sub, sub_add_sub_comm]
      exact sub_eq_zero.2 e
    have er := congrArg Complex.re ee
    have ei := congrArg Complex.im ee
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.zero_re,
      Complex.zero_im, (hcis v).1, (hcis v).2] at er ei
    norm_num at er ei
    have hpi := Real.pi_pos
    have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → (1 - s) * x + s * y = 0 → False := fun {x y} hx hy h => by
      rcases eq_or_lt_of_le hs0 with rfl | hs'
      · norm_num at h; linarith
      · nlinarith [mul_pos hs' hy, mul_nonneg (sub_nonneg.2 hs1) hx.le]
    by_cases hends : v = 0 ∨ v = 1
    · have hL : pressedLoop X ν δ₀ 1 (v / 2) = -(1 / 2) := by
        rcases hends with rfl | rfl
        · rw [zero_div]; exact (pressedLoop_ends X ν δ₀ 1).1
        · exact (pressedLoop_ends X ν δ₀ 1).2.2
      have hc1 : Real.cos (2 * Real.pi * v) = 1 := by
        rcases hends with rfl | rfl
        · simp
        · rw [mul_one]; exact Real.cos_two_pi
      rw [hL, hc1] at er
      norm_num at er
      linarith
    rw [not_or] at hends
    have hv0' : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hends.1)
    have hv1' : v < 1 := lt_of_le_of_ne hv1 hends.2
    obtain ⟨hp0, hpu, hplow, -⟩ := pressing_mem (v / 2)
    rcases le_total v (1 / 3) with g | g
    · have hsin : 0 < Real.sin (2 * Real.pi * v) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      have him : (pressedLoop X ν δ₀ 1 (v / 2)).im < 0 := by
        have hz : ∀ j : ℕ, 1 ≤ j → leg j (v / 2) = 0 := fun j hj => leg_eq_zero (by
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith)
        have h0 : 0 < leg 0 (v / 2) := Real.smoothTransition.pos_of_pos (by simp; linarith)
        simp only [pressedLoop, loopPlace, hplow (by linarith), loopRise, hz 1 le_rfl,
          hz 4 (by norm_num), loopRe, hz 2 (by norm_num), hz 3 (by norm_num), hz 5 (by norm_num)]
        have hν := hs.root_mem.2
        have : bottomArc ν (-(1 / 2) + (11 / 20 + 1 / 2) * (leg 0 (v / 2) - 0) +
            (X + 1 / 2) * (0 - 0)) < 0 := by
          simp only [bottomArc]
          exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
        nlinarith [mul_neg_of_pos_of_neg hδ this]
      exact hpos (neg_pos.2 him) hsin (by linarith)
    rcases le_total v (2 / 3) with g' | g'
    · have hx : (pressedLoop X ν δ₀ 1 (v / 2)).re = 11 / 20 := by
        simp only [pressedLoop, loopRe, leg_eq_one (j := 0) (u := v / 2) (by norm_num; linarith),
          leg_eq_zero (j := 2) (u := v / 2) (by norm_num; linarith),
          leg_eq_zero (j := 3) (u := v / 2) (by norm_num; linarith),
          leg_eq_zero (j := 5) (u := v / 2) (by norm_num; linarith)]
        norm_num
      have hcos : Real.cos (2 * Real.pi * v) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
      exact hpos (show (0 : ℝ) < (pressedLoop X ν δ₀ 1 (v / 2)).re - 1 / 2 by linarith)
        (neg_pos.2 hcos) (by linarith)
    · have hsin : Real.sin (2 * Real.pi * v) < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
      have him : 0 < (pressedLoop X ν δ₀ 1 (v / 2)).im := by
        have hp1 : pressing (v / 2) < 1 := lt_of_le_of_ne hp0.2 fun h => by
          have := hpu h; linarith
        have hrise : loopRise (v / 2) = 1 := by
          simp [loopRise, leg_eq_one (j := 1) (u := v / 2) (by norm_num; linarith),
            leg_eq_zero (j := 4) (u := v / 2) (by norm_num; linarith)]
        simp only [pressedLoop, loopPlace, hrise]
        have hr' := (pressedLoop_mem hs (s := 1) (u := v / 2) ⟨zero_le_one, le_rfl⟩).2
        have hb := abs_le.1 (abs_bottomArc_le (ν := ν) (x := loopRe X (11 / 20) (v / 2))
          ⟨hs.root_mem.1.le, by linarith [hs.root_mem.2]⟩
          ⟨hX.le.trans hr'.1, hr'.2.trans (by norm_num)⟩)
        exact mul_pos (by linarith) (by nlinarith)
      exact hpos him (neg_pos.2 hsin) (by linarith)
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => ⟨_, hmem q⟩
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun c => ?_) _
    map_zero_left := fun v => Subtype.ext (funext fun c => ?_)
    map_one_left := fun v => Subtype.ext (funext fun c => ?_)
    prop' := fun s v hv => Subtype.ext (funext fun c => ?_) }⟩
  · have hv : Continuous fun q : unitInterval × unitInterval => ((q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hs' : Continuous fun q : unitInterval × unitInterval => ((q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc : Continuous fun q : unitInterval × unitInterval => circlePlace (2 * (q.2 : ℝ)) / 2 :=
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul hv))).mul continuous_const)).div_const 2
    split_ifs
    · exact ((continuous_const.sub hs').smul ((continuous_pressedLoop X ν δ₀).comp
        (continuous_const.prodMk (hv.div_const 2)))).add (hs'.smul hc.neg)
    · exact ((continuous_const.sub hs').smul continuous_const).add (hs'.smul hc)
    · exact continuous_const
  · show (if c = innerNeg hn then za 0 v else if c = innerPos hp then zb 0 v else c.point) =
      update Strand.point (innerNeg hn) (pressedLoop X ν δ₀ 1 ((v : ℝ) / 2)) c
    rw [update_apply]
    split_ifs with g g'
    · simp [za]
    · subst g'
      simp [zb, point_innerPos]
    · rfl
  · show (if c = innerNeg hn then za 1 v else if c = innerPos hp then zb 1 v else c.point) =
      (neighbourTwist l i v).1 c
    rw [neighbourTwist_apply hp hn hi]
    simp [za, zb]
  · show (if c = innerNeg hn then za s v else if c = innerPos hp then zb s v else c.point) =
      update Strand.point (innerNeg hn) (pressedLoop X ν δ₀ 1 ((v : ℝ) / 2)) c
    have hz : circlePlace (2 * (v : ℝ)) = 1 ∧ pressedLoop X ν δ₀ 1 ((v : ℝ) / 2) = -(1 / 2) := by
      rcases hv with rfl | hv
      · exact ⟨by simp [circlePlace], by simpa using (pressedLoop_ends X ν δ₀ 1).1⟩
      · rw [mem_singleton_iff] at hv
        subst hv
        refine ⟨?_, by simpa using (pressedLoop_ends X ν δ₀ 1).2.2⟩
        rw [circlePlace, Icc.coe_one]; push_cast
        rw [show (Real.pi : ℂ) * (2 * 1) * Complex.I = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I]
    rw [update_apply]
    split_ifs with g g'
    · simp only [za, hz.1, hz.2, ← add_smul, sub_add_cancel, one_smul]
    · subst g'
      simp [zb, hz.1, point_innerPos]
      ring
    · rfl

variable {A : Theory.{v} R N} {T : Knot.Tube L}

include hp in
/-- **The loop acts as the full turn** if the full turns among the strands against the component
act as the identity. -/
theorem classMap_loop_eq_neighbourTwist
    (hneg : ∀ i : Fin (k.2 l + k.1 l - 1), (i : ℕ) + 1 < k.2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    {i : Fin (k.2 l + k.1 l - 1)} (hi : (i : ℕ) + 1 = k.2 l)
    (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hpath : ∀ u, (p u).1 = update Strand.point (innerNeg hn)
      (loopPlace X (11 / 20) (fun x => δ₀ * bottomArc ν x) (5 * δ₀) u)) (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk p) d =
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d := by
  have h0 : p = pressedPath hp hn hs 0 := Path.ext (funext fun u => Subtype.ext ((hpath u).trans
    (congrArg (update Strand.point (innerNeg hn))
      (Complex.ext rfl (by simp [pressedLoop])))))
  have h1 : Path.Homotopic.Quotient.mk (pressedPath hp hn hs 0) =
      Path.Homotopic.Quotient.mk (pressedPath hp hn hs 1) := by
    refine Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun q => pressedConf hp hn hs q.1 q.2
      continuous_toFun := (continuous_pressedConf hp hn hs).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun u => rfl
      map_one_left := fun u => rfl
      prop' := fun s u hu => ?_ }⟩
    show pressedConf hp hn hs s u = pressedConf hp hn hs 0 u
    rcases hu with rfl | hu
    · rw [Icc.coe_zero, pressedConf_eq_one hp hn hs (pressedLoop_ends X ν δ₀ s).1,
        pressedConf_eq_one hp hn hs (pressedLoop_ends X ν δ₀ _).1]
    · rw [mem_singleton_iff] at hu
      subst hu
      rw [Icc.coe_one, pressedConf_eq_one hp hn hs (pressedLoop_ends X ν δ₀ s).2.1,
        pressedConf_eq_one hp hn hs (pressedLoop_ends X ν δ₀ _).2.1]
  have h2 : pressedPath hp hn hs 1 = (firstHalf hp hn hs).trans (secondHalf hp hn hs) := by
    refine Path.ext (funext fun u => ?_)
    show pressedConf hp hn hs 1 u = _
    rw [Path.trans_apply]
    split_ifs with h
    · show _ = pressedConf hp hn hs 1 (2 * (u : ℝ) / 2)
      rw [mul_div_cancel_left₀ _ two_ne_zero]
    · show _ = pressedConf hp hn hs 1 ((1 + (2 * (u : ℝ) - 1)) / 2)
      rw [add_sub_cancel, mul_div_cancel_left₀ _ two_ne_zero]
  have hsecond : A.classMap T (Path.Homotopic.Quotient.mk (secondHalf hp hn hs)) d =
      LinearMap.id := by
    refine classMap_eq_id_of_negative hneg _ (fun v c hc => ?_) (fun v c hcl hc => ?_) d
    · show update Strand.point (innerNeg hn) _ c = c.point
      refine update_of_ne (fun e => hc ?_) ..
      rw [e]
      exact ⟨rfl, by rw [rank_innerNeg]; omega⟩
    · show (update Strand.point (innerNeg hn) _ c).re ≤ _
      rw [update_apply]
      split_ifs with e
      · set u := (1 + (v : ℝ)) / 2 with hu
        have hu' : 1 ≤ 2 * u := by rw [hu]; linarith [v.2.1]
        show loopRe X (11 / 20) u ≤ -(1 / 2)
        have o : ∀ j : ℕ, j ≤ 2 → leg j u = 1 := fun j hj => leg_eq_one (by
          have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
          linarith)
        have h35 := leg_le (show 3 ≤ 5 by norm_num) u
        simp only [loopRe, o 0 (by norm_num), o 2 le_rfl]
        nlinarith [hs.left_mem.2]
      · subst hcl
        obtain ⟨c1, j | j⟩ := c
        · simp [Strand.rank] at hc
        · have hj : (0 : ℝ) ≤ (j : ℕ) := by positivity
          simp only [Strand.point, Sum.elim_inr, Complex.neg_re, Complex.ofReal_re, neg_le_neg_iff]
          rw [copyRadius, le_div_iff₀ (by positivity)]
          linarith
  rw [h0, h1, h2, Path.Homotopic.Quotient.mk_trans, Theory.classMap_loop_trans, hsecond,
    LinearMap.id_comp, mk_firstHalf hp hn hs hi]

end FurtherProofs.LasagnaBraid.Opposite

end
