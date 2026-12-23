/-
The cobordism that caps a pair off and bears it anew ends with the bare annulus.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.CapCupDots

/-!
# The second half of `⌣ ∘ ⌢`

The annulus that bears the pair anew runs over the arc of the bare annulus, at another speed.  So
its map is that of the bare annulus, and the map of the cobordism factors through it.

## Main results

* `StatementNotions.isCurveFamily_born`: the change of speed.
* `StatementNotions.IsCapCup.exists_eq_bareMap_comp`: the map factors through the bare annulus.
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Lasagna.Shape Metric Set Function

noncomputable section

namespace StatementNotions

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The parameter of the arc at the time `s`: from the arc of the pair to the born arc with ends of
length `ε`. -/
def arcTime (ε s v : ℝ) : ℝ := (1 - s) * Real.smoothTransition (3 * v - 1) + s * bornTime ε v

variable {ε s : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hs : s ∈ Icc (0 : ℝ) 1)

include hε hε' hs in
/-- It stays in the interval, on its side of the middle. -/
theorem arcTime_spec (v : ℝ) : arcTime ε s v ∈ Icc (0 : ℝ) 1 ∧
    (v < 1 / 2 → arcTime ε s v < 1 / 2) ∧ (1 / 2 < v → 1 / 2 < arcTime ε s v) := by
  obtain ⟨h0, h1⟩ := bornTime_bounds hε hε' (s := v)
  have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hsum : 1 - s + s = 1 := by ring
  refine ⟨convex_Icc 0 1 ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ?_
    hs' hs.1 hsum, fun hv => convex_Iio (1 / 2 : ℝ) (Real.smoothTransition_lt_half (by linarith))
      ((h0 hv.le).2.trans_lt (max_lt hv (by norm_num))) hs' hs.1 hsum, fun hv =>
    convex_Ioi (1 / 2 : ℝ) (Real.half_lt_smoothTransition (by linarith))
      ((lt_min hv (by norm_num)).trans_le (h1 hv.le).1) hs' hs.1 hsum⟩
  rcases le_total v (1 / 2) with hv | hv
  · exact ⟨(h0 hv).1, (h0 hv).2.trans (max_le (by linarith) zero_le_one)⟩
  · exact ⟨(le_min (by linarith) zero_le_one).trans (h1 hv).1, (h1 hv).2⟩

include hε hε' in
/-- It stands still near the ends. -/
theorem arcTime_ends (v : ℝ) :
    (v ≤ ε → arcTime ε s v = 0) ∧ (1 - ε ≤ v → arcTime ε s v = 1) := by
  constructor <;> intro hv
  · rw [arcTime, bornTime_of_le hε hε' hv, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [arcTime, bornTime_of_ge hε hv, Real.smoothTransition.one_of_one_le (by linarith)]
    ring

include hε hε' in
/-- It grows in the middle. -/
theorem hasDerivAt_arcTime : HasDerivAt (arcTime ε s) ((1 - s) * 6 + s) (1 / 2) := by
  have h1 : HasDerivAt (fun v : ℝ => 3 * v - 1) 3 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have h2 : HasDerivAt (fun v : ℝ => Real.smoothTransition (3 * v - 1)) (2 * 3) (1 / 2) := by
    refine HasDerivAt.comp (1 / 2 : ℝ) (h₂ := Real.smoothTransition) ?_ h1
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 : HasDerivAt (bornTime ε) 1 (1 / 2) := by
    refine (hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (show 2 * ε < 1 / 2 by linarith)
      (show (1 / 2 : ℝ) < 1 - 2 * ε by linarith)] with v hv using bornTime_of_mem hε hv
  refine ((h2.const_mul (1 - s)).add (h3.const_mul s)).congr_deriv ?_
  ring

/-- It is smooth in time and parameter. -/
theorem contDiff_arcTime : ContDiff ℝ ∞ fun q : ℝ × ℝ => arcTime ε q.1 q.2 :=
  ((contDiff_const.sub contDiff_fst).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_snd).sub contDiff_const))).add
    (contDiff_fst.mul ((contDiff_bornTime ε).comp contDiff_snd))

/-- The born arc at the time `s`, run backwards. -/
def arcCurve (ε s u : ℝ) : ℝ × ℂ := (bornHeight (1 - u), bornArc k i (arcTime ε s (1 - u)))

/-- It is smooth in time and parameter. -/
theorem contDiff_arcCurve (ε : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => arcCurve k i ε q.1 q.2 :=
  (contDiff_bornHeight.comp (contDiff_const.sub contDiff_snd)).prodMk ((contDiff_bornArc k i).comp
    (contDiff_arcTime.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))))

/-- Its velocity. -/
theorem hasDerivAt_arcCurve (u : ℝ) : HasDerivAt (arcCurve k i ε s)
    (-deriv bornHeight (1 - u), -deriv (fun v => bornArc k i (arcTime ε s v)) (1 - u)) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
  have hA : ContDiff ℝ ∞ (arcTime ε s) := contDiff_arcTime.comp
    (f := fun v : ℝ => (s, v)) (contDiff_const.prodMk contDiff_id)
  have h2 := ((contDiff_bornHeight.differentiable (by simp)) (1 - u)).hasDerivAt.comp u h1
  have h3 := ((((contDiff_bornArc k i).comp hA).differentiable (by simp)) (1 - u)).hasDerivAt.scomp
    u h1
  exact (h2.prodMk h3).congr_deriv (Prod.ext (mul_neg_one _) (neg_one_smul ℝ _))

include hε hε' hs in
/-- At all times the old strands with the born arc are a profile. -/
theorem isProfile_arcCurve :
    IsProfile (1 / 2) k (addPair k i) (layerComp fun _ : Unit => i)
      (layerCurves (1 / 2) k (constPath k) (fun _ => arcCurve k i ε s) (fun _ => 0)
        fun _ => 1) := by
  have hflip : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hM : ContDiff ℝ ∞ (arcCurve k i ε s) := ContDiff.comp
    (g := fun q : ℝ × ℝ => arcCurve k i ε q.1 q.2) (f := fun u => (s, u)) (contDiff_arcCurve k i ε)
    (contDiff_const.prodMk contDiff_id)
  have hrad : ∀ u ∈ Icc (0 : ℝ) 1, (arcCurve k i ε s u).1 = bornRadius (1 - u) := fun u hu => by
    rw [arcCurve, bornHeight_eq (hflip u hu)]
  have hd := fun u => (hasDerivAt_arcCurve k i (ε := ε) (s := s) u).deriv
  have h1 := (arcTime_ends (s := s) hε hε' 1).2 (by linarith)
  have h0 := (arcTime_ends (s := s) hε hε' 0).1 hε.le
  have hpos : arcCurve k i ε s 1 = (1, (Strand.newPos k i).point) ∧
      0 < (Strand.newPos k i).direction * (deriv (arcCurve k i ε s) 1).1 := by
    constructor
    · refine Prod.ext ((hrad 1 (by simp)).trans (by simp [bornRadius])) ?_
      rw [arcCurve, sub_self, h0, (bornArc_ends k i).1]
    · rw [hd, (Strand.direction_new k i).1, sub_self]
      have := deriv_bornHeight_neg (s := 0) (by norm_num)
      linarith
  have hneg : arcCurve k i ε s 0 = (1, (Strand.newNeg k i).point) ∧
      0 < (Strand.newNeg k i).direction * (deriv (arcCurve k i ε s) 0).1 := by
    constructor
    · refine Prod.ext ((hrad 0 (by simp)).trans (by simp [bornRadius])) ?_
      rw [arcCurve, sub_zero, h1, (bornArc_ends k i).2]
    · rw [hd, (Strand.direction_new k i).2, sub_zero]
      have := deriv_bornHeight_pos (s := 1) (by norm_num)
      linarith
  refine isProfile_arc (i := i) (by norm_num) id (fun a => ⟨rfl, rfl, rfl⟩) (Strand.old i)
    (Strand.old_spec k i) hM (fun u hu => ?_) (fun u hu => ?_) (fun u hu h => ?_)
    (fun u hu v hv e => ?_) (fun a ha u _ e => ?_) ?_ (fun a => .inl ⟨a, rfl⟩) fun a => ?_
  · rw [hrad u hu]
    have := (radius_bounds (hflip u hu)).2
    exact ⟨le_trans (by norm_num) this.1, this.2⟩
  · rw [hrad u (Ioo_subset_Icc_self hu)]
    exact ⟨lt_of_lt_of_le (by norm_num) (radius_bounds (hflip u (Ioo_subset_Icc_self hu))).2.1,
      (radius_bounds_of_mem_Ioo ⟨by linarith [hu.2], by linarith [hu.1]⟩).2⟩
  · rw [hd] at h ⊢
    have hu2 : 1 - u = 1 / 2 := by
      rcases lt_trichotomy (1 - u) (1 / 2) with h' | h' | h'
      · linarith [deriv_bornHeight_neg h']
      · exact h'
      · linarith [deriv_bornHeight_pos h']
    have hhalf : arcTime ε s (1 / 2) = 1 / 2 := by
      rw [arcTime, bornTime_of_mem hε ⟨by linarith, by linarith⟩,
        show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.smoothTransition_half]
      ring
    have h3 : HasDerivAt (fun v => bornArc k i (arcTime ε s v))
        (((1 - s) * 6 + s) • deriv (bornArc k i) (1 / 2)) (1 / 2) := by
      refine HasDerivAt.scomp (1 / 2 : ℝ) (g₁ := bornArc k i) ?_ (hasDerivAt_arcTime hε hε')
      rw [hhalf]
      exact (((contDiff_bornArc k i).differentiable (by simp)) _).hasDerivAt
    rw [hu2, h3.deriv]
    have h4 := deriv_bornArc_half_re k i
    have h5 : 0 < (1 - s) * 6 + s := by linarith [hs.1, hs.2]
    simp only [Complex.neg_re, Complex.smul_re, smul_eq_mul]
    exact (neg_pos.2 (mul_neg_of_pos_of_neg h5 h4)).ne'
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e3 := bornArc_injOn k i (arcTime_spec hε hε' hs _).1 (arcTime_spec hε hε' hs _).1 e2
    rcases eq_or_eq_one_sub_of_bornHeight_eq e1 with h | h
    · linarith
    · obtain ⟨-, h5, h6⟩ := arcTime_spec hε hε' hs (1 - u)
      obtain ⟨-, h7, h8⟩ := arcTime_spec hε hε' hs (1 - v)
      rcases lt_trichotomy (1 - u) (1 / 2) with h' | h' | h'
      · linarith [h5 h', h8 (by linarith)]
      · linarith
      · linarith [h6 h', h7 (by linarith)]
  · exact BornSphere.bornArc_ne_point k i (arcTime_spec hε hε' hs _).1 ha e
  · rintro u (rfl | rfl)
    · exact .inr ⟨_, rfl, hneg⟩
    · exact .inr ⟨_, rfl, hpos⟩
  · rcases Strand.old_or_new k i a with h | rfl | rfl
    exacts [.inl h, .inr ⟨1, .inr rfl, rfl, hpos.1⟩, .inr ⟨0, .inl rfl, rfl, hneg.1⟩]

include hε hε' in
/-- **The change of speed** is a family of curves. -/
theorem isCurveFamily_born :
    IsCurveFamily (layerComp (k := k) fun _ : Unit => i) (1 / 2) ε fun α s =>
      layerCurves (1 / 2) k (constPath k) (fun _ => arcCurve k i ε s) (fun _ => 0)
        (fun _ => 1) α := by
  have hM : ∀ s u, layerCurves (1 / 2) k (constPath k) (fun _ : Unit => arcCurve k i ε s)
      (fun _ => 0) (fun _ => 1) (.inr ()) u = arcCurve k i ε s u := fun s u => by
    simp [layerCurves]
  have hP := fun s hs => isProfile_arcCurve k i (s := s) hε hε' hs
  refine ⟨?_, fun α s hs => (hP s hs).mem_Icc α, fun α s hs u hu => (hP s hs).mem_Ioo α u
    ⟨hε.trans_le hu.1, by linarith [hu.2]⟩, fun α s hs => (hP s hs).re_ne_zero α,
    fun s hs => (hP s hs).injective, ?_⟩
  · rintro (a | _)
    · exact ((hP 0 (by simp)).contDiff (.inl a)).comp contDiff_snd
    · simp only [hM]
      exact contDiff_arcCurve k i ε
  · rintro (a | _) u hu hu' s s'
    · rfl
    · simp only [hM, arcCurve]
      rw [mem_Icc, not_and_or, not_le, not_le] at hu'
      rcases hu' with h | h
      · rw [(arcTime_ends hε hε' _).2 (by linarith), (arcTime_ends hε hε' _).2 (by linarith)]
      · rw [(arcTime_ends hε hε' _).1 (by linarith), (arcTime_ends hε hε' _).1 (by linarith)]

variable {k i} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {R : Type} [CommRing R] {N : ℕ}

/-- **The annulus that bears the pair anew** has the map of the bare annulus. -/
theorem totalMap_born (A : Theory.{0} R N)
    {B : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i))}
    (hb : ∀ x, (B.ball ()).toFun x = (11 / 16 : ℝ) • x)
    (hB : B.surface.HasShape T
      (strands k (constPath k) (Icc (11 / 16) 1) ∪ arc i (bornBack k i) (Icc 0 1))) :
    A.totalMap B = A.bareMap T k i := by
  obtain ⟨hε, hεw⟩ := half_endWidth_mem T k i
  set ε := endWidth T k i / 2
  have hε' : ε < 1 / 4 := hεw.trans_le (endWidth_spec T k i).2
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hex := fun s hs => (isProfile_arcCurve k i (s := s) hε hε' hs).exists_diagram T hr
  obtain ⟨D₀, hD₀, sD₀⟩ := hex 0 (by simp)
  obtain ⟨D₁, hD₁, sD₁⟩ := hex 1 (by simp)
  have hfam := A.totalMap_eq_of_curveFamily hr (isCurveFamily_born k i hε hε') hex D₀ D₁ hD₀ hD₁
    sD₀ sD₁
  have hdiff : ∀ s, Differentiable ℝ (arcCurve k i ε s) := fun s u =>
    (hasDerivAt_arcCurve k i u).differentiableAt
  have hsh : ∀ s, ofCurves (layerComp (k := k) fun _ : Unit => i) (fun α => layerCurves (1 / 2) k
      (constPath k) (fun _ => arcCurve k i ε s) (fun _ => 0) (fun _ => 1) α) =
        strands k (constPath k) (Icc (1 / 2) 1) ∪ arc i (arcCurve k i ε s) (Icc 0 1) := fun s => by
    rw [ofCurves_layers (w := constPath k) (by norm_num) (fun _ => one_pos)
      (fun _ => differentiable_const _) fun _ => hdiff s, iUnion_const]
  rw [hsh] at sD₀ sD₁
  obtain ⟨I, hI, -, sI⟩ := exists_radial_hasShape T k (r := 8 / 11) (by norm_num)
  have h1 : A.totalMap D₀ = A.totalMap B := by
    rw [A.totalMap_comp I B D₀ hI hb (fun x => by rw [hD₀]; norm_num) sI hB sD₀ ?_,
      A.totalMap_eq_id (by norm_num) I hI sI, LinearMap.comp_id]
    rw [scale_strands_const k (by norm_num), arc_congr i (hdiff 0) (differentiable_curves k i).2
      zero_lt_one fun u hu => ?_, ← strands_Icc_union k (w := constPath k)
        (show (1 / 2 : ℝ) ≤ 11 / 16 by norm_num) (show (11 / 16 : ℝ) ≤ 1 by norm_num)]
    · norm_num
      ac_rfl
    · rw [arcCurve, bornHeight_eq ⟨by linarith [hu.2], by linarith [hu.1]⟩, arcTime, sub_zero,
        one_mul, zero_mul, add_zero]
      rfl
  rw [← h1, ← hfam]
  refine A.totalMap_eq_bareMap ⟨hε, hεw⟩ D₁ hD₁ ?_
  rw [bareShape, bornShape, bornInterval_one]
  convert sD₁ using 3
  funext u
  simp [bornCurve, arcCurve, arcTime]

/-- **The cobordism ends with the bare annulus.** -/
theorem IsCapCup.exists_eq_bareMap_comp (A : Theory.{0} R N)
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) :
    ∃ c : (⨁ d, A.space (cable T (addPair k i)) d) →ₗ[R] ⨁ d, A.space (cable T k) d,
      A.totalMap E = A.bareMap T k i ∘ₗ c := by
  obtain ⟨C, hCb, hC⟩ := exists_cappedDiagram k i T
  obtain ⟨B, hBb, hB⟩ := exists_bornDiagram k i T
  obtain ⟨E₀, -, -, -, ⟨hE₀, hE₀b, sE₀⟩, -⟩ := exists_capCupLayers T k i
  have hd := differentiable_curves k i
  refine ⟨A.totalMap C, (h.totalMap_eq A hE₀).trans ?_⟩
  have hfac : A.totalMap E₀ = A.totalMap B ∘ₗ A.totalMap C := by
    refine A.totalMap_comp C B E₀ hCb hBb (fun x => by rw [hE₀b]; norm_num) hC hB sE₀ ?_
    have e : (fun u => (11 / 16 * (cappedCurve k i u).1, (cappedCurve k i u).2)) =
        capCupCurve k i (.inr false) := funext fun u => Prod.ext (by
      simp only [cappedCurve, capCupCurve]; ring) rfl
    rw [ofCurves_capCup, scale_union, scale_strands_const k (by norm_num), scale_arc _ _ _ _ hd.1,
      e, ← strands_Icc_union k (w := constPath k) (show (1 / 2 : ℝ) ≤ 11 / 16 by norm_num)
        (show (11 / 16 : ℝ) ≤ 1 by norm_num)]
    norm_num
    ac_rfl
  rw [hfac, totalMap_born A hBb hB]

end StatementNotions

end
