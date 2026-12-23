/-
Existence of temporal frames of connections on the product of the line with a bifold.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LinearSolution

/-!
# Existence of temporal frames

A connection on a bundle over the product cylinder which at negative times is pulled back from space
has a temporal frame.  Parallel transport along the lines of time, from the time `-1`, gives it in
the charts over all times, and the changes of frames between the windows and all times turn it to
the frames over a window.

## Main results

* `GaugeAnalysis.WebTemporalGauge.exists_timeTransport`: transport along the lines of time.
* `GaugeAnalysis.WebTemporalGauge.exists_temporalFrame`: the temporal frame.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isRotation_star)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S}

/-- **Transport along the lines of time** for a skew coefficient. -/
theorem exists_timeTransport {D : Set (Coord 3)} (hD : IsOpen D) {c : Coord 4 → End3}
    (hc : ContDiffOn ℝ ∞ c {z | spaceProj z ∈ D}) (hs : ∀ z, star (c z) = -c z) :
    ∃ k : Coord 4 → End3, ContDiffOn ℝ ∞ k {z | spaceProj z ∈ D} ∧
      (∀ z, spaceProj z ∈ D → IsRotation (k z)) ∧ (∀ x ∈ D, k (joinTime (-1) x) = 1) ∧
        ∀ x ∈ D, ∀ t, HasDerivAt (fun s => k (joinTime s x))
          (-(c (joinTime t x) * k (joinTime t x))) t := by
  have hm {x : Coord 3} (hx : x ∈ D) (t : ℝ) : joinTime t x ∈ {z | spaceProj z ∈ D} := by
    simpa using hx
  have hj : Continuous fun p : ℝ × Coord 3 => joinTime p.1 p.2 := contDiff_joinTime.continuous
  have hcx (x : Coord 3) (hx : x ∈ D) : Continuous fun s : ℝ => -c (joinTime (s - 1) x) :=
    hc.continuousOn.neg.comp_continuous
      (hj.comp ((continuous_id.sub continuous_const).prodMk continuous_const)) fun s => hm hx _
  choose! G hG0 hG using fun x hx => LinearEquationLine.exists_solution (hcx x hx)
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞
      (fun p : ℝ × Coord 3 => G p.2 p.1) (univ ×ˢ D) :=
    FurtherProofs.InstantonKnot.contMDiffOn_linearSolution hD
      (c := fun p => -c (joinTime (p.1 - 1) p.2))
      (hc.neg.contMDiffOn.comp (contDiff_joinTime.comp_contMDiff
        ((contMDiff_fst.sub contMDiff_const).prodMk_space contMDiff_snd)).contMDiffOn
          fun p hp => hm hp.2 _) hG0 fun t y hy => hG y hy t
  have hd {x : Coord 3} (hx : x ∈ D) (t : ℝ) : HasDerivAt (fun s => G x (s + 1))
      (-(c (joinTime t x) * G x (t + 1))) t := by
    have h := (hG x hx (t + 1)).comp_add_const t 1
    rwa [add_sub_cancel_right, neg_mul_end3] at h
  have h1 {x : Coord 3} (hx : x ∈ D) (t : ℝ) : star (G x t) * G x t = 1 := by
    have h (s : ℝ) : HasDerivAt (fun s => star (G x s) * G x s) 0 s := by
      refine (((starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp_hasDerivAt s (hG x hx s)).mul
        (hG x hx s)).congr_deriv ?_
      change star (-c (joinTime (s - 1) x) * G x s) * G x s +
        star (G x s) * (-c (joinTime (s - 1) x) * G x s) = 0
      rw [star_mul, star_neg_end3, hs, neg_neg, neg_mul_end3, mul_neg_end3, mul_assoc]
      exact add_neg_cancel _
    refine (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t
      0).trans ?_
    rw [hG0 x hx, star_one, one_mul]
  have h2 {x : Coord 3} (hx : x ∈ D) (t : ℝ) : (G x t).det = 1 := by
    have hc : Continuous fun s => (G x s).det := ContinuousLinearMap.continuous_det.comp
      (continuous_iff_continuousAt.2 fun s => (hG x hx s).continuousAt)
    rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hc.continuousOn fun s _ => by
      have h := congrArg ContinuousLinearMap.det (h1 hx s)
      rw [det_mul_end, det_star_end, det_one_end, ← sq] at h
      exact h with h | h
    · exact h (mem_univ t)
    · have h0 := h (mem_univ 0)
      beta_reduce at h0
      rw [hG0 x hx, det_one_end] at h0
      norm_num at h0
  refine ⟨fun z => G (spaceProj z) (z 0 + 1), ?_, fun z hz => ⟨h1 hz _, h2 hz _⟩, fun x hx => ?_,
    fun x hx t => ?_⟩
  · exact (hu.comp (f := fun z : Coord 4 => (z 0 + 1, spaceProj z)) (((contDiff_piLp_apply (𝕜 := ℝ)
      (p := 2) (E := fun _ : Fin 4 => ℝ)).add contDiff_const).contMDiff.prodMk
        spaceProj.contDiff.contMDiff).contMDiffOn fun z hz => ⟨trivial, hz⟩).contDiffOn
  · simpa using hG0 x hx
  · simpa using hd hx t

/-- The derivative in the time at a fixed place. -/
theorem hasDerivAt_joinTime {F : Coord 4 → End3} {t : ℝ} {x : Coord 3}
    (hF : DifferentiableAt ℝ F (joinTime t x)) :
    HasDerivAt (fun s => F (joinTime s x)) (pderiv 0 F (joinTime t x)) t := by
  have h1 : (fun s => joinTime s x) = fun s =>
      s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) + joinTime 0 x := funext fun s =>
    coord_ext fun k => by cases k using Fin.cases <;> simp [joinTime]
  have h2 : HasDerivAt (fun s => joinTime s x) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) t := by
    rw [h1]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add_const
      (joinTime 0 x)
  exact hF.hasFDerivAt.comp_hasDerivAt t h2

variable {P : BifoldBundle A} {Q : BifoldBundle (atlas A)} {C : FrameOneForm (atlas A)}

/-- **The frames over a window** turned to those over all times. -/
theorem exists_windowTurn (hC : Q.IsConnection C) (p : (atlas A).Index) :
    ∃ h : Coord 4 → End3, ContDiffOn ℝ ∞ h ((atlas A).domain p) ∧
      (∀ z ∈ (atlas A).domain p, IsRotation (h z)) ∧
      (∀ z, (atlas A).IsRegularPoint p z → h z = Q.transition p (none, p.2) z z) ∧
      ∀ z ∈ (atlas A).domain p, pderiv 0 h z = h z * C p z 0 - C (none, p.2) z 0 * h z := by
  have hl := isLift_window (A := A) p.1 p.2
  obtain ⟨h, hs, he⟩ := Q.exists_extension _ _ _ _ hl
  have hd := (atlas A).isOpen_domain p
  have hr (z : Coord 4) (hz : (atlas A).IsRegularPoint p z) : IsRotation (h z) := by
    rw [he z hz.1 hz.2]
    exact isRotation_lift Q hl hz.1 hz.2
  refine ⟨h, hs, fun z hz => ⟨?_, ?_⟩, fun z hz => he z hz.1 hz.2, fun z hz => ?_⟩
  · exact BifoldConnection.eqOn_domain (A := atlas A) (i := p) (f := fun z => star (h z) * h z)
      (((starL' ℝ : End3 ≃L[ℝ] End3).continuous.comp_continuousOn hs.continuousOn).mul
        hs.continuousOn) continuousOn_const
        (fun r h' => (hr r h').1) hz
  · exact BifoldConnection.eqOn_domain (A := atlas A) (i := p)
      (ContinuousLinearMap.continuous_det.comp_continuousOn hs.continuousOn) continuousOn_const
        (fun r h' => (hr r h').2) hz
  · refine BifoldConnection.eqOn_domain (A := atlas A) (i := p) (f := pderiv 0 h)
      (g := fun z => h z * C p z 0 - C (none, p.2) z 0 * h z)
      ((hs.fderiv_of_isOpen (m := ∞) hd le_rfl).clm_apply contDiffOn_const).continuousOn
      ((hs.continuousOn.mul (hC.1 p 0).continuousOn).sub
        (((hC.1 (none, p.2) 0).continuousOn.mono hl.2.2.1).mul hs.continuousOn))
          (fun r hr' => ?_) hz
    have h1 := connection_law hC hl (r := r) (h := h) (by
      filter_upwards [hd.mem_nhds hr'.1, (isOpen_setOf_isFree _).mem_nhds hr'.2] with y hy hyf
      exact ⟨hy, hyf, he y hy hyf⟩) 0
    have h2 : ∑ ν, jacobian id r ν 0 • C (none, p.2) (id r) ν = C (none, p.2) r 0 := by
      simp [jacobian_id_four, Matrix.one_apply, ite_smul, zero_smul_end]
    rw [h2] at h1
    rw [h1]
    exact (sub_sub_cancel _ _).symm

/-- Free points at a time. -/
theorem isRegularPoint_joinTime {o : Option Bool} {i : A.Index} {x : Coord 3} {t : ℝ}
    (hx : A.IsRegularPoint i x) (ht : t ∈ window o) :
    (atlas A).IsRegularPoint (o, i) (joinTime t x) :=
  ⟨⟨ht, by simpa using hx.1⟩, isFree_map.2 (by simpa using hx.2)⟩

/-- The frames over all times, along a change of the charts of space: they change by an equation in
the time. -/
theorem hasDerivAt_transition (hC : Q.IsConnection C) {i j : A.Index} {x y : Coord 3}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (h : A.chart i x = A.chart j y)
    (t : ℝ) : HasDerivAt
      (fun s => Q.transition (none, i) (none, j) (joinTime s x) (joinTime s y))
      (Q.transition (none, i) (none, j) (joinTime t x) (joinTime t y) *
        C (none, i) (joinTime t x) 0 - C (none, j) (joinTime t y) 0 *
          Q.transition (none, i) (none, j) (joinTime t x) (joinTime t y)) t := by
  obtain ⟨V, φ, hV, hxV, hVd, hφx, hm, hφ, hc⟩ := A.exists_lift i j x hx.1 y hy.1 h
  have hL := isLift_joinTime (A := A) ⟨hV, hVd, hm, hφ, hc⟩
  obtain ⟨g, hg, hge⟩ := Q.exists_extension _ _ _ _ hL
  have hmem (s : ℝ) : joinTime s x ∈ {z | spaceProj z ∈ V} := by simpa using hxV
  have hfree (s : ℝ) : IsFree ((atlas A).axes (none, i)) (joinTime s x) :=
    (isRegularPoint_joinTime (o := none) hx trivial).2
  have hψ (s : ℝ) :
      joinTime ((joinTime s x) 0) (φ (spaceProj (joinTime s x))) = joinTime s y := by simp [hφx]
  have he (s : ℝ) :
      Q.transition (none, i) (none, j) (joinTime s x) (joinTime s y) = g (joinTime s x) := by
    rw [hge _ (hmem s) (hfree s), hψ]
  simp only [he]
  refine (hasDerivAt_joinTime ((hg.contDiffAt (hL.1.mem_nhds (hmem t))).differentiableAt
    (by simp))).congr_deriv ?_
  have h1 := connection_law hC hL (r := joinTime t x) (h := g) (by
    filter_upwards [hL.1.mem_nhds (hmem t), (isOpen_setOf_isFree _).mem_nhds (hfree t)]
      with z hz hzf
    exact ⟨hz, hzf, hge z hz hzf⟩) 0
  rw [jacobian_joinTime (by
    simpa using (hφ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)), hψ,
    Fin.sum_univ_succ] at h1
  simp only [blockOne, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_smul, zero_smul_end,
    Finset.sum_const_zero, add_zero] at h1
  rw [h1]
  exact (sub_sub_cancel _ _).symm

/-- The rate of change of `a⋆ r b` for rates `-c a` and `-d b` of the factors outside and
`r d - c r` of that inside. -/
theorem star_mul_rate {c : End3} (hc : star c = -c) (d a r b : End3) :
    star (-(c * a)) * (r * b) + star a * ((r * d - c * r) * b + r * -(d * b)) = 0 := by
  have h1 : (r * d - c * r) * b + r * -(d * b) = -(c * (r * b)) := by
    rw [sub_mul, mul_neg_end3, mul_assoc, mul_assoc]
    abel
  rw [h1, star_neg_end3, star_mul, hc, mul_neg_end3, neg_neg, mul_neg_end3, mul_assoc]
  exact add_neg_cancel _

/-- The rate of change of `a⋆ b` for rates `a c - d a` and `-d b` of the factors. -/
theorem star_turn_rate {c d : End3} (hc : star c = -c) (hd : star d = -d) (a b : End3) :
    star (a * c - d * a) * b + star a * -(d * b) = -(c * (star a * b)) := by
  have h1 : star (a * c - d * a) = star (a * c) - star (d * a) :=
    map_sub (starL' ℝ : End3 ≃L[ℝ] End3) _ _
  rw [h1, star_mul, star_mul, hc, hd, neg_mul_end3, mul_neg_end3, sub_neg_eq_add, add_mul,
    neg_mul_end3, mul_neg_end3, mul_assoc, mul_assoc, add_assoc, add_neg_cancel, add_zero]

/-- The adjoint of a rotation cancels it on the left. -/
theorem star_mul_mul {g : End3} (hg : IsRotation g) (a : End3) : star g * (g * a) = a := by
  rw [← mul_assoc, hg.1, one_mul]

/-- A rotation cancels its adjoint on the left. -/
theorem mul_star_mul {g : End3} (hg : IsRotation g) (a : End3) : g * (star g * a) = a := by
  rw [← mul_assoc, mul_star_of_isRotation hg, one_mul]

/-- A change of frames `r` which rotations `g` and `g'` turn to `r'`. -/
theorem turn_mul {g g' r r' : End3} (hg : IsRotation g) (hg' : IsRotation g')
    (h : r' * g = g' * r) (a : End3) : r * (star g * a) = star g' * (r' * a) := by
  rw [← star_mul_mul hg' r, ← h, mul_assoc, mul_assoc, mul_star_mul hg]

/-- Points of space with one image have one image at each time. -/
theorem chart_joinTime {i j : A.Index} {x y : Coord 3} (h : A.chart i x = A.chart j y)
    (o o' : Option Bool) (t : ℝ) :
    (atlas A).chart (o, i) (joinTime t x) = (atlas A).chart (o', j) (joinTime t y) :=
  Prod.ext rfl ((congrArg (A.chart i) (spaceProj_joinTime t x)).trans
    (h.trans (congrArg (A.chart j) (spaceProj_joinTime t y)).symm))

/-- **Temporal frames**: over a bundle which at negative times is pulled back from space a
connection has a temporal frame that is at the time `-1` the frame of space. -/
theorem exists_temporalFrame (hC : Q.IsConnection C)
    (hP : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      ∀ t < 0, Q.transition (some false, i) (some false, j) (joinTime t x) (joinTime t y) =
        P.transition i j x y) :
    ∃ K : FrameZeroForm (atlas A), IsTemporalFrame P Q C K ∧
      ∀ i, ∀ x ∈ A.domain i, K (some false, i) (joinTime (-1) x) = 1 := by
  have hD (i : A.Index) : {z : Coord 4 | spaceProj z ∈ A.domain i} = (atlas A).domain (none, i) :=
    Set.ext fun z => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  choose T hT hTr hT1 hTd using fun i : A.Index =>
    exists_timeTransport (A.isOpen_domain i) (c := fun z => C (none, i) z 0)
      ((hD i).symm ▸ hC.1 (none, i) 0) fun z => hC.2.2.1 _ _ _
  choose h hs hr he hd using exists_windowTurn hC
  have hneg (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) :
      joinTime (-1) x ∈ (atlas A).domain (some false, i) :=
    ⟨(by norm_num : (-1 : ℝ) < 0), by simpa using hx⟩
  let k (i : A.Index) (z : Coord 4) : End3 :=
    T i z * h (some false, i) (joinTime (-1) (spaceProj z))
  have hkr (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) (t : ℝ) :
      IsRotation (k i (joinTime t x)) :=
    isRotation_mul (hTr i _ (by simpa using hx)) (by simpa using hr _ _ (hneg i hx))
  have hk1 (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) :
      k i (joinTime (-1) x) = h (some false, i) (joinTime (-1) x) := by
    simp only [k, spaceProj_joinTime, hT1 i x hx, one_mul]
  have hkd (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) (t : ℝ) :
      HasDerivAt (fun s => k i (joinTime s x))
        (-(C (none, i) (joinTime t x) 0 * k i (joinTime t x))) t := by
    simp only [k, spaceProj_joinTime]
    refine ((hTd i x hx t).mul_const _).congr_deriv ?_
    rw [neg_mul_end3, mul_assoc]
  have key {i j : A.Index} {x y : Coord 3} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
      (hxy : A.chart i x = A.chart j y) (t : ℝ) :
      Q.transition (none, i) (none, j) (joinTime t x) (joinTime t y) * k i (joinTime t x) =
        k j (joinTime t y) * P.transition i j x y := by
    have hf (s : ℝ) : HasDerivAt (fun s => star (k j (joinTime s y)) *
        (Q.transition (none, i) (none, j) (joinTime s x) (joinTime s y) *
          k i (joinTime s x))) 0 s := by
      refine (((starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp_hasDerivAt s (hkd j hy.1 s)).mul
        ((hasDerivAt_transition hC hx hy hxy s).mul (hkd i hx.1 s))).congr_deriv ?_
      exact star_mul_rate (hC.2.2.1 _ _ _) _ _ _ _
    have h0 : (-1 : ℝ) ∈ window none := trivial
    have h1 : (-1 : ℝ) ∈ window (some false) := by norm_num [window]
    have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
      (fun s => (hf s).deriv) t (-1)
    beta_reduce at hc
    rw [hk1 i hx.1, hk1 j hy.1, he _ _ (isRegularPoint_joinTime hx h1),
      Q.transition_comp _ _ _ _ _ _ (isRegularPoint_joinTime hx h1)
        (isRegularPoint_joinTime hx h0) (isRegularPoint_joinTime hy h0) rfl
          (chart_joinTime hxy _ _ _),
      ← Q.transition_comp _ _ _ _ _ _ (isRegularPoint_joinTime hx h1)
        (isRegularPoint_joinTime hy h1) (isRegularPoint_joinTime hy h0)
          (chart_joinTime hxy _ _ _) rfl, ← he _ _ (isRegularPoint_joinTime hy h1)] at hc
    have hc' := hc.trans ((star_mul_mul (hr _ _ (isRegularPoint_joinTime hy h1).1) _).trans
      (hP i j x y hx hy hxy _ (by norm_num)))
    rw [← hc', mul_star_mul (hkr j hy.1 t)]
  have hks (p : (atlas A).Index) : ContDiffOn ℝ ∞ (fun z => star (h p z) * k p.2 z)
      ((atlas A).domain p) :=
    ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (hs p)).mul
      (((hT p.2).mono fun z hz => hz.2).mul ((hs (some false, p.2)).comp
        (contDiff_joinTime.comp (contDiff_const.prodMk spaceProj.contDiff)).contDiffOn
          fun z hz => hneg p.2 hz.2))
  refine ⟨fun p z => star (h p z) * k p.2 z, ⟨⟨hks, fun p z hz => ?_,
    fun p q z w hz hw hzw => ?_⟩, fun p z hz => ?_⟩, fun i x hx => ?_⟩
  · have h1 := hkr p.2 hz.2 (z 0)
    rw [joinTime_spaceProj] at h1
    exact isRotation_mul (isRotation_star (hr p z hz)) h1
  · obtain ⟨t, x, rfl⟩ : ∃ t x, z = joinTime t x := ⟨_, _, (joinTime_spaceProj z).symm⟩
    obtain ⟨u, y, rfl⟩ : ∃ u y, w = joinTime u y := ⟨_, _, (joinTime_spaceProj w).symm⟩
    obtain rfl : t = u := congrArg Prod.fst hzw
    have hx := isRegularPoint_snd hz
    have hy := isRegularPoint_snd hw
    have hxy := congrArg Prod.snd hzw
    change A.chart _ _ = A.chart _ _ at hxy
    simp only [spaceProj_joinTime] at hx hy hxy
    have h0 : t ∈ window none := trivial
    have e := (Q.transition_comp _ _ _ _ _ _ hz (isRegularPoint_joinTime hx h0)
      (isRegularPoint_joinTime hy h0) rfl (chart_joinTime hxy _ _ t)).trans
        (Q.transition_comp _ _ _ _ _ _ hz hw (isRegularPoint_joinTime hy h0) hzw rfl).symm
    rw [← he p _ hz, ← he q _ hw] at e
    change _ = _ * P.transition p.2 q.2 (spaceProj (joinTime t x)) (spaceProj (joinTime t y))
    rw [spaceProj_joinTime, spaceProj_joinTime, mul_assoc, ← key hx hy hxy t]
    exact turn_mul (hr p _ hz.1) (hr q _ hw.1) e _
  · obtain ⟨t, x, rfl⟩ : ∃ t x, z = joinTime t x := ⟨_, _, (joinTime_spaceProj z).symm⟩
    have hn := ((atlas A).isOpen_domain p).mem_nhds hz
    refine (hasDerivAt_joinTime (((hks p).contDiffAt hn).differentiableAt (by simp))).unique ?_
    have h1 := hasDerivAt_joinTime (((hs p).contDiffAt hn).differentiableAt (by simp))
    rw [hd p _ hz] at h1
    refine (((starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp_hasDerivAt t h1).mul
      (hkd p.2 (by simpa using hz.2) t)).congr_deriv ?_
    exact star_turn_rate (hC.2.2.1 _ _ _) (hC.2.2.1 _ _ _) _ _
  · change star (h (some false, i) (joinTime (-1) x)) * k i (joinTime (-1) x) = 1
    rw [hk1 i hx, (hr _ _ (hneg i hx)).1]

end GaugeAnalysis.WebTemporalGauge
