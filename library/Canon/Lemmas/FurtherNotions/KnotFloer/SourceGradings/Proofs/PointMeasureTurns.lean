/-
The point measures of a periodic domain and the turns of the map dual to its boundary.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.NullBoundary
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WoundRadius
import Canon.Lemmas.FloerAnalysis.CLS.CrossingFamilies
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.Naturality.PeriodicZero
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel

/-!
# Point measures and turns

Let `P` be a periodic domain of two transverse systems of circles `a` and `c` with the part
`∑ ja i • a i` of its boundary on the first system.  Between two generators of the two systems run
arcs on the circles `a` and back arcs on the circles `c`.  The map to the circle dual to the first
part of the boundary turns along these arcs by the difference of the point measures of `P` at the
two generators.

## Main results

* `FurtherNotions.KnotFloer.pointMeasureAt_eq_of_angles`: the point measure at a crossing.
* `FurtherNotions.KnotFloer.exists_angles`: a periodic domain as a function less angles of dual maps.
* `FurtherNotions.KnotFloer.sum_turns_eq`: point measures and turns.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherNotions.KnotFloer

section

variable {S : Type} [TopologicalSpace S] {d : ℕ} {a : Fin d → Circle → S}
  {u : Fin d → C(S, Circle)}

/-- The angle of a map to the circle is continuous where the map is not `-1`. -/
theorem continuousAt_arg_of_ne {v : C(S, Circle)} {p : S} (h : v p ≠ -1) :
    ContinuousAt (fun y => Complex.arg (v y)) p := by
  refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
    ⟨fun h' => h ?_, (v p).coe_ne_zero⟩)).comp (f := fun y => (v y : ℂ))
    (continuous_subtype_val.comp v.continuous).continuousAt
  rw [← Circle.exp_arg (v p), h']
  ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

/-- **A combination of angles near a circle.**  The maps `u k` are `-1` on the circles `a k` only.
Near a point of `a i` the combination of their angles is continuous, up to whole turns on the side
of `a i` where the imaginary part of `u i` is negative. -/
theorem exists_branch (hu : ∀ k x, u k x = -1 ↔ x ∈ range (a k))
    (ha : Pairwise (onFun Disjoint (range ∘ a))) (j : Fin d → ℤ) {i : Fin d} {p : S}
    (hp : p ∈ range (a i)) :
    ∃ F : S → ℝ, ContinuousAt F p ∧ F p = ∑ k, (j k : ℝ) * Complex.arg (u k p) ∧
      ∀ᶠ y in 𝓝 p, ∑ k, (j k : ℝ) * Complex.arg (u k y) =
        F y - 2 * π * (if (u i y : ℂ).im < 0 then j i else 0 : ℤ) := by
  classical
  have hone : -((u i p : Circle) : ℂ) = 1 := by
    rw [(hu i p).2 hp]
    simp
  have hcont : Continuous fun y => -((u i y : Circle) : ℂ) :=
    (continuous_subtype_val.comp (u i).continuous).neg
  let α : Fin d → S → ℝ := update (fun k y => Complex.arg (u k y)) i
    fun y => Complex.arg (-((u i y : Circle) : ℂ)) + π
  have hi : α i = fun y => Complex.arg (-((u i y : Circle) : ℂ)) + π := update_self ..
  have hk : ∀ {k}, k ≠ i → α k = fun y => Complex.arg (u k y) := fun h => update_of_ne h ..
  have hα : ∀ k, ContinuousAt (α k) p ∧ α k p = Complex.arg (u k p) := fun k => by
    rcases eq_or_ne k i with rfl | h
    · rw [hi]
      refine ⟨((Complex.continuousAt_arg (by rw [hone]; exact Complex.one_mem_slitPlane)).comp
        (f := fun y => -((u k y : Circle) : ℂ)) hcont.continuousAt).add continuousAt_const, ?_⟩
      simp only [hone, Complex.arg_one, zero_add]
      rw [show ((u k p : Circle) : ℂ) = -1 by rw [← hone, neg_neg], Complex.arg_neg_one]
    · rw [hk h]
      exact ⟨continuousAt_arg_of_ne fun h' => disjoint_left.1 (ha h) ((hu k p).1 h') hp, rfl⟩
  refine ⟨fun y => ∑ k, (j k : ℝ) * α k y,
    tendsto_finsetSum _ fun k _ => (hα k).1.const_mul _,
    Finset.sum_congr rfl fun k _ => by rw [(hα k).2], ?_⟩
  have hre : ∀ᶠ y in 𝓝 p, 0 < (-((u i y : Circle) : ℂ)).re :=
    (Complex.continuous_re.comp hcont).continuousAt.eventually (eventually_gt_nhds (by
      simp [hone]))
  filter_upwards [hre] with y hy
  have h0 : ∀ k, (j k : ℝ) * Complex.arg (u k y) = (j k : ℝ) * α k y -
      if k = i then 2 * π * (if (u i y : ℂ).im < 0 then j i else 0 : ℤ) else 0 := fun k => by
    split_ifs with h h'
    · subst h
      have e : α k y = Complex.arg (u k y) + 2 * π :=
        (congrFun hi y).trans (by
          linarith [Complex.arg_neg_eq_arg_add_pi_iff (x := (u k y : ℂ)) |>.2 (Or.inl h')])
      rw [e]
      ring
    · subst h
      have e : α k y = Complex.arg (u k y) := by
        refine (congrFun hi y).trans ?_
        have := (Complex.arg_neg_eq_arg_sub_pi_iff (x := (u k y : ℂ))).2 <| by
          rcases (not_lt.1 h').lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.symm, by simpa using hy⟩
        linarith
      rw [e]
      push_cast
      ring
    · rw [hk h, sub_zero]
  rw [Finset.sum_congr rfl fun k _ => h0 k, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

variable [ChartedSpace ℂ S]

/-- **The two sides of a circle near one of its points**, where the imaginary part of the dual map
is positive and negative. -/
theorem exists_sides (hu : ∀ k x, u k x = -1 ↔ x ∈ range (a k))
    (hu' : ∀ k θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (u k (sidePoint (a k) θ r) : ℂ).im < 0)
    (ha : Pairwise (onFun Disjoint (range ∘ a))) {i : Fin d} {p : S} (hp : p ∈ range (a i)) :
    ∃ R : Bool → Set S, (∀ e, IsOpen (R e)) ∧ Disjoint (R false) (R true) ∧
      (∀ e, Disjoint (R e) (curveUnion (range ∘ a))) ∧
      (∀ᶠ y in 𝓝 p, y ∉ curveUnion (range ∘ a) → ∃ e, y ∈ R e) ∧ (∀ e, p ∈ closure (R e)) ∧
      ∀ e, ∀ y ∈ R e, (u i y : ℂ).im < 0 ↔ e = true := by
  have hc : ∀ k, Continuous fun y => ((u k y : Circle) : ℂ) := fun k =>
    continuous_subtype_val.comp (u k).continuous
  -- the points off the other circles
  let N : Set S := {y | ∀ k, k ≠ i → u k y ≠ -1}
  have hN : IsOpen N := by
    have e : N = ⋂ k, ⋂ _ : k ≠ i, {y | u k y ≠ -1} := by
      ext
      simp [N]
    exact e ▸ isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (u k).continuous continuous_const
  have hpN : p ∈ N := fun k hk h => disjoint_left.1 (ha hk) ((hu k p).1 h) hp
  refine ⟨fun e => N ∩ {y | if e then (u i y : ℂ).im < 0 else 0 < (u i y : ℂ).im}, fun e => ?_,
    ?_, fun e => ?_, ?_, fun e => ?_, fun e y hy => ?_⟩
  · cases e
    · exact hN.inter (isOpen_lt continuous_const (Complex.continuous_im.comp (hc i)))
    · exact hN.inter (isOpen_lt (Complex.continuous_im.comp (hc i)) continuous_const)
  · exact disjoint_left.2 fun y h h' => lt_asymm (by simpa using h.2) (by simpa using h'.2)
  · refine disjoint_left.2 fun y h h' => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    have hk1 := (hu k y).2 hk
    rcases eq_or_ne k i with rfl | hki
    · have h2 := h.2
      cases e <;> simp [hk1] at h2
    · exact h.1 k hki hk1
  · have hre : ∀ᶠ y in 𝓝 p, (u i y : ℂ).re < 0 :=
      (Complex.continuous_re.comp (hc i)).continuousAt.eventually (eventually_lt_nhds (by
        simp [(hu i p).2 hp]))
    filter_upwards [hre, hN.mem_nhds hpN] with y hy hyN hya
    have hne : u i y ≠ -1 := fun h => hya (mem_iUnion.2 ⟨i, (hu i y).1 h⟩)
    have him : (u i y : ℂ).im ≠ 0 := fun h0 => hne <| by
      have h1 := Circle.normSq_coe (u i y)
      rw [Complex.normSq_apply, h0, mul_zero, add_zero] at h1
      ext
      refine Complex.ext ?_ (by simp [h0])
      simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
      nlinarith
    rcases lt_or_gt_of_ne him with h | h
    · exact ⟨true, hyN, h⟩
    · exact ⟨false, hyN, h⟩
  · obtain ⟨s, rfl⟩ := hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have ht := tendsto_sidePoint (a i) θ
    cases e
    · have hl : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun r (h : r < 0) => h.ne
      refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (ht.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hl (hu' i θ), self_mem_nhdsWithin,
        (ht.mono_left nhdsWithin_le_nhds).eventually (hN.mem_nhds hpN)] with r h h0 hr
      exact ⟨hr, pos_of_mul_neg_right h (le_of_lt h0)⟩
    · have hl : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsGT_le_nhdsNE 0
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (ht.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hl (hu' i θ), self_mem_nhdsWithin,
        (ht.mono_left nhdsWithin_le_nhds).eventually (hN.mem_nhds hpN)] with r h h0 hr
      exact ⟨hr, neg_of_mul_neg_right h (le_of_lt h0)⟩
  · have h := hy.2
    cases e
    · simpa using le_of_lt h
    · simpa using h

variable {c : Fin d → Circle → S} {v : Fin d → C(S, Circle)} {ja jc : Fin d → ℤ} {L : S → ℝ}
  {P : S → ℤ}

omit [ChartedSpace ℂ S] in
/-- An integral function that differs near a point from a continuous one by integers does so from
its value there. -/
theorem eventually_eq_add {m : S → ℤ} {R : S → ℝ} {p : S} (hR : ContinuousAt R p)
    (h0 : R p = 2 * π * P p) (h : ∀ᶠ y in 𝓝 p, 2 * π * P y = R y + 2 * π * m y) :
    ∀ᶠ y in 𝓝 p, P y = P p + m y := by
  have h2 := Real.two_pi_pos
  filter_upwards [h, hR.eventually (Metric.ball_mem_nhds _ h2)] with y h1 h3
  rw [h0, Real.dist_eq, show R y = 2 * π * ((P y - m y : ℤ) : ℝ) by push_cast; linarith,
    ← mul_sub, abs_mul, abs_of_pos h2, mul_lt_iff_lt_one_right h2] at h3
  have : |P y - m y - P p| < 1 := by exact_mod_cast h3
  have := Int.abs_lt_one_iff.1 this
  omega

variable (hu : ∀ k x, u k x = -1 ↔ x ∈ range (a k)) (hv : ∀ k x, v k x = -1 ↔ x ∈ range (c k))
  (hL : Continuous L) (hP : ∀ y, 2 * π * P y = L y - ∑ k, (ja k : ℝ) * Complex.arg (u k y) -
    ∑ k, (jc k : ℝ) * Complex.arg (v k y))

include hu hv hL hP

omit [ChartedSpace ℂ S] in
/-- An integral function that is a continuous one less angles of dual maps is constant near every
point off the circles. -/
theorem eventually_eq_of_angles {p : S}
    (hp : p ∉ curveUnion (range ∘ a) ∪ curveUnion (range ∘ c)) : ∀ᶠ y in 𝓝 p, P y = P p := by
  have h := eventually_eq_add (P := P) (m := 0) ((hL.continuousAt.sub
    (tendsto_finsetSum _ fun k _ =>
    (continuousAt_arg_of_ne fun h => hp (Or.inl (mem_iUnion.2 ⟨k, (hu k p).1 h⟩))).const_mul _)).sub
      (tendsto_finsetSum _ fun k _ => (continuousAt_arg_of_ne fun h =>
        hp (Or.inr (mem_iUnion.2 ⟨k, (hv k p).1 h⟩))).const_mul _)) (hP p).symm
    (Eventually.of_forall fun y => by simp [hP])
  simpa using h

/-- It jumps across a circle by its coefficient. -/
theorem hasJump_of_angles (ha : Pairwise (onFun Disjoint (range ∘ a)))
    (hu' : ∀ k θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (u k (sidePoint (a k) θ r) : ℂ).im < 0) {i : Fin d}
    {θ : ℝ} (h : a i (Circle.exp θ) ∉ curveUnion (range ∘ c)) : HasJump P (a i) θ (ja i) := by
  obtain ⟨F, hF, hFp, hFe⟩ := exists_branch hu ha ja (mem_range_self (f := a i) (Circle.exp θ))
  have hn := eventually_eq_add (P := P) (m := fun y => if (u i y : ℂ).im < 0 then ja i else 0)
    (R := fun y => L y - F y - ∑ k, (jc k : ℝ) * Complex.arg (v k y))
    ((hL.continuousAt.sub hF).sub (tendsto_finsetSum _ fun k _ => (continuousAt_arg_of_ne fun h' =>
        h (mem_iUnion.2 ⟨k, (hv k _).1 h'⟩)).const_mul _)) (by simp only [hFp, hP])
    (hFe.mono fun y hy => by simp only [hP, hy]; ring)
  have ht := tendsto_sidePoint (a i) θ
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ neg_zero).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with r (h0 : 0 < r) using neg_ne_zero.2 h0.ne'⟩
  filter_upwards [self_mem_nhdsWithin, nhdsGT_le_nhdsNE 0 (hu' i θ), hneg.eventually (hu' i θ),
    (ht.mono_left nhdsWithin_le_nhds).eventually hn,
    hneg.eventually ((ht.mono_left nhdsWithin_le_nhds).eventually hn)] with
    r (h0 : 0 < r) h1 h2 h3 h4
  rw [h3, h4, if_pos (neg_of_mul_neg_right h1 h0.le),
    if_neg (pos_of_mul_neg_right h2 (neg_nonpos.2 h0.le)).not_gt]
  ring

variable [RiemannSurface S]

/-- **The point measure at a crossing** is the value there and half the two jumps. -/
theorem pointMeasureAt_eq_of_angles (ha : IsCurveFamily a) (hc : IsCurveFamily c)
    (hac : Crosses a c)
    (hu' : ∀ k θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (u k (sidePoint (a k) θ r) : ℂ).im < 0)
    (hv' : ∀ k θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (v k (sidePoint (c k) θ r) : ℂ).im < 0) {i j : Fin d}
    {p : S} (hi : p ∈ range (a i)) (hj : p ∈ range (c j)) :
    pointMeasureAt (range ∘ a) (range ∘ c) P p = P p + ((ja i + jc j : ℤ) : ℚ) / 2 := by
  obtain ⟨F, hF, hFp, hFe⟩ := exists_branch hu (fun k l h => ha.disjoint h) ja hi
  obtain ⟨G, hG, hGp, hGe⟩ := exists_branch hv (fun k l h => hc.disjoint h) jc hj
  obtain ⟨A, hA, hA0, hAa, hAe, hAp, hAs⟩ := exists_sides hu hu' (fun k l h => ha.disjoint h) hi
  obtain ⟨C, hC, hC0, hCc, hCe, hCp, hCs⟩ := exists_sides hv hv' (fun k l h => hc.disjoint h) hj
  have hnear := eventually_eq_add (P := P)
    (m := fun y => (if (u i y : ℂ).im < 0 then ja i else 0) +
      if (v j y : ℂ).im < 0 then jc j else 0)
    (R := fun y => L y - F y - G y) ((hL.continuousAt.sub hF).sub hG)
    (by simp only [hFp, hGp, hP])
    ((hFe.and hGe).mono fun y hy => by simp only [hP, hy.1, hy.2]; push_cast; ring)
  rw [pointMeasureAt_of_sides (fun x hx y hy => BP.eq_of_mem_connectedComponentIn
    (fun q hq => eventually_eq_of_angles hu hv hL hP hq) hy)
    (MOV.exists_isCrossingChart_of_crosses ha hc hac ⟨mem_iUnion.2 ⟨i, hi⟩, mem_iUnion.2 ⟨j, hj⟩⟩)
    (hnear.and (hAe.and hCe)) hA hC hA0 hC0 hAa hCc (fun y hy => hy.2.1) (fun y hy => hy.2.2)
    hAp hCp (u := fun e => if e then ja i else 0) (v := fun e => P p + if e then jc j else 0)
    fun e e' y hy he he' _ => by
      rw [hy.1]
      simp only [hAs e y he, hCs e' y he']
      ring]
  push_cast
  simp
  ring

end

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {u v : Fin d → C(S, Circle)} {P : S → ℤ} {ja jc : Fin d → ℤ}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The exponential of a combination of angles. -/
theorem exp_sum_arg (u : Fin d → C(S, Circle)) (j : Fin d → ℤ) (y : S) :
    Circle.exp (∑ k, (j k : ℝ) * Complex.arg (u k y)) = (∏ k, u k ^ j k : C(S, Circle)) y := by
  rw [ContinuousMap.prod_apply]
  refine (map_sum Circle.expHom (fun k => (j k * Complex.arg (u k y) : ℝ)) Finset.univ).trans ?_
  show ∏ k, Circle.exp (j k * Complex.arg (u k y)) = _
  exact Finset.prod_congr rfl fun k _ => by rw [Circle.exp_intCast_mul, Circle.exp_arg]; rfl

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The class of a product of powers of maps to the circle. -/
theorem cls_prod_zpow (u : Fin d → C(S, Circle)) (j : Fin d → ℤ) :
    cls (∏ k, u k ^ j k) = ∑ k, j k • cls (u k) := by
  classical
  suffices h : ∀ A : Finset (Fin d), cls (∏ k ∈ A, u k ^ j k) = ∑ k ∈ A, j k • cls (u k) from h _
  intro A
  induction A using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, cls_one]
  | insert k A hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, cls_mul, cls_zsmul, ih]

/-- **The potential of a periodic domain** of the first and the last family: off their circles it
is a continuous function less the angles of the dual maps. -/
theorem exists_angles (hT : IsPointedTriple a b c z) (hP : HasPeriodicBoundary a b c z P ja 0 jc)
    (hreg : ∀ p ∈ offCurves (range ∘ a) (range ∘ c),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) p, P q = P p)
    (hu : ∀ k x, u k x = -1 ↔ x ∈ range (a k)) (hv : ∀ k x, v k x = -1 ↔ x ∈ range (c k))
    (hu' : ∀ k θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (u k (sidePoint (a k) θ r) : ℂ).im < 0)
    (hv' : ∀ k θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (v k (sidePoint (c k) θ r) : ℂ).im < 0)
    (hud : ∀ k, IsDualClass (a k) (cls (u k))) (hvd : ∀ k, IsDualClass (c k) (cls (v k))) :
    ∃ (L : C(S, ℝ)) (K : S → ℤ), (∀ y, 2 * π * K y = L y -
        ∑ k, (ja k : ℝ) * Complex.arg (u k y) - ∑ k, (jc k : ℝ) * Complex.arg (v k y)) ∧
      EqOn P K (offCurves (range ∘ a) (range ∘ c)) := by
  classical
  have := hT.1.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  have hc' := hc.isCurveFamily
  have hnull : IsNull ((∏ k, u k ^ ja k) * ∏ k, v k ^ jc k) := by
    rw [← cls_eq_zero_iff, cls_mul, cls_prod_zpow, cls_prod_zpow]
    refine eq_zero_of_forall_degree hS ha fun δ hδ => ?_
    obtain ⟨w, hw, -⟩ := exists_isDualClass hδ
    have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) w
    simp only [circleSum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    simp only [map_add, map_sum, map_zsmul, (hud _).degree_eq_neg hw (ha.1 _) hδ,
      (hvd _).degree_eq_neg hw (hc.1 _) hδ, smul_neg, Finset.sum_neg_distrib]
    rw [← neg_add, neg_eq_zero]
    exact h
  obtain ⟨F, hF⟩ := hnull
  have hex : ∀ y, ∃ m : ℤ, F y = (∑ k, (ja k : ℝ) * Complex.arg (u k y) +
      ∑ k, (jc k : ℝ) * Complex.arg (v k y)) + m * (2 * π) := fun y =>
    Circle.exp_eq_exp.1 (by
      rw [Circle.exp_add, exp_sum_arg, exp_sum_arg, ← hF]
      rfl)
  choose m hm using hex
  let L : C(S, ℝ) := F - ContinuousMap.const S (m z * (2 * π))
  let K : S → ℤ := fun y => m y - m z
  have hK : ∀ y, 2 * π * K y = L y - ∑ k, (ja k : ℝ) * Complex.arg (u k y) -
      ∑ k, (jc k : ℝ) * Complex.arg (v k y) := fun y => by
    show 2 * π * ((m y - m z : ℤ) : ℝ) = F y - m z * (2 * π) - _ - _
    rw [hm y]
    push_cast
    ring
  have hK' : ∀ y, 2 * π * K y = L y - ∑ k, (jc k : ℝ) * Complex.arg (v k y) -
      ∑ k, (ja k : ℝ) * Complex.arg (u k y) := fun y => (hK y).trans (sub_right_comm _ _ _)
  have hloc : ∀ p ∈ offCurves (range ∘ a) (range ∘ c), ∀ᶠ y in 𝓝 p, K y = K p := fun p hp =>
    eventually_eq_of_angles hu hv L.continuous hK hp
  have hKb : HasPeriodicBoundary a b c z K ja 0 jc := by
    refine ⟨fun p hp q hq => BP.eq_of_mem_connectedComponentIn (U' := offTriple a b c)
      (fun w hw => hloc w fun h => hw (h.elim (fun h => .inl (.inl h)) .inr)) hq, sub_self _,
      fun i => hasCircleJump_of_forall_hasJump fun θ hθ => hasJump_of_angles hu hv L.continuous hK
        (fun k l h => ha'.disjoint h) hu' fun h => hθ (.inl (.inr h)),
      fun i => hasCircleJump_of_forall_hasJump fun θ hθ => ?_,
      fun i => hasCircleJump_of_forall_hasJump fun θ hθ => hasJump_of_angles hv hu L.continuous hK'
        (fun k l h => hc'.disjoint h) hv' fun h => hθ (.inl (.inl h))⟩
    have hp := hloc (b i (Circle.exp θ)) fun h => hθ (.inl h)
    have ht := tendsto_sidePoint (b i) θ
    have hneg : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ neg_zero
    filter_upwards [nhdsWithin_le_nhds (ht.eventually hp),
      nhdsWithin_le_nhds (hneg.eventually (ht.eventually hp))] with r h1 h2
    rw [h1, h2, sub_self, Pi.zero_apply]
  refine ⟨L, K, hK, fun p hp => ?_⟩
  -- the region of the point meets the complement of the middle family
  have hopen : IsOpen (offCurves (range ∘ a) (range ∘ c)) := by
    have h1 : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (curveUnion (range ∘ g)) :=
      fun hg => isClosed_iUnion_of_finite fun k => (isCompact_range (hg.continuous k)).isClosed
    exact ((h1 ha').union (h1 hc')).isOpen_compl
  obtain ⟨q, hq, hqb⟩ := (dense_compl_iUnion_range hb').inter_open_nonempty _
    hopen.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩
  have hqo : q ∈ offCurves (range ∘ a) (range ∘ c) := connectedComponentIn_subset _ _ hq
  have hqT : q ∈ offTriple a b c := fun h => h.elim
    (fun h => h.elim (fun h => hqo (.inl h)) hqb) fun h => hqo (.inr h)
  rw [← hreg p hp q hq, ← BP.eq_of_mem_connectedComponentIn hloc hq]
  exact hP.eq_of_jumps hKb ha' hb' hc' hab.crosses
    (fun h => h.elim (fun h => h.elim ha.2.2.2 hb.2.2.2) hc.2.2.2) hqT
    (hc.2.2.1.subset_connectedComponentIn (fun h => hqT (.inr h)) subset_rfl hc.2.2.2)

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The sum of a function over the points of a tuple. -/
theorem sum_eq_sum_points {M : Type*} [AddCommMonoid M] (f : S → M) {p : Fin d → S}
    {x : SymmetricProductSpace S d} (h : SymmetricProductSpace.mk p = x) :
    ∑ k, f (p k) = ((SymmetricProductSpace.points x).map f).sum := by
  rw [← h, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
    List.sum_ofFn]
  rfl

/-- **Point measures and turns.**  Let `P` be a periodic domain of the first and the last family.
Along arcs from one generator to another on the circles `a` and back on the circles `c`, the map
dual to the part of its boundary on `a` turns by the difference of the point measures. -/
theorem sum_turns_eq (hT : IsPointedTriple a b c z) (hP : HasPeriodicBoundary a b c z P ja 0 jc)
    (hreg : ∀ p ∈ offCurves (range ∘ a) (range ∘ c),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) p, P q = P p)
    (hu : ∀ k x, u k x = -1 ↔ x ∈ range (a k))
    (hu' : ∀ k θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (u k (sidePoint (a k) θ r) : ℂ).im < 0)
    (hud : ∀ k, IsDualClass (a k) (cls (u k))) {x y : SymmetricProductSpace S d}
    {sa ea sc ec : Fin d → ℝ}
    (hsa : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = x)
    (hea : SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) = y)
    (hsc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = y)
    (hec : SymmetricProductSpace.mk (fun k => c k (Circle.exp (ec k))) = x)
    {Ha Hc : Fin d → ℝ → ℝ} (hHa : ∀ k, IsCircleLift (∏ i, u i ^ ja i) (a k) (Ha k))
    (hHc : ∀ k, IsCircleLift (∏ i, u i ^ ja i) (c k) (Hc k)) :
    ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hc k (ec k) - Hc k (sc k)) =
      2 * π * ((pointMeasure (range ∘ a) (range ∘ c) P x -
        pointMeasure (range ∘ a) (range ∘ c) P y : ℚ) : ℝ) := by
  have := hT.1.compactSpace
  have ha := hT.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  choose v hvd hv hv' using fun k => exists_isDualClass_cls (hT.2.2.2.1.1 k)
  obtain ⟨L, K, hK, hPK⟩ := exists_angles hT hP hreg hu hv hu' hv' hud hvd
  set A : S → ℝ := fun q => ∑ k, (ja k : ℝ) * Complex.arg (u k q) with hA
  set C : S → ℝ := fun q => ∑ k, (jc k : ℝ) * Complex.arg (v k q) with hC
  -- the lifts from the angles
  have hcont : ∀ {g : Fin d → Circle → S} {w : Fin d → C(S, Circle)} {j : Fin d → ℤ},
      IsCurveFamily g → (∀ k q, w k q = -1 ↔ q ∈ range (g k)) → ∀ k,
        Continuous fun t : ℝ => ∑ l, (j l : ℝ) * Complex.arg (w l (g k (Circle.exp t))) := by
    intro g w j hg hw k
    refine continuous_finsetSum _ fun l _ => Continuous.const_mul ?_ _
    rcases eq_or_ne l k with rfl | h
    · simp only [(hw l _).2 (mem_range_self _)]
      exact continuous_const
    · refine continuous_iff_continuousAt.2 fun t => (continuousAt_arg_of_ne fun h' =>
        disjoint_left.1 (hg.disjoint h) ((hw l _).1 h') (mem_range_self _)).comp
          (f := fun t : ℝ => g k (Circle.exp t)) ?_
      exact ((hg.continuous k).comp Circle.exp.continuous).continuousAt
  have hla : ∀ k, IsCircleLift (∏ i, u i ^ ja i) (a k) fun t => A (a k (Circle.exp t)) :=
    fun k => ⟨hcont ha hu k, fun t => exp_sum_arg u ja _⟩
  have hlc : ∀ k, IsCircleLift (∏ i, u i ^ ja i) (c k)
      fun t => L (c k (Circle.exp t)) - C (c k (Circle.exp t)) := fun k =>
    ⟨(L.continuous.comp ((hc.continuous k).comp Circle.exp.continuous)).sub (hcont hc hv k),
      fun t => by
        rw [← exp_sum_arg u ja]
        refine Circle.exp_eq_exp.2 ⟨K (c k (Circle.exp t)), ?_⟩
        have := hK (c k (Circle.exp t))
        simp only [hC]
        linarith⟩
  -- the point measures
  have hpm : ∀ {s t : Fin d → ℝ} {w : SymmetricProductSpace S d},
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = w →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = w →
      ((pointMeasure (range ∘ a) (range ∘ c) P w : ℚ) : ℝ) =
        ∑ k, (K (a k (Circle.exp (s k))) : ℝ) + (∑ k, (ja k : ℝ) + ∑ k, (jc k : ℝ)) / 2 := by
    intro s t w hs ht
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (ht.trans hs.symm)
    have h1 : ∀ k, pointMeasureAt (range ∘ a) (range ∘ c) K (a k (Circle.exp (s k))) =
        K (a k (Circle.exp (s k))) + ((ja k + jc (σ k) : ℤ) : ℚ) / 2 := fun k =>
      pointMeasureAt_eq_of_angles hu hv L.continuous hK ha hc hT.2.2.2.2.2.1.crosses hu' hv'
        (mem_range_self _) ⟨_, (congrFun hσ k).symm⟩
    rw [pointMeasure_congr hPK, pointMeasure, ← sum_eq_sum_points _ hs,
      Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, ← Finset.sum_div]
    push_cast
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ fun k => (jc k : ℝ)]
  have hx := sum_eq_sum_points (fun q => L q - C q) hec
  have hy := sum_eq_sum_points (fun q => L q - C q) hsc
  rw [← sum_eq_sum_points _ hsa] at hx
  rw [← sum_eq_sum_points _ hea] at hy
  have hKs : ∀ s : Fin d → ℝ, 2 * π * ∑ k, (K (a k (Circle.exp (s k))) : ℝ) =
      ∑ k, (L (a k (Circle.exp (s k))) - C (a k (Circle.exp (s k)))) -
        ∑ k, A (a k (Circle.exp (s k))) := fun s => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (hK _).trans (sub_right_comm _ _ _)
  have e1 : ∀ k, Ha k (ea k) - Ha k (sa k) =
      A (a k (Circle.exp (ea k))) - A (a k (Circle.exp (sa k))) := fun k => by
    linarith [(hHa k).sub_eq_sub (hla k) (sa k) (ea k)]
  have e2 : ∀ k, Hc k (ec k) - Hc k (sc k) = (L (c k (Circle.exp (ec k))) -
      C (c k (Circle.exp (ec k)))) - (L (c k (Circle.exp (sc k))) - C (c k (Circle.exp (sc k)))) :=
    fun k => by linarith [(hHc k).sub_eq_sub (hlc k) (sc k) (ec k)]
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun k _ => e2 k,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, hx, hy, Rat.cast_sub, hpm hsa hec, hpm hea hsc]
  linarith [hKs sa, hKs ea]

end FurtherNotions.KnotFloer

end
