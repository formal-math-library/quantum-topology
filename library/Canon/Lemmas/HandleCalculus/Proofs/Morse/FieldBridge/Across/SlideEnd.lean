/-
The tube of the end in the members of a twisted family which slide.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.SlideTubes

/-!
# The tube of the end

In the members with the parameters `(1, 1, σ, 1)` the tube of the end is straight near the
crossing: there it is the graph of the shift in the meridian region of the start, and elsewhere it
does not depend on `σ`.

## Main definitions

* `HandleCalculus.Cerf.TwistData.endTube`: the tube of the end;
* `HandleCalculus.Cerf.TwistData.endSide`: its closed hull.

## Main results

* `HandleCalculus.Cerf.IsTwist.endTube_eq_meridian`: the tube near the crossing;
* `HandleCalculus.Cerf.IsTwist.exists_of_endTube_eq_meridian`: only there it meets the region;
* `HandleCalculus.Cerf.IsTwist.endTube_far`: elsewhere it stays;
* `HandleCalculus.Cerf.IsTwist.endCore_cases`: the crossings of its core in all members.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition

namespace TwistData

variable {M : Type*} (D : TwistData M)

/-- The tube of the end in the member with the parameters `(1, 1, σ, 1)`. -/
def endTube (h : M → ℝ) (d : ℂ × ℂ → M) (σ : ℝ) : ℝ × ℂ → M :=
  sideTube (D.flow ![1, 1, σ, 1]) h (D.endBox d)

/-- The crossings of the closed side of the narrowed box of the end. -/
def endSide (h : M → ℝ) (d : ℂ × ℂ → M) (σ : ℝ) : Set M :=
  (fun q => crossPoint (D.flow ![1, 1, σ, 1]) h (D.endBox d q)) ''
    (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)

/-- The tube of the end lies in its hull. -/
theorem endTube_mem (h : M → ℝ) (d : ℂ × ℂ → M) (σ : ℝ) (q : ℝ × ℂ) :
    D.endTube h d σ q ∈ D.endSide h d σ :=
  ⟨boxSide q, ⟨mem_sphere_zero_iff_norm.2 (norm_boxSide_fst q),
    mem_closedBall_zero_iff.2 (norm_squash_lt_one q.2).le⟩, rfl⟩

end TwistData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : Fin m → ℂ × ℂ → M} {l k : Fin m}
  {v v' : ℝ} {D : TwistData M}

namespace IsTwist

variable (T : IsTwist g a b X φ c l k v v' D)
include T

/-- The hull of the tube of the end is compact. -/
theorem isCompact_endSide {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) :
    IsCompact (D.endSide (fun x => g x - a) (c k) σ) := by
  refine (((isCompact_sphere _ _).prod (isCompact_closedBall _ _))).image_of_continuousOn
    fun q hq => ?_
  obtain ⟨h1, h2⟩ := hq
  rw [mem_sphere_zero_iff_norm] at h1
  rw [mem_closedBall_zero_iff] at h2
  have hin : ((q.1, (⟨D.scale / 8 * q.2.re,
      D.scale * (D.normal * D.stretch) / 8 * q.2.im⟩ : ℂ)) : ℂ × ℂ) ∈ boxDomain :=
    ⟨h1.trans_lt one_lt_two, (T.end_lt_side h2).trans (T.side_mem.2.trans_lt one_lt_two)⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (contMDiffAt_crossPoint (T.family.isFlowCut _) (T.family.isFlow _)
    (T.crossPoint_endBox hσ h1 h2).1).continuousAt.comp ?_
  refine ContinuousAt.comp (g := c k) (f := fun q : ℂ × ℂ => ((q.1, (⟨D.scale / 8 * q.2.re,
    D.scale * (D.normal * D.stretch) / 8 * q.2.im⟩ : ℂ)) : ℂ × ℂ))
    ((T.family.isFlowBox 0 k).isLocalDiffeomorphAt _ hin).contMDiffAt.continuousAt ?_
  exact continuousAt_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (f := fun q : ℂ × ℂ => ((D.scale / 8 * q.2.re,
      D.scale * (D.normal * D.stretch) / 8 * q.2.im) : ℝ × ℝ)) (by fun_prop))

/-- The tube of the end over one period. -/
theorem exists_endTube_eq {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) (s : ℝ) (w : ℂ) :
    ∃ (s₀ : ℝ) (n : ℤ), s = s₀ + n * (2 * Real.pi) ∧ s₀ ∈ Ioc (-Real.pi) Real.pi ∧
      D.point φ (fun x => g x - v) (c k) (D.move ![1, 1, σ, 1] (D.endArg s₀ (squash w))) ∈
        IsFlowCut.crossed φ (fun x => g x - a) ∧
      D.endTube (fun x => g x - a) (c k) σ (s, w) = crossPoint φ (fun x => g x - a)
        (D.point φ (fun x => g x - v) (c k) (D.move ![1, 1, σ, 1] (D.endArg s₀ (squash w)))) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
    (show Circle.exp s = Circle.exp ((Circle.exp s : ℂ)).arg from Circle.ext (by
      rw [circleExp_arg (Circle.coe_ne_zero _), Circle.norm_coe, Complex.ofReal_one, div_one]))
  exact ⟨((Circle.exp s : ℂ)).arg, n, hn, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,
    T.endArg_crossed hσ ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      (norm_squash_lt_one w).le,
    (T.crossPoint_endBox hσ (norm_boxSide_fst (s, w)) (norm_squash_lt_one w).le).2⟩

/-- Near the crossing the straightened tube of the end is straight. -/
theorem straighten_endArg {x : ℝ} (hx : |x| < 8) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    D.straighten 1 (D.endArg (x / 16) (squash w)) = (⟨x, w.re / 8⟩, w.im / 8) := by
  have h := T.straighten_near (x / 16 / D.scale) w (by
    rw [abs_div, abs_of_pos T.scale_pos, div_le_div_iff₀ T.scale_pos (by linarith [T.scale_pos]),
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    nlinarith [T.scale_pos]) hw
  rw [show 16 * D.scale * (x / 16 / D.scale) = x by field_simp [T.scale_pos.ne']] at h
  exact h

/-- **The tube of the end near the crossing** is the graph of the shift in the meridian region. -/
theorem endTube_eq_meridian {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) {x : ℝ} (hx : |x| < 8) {w : ℂ}
    (hw : ‖w‖ ≤ 1) {G : ℝ} (hG : twistGraph ![1, 1, σ, 1] x = G) (hG3 : |G| ≤ 3)
    (h0 : (⟨x, G + w.re / 8⟩ : ℂ) ≠ 0) :
    D.endTube (fun x => g x - a) (c k) σ (x / 16, w) =
      D.meridian φ (fun x => g x - a) (c l) (⟨x, G + w.re / 8⟩, w.im / 8) := by
  have hs : |x / 16| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  obtain ⟨-, hmv, -, -⟩ := T.move_endArg (σ := σ)
    (by rcases hσ with rfl | rfl <;> simp) (s := x / 16) (hs.trans (by norm_num))
    (norm_squash_lt_one w).le
  rw [show twistShift ![1, 1, σ, 1] (D.straighten 1 (D.endArg (x / 16) (squash w))) =
      (⟨x, G + w.re / 8⟩, w.im / 8) by
    rw [T.straighten_endArg hx hw, twistShift, hG, add_comm (w.re / 8)]] at hmv
  have hwr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hwi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  obtain ⟨hG1, hG2⟩ := abs_le.1 hG3
  obtain ⟨-, hu⟩ := T.meridian_eq (⟨x, G + w.re / 8⟩, w.im / 8)
    (hx.le.trans (by norm_num))
    (show |G + w.re / 8| ≤ 12 by rw [abs_le]; constructor <;> linarith)
    (show |w.im / 8| ≤ 2 by rw [abs_le]; constructor <;> linarith)
  have harg : (boxSide (x / 16, w)).1.arg = x / 16 :=
    Circle.arg_exp (by linarith [(abs_lt.1 hs).1, Real.pi_gt_three])
      (by linarith [(abs_lt.1 hs).2, Real.pi_gt_three])
  refine (T.crossPoint_endBox hσ (norm_boxSide_fst (x / 16, w)) (norm_squash_lt_one w).le).2.trans
    ((congrArg (fun q => crossPoint φ (fun x => g x - a)
      (D.point φ (fun x => g x - v) (c k) q)) ?_).trans (hu h0).2)
  rw [harg]
  exact hmv

/-- The first member meets the meridian region only near the crossing. -/
theorem exists_of_endTube_eq_meridian {s : ℝ} {w : ℂ} {u : ℂ × ℝ}
    (hu1 : |u.1.re| < 8) (hu1' : |u.1.im| < 8) (hu2 : |u.2| < 1) (hu0 : u.1 ≠ 0)
    (he : D.endTube (fun x => g x - a) (c k) 0 (s, w) =
      D.meridian φ (fun x => g x - a) (c l) u) :
    ∃ (x : ℝ) (n : ℤ), |x| < 8 ∧ s = x / 16 + n * (2 * Real.pi) := by
  set e : ℂ × ℝ → M := D.point φ (fun x => g x - v) (c k)
  set P : Fin 4 → ℝ := ![1, 1, 0, 1]
  obtain ⟨s₀, n, hsn, hs₀, hcy, htube⟩ := T.exists_endTube_eq (.inl rfl) s w
  obtain ⟨hudom, hu⟩ := T.meridian_eq u (hu1.le.trans (by norm_num))
    (hu1'.le.trans (by norm_num)) (hu2.le.trans one_le_two)
  obtain ⟨huc, hucp⟩ := hu hu0
  have hkk : crossPoint φ (fun x => g x - a) (e (D.move P (D.endArg s₀ (squash w)))) =
      crossPoint φ (fun x => g x - a) (e (D.untwist 1 u)) := by
    rw [← htube, he]
    exact hucp.symm
  obtain ⟨r, hr⟩ := (crossPoint_eq_iff T.cut_low T.isFlow hcy).1 ⟨huc, hkk⟩
  obtain ⟨hrange, hlev, -⟩ := T.move_spec P (q := D.endArg s₀ (squash w))
    (by rw [T.coord_endArg]; exact hs₀)
    (by rw [T.coord_endArg]; exact T.end_lt_side (norm_squash_lt_one w).le)
  have hsame : e (D.move P (D.endArg s₀ (squash w))) = e (D.untwist 1 u) := by
    have h1 := crossPoint_eq_of_flow_eq T.cut T.isFlow (T.isFlow.map_zero _)
      (sub_eq_zero.2 hlev)
    have h2 := crossPoint_eq_of_flow_eq T.cut T.isFlow (T.isFlow.map_zero _)
      (sub_eq_zero.2 (T.apply_point hudom))
    have h3 := crossPoint_flow T.cut T.isFlow h1.1 r
    rw [hr, h2.2, h1.2] at h3
    exact h3.symm
  have hmove := T.injective_coord (T.injOn hrange
    ⟨⟨by linarith [(abs_lt.1 hudom.1).1, Real.pi_gt_three],
      by linarith [(abs_lt.1 hudom.1).2, Real.pi_gt_three]⟩, hudom.2⟩ hsame)
  have hdom : D.endArg s₀ (squash w) ∈ D.domain := by
    obtain ⟨K, -, hK, hfix, -⟩ := T.exists_support
    by_contra h'
    rw [hfix _ _ fun h'' => h' (hK h'')] at hmove
    exact h' (hmove ▸ hudom)
  have hs3 : |s₀| < 3 := by
    have h3 := hdom.1
    rwa [T.coord_endArg] at h3
  obtain ⟨-, hmv, -, -⟩ := T.move_endArg (σ := 0) (left_mem_Icc.2 zero_le_one) hs3
    (norm_squash_lt_one w).le
  have hre : (D.straighten 1 (D.endArg s₀ (squash w))).1.re = u.1.re := by
    rw [← (D.untwist 1).injective (hmv.symm.trans hmove)]
    rfl
  have hsmall : |s₀| < 1 / 2 := by
    by_contra! hge
    have hfar : 8 ≤ |(D.straighten 1 (D.endArg s₀ (squash w))).1.re| :=
      T.straighten_far (s₀ / D.scale) w (by
        rw [abs_div, abs_of_pos T.scale_pos,
          div_le_div_iff₀ (by linarith [T.scale_pos]) T.scale_pos]
        nlinarith [T.scale_pos])
    rw [hre] at hfar
    linarith
  refine ⟨16 * s₀, n, ?_, by rw [hsn]; ring⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  linarith

/-- Away from the crossing the tube of the end stays. -/
theorem endTube_far {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hs : ∀ n : ℤ, 4 / 16 ≤ |s - n * (2 * Real.pi)|) :
    D.endTube (fun x => g x - a) (c k) 1 (s, w) = D.endTube (fun x => g x - a) (c k) 0 (s, w) := by
  obtain ⟨s₀, n, hsn, hs₀, -, htube⟩ := T.exists_endTube_eq (.inl rfl) s w
  obtain ⟨s₁, n', hsn', hs₁, -, htube'⟩ := T.exists_endTube_eq (.inr rfl) s w
  obtain rfl : s₁ = s₀ := by
    have hn : |((n : ℝ) - n')| * (2 * Real.pi) < 2 * Real.pi := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_lt]
      rw [abs_of_pos Real.two_pi_pos]
      constructor <;> nlinarith [hs₀.1, hs₀.2, hs₁.1, hs₁.2]
    have : n = n' := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((n : ℝ) - n')| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      nlinarith [Real.two_pi_pos]
    subst this
    linarith
  rw [htube, htube']
  by_cases hdom : D.endArg s₁ (squash w) ∈ D.domain
  swap
  · obtain ⟨K, -, hK, hfix, -⟩ := T.exists_support
    rw [hfix _ _ fun h' => hdom (hK h'), hfix _ _ fun h' => hdom (hK h')]
  have hs3 : |s₁| < 3 := by
    have h3 := hdom.1
    rwa [T.coord_endArg] at h3
  obtain ⟨-, hmv, -, -⟩ := T.move_endArg (σ := 0) (left_mem_Icc.2 zero_le_one) hs3
    (norm_squash_lt_one w).le
  obtain ⟨-, hmv', -, -⟩ := T.move_endArg (σ := 1) (right_mem_Icc.2 zero_le_one) hs3
    (norm_squash_lt_one w).le
  have hs4 : 1 / 4 ≤ |s₁| := by
    have := hs n
    rw [hsn, add_sub_cancel_right] at this
    linarith
  have hx3 : 3 ≤ |(D.straighten 1 (D.endArg s₁ (squash w))).1.re| := by
    rcases le_or_gt (1 / 2) |s₁| with hbig | hsml
    · refine le_trans (by norm_num) (T.straighten_far (s₁ / D.scale) w ?_)
      rw [abs_div, abs_of_pos T.scale_pos, div_le_div_iff₀ (by linarith [T.scale_pos])
        T.scale_pos]
      nlinarith [T.scale_pos]
    · have hnear := T.straighten_endArg (x := 16 * s₁) (w := w) (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith) hw
      rw [mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0)] at hnear
      rw [hnear]
      show 3 ≤ |16 * s₁|
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      linarith
  rw [hmv, hmv']
  congr 3
  simp only [twistShift, twistGraph]
  rw [Real.smoothTransition.zero_of_nonpos (x := (9 - _ ^ 2) / 5) (by
    rw [div_nonpos_iff]
    right
    exact ⟨by nlinarith [sq_abs (D.straighten 1 (D.endArg s₁ (squash w))).1.re], by norm_num⟩)]
  simp

/-- In all members the crossing of a point of the core of the end is that of the first member or
lies in the middle plane of the meridian region. -/
theorem endCore_cases {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ = 1)
    (hc : c k (w, 0) ∈ IsFlowCut.crossed (D.flow ![1, 1, σ, 1]) fun x => g x - a) :
    crossPoint (D.flow ![1, 1, σ, 1]) (fun x => g x - a) (c k (w, 0)) =
        crossPoint (D.flow ![1, 1, 0, 1]) (fun x => g x - a) (c k (w, 0)) ∨
      ∃ u : ℂ × ℝ, u.1 ≠ 0 ∧ ‖u.1‖ ≤ 6 ∧ u.2 = 0 ∧
        crossPoint (D.flow ![1, 1, σ, 1]) (fun x => g x - a) (c k (w, 0)) =
          D.meridian φ (fun x => g x - a) (c l) u := by
  have harg : ((Circle.exp w.arg : Circle) : ℂ) = w := by
    rw [circleExp_arg (norm_pos_iff.1 (hw ▸ one_pos)), hw, Complex.ofReal_one, div_one]
  set q := D.endArg w.arg 0
  have hqc : D.coord q = (w.arg, 0) := by
    rw [T.coord_endArg]; exact Prod.ext rfl (Complex.ext (by simp) (by simp))
  have hr : (D.coord q).1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖(D.coord q).2‖ < D.side := by
    rw [hqc, norm_zero]
    exact ⟨⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, T.side_mem.1⟩
  obtain ⟨-, hiff, heq⟩ := T.crossPoint_side ![1, 1, σ, 1] hr.1 hr.2
  rw [hqc, harg] at hiff heq
  have hyc := hiff.1 hc
  obtain ⟨-, -, heq0⟩ := T.crossPoint_side ![1, 1, 0, 1] hr.1 hr.2
  rw [hqc, harg] at heq0
  have hy0 := T.endArg_crossed (σ := 0) (.inl rfl)
    (s := w.arg) ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ (z := 0) (by simp)
  have hsame : D.move ![1, 1, σ, 1] q = D.move ![1, 1, 0, 1] q →
      crossPoint (D.flow ![1, 1, σ, 1]) (fun x => g x - a) (c k (w, 0)) =
        crossPoint (D.flow ![1, 1, 0, 1]) (fun x => g x - a) (c k (w, 0)) := fun hm => by
    rw [heq hyc, hm, ← heq0 hy0]
  by_cases hdom : q ∈ D.domain
  swap
  · obtain ⟨K, -, hK, hfix, -⟩ := T.exists_support
    exact .inl (hsame (by rw [hfix _ _ fun h' => hdom (hK h'), hfix _ _ fun h' => hdom (hK h')]))
  have hs3 : |w.arg| < 3 := by
    have h3 := hdom.1
    rwa [hqc] at h3
  obtain ⟨-, hmv, -, -⟩ := T.move_endArg (σ := σ) hσ hs3 (z := 0) (by simp)
  obtain ⟨-, hmv0, -, -⟩ := T.move_endArg (σ := 0) (left_mem_Icc.2 zero_le_one) hs3 (z := 0)
    (by simp)
  obtain ⟨x', hx'⟩ := T.straighten_axis 1 (w.arg / D.scale)
  have hq' : D.straighten 1 q = ((x' : ℂ), 0) := by
    rw [← hx']
    congr 1
    exact Prod.ext (Complex.ext (by simp [q, TwistData.endArg]) (by simp [q, TwistData.endArg]))
      (by simp [q, TwistData.endArg])
  rcases le_or_gt 3 |x'| with hx3 | hx3
  · refine .inl (hsame ?_)
    rw [hmv, hmv0, hq']
    congr 1
    simp only [twistShift, twistGraph, Complex.ofReal_re]
    rw [Real.smoothTransition.zero_of_nonpos (x := (9 - x' ^ 2) / 5) (by
      rw [div_nonpos_iff]
      right
      exact ⟨by nlinarith [sq_abs x'], by norm_num⟩)]
    simp
  set G := twistGraph ![1, 1, σ, 1] x'
  have hG : |G| ≤ 3 := by
    rw [show G = -3 + 6 * σ * Real.smoothTransition ((9 - x' ^ 2) / 5) from
      twistGraph_slide σ (by linarith), abs_le]
    have h1 := mul_le_one₀ hσ.2 (Real.smoothTransition.nonneg ((9 - x' ^ 2) / 5))
      (Real.smoothTransition.le_one ((9 - x' ^ 2) / 5))
    have h2 := mul_nonneg hσ.1 (Real.smoothTransition.nonneg ((9 - x' ^ 2) / 5))
    constructor <;> linarith
  set u : ℂ × ℝ := (⟨x', G⟩, 0)
  have hmu : D.move ![1, 1, σ, 1] q = D.untwist 1 u := by
    rw [hmv, hq']
    simp [twistShift, u, G]
  have hu0 : u.1 ≠ 0 := fun h0 => by
    refine T.origin ?_
    rw [show (0 : ℂ × ℝ) = u from Prod.ext h0.symm rfl, ← hmu]
    exact hyc
  obtain ⟨-, hu⟩ := T.meridian_eq u (hx3.le.trans (by norm_num)) (hG.trans (by norm_num))
    (by simp [u])
  refine .inr ⟨u, hu0, (Complex.norm_le_abs_re_add_abs_im _).trans ?_, rfl, ?_⟩
  · show |x'| + |G| ≤ 6
    linarith
  · rw [heq hyc, hmu]
    exact (hu hu0).2

end IsTwist

end HandleCalculus.Cerf

end
