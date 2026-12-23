/-
The neck of the standard handle cut, and the capped handle as a diagram.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.Cutting.ImageFrames
import Canon.Lemmas.Lasagna.Twist.Handle.CappedShape
import Canon.Lemmas.Lasagna.Twist.Handle.Framing
import Canon.Lemmas.Lasagna.Twist.Handle.NeckFrames
import Canon.Lemmas.Lasagna.Twist.Handle.Splice

/-!
# Cutting the neck of the handle

A framing of the handle without horizontal winding may be made, up to isotopy, the image of `e₃`
along a band of the neck slightly longer than the tube.  Then the diagram is the tube inserted
into the part outside the neck ball, and the discs inserted into the same part make a diagram on
the capped handle.

## Main results

* `Lasagna.StandardHandle.exists_neckCut`: the two insertions.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Filter Function

noncomputable section

namespace Lasagna.StandardHandle

open Lasagna.TubeNeck (tubeSet discsSet tubeFrames discsFrames neckNormal barrel sideBarrel
  sideSign axis barrelFrames IsBarrelBasis IsTubeModel IsDiscsModel)
open FoldModel (neckLink fieldLength fieldLength_pos)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-- The unit vector off the slice. -/
private abbrev e₃ : E4 := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)

/-- Outside the ball the short barrels are the long one, with the same positive bases. -/
theorem outside_iff {x : E4} (h1 : 1 ≤ ‖straighten x‖) (h0 : |x 0| ≤ 1) :
    ((∃ b, x ∈ sideBarrel b) ↔ x ∈ barrel (4 / 5)) ∧
      ∀ q : TE4 × TE4, q.1.proj = x →
        ((∃ b, q ∈ barrelFrames 0 ((sideSign b * (4 / 5)) • axis) 1) ↔
          q ∈ barrelFrames (4 / 5) 0 1) := by
  have hge : ∀ b, x ∈ sideBarrel b → 4 / 5 ≤ sideSign b * x 0 := fun b hb => by
    have hp := TubeNeck.side_pos_of_mem hb
    have habs : |x 0| = sideSign b * x 0 := by
      rcases TubeNeck.sideSign_cases b with e | e <;> rw [e] at hp ⊢
      · rw [one_mul] at hp ⊢; exact abs_of_nonneg (by linarith)
      · rw [neg_one_mul] at hp ⊢; exact abs_of_nonpos (by linarith)
    by_contra hlt
    rw [not_le, ← habs] at hlt
    rw [straighten_of_abs_le hlt.le] at h1
    obtain ⟨n1, n2⟩ := TubeNeck.norm_le_one_iff_side hb
    exact hlt.ne (n2.1 (le_antisymm (n1.2 hlt.le) h1))
  have hbar : x ∈ barrel (4 / 5) → ∃ b, 4 / 5 ≤ sideSign b * x 0 := fun h => by
    have hge' : 4 / 5 ≤ |x 0| := not_lt.1 fun hlt => by
      linarith [(norm_straighten_lt_one_iff h h0).2 hlt]
    rcases le_total 0 (x 0) with hs | hs
    · exact ⟨true, by simpa [TubeNeck.sideSign, abs_of_nonneg hs] using hge'⟩
    · exact ⟨false, by simpa [TubeNeck.sideSign, abs_of_nonpos hs] using hge'⟩
  refine ⟨⟨fun ⟨b, hb⟩ => (TubeNeck.side_iff (hge b hb)).1.1 (TubeNeck.mem_sideBarrel_iff.1 hb),
    fun h => ?_⟩, fun q hqx => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hbar h
    exact ⟨b, TubeNeck.mem_sideBarrel_iff.2 ((TubeNeck.side_iff hb).1.2 h)⟩
  · rintro ⟨b, h12, y, hy, hp, hB⟩
    rw [one_smul] at hp
    have hxb : x ∈ sideBarrel b := hqx ▸ hp ▸ ⟨y, hy, rfl⟩
    have hy' : y = x - (sideSign b * (4 / 5)) • axis := by rw [← hqx, hp, add_sub_cancel_left]
    subst hy'
    obtain ⟨s1, s2⟩ := TubeNeck.side_iff (hge b hxb)
    exact ⟨h12, x, s1.1 hy, by rw [hqx, one_smul, zero_add], (s2 _ _).1 hB⟩
  · rintro ⟨h12, y, hy, hp, hB⟩
    rw [one_smul, zero_add, hqx] at hp
    subst hp
    obtain ⟨b, hb⟩ := hbar hy
    obtain ⟨s1, s2⟩ := TubeNeck.side_iff hb
    exact ⟨b, h12, _, s1.2 hy, by rw [hqx, one_smul, add_sub_cancel], (s2 _ _).2 hB⟩

/-- The inversion keeps the direction off the slice. -/
theorem fderiv_invert_single {y : E4} (hy : y ≠ spot) (h3 : y 3 = 0) :
    fderiv ℝ invert y e₃ = (10 * ‖y - spot‖ ^ 2)⁻¹ • e₃ := by
  have hn : ‖y - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have hc : HasFDerivAt (fun x : E4 => (10 * ‖x - spot‖ ^ 2)⁻¹) _ y :=
    (hasDerivAt_inv (show (10 : ℝ) * ‖y - spot‖ ^ 2 ≠ 0 by positivity)).comp_hasFDerivAt y
      ((((hasFDerivAt_id y).sub_const spot).norm_sq).const_mul 10)
  have h : HasFDerivAt invert _ y := hc.smul ((hasFDerivAt_id y).sub_const spot)
  rw [h.fderiv]
  simp [h3, spot, EuclideanSpace.inner_single_right]

namespace IsNeckChart

variable {φ : Ball (Manifold.Orientation.euclidean 4)} {L : E4 →L[ℝ] E4}
  {G : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {N : Set E4}

/-- On the long barrel the coordinates keep the direction off the slice. -/
theorem exists_fderiv_single (h : IsNeckChart φ L G N) {x : E4} (hx : x ∈ N)
    (hb : x ∈ barrel (4 / 5)) : ∃ k : ℝ, k ≠ 0 ∧ fderiv ℝ G x e₃ = k • e₃ := by
  obtain ⟨-, -, hL, hNo, -, hN, -⟩ := h
  obtain ⟨-, h1, e⟩ := hN x hx
  obtain ⟨l0, l1, l2, l3⟩ := hL e₃
  obtain ⟨-, a1, a2, a3⟩ := hL (straighten x)
  have hLe : L e₃ = L e₃ 3 • e₃ := by
    ext i
    fin_cases i
    · simpa using l0
    · simpa using l1
    · simpa using l2
    · simp
  have hε : L e₃ 3 ≠ 0 := fun h0 => by simp [h0] at l3
  set ε := L e₃ 3
  set a := L (straighten x)
  have hs : neckMap a ≠ spot := ne_spot_of_far
    (lt_norm_neckMap_sub_spot_of_sq_le (by rw [a1, a2]; exact h1)).le
  have ha3 : a 3 = 0 := by
    have : straighten x 3 = 0 := by rw [straighten_apply]; simpa [straightenMap] using hb.1
    rw [this] at a3
    simpa using a3
  have hn3 : neckMap a 3 = 0 := by rw [(neckMap_apply a).2.2, ha3]
  have hcurve : (fun s : ℝ => G (x + s • e₃)) =ᶠ[𝓝 0]
      fun s => invert (neckMap a + (s * ε) • e₃) := by
    have hc : Continuous fun s : ℝ => x + s • e₃ := by fun_prop
    filter_upwards [(hNo.preimage hc).mem_nhds (show (0 : ℝ) ∈ _ by simpa using hx)] with s hs
    have e1 : straighten (x + s • e₃) = straighten x + s • e₃ := by
      rw [straighten_apply, straighten_apply]
      ext i
      fin_cases i <;> simp [straightenMap]
    rw [(hN _ hs).2.2, e1, map_add, map_smul, hLe, smul_smul]
    refine congrArg invert ?_
    ext i
    fin_cases i <;> simp [neckMap, a]
  have h₁ : HasDerivAt (fun s : ℝ => G (x + s • e₃)) (fderiv ℝ G x e₃) 0 := by
    have hl : HasDerivAt (fun s : ℝ => x + s • e₃) e₃ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₃).const_add x
    have hd := ((G.contMDiff.contDiff).differentiable (by simp) x).hasFDerivAt
    exact hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h₂ : HasDerivAt (fun s : ℝ => invert (neckMap a + (s * ε) • e₃))
      (fderiv ℝ invert (neckMap a) (ε • e₃)) 0 := by
    have hl : HasDerivAt (fun s : ℝ => neckMap a + (s * ε) • e₃) (ε • e₃) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ε).smul_const e₃).const_add (neckMap a)
    exact ((contDiffAt_invert hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hl (by simp)
  have hne : ‖neckMap a - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hs)
  refine ⟨ε * (10 * ‖neckMap a - spot‖ ^ 2)⁻¹, mul_ne_zero hε (by positivity), ?_⟩
  rw [h₁.unique (h₂.congr_of_eventuallyEq hcurve), map_smul, fderiv_invert_single hs hn3,
    smul_smul]

/-- Near the long barrel the meridional part is on the left. -/
theorem merid_neg (h : IsNeckChart φ L G N) {x : E4} (hx : x ∈ N) :
    (merid (uninvert (G x))).re < 0 := by
  obtain ⟨-, -, hL, -, -, hN, -⟩ := h
  obtain ⟨-, h1, e⟩ := hN x hx
  obtain ⟨-, a1, a2, -⟩ := hL (straighten x)
  have h1' : L (straighten x) 1 ^ 2 + L (straighten x) 2 ^ 2 ≤ 1 := by rw [a1, a2]; exact h1
  rw [e, uninvert_invert (ne_spot_of_far (lt_norm_neckMap_sub_spot_of_sq_le h1').le)]
  show radial _ - 4 < 0
  linarith [radial_neckMap_le h1']

/-- Near the long barrel the coordinates lead into the open unit ball. -/
theorem norm_lt_one (h : IsNeckChart φ L G N) {x : E4} (hx : x ∈ N) : ‖G x‖ < 1 := by
  obtain ⟨-, -, hL, -, -, hN, -⟩ := h
  obtain ⟨-, h1, e⟩ := hN x hx
  obtain ⟨-, a1, a2, -⟩ := hL (straighten x)
  have := lt_norm_neckMap_sub_spot_of_sq_le (x := L (straighten x)) (by rw [a1, a2]; exact h1)
  rw [e, norm_invert]
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- The ball of the chart meets the handle in the tube. -/
theorem ball_mem_carrier_iff (h : IsNeckChart φ L G N) {p : E4} (hp : ‖p‖ ≤ 1) :
    φ.toFun p ∈ carrier ↔ p ∈ tubeSet := by
  obtain ⟨-, hφ, hL, -⟩ := h
  obtain ⟨l0, l1, l2, l3⟩ := hL p
  have hn : ‖L p‖ = ‖p‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, l0, l1, l2, l3]
  rw [hφ, invert_neckMap_mem_carrier_iff (hn ▸ hp)]
  simp only [tubeSet, barrel, mem_inter_iff, mem_ofPred_eq, l0, l1, l2]
  rw [← pow_eq_zero_iff two_ne_zero, l3, pow_eq_zero_iff two_ne_zero]

end IsNeckChart

/-- **The neck cut.** -/
theorem exists_neckCut (U : DiscDiagram) (hU : U.surface.carrier = carrier) {m v : E4 → E4}
    {b : ℤ} (hm : U.surface.IsPartner sliceField m) (hmc : ContinuousOn m U.surface.carrier)
    (hcl : HasClass U m v 0 b) :
    ∃ (U' : DiscDiagram) (W S : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink)
      (O : Diagram (fun i : Option Empty => i.elim neckLink fun e : Empty => (e.elim : SphereLink))
        roundUnknot) (D₀ : DiscDiagram),
      U.IsIsotopicRel U' ∧ IsTubeModel W ∧ IsDiscsModel S ∧
      IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) U'.ball) U'.surface ∧
      IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D₀.ball) D₀.surface ∧
      D₀.surface.carrier = cappedSet ∧
      ∀ x ∈ discsSet, (O.ball none).toFun x ∈ cappedSet ∧ ‖(O.ball none).toFun x‖ < 1 := by
  classical
  obtain ⟨φ, L, G, N, δ, hc, hδ, hδ1, hbN, hpos⟩ := exists_positiveChart hU hm hmc
  obtain ⟨W, S, -, -, -, hW, hS, -⟩ := TubeNeck.exists_models
  obtain ⟨Q₀, hQc, -, -, hQf⟩ := TubeNeck.exists_barrelSurface (l := 4 / 5) (by norm_num) 0
    (s := 1) one_pos fieldLength_pos.ne'
  simp only [one_smul, zero_add, image_id'] at hQc
  have hP' := fun e : Bool => TubeNeck.exists_barrelSurface (l := 0) le_rfl
    ((sideSign e * (4 / 5)) • axis) (s := 1) one_pos fieldLength_pos.ne'
  simp only [one_smul] at hP'
  choose P' hP'c hP'b hP'n hP'f using hP'
  replace hP'c : ∀ e, (P' e).carrier = sideBarrel e := fun e => hP'c e
  obtain ⟨P, hPc, hPb, hPf, hPn⟩ := (P' true).exists_union (P' false) (by
    rw [hP'c, hP'c]
    refine disjoint_left.2 fun x h h' => ?_
    have e := (TubeNeck.side_pos_of_mem h).1
    have e' := (TubeNeck.side_pos_of_mem h').1
    simp [TubeNeck.sideSign] at e e'
    linarith)
  replace hPc : ∀ x, x ∈ P.carrier ↔ ∃ e, x ∈ sideBarrel e := fun x => by
    rw [hPc, hP'c, hP'c, mem_union, Bool.exists_bool, or_comm]
  replace hPb : P.boundary = ∅ := by rw [hPb, hP'b, hP'b, union_empty]
  replace hPf : ∀ q, q ∈ P.frames ↔ ∃ e, q ∈ barrelFrames 0 ((sideSign e * (4 / 5)) • axis) 1 :=
    fun q => by rw [hPf, hP'f, hP'f, mem_union, Bool.exists_bool, or_comm]
  replace hPn : P.normal = (fun x => (⟨x, fieldLength • e₃⟩ : TE4)) '' P.carrier := by
    rw [hPn, hP'n, hP'n, ← image_union, hP'c, hP'c,
      show P.carrier = sideBarrel true ∪ sideBarrel false from by
        ext x
        rw [hPc, Bool.exists_bool, mem_union, or_comm]]
    rfl
  have hGs : ContDiff ℝ ∞ G := G.contMDiff.contDiff
  let wG : E4 → E4 := fun z => fderiv ℝ G (G.symm z) (fieldLength • e₃)
  have hwGs : ContDiff ℝ ∞ wG :=
    ((hGs.fderiv_right (by simp)).comp G.symm.contMDiff.contDiff).clm_apply contDiff_const
  have hwG : ∀ x, wG (G x) = fderiv ℝ G x (fieldLength • e₃) := fun x => by
    simp only [wG, G.symm_apply_apply]
  have htan : ∀ x, tangentMap (𝓡 4) (𝓡 4) G (⟨x, fieldLength • e₃⟩ : TE4) = ⟨G x, wG (G x)⟩ :=
    fun x => by rw [tangentMap_euclidean_apply, hwG]
  set T := P.push G
  have hTn : T.normal = (fun z => (⟨z, wG z⟩ : TE4)) '' T.carrier := by
    show tangentMap (𝓡 4) (𝓡 4) G '' P.normal = _ '' (G '' P.carrier)
    rw [hPn, image_image, image_image]
    exact image_congr fun x _ => htan x
  -- the values of the framing
  obtain ⟨him, hφ, hL, hNo, hsub, -, hballs⟩ := id hc
  set B : Set E4 := G '' band δ with hBdef
  have hBcl : IsClosed B := ((isCompact_band δ).image hGs.continuous).isClosed
  have hBc : B ⊆ carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hc.mem_carrier_iff (hbN hx)).2 hx.1
  obtain ⟨ρ, hρ, hBρ⟩ := exists_lt_subset_ball hBcl
    (show B ⊆ ball (0 : E4) 1 by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 (hc.norm_lt_one (hbN hx)))
  have hBn : ∀ z ∈ B, ‖z‖ < ρ := fun z hz => mem_ball_zero_iff.1 (hBρ hz)
  have hbd : ∀ z ∈ U.surface.boundary, ‖z‖ = 1 := fun z hz => ((mem_boundary_iff U).1 hz).1
  have hbdcl : IsClosed U.surface.boundary := by
    obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, -, -, -, -, -, -, hbdr, -⟩ :=
      U.surface.exists_parametrization'
    rw [hbdr]
    exact ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := X) (n := ∞)
      (by simp)).isCompact.image hj.continuous).isClosed
  obtain ⟨hv, -, -, g, -, hg, hgl⟩ := id hcl
  obtain ⟨g₁, hg₁c, hg₁⟩ := U.surface.exists_code hm (hU.symm ▸ continuousOn_sliceField) hmc
    hwGs.continuous.continuousOn
  have hframe : ∀ z ∈ U.surface.carrier, ∃ q ∈ U.surface.frames, q.1.proj = z := fun z hz => by
    obtain ⟨O', T₁, T₂, hO', -, -, hT'⟩ := U.surface.exists_local_frames hz
    exact ⟨_, hT' z ⟨hz, mem_of_mem_nhds hO'⟩, rfl⟩
  have him₁ : ∀ z ∈ B, (g₁ z).im ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hqx⟩ := hframe (G x) (hU.symm ▸ hBc (mem_image_of_mem _ hx))
    obtain ⟨k, hk, e⟩ := hc.exists_fderiv_single (hbN hx) hx.1
    have := im_code_ne_zero hU hg₁ hq (mul_ne_zero fieldLength_pos.ne' hk) (by
      rw [hqx, hwG, map_smul, e, smul_smul])
    rwa [hqx] at this
  have hlog : IsLogEquiv B g₁ (winding 0 b) := by
    refine (IsLogEquiv.of_mem_slitPlane (g := fun _ => (1 : ℂ)) (hg₁c.mono (hU.symm ▸ hBc))
      continuousOn_const (fun _ _ => one_ne_zero) fun z hz => ?_).trans
      (IsLogEquiv.symm ?_)
    · rw [div_one]
      exact Complex.mem_slitPlane_iff.2 (.inr (him₁ z hz))
    · have hneg : ∀ z ∈ B, (merid (uninvert z)).re < 0 := by
        rintro _ ⟨x, hx, rfl⟩
        exact hc.merid_neg (hbN hx)
      refine ⟨fun z => (b : ℂ) * (((-merid (uninvert z)).arg + Real.pi : ℝ) * Complex.I), ?_,
        fun z hz => ?_⟩
      · refine continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn ?_).mul
          continuousOn_const)
        refine fun z hz => (ContinuousAt.add ?_ continuousAt_const).continuousWithinAt
        exact ContinuousAt.comp (g := Complex.arg) (f := fun z => -merid (uninvert z))
          (Complex.continuousAt_arg
            (Complex.mem_slitPlane_iff.2 (.inl (by simpa using hneg z hz))))
          (continuous_merid.continuousAt.comp
            (contDiffAt_uninvert (mem_carrier_iff.1 (hBc hz)).1).continuousAt).neg
      · have hne := merid_ne_zero (mem_carrier_iff.1 (hBc hz)).2.2
        have e := dir_eq_exp (neg_ne_zero.2 hne)
        rw [norm_neg, neg_div] at e
        have hd : meridDir (uninvert z) =
            Complex.exp (((-merid (uninvert z)).arg + Real.pi : ℝ) * Complex.I) := by
          push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← e, meridDir]
          ring
        simp [winding, hd, ← Complex.exp_int_mul]
  let w : E4 → E4 := fun z => if ‖z‖ < ρ then wG z else FlatDisc.normalVector
  let gw : E4 → ℂ := fun z => if ‖z‖ < ρ then g₁ z else g z
  have hwB : ∀ z ∈ B, w z = wG z ∧ gw z = g₁ z := fun z hz => by
    simp only [w, gw, if_pos (hBn z hz), and_self]
  have hwbd : ∀ z ∈ U.surface.boundary, w z = v z ∧ gw z = g z := fun z hz => by
    have hn : ¬‖z‖ < ρ := by rw [hbd z hz]; linarith
    exact ⟨(if_neg hn).trans (field_of_mem_boundary U hv hz).symm, if_neg hn⟩
  set Ow : Set E4 := Metric.ball 0 ρ ∪ {z | ρ < ‖z‖}
  have hwO : ContDiffOn ℝ ∞ w Ow := by
    rintro z (hz | hz)
    · refine (hwGs.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact if_pos (mem_ball_zero_iff.1 hy)
    · refine ((contDiffAt_const (c := FlatDisc.normalVector)).congr_of_eventuallyEq
        (f₁ := w) ?_).contDiffWithinAt (n := ∞) (s := Ow)
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show ρ < ‖z‖ from hz)] with y hy
      exact if_neg (not_lt.2 (le_of_lt (show ρ < ‖y‖ from hy)))
  obtain ⟨Nf, U', hNs, hNA, hU'c, hU'f, hcl', hiso⟩ := exists_normalForm U hU hm hmc hcl
    (A := B ∪ U.surface.boundary) (O := Ow) (w := w) (gw := gw) (hBcl.union hbdcl)
    (isOpen_ball.union (isOpen_lt continuous_const continuous_norm))
    (union_subset (fun z hz => Or.inl (hBρ hz))
      fun z hz => Or.inr (show ρ < ‖z‖ by rw [hbd z hz]; exact hρ)) hwO
    (fun z hz => ⟨Or.inr hz, (hwbd z hz).1⟩)
    (fun q hq hqA => by
      rcases hqA with h | h
      · rw [(hwB _ h).1, (hwB _ h).2]
        exact hg₁ q hq
      · rw [(hwbd _ h).1, (hwbd _ h).2]
        exact hg q hq)
    (by
      obtain ⟨l₁, hl₁, hl₁e⟩ := hlog
      obtain ⟨l₂, hl₂, hl₂e⟩ := hgl.mono (K' := U.surface.boundary ∩ carrier)
        fun z hz => hU.symm ▸ hz.2
      refine ⟨fun z => if ‖z‖ < ρ then l₁ z else l₂ z, ?_, fun z hz => ?_⟩
      · rw [union_inter_distrib_right]
        refine ContinuousOn.union_of_isClosed ?_ ?_ (hBcl.inter isCompact_carrier.isClosed)
          (hbdcl.inter isCompact_carrier.isClosed)
        · exact (hl₁.mono inter_subset_left).congr fun z hz => if_pos (hBn z hz.1)
        · refine hl₂.congr fun z hz => if_neg ?_
          rw [hbd z hz.1]
          linarith
      · rcases hz.1 with h | h
        · rw [(hwB z h).2]
          simp only [hBn z h, if_true]
          exact hl₁e z h
        · rw [(hwbd z h).2]
          simp only [hbd z h, show ¬((1 : ℝ) < ρ) from not_lt.2 hρ.le, if_false]
          exact hl₂e z ⟨h, hz.2⟩)
  obtain ⟨hn', -⟩ := hcl'
  -- the window
  set N' : Set E4 := N ∩ {x | |x 0| < 4 / 5 + δ}
  have hN'o : IsOpen N' := hNo.inter (isOpen_lt (contDiff_coord 0).continuous.abs continuous_const)
  have hmodels : tubeSet ∪ discsSet ⊆ N' := fun x hx =>
    ⟨hsub hx, show |x 0| < 4 / 5 + δ by linarith [(bounds_of_mem hx).1]⟩
  have hband : ∀ x ∈ N', x ∈ barrel (4 / 5) → x ∈ band δ := fun x hx hb =>
    ⟨hb, le_of_lt (show |x 0| < 4 / 5 + δ from hx.2)⟩
  -- on the band the framing is the image of `e₃` and the frames those of the long barrel
  have hnormal : ∀ x ∈ band δ, Nf (G x) = wG (G x) ∧
      (⟨G x, wG (G x)⟩ : TE4) ∈ U'.surface.normal := fun x hx => by
    have hz : G x ∈ B := mem_image_of_mem _ hx
    have e : Nf (G x) = wG (G x) := (hNA (Or.inl hz)).trans (hwB _ hz).1
    refine ⟨e, ?_⟩
    rw [hn', hU'c, ← e]
    exact mem_image_of_mem _ (hBc hz)
  have hframes : ∀ x ∈ band δ, ∀ q : TE4 × TE4, q.1.proj = G x →
      (q ∈ U'.surface.frames ↔ q ∈ (Q₀.push G).frames) := fun x hx q hq => by
    have h0 : ((⟨x, alongVec x⟩ : TE4), (⟨x, circleVec x⟩ : TE4)) ∈ barrelFrames (4 / 5) 0 1 :=
      ⟨rfl, x, hx.1, by simp, isBarrelBasis_band (by linarith) hx⟩
    rw [hU'f]
    exact Surface.mem_frames_iff_of_mem (hpos _ h0 hx) (mem_image_of_mem _ (hQf.symm ▸ h0)) hq
  have htube : ∀ {x}, x ∈ tubeSet → x ∈ band δ := fun {x} hx =>
    hband x (hmodels (Or.inl hx)) hx.1
  -- the sphere of the ball is crossed along the neck link
  have htubeframe : ∀ q ∈ tubeFrames,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) φ.toFun) (tangentMap (𝓡 4) (𝓡 4) φ.toFun) q ∈
        U'.surface.frames := by
    intro q hq
    obtain ⟨⟨h12, x, hx, hp, hB'⟩, ha⟩ := id hq
    have hxt : q.1.proj ∈ tubeSet := by
      rw [one_smul, zero_add] at hp
      exact ⟨hp ▸ hx, ha⟩
    rw [Prod.map_apply, ← hc.tangentMap_eq (Or.inl hxt),
      ← hc.tangentMap_eq (show q.2.proj ∈ _ from h12.symm ▸ Or.inl hxt), hU'f]
    exact hpos q ⟨h12, x, hx, hp, hB'⟩ (htube hxt)
  have htubenormal : ∀ u ∈ neckNormal tubeSet,
      tangentMap (𝓡 4) (𝓡 4) φ.toFun u ∈ U'.surface.normal := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hc.tangentMap_eq (show x ∈ _ from Or.inl hx)]
    exact mem_of_eq_of_mem (htan x) (hnormal x (htube hx)).2
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have htm : ∀ v : TangentBundle (𝓡 3) (sphere (0 : E4) 1),
      tangentMap (𝓡 3) (𝓡 4) φ.sphereMap v = tangentMap (𝓡 4) (𝓡 4) φ.toFun
        (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v) := fun v => by
    rw [show φ.sphereMap = φ.toFun ∘ Subtype.val from rfl]
    exact tangentMap_comp_at v (φ.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) v.proj)
  have hcross : U'.surface.Crosses φ neckLink := by
    obtain ⟨w1, w2, w3⟩ := W.crosses_standard'
    rw [hW.1] at w1
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨hz, p, rfl⟩
        have hp : (p : E4) ∈ tubeSet :=
          (hc.ball_mem_carrier_iff (norm_eq_of_mem_sphere p).le).1 (hU'c ▸ hz)
        obtain ⟨p', hp', e⟩ := w1.le ⟨hp, p, rfl⟩
        exact ⟨p', hp', congrArg φ.sphereMap (Subtype.ext e)⟩
      · rintro ⟨p, hp, rfl⟩
        have hp' := (w1.ge (mem_image_of_mem _ hp)).1
        exact ⟨hU'c.symm ▸ (hc.ball_mem_carrier_iff (norm_eq_of_mem_sphere p).le).2 hp',
          p, rfl⟩
    · obtain ⟨a, ha, hfr⟩ := w2 v hv
      refine ⟨a, ha, ?_⟩
      rw [hW.2.1] at hfr
      have h := htubeframe _ hfr
      rw [Prod.map_apply, tangentMap_euclidean_apply] at h
      rw [htm, mfderiv_eq_fderiv]
      refine (congrArg (· ∈ U'.surface.frames) (Prod.ext ?_ ?_)).mp h
      · simp [Ball.standard, mfderiv_id]
        rfl
      · rfl
    · rintro _ ⟨v, hv, rfl⟩
      rw [htm]
      exact htubenormal _ (hW.2.2 ▸ w3 (mem_image_of_mem _ hv))
  obtain ⟨D₁, O, -, hOb, -, hOc, hOf, hOn, -⟩ :=
    U'.exists_insertion_of_crosses_outer φ neckLink him (fun e => e.elim) hcross
  -- the ball meets the handle in the tube
  have htubeim : φ.toFun '' tubeSet = U'.surface.carrier ∩ φ.image := by
    rw [hU'c]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hn := (bounds_of_mem (Or.inl hx)).2.1
      exact ⟨(hc.ball_mem_carrier_iff hn).2 hx,
        mem_image_of_mem _ (mem_closedBall_zero_iff.2 hn)⟩
    · rintro ⟨hz, x, hx, rfl⟩
      exact mem_image_of_mem _ ((hc.ball_mem_carrier_iff (mem_closedBall_zero_iff.1 hx)).1 hz)
  have hWin : IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) U'.ball)
      U'.surface := by
    refine ⟨fun e => e.elim, fun e => e.elim, ?_⟩
    rw [hOb]
    refine Surface.isUnionAlong_of_cut φ hOc hOf hOn (hW.1 ▸ htubeim) ?_ ?_
    · ext q
      refine ⟨?_, fun ⟨hq, hqi⟩ => Surface.mem_frames_image W.surface U'.surface ?_ hq
        (hW.1.symm ▸ htubeim.ge ⟨(U'.surface.proj_mem_carrier_of_mem_frames hq).1, hqi⟩)⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨htubeframe p (hW.2.1 ▸ hp), ?_⟩
        exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 (bounds_of_mem (Or.inl
          (hW.1 ▸ (W.surface.proj_mem_carrier_of_mem_frames hp).1))).2.1)
      · rintro _ ⟨p, hp, rfl⟩
        exact htubeframe p (hW.2.1 ▸ hp)
    · ext u
      refine ⟨?_, fun ⟨hu, hui⟩ => Surface.mem_normal_image W.surface U'.surface ?_ hu
        (hW.1.symm ▸ htubeim.ge ⟨U'.surface.proj_mem_carrier_of_mem_normal hu, hui⟩)⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨htubenormal p (hW.2.2 ▸ hp), ?_⟩
        exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 (bounds_of_mem (Or.inl
          (hW.1 ▸ W.surface.proj_mem_carrier_of_mem_normal hp))).2.1)
      · rintro _ ⟨p, hp, rfl⟩
        exact htubenormal p (hW.2.2 ▸ hp)
  -- the short barrels in the closed ball are the discs
  have hdisc : ∀ x, x ∈ P.carrier → (G x ∈ φ.image ↔ x ∈ discsSet) := by
    intro x hx
    obtain ⟨e, he⟩ := (hPc x).1 hx
    refine ⟨fun h => ⟨⟨e, he⟩, ?_⟩, fun h => ?_⟩
    · have hn := (hballs x).2.1 h
      by_contra hgt
      rw [not_le] at hgt
      have h0 : |x 0| ≤ 1 := by
        have hx0 : straighten x 0 = x 0 := by
          rw [straighten_apply]; exact (straightenMap_apply x).1
        rw [← hx0]
        exact (PiLp.norm_apply_le (straighten x) 0).trans hn
      have hp := TubeNeck.side_pos_of_mem he
      have h4 : 4 / 5 ≤ sideSign e * x 0 := by
        rcases TubeNeck.sideSign_cases e with hb | hb <;> rw [hb] at hp ⊢
        · rw [one_mul] at hp ⊢; rw [abs_of_nonneg (by linarith)] at hgt; linarith
        · rw [neg_one_mul] at hp ⊢; rw [abs_of_nonpos (by linarith)] at hgt; linarith
      have hb := (TubeNeck.side_iff h4).1.1 (TubeNeck.mem_sideBarrel_iff.1 he)
      obtain ⟨-, hcyl⟩ := (straighten_cylinder_iff h0).2 hb
      have h3 : straighten x 3 = 0 := ((straighten_cylinder_iff h0).2 hb).1
      have hx0 : straighten x 0 = x 0 := by
        rw [straighten_apply]; exact (straightenMap_apply x).1
      have hsq : ‖straighten x‖ ^ 2 = x 0 ^ 2 + 9 / 25 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs, h3, hx0]
        linarith
      rw [← sq_abs (x 0)] at hsq
      nlinarith [norm_nonneg (straighten x)]
    · refine (hballs x).2.2 ?_
      rw [straighten_of_abs_le h.2]
      exact (bounds_of_mem (Or.inr h)).2.1
  -- the splice
  set Os : Set E4 := G.symm ⁻¹' N' ∪ (U'.surface.carrier ∪ T.carrier)ᶜ with hOs
  have hclosed : IsClosed (U'.surface.carrier ∪ T.carrier) := by
    refine IsClosed.union (hU'c ▸ isCompact_carrier.isClosed) ?_
    obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, -, -, -, -, -, hcT, -⟩ := T.exists_parametrization'
    exact hcT ▸ (isCompact_range hj.continuous).isClosed
  have hwin : ∀ z ∈ Os, z ∈ U'.surface.carrier ∪ T.carrier → ∃ x ∈ N', G x = z := fun z hz hzc =>
    ⟨G.symm z, hz.resolve_right (not_not.2 hzc), G.apply_symm_apply z⟩
  have hbig : ∀ x, G x ∉ φ.toFun '' Metric.ball 0 1 → x ∈ N' →
      1 ≤ ‖straighten x‖ ∧ |x 0| ≤ 1 := fun x hx hxN =>
    ⟨not_lt.1 fun h => hx ((hballs x).1.2 h), by
      linarith [show |x 0| < 4 / 5 + δ from hxN.2]⟩
  have hcagree : ∀ x ∈ N', G x ∉ φ.toFun '' Metric.ball 0 1 →
      (G x ∈ T.carrier ↔ G x ∈ U'.surface.carrier) := fun x hxN hxB => by
    obtain ⟨h1, h0⟩ := hbig x hxB hxN
    show G x ∈ G '' P.carrier ↔ _
    rw [Function.Injective.mem_set_image (f := (G : E4 → E4)) G.injective, hPc, (outside_iff h1 h0).1, hU'c, hc.mem_carrier_iff hxN.1]
  have hbdry : ∀ z ∈ U'.surface.boundary, ‖z‖ = 1 := fun z hz =>
    ((mem_boundary_iff U').1 hz).1
  have hKO : φ.image ⊆ Os := fun z hz => by
    by_cases hzc : z ∈ U'.surface.carrier ∪ T.carrier
    · refine Or.inl ?_
      show G.symm z ∈ N'
      rcases hzc with h | ⟨x, hx, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := htubeim.ge ⟨h, hz⟩
        rw [← (hc.eq_ball (Or.inl hx)).1, G.symm_apply_apply]
        exact hmodels (Or.inl hx)
      · rw [G.symm_apply_apply]
        exact hmodels (Or.inr ((hdisc x hx).1 hz))
    · exact Or.inr hzc
  obtain ⟨R, hRc, hRb, hRf, hRn⟩ := U'.surface.exists_spliced T φ.isOpen_image_ball
    φ.isCompact_image.isClosed ((hN'o.preimage G.symm.contMDiff.continuous).union
      hclosed.isOpen_compl) (image_mono ball_subset_closedBall) hKO hNs hwGs hn' hTn
    (fun z hz hzB => by
      by_cases hzc : z ∈ U'.surface.carrier ∪ T.carrier
      · obtain ⟨x, hx, rfl⟩ := hwin z hz hzc
        exact hcagree x hx hzB
      · exact iff_of_false (fun h => hzc (Or.inr h)) fun h => hzc (Or.inl h))
    (fun z hz hzB => by
      have hTb : z ∉ T.boundary := by
        show z ∉ G '' P.boundary
        simp [hPb]
      refine iff_of_false hTb fun h => ?_
      have hzc : z ∈ U'.surface.carrier := by
        obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, -, -, -, -, hcS, hbS, -⟩ :=
          U'.surface.exists_parametrization'
        exact (hbS ▸ hcS ▸ image_subset_range _ _ : U'.surface.boundary ⊆ U'.surface.carrier) h
      obtain ⟨x, hx, rfl⟩ := hwin z hz (Or.inl hzc)
      exact (hc.norm_lt_one hx.1).ne (hbdry _ h))
    (fun q hq hqB => by
      by_cases hzc : q.1.proj ∈ U'.surface.carrier ∪ T.carrier
      · obtain ⟨x, hx, hxq⟩ := hwin _ hq hzc
        by_cases hxc : x ∈ barrel (4 / 5)
        · rw [hframes x (hband x hx hxc) q hxq.symm]
          obtain ⟨h1, h0⟩ := hbig x (hxq.symm ▸ hqB) hx
          show q ∈ _ '' P.frames ↔ q ∈ _ '' Q₀.frames
          constructor <;> rintro ⟨p, hp, rfl⟩
          all_goals
            have hpx : p.1.proj = x := G.injective hxq.symm
            refine mem_image_of_mem _ ?_
          · rw [hQf]
            exact ((outside_iff h1 h0).2 p hpx).1 ((hPf p).1 hp)
          · rw [hPf]
            exact ((outside_iff h1 h0).2 p hpx).2 (hQf ▸ hp)
        · have hnU : G x ∉ U'.surface.carrier := fun h =>
            hxc ((hc.mem_carrier_iff hx.1).1 (hU'c ▸ h))
          refine iff_of_false (fun h => hnU ?_) fun h => hnU ?_
          · exact (hcagree x hx (hxq.symm ▸ hqB)).1
              (hxq.symm ▸ (T.proj_mem_carrier_of_mem_frames h).1)
          · exact hxq.symm ▸ (U'.surface.proj_mem_carrier_of_mem_frames h).1
      · exact iff_of_false (fun h => hzc (Or.inr (T.proj_mem_carrier_of_mem_frames h).1))
          fun h => hzc (Or.inl (U'.surface.proj_mem_carrier_of_mem_frames h).1))
    (fun z hz hzB => by
      obtain ⟨x, hx, rfl⟩ := hwin z hz.2 (Or.inr hz.1)
      have hxb := (hc.mem_carrier_iff hx.1).1 (hU'c ▸ (hcagree x hx hzB).1 hz.1)
      exact (hnormal x (hband x hx hxb)).1.symm)
  -- the discs in the ball
  have hTK : T.carrier ∩ φ.image = φ.toFun '' discsSet := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      have hd := (hdisc x hx).1 hz
      exact ⟨x, hd, (hc.eq_ball (Or.inr hd)).1.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, (hPc x).2 hx.1, (hc.eq_ball (Or.inr hx)).1⟩,
        mem_image_of_mem _ (mem_closedBall_zero_iff.2 (bounds_of_mem (Or.inr hx)).2.1)⟩
  have hLn : ∀ x, ‖L x‖ = ‖x‖ := fun x => by
    obtain ⟨l0, l1, l2, l3⟩ := hL x
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, l0, l1, l2, l3]
  have hLimage : ∀ V : Set E4, (∀ x, L x ∈ V ↔ x ∈ V) →
      φ.toFun '' V = (invert ∘ neckMap) '' V := fun V hV => by
    have hsur : Surjective L := LinearMap.injective_iff_surjective.1 (show Injective L from
      fun x y e => by rw [← sub_eq_zero, ← norm_eq_zero, ← hLn, map_sub, e, sub_self, norm_zero])
    ext z
    constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨L x, (hV x).2 hx, (hφ x).symm⟩
    · obtain ⟨y, rfl⟩ := hsur x
      exact ⟨y, (hV y).1 hx, hφ y⟩
  have hR₀ : R.carrier = cappedSet := by
    rw [hRc, hTK, hU'c, cappedSet,
      hLimage _ fun x => by rw [mem_ball_zero_iff, hLn, ← mem_ball_zero_iff],
      hLimage discsSet fun x => by
        obtain ⟨l0, l1, l2, l3⟩ := hL x
        obtain ⟨-, a1, a2, a3⟩ := TubeNeck.axis_apply
        simp only [discsSet, mem_ofPred_eq, TubeNeck.mem_sideBarrel_iff, barrel,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a1, a2, a3, mul_zero, sub_zero, l0, l1, l2]
        rw [show L x 3 = 0 ↔ x 3 = 0 by
          rw [← pow_eq_zero_iff two_ne_zero, l3, pow_eq_zero_iff two_ne_zero]]]
  have hball1 : φ.image ⊆ Metric.ball 0 1 := him
  have hsphere : ∀ z : E4, ‖z‖ = 1 → z ∉ φ.image := fun z hz h =>
    (mem_ball_zero_iff.1 (hball1 h)).ne hz
  have hsphereB : ∀ z : E4, ‖z‖ = 1 → z ∉ φ.toFun '' Metric.ball 0 1 := fun z hz h =>
    hsphere z hz (image_mono ball_subset_closedBall h)
  let D₀ : DiscDiagram :=
    { ball := fun e => e.elim
      surface := R
      disjoint' := fun e => e.elim
      inter_image' := fun e => e.elim
      crosses' := fun e => e.elim
      image_subset' := fun e => e.elim
      carrier_subset' := hR₀ ▸ fun z hz =>
        mem_closedBall_zero_iff.2 (norm_le_one_of_mem_cappedSet hz).2
      crosses_standard' := by
        obtain ⟨c1, c2, c3⟩ := U'.crosses_standard'
        refine ⟨?_, fun v hv => ?_, fun u hu => ?_⟩
        · rw [← c1, hRc]
          ext z
          refine and_congr_left fun ⟨p, hp⟩ => ?_
          have hn : ‖z‖ = 1 := hp ▸ norm_eq_of_mem_sphere p
          simp [hsphere z hn, hsphereB z hn]
        · obtain ⟨a, ha, hfr⟩ := c2 v hv
          exact ⟨a, ha, hRf ▸ Or.inl ⟨hfr, hsphereB _ (norm_eq_of_mem_sphere v.proj)⟩⟩
        · obtain ⟨v, hv, rfl⟩ := hu
          exact hRn ▸ Or.inl ⟨c3 (mem_image_of_mem _ hv), hsphereB _ (norm_eq_of_mem_sphere v.proj)⟩
      boundary_eq' := by
        rw [hRb, show T.boundary = ∅ by show G '' P.boundary = ∅; simp [hPb], empty_inter,
          union_empty, (disjoint_left.2 fun z hz => hsphereB z (hbdry z hz)).sdiff_eq_left]
        rw [U'.boundary_eq', iUnion_of_empty, iUnion_of_empty] }
  refine ⟨U', W, S, O, D₀, hiso, hW, hS, hWin, ⟨fun e => e.elim, fun e => e.elim, ?_⟩, hR₀,
    fun x hd => ?_⟩
  · rw [hOb]
    refine ⟨?_, ?_, ?_⟩
    · show R.carrier = _
      rw [hOc, hS.1, ← hTK, hRc]
    · show R.frames = _
      rw [hRf, hOf, hS.2.1]
      congr 1
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hqi⟩
        have hd := (hdisc _ (P.proj_mem_carrier_of_mem_frames hp).1).1 hqi
        refine ⟨p, ⟨(hPf p).1 hp, hd.2⟩, ?_⟩
        have h2 := P.proj_snd_of_mem_frames hp
        exact Prod.ext (hc.tangentMap_eq (Or.inr hd)).symm
          (hc.tangentMap_eq (show p.2.proj ∈ _ from h2 ▸ Or.inr hd)).symm
      · rintro ⟨p, ⟨hpb, hpa⟩, rfl⟩
        have hp : p ∈ P.frames := (hPf p).2 hpb
        have hd : p.1.proj ∈ discsSet :=
          ⟨(hPc _).1 (P.proj_mem_carrier_of_mem_frames hp).1, hpa⟩
        have h2 := P.proj_snd_of_mem_frames hp
        refine ⟨⟨p, hp, Prod.ext (hc.tangentMap_eq (Or.inr hd))
          (hc.tangentMap_eq (show p.2.proj ∈ _ from h2 ▸ Or.inr hd))⟩,
          mem_image_of_mem _ (mem_closedBall_zero_iff.2 (bounds_of_mem (Or.inr hd)).2.1)⟩
    · show R.normal = _
      rw [hRn, hOn, hS.2.2]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hui⟩
        rw [hPn] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        have hd := (hdisc x hx).1 hui
        exact ⟨_, mem_image_of_mem _ hd, (hc.tangentMap_eq (Or.inr hd)).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨⟨_, hPn ▸ mem_image_of_mem _ ((hPc x).2 hx.1), hc.tangentMap_eq (Or.inr hx)⟩,
          mem_image_of_mem _ (mem_closedBall_zero_iff.2 (bounds_of_mem (Or.inr hx)).2.1)⟩
  · rw [hOb, ← hR₀, hRc, hTK]
    exact ⟨Or.inr (mem_image_of_mem _ hd), mem_ball_zero_iff.1
      (him (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (bounds_of_mem (Or.inr hd)).2.1)))⟩

end Lasagna.StandardHandle

end
