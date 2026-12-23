/-
The value of a dot on the capped standard handle.
-/
import Canon.Models.StatementNotions.DotSlide.DiscFill
import Canon.Models.StatementNotions.DotSlide.Cut
import Canon.Lemmas.Lasagna.SurfaceOrientation
import Canon.Lemmas.Lasagna.Twist.Collar
import Canon.Lemmas.Lasagna.Twist.Handle.CappedDisc
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.DotHomotopy
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Composite
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.Twist.Turn

/-!
# The dotted capped handle

A diagram without balls over the flat disc, dotted and labelled, has the value of the label if
cylinders over the round unknot do not see the framing: its framing is homotopic rel boundary to
one with which the dot of radius `1/2` about the centre leaves a cylinder.  The capped standard
handle is moved to the flat disc, so the same holds for it.

## Main results

* `Lasagna.Theory.of_evaluate_dotted_flatDisc`: a dotted flat disc.
* `Lasagna.StandardHandle.of_evaluate_dotted_capped`: **the dotted capped handle**.
-/

open scoped Manifold ContDiff Topology DirectSum RealInnerProductSpace
open Set Function Filter Metric Module

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

open DotSlide (circlePoint)

/-- A code without zeros on the flat disc which is `1` on the rim has an angle which vanishes
there. -/
private theorem exists_angle_flatDisc {g : E4 → ℂ} (hg : ContinuousOn g flatDisc)
    (hne : ∀ x ∈ flatDisc, g x ≠ 0) (h1 : ∀ t, g (circlePoint t) = 1) :
    ∃ θ : E4 → ℝ, ContinuousOn θ flatDisc ∧ (∀ t, θ (circlePoint t) = 0) ∧
      ∀ x ∈ flatDisc, (g x).re = ‖g x‖ * Real.cos (θ x) ∧ (g x).im = ‖g x‖ * Real.sin (θ x) := by
  classical
  have hcp : ∀ t, circlePoint t ∈ flatDisc := fun t =>
    ⟨(mem_closedBall_zero_iff.1 (sphere_subset_closedBall (DotSlide.circlePoint_mem t).1)),
      (DotSlide.circlePoint_mem t).2⟩
  let pt : ↑unitInterval × flatDisc → E4 := fun q => (q.1 : ℝ) • (q.2 : E4)
  have hpt : ∀ q, pt q ∈ flatDisc := fun q => by
    obtain ⟨h, h2, h3⟩ := q.2.2
    refine ⟨?_, by simp [pt, h2], by simp [pt, h3]⟩
    rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
    exact mul_le_one₀ q.1.2.2 (norm_nonneg _) h
  have hgc : Continuous fun q => g (pt q) := hg.comp_continuous (by fun_prop) hpt
  let H : C(↑unitInterval × flatDisc, Circle) :=
    ⟨fun q => ⟨‖g (pt q)‖⁻¹ • g (pt q), mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (hne _ (hpt q)))⟩,
      ((hgc.norm.inv₀ fun q => norm_ne_zero_iff.2 (hne _ (hpt q))).smul hgc).subtype_mk _⟩
  have hH : ∀ q, (H q : ℂ) = ‖g (pt q)‖⁻¹ • g (pt q) := fun _ => rfl
  set a₀ := Complex.arg (H (0, ⟨circlePoint 0, hcp 0⟩) : ℂ)
  have hH0 : ∀ a : flatDisc, H (0, a) = Circle.exp a₀ := fun a => by
    rw [Circle.exp_arg]
    exact Subtype.ext (by rw [hH, hH]; simp [pt])
  let F := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const flatDisc a₀) hH0
  have hF : ∀ q, Circle.exp (F q) = H q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ hH0) q
  let θ₀ : E4 → ℝ := fun x => if h : x ∈ flatDisc then F (1, ⟨x, h⟩) else 0
  have hθ₀ : ContinuousOn θ₀ flatDisc := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp ((continuous_const (y := (1 : ↑unitInterval))).prodMk
      continuous_id)).congr fun x => by simp [θ₀, x.2]
  have he : ∀ x ∈ flatDisc, (Circle.exp (θ₀ x) : ℂ) = ‖g x‖⁻¹ • g x := fun x hx => by
    simp only [θ₀, dif_pos hx, hF, hH]
    simp [pt]
  have hrim : ∀ t, Circle.exp (θ₀ (circlePoint t)) = 1 := fun t =>
    Subtype.ext (by rw [he _ (hcp t), h1]; simp)
  have hconst : ∀ t, θ₀ (circlePoint t) = θ₀ (circlePoint 0) := by
    have hc : Continuous fun t => θ₀ (circlePoint t) := hθ₀.comp_continuous
      (by unfold DotSlide.circlePoint; fun_prop) hcp
    exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hc continuous_const
      (funext fun t => (hrim t).trans (hrim 0).symm) 0 rfl)
  refine ⟨fun x => θ₀ x - θ₀ (circlePoint 0), hθ₀.sub continuousOn_const,
    fun t => sub_eq_zero.2 (hconst t), fun x hx => ?_⟩
  have e : (Circle.exp (θ₀ x - θ₀ (circlePoint 0)) : ℂ) = ‖g x‖⁻¹ • g x := by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hrim 0, inv_one, mul_one]
    exact he x hx
  rw [Circle.coe_exp] at e
  have hn := norm_ne_zero_iff.2 (hne x hx)
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] at er ei
  constructor
  · rw [er, mul_inv_cancel_left₀ hn]
  · rw [ei, mul_inv_cancel_left₀ hn]

namespace Theory

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)

/-- **A dotted flat disc has the value of the label.** -/
theorem of_evaluate_dotted_flatDisc (hI : A.IgnoresFraming roundUnknot)
    {D : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hc : D.surface.carrier = flatDisc)
    {G : Diagram (fun b : Option Empty => b.elim roundUnknot fun e => e.elim) roundUnknot}
    (hG : D.IsDottedOn G) {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    DirectSum.of (fun q => A.space roundUnknot q)
        (G.surface.degree N fun b : Option Empty => b.elim p fun e => e.elim)
        (A.evaluate G (fun b : Option Empty => b.elim p fun e => e.elim) fun b => match b with
          | none => x
          | some e => e.elim) =
      DirectSum.of (fun q => A.space roundUnknot q) p x := by
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  -- the rim
  have hbd : ∀ (E : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot) (y : E4),
      y ∈ E.surface.boundary ↔ ∃ t, y = circlePoint t := fun E y => by
    rw [E.boundary_eq', CapDiagram.carrier_roundUnknot]
    have e : ∀ t, Ball.standard.sphereMap (Knot.SphereTube.greatCircle 0 t) = circlePoint t :=
      fun t => by
        show ((Knot.SphereTube.greatCircle 0 t : sphere (0 : E4) 1) : E4) = _
        rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
        simp [DotSlide.circlePoint]
    constructor
    · rintro (⟨q, ⟨t, rfl⟩, rfl⟩ | h)
      · exact ⟨t, e t⟩
      · obtain ⟨i, -⟩ := mem_iUnion.1 h
        exact i.elim
    · rintro ⟨t, rfl⟩
      exact Or.inl ⟨_, ⟨t, rfl⟩, e t⟩
  have hbsub : D.surface.boundary ⊆ D.surface.carrier := fun y hy => by
    obtain ⟨t, rfl⟩ := (hbd D y).1 hy
    rw [hc]
    exact ⟨mem_closedBall_zero_iff.1 (sphere_subset_closedBall (DotSlide.circlePoint_mem t).1),
      (DotSlide.circlePoint_mem t).2⟩
  have hflat : IsPreconnected flatDisc := by
    refine Convex.isPreconnected fun y hy z hz a b ha hb hab => ⟨?_, ?_, ?_⟩
    · exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : E4) 1
        (mem_closedBall_zero_iff.2 hy.1) (mem_closedBall_zero_iff.2 hz.1) ha hb hab)
    · simp [hy.2.1, hz.2.1]
    · simp [hy.2.2, hz.2.2]
  have hDf : D.surface.frames = FlatDisc.discFrames := by
    refine (Surface.frames_eq_of_side (hc.trans hUc.symm) fun y hy => ?_).trans hUf
    obtain ⟨v, hv, -⟩ : (Knot.SphereTube.greatCircle 0 0) ∈ roundUnknot.carrier :=
      CapDiagram.carrier_roundUnknot.superset ⟨0, rfl⟩
    obtain ⟨a, ha, hq⟩ := D.crosses_standard'.2.1 v hv
    obtain ⟨a', ha', hq'⟩ := U.crosses_standard'.2.1 v hv
    refine ⟨_, subset_rfl, hc ▸ hflat, hy, _, hq, _, hq', rfl,
      (D.surface.proj_mem_carrier_of_mem_frames hq).2, innerₛₗ ℝ (v.proj : E4), inner_sphereVec v,
      ?_, ?_⟩
    · show 0 < ⟪(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a⟫
      rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
      exact ha.trans_eq (real_inner_comm _ _)
    · show 0 < ⟪(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a'⟫
      rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
      exact ha'.trans_eq (real_inner_comm _ _)
  have hrimN : ∀ (E : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot) (t : ℝ),
      (⟨circlePoint t, EuclideanSpace.single 2 1⟩ : TangentBundle (𝓡 4) E4) ∈
        E.surface.normal := fun E t => by
    have h := E.crosses_standard'.2.2 (mem_image_of_mem _
      (mem_range_self (f := (Knot.SphereTube.tube 0).coreField 1 0) t))
    rw [show tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap
      ((Knot.SphereTube.tube 0).coreField 1 0 t) = tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : E4) 1 → E4) ((Knot.SphereTube.tube 0).coreField 1 0 t) from rfl,
      FlatDisc.tangentMap_coe_coreField] at h
    rwa [show FlatDisc.plane !₂[Real.cos t, Real.sin t] = circlePoint t by
      rw [FlatDisc.plane_apply]; simp [DotSlide.circlePoint]] at h
  -- the standard field
  let c : E4 → ℝ := fun y => 1 / 2 + Real.smoothTransition (4 * ‖y‖ ^ 2 - 2) / 2
  have hc_pos : ∀ y, 0 < c y := fun y => by
    have := Real.smoothTransition.nonneg (4 * ‖y‖ ^ 2 - 2)
    simp only [c]
    linarith
  let n₀ : E4 → E4 := fun y => c y • EuclideanSpace.single 2 1
  let m₀ : E4 → E4 := fun _ => EuclideanSpace.single 3 1
  have hn₀ : ContDiff ℝ ∞ n₀ := (contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).div_const _)).smul
      contDiff_const
  have hrim₀ : ∀ t, n₀ (circlePoint t) = EuclideanSpace.single 2 1 := fun t => by
    have e : c (circlePoint t) = 1 := by
      simp only [c, mem_sphere_zero_iff_norm.1 (DotSlide.circlePoint_mem t).1]
      rw [Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    simp [n₀, e]
  have hm : D.surface.IsPartner n₀ m₀ := fun q hq => by
    rw [hDf] at hq
    obtain ⟨y, u, v, -, huv, rfl⟩ := hq
    show 0 < vol (FlatDisc.plane u) (FlatDisc.plane v) (n₀ (FlatDisc.plane y))
      (m₀ (FlatDisc.plane y))
    simp [vol_eq, n₀, m₀, FlatDisc.plane_apply]
    exact mul_pos (by linarith) (hc_pos _)
  have ht₀ : ∀ q ∈ U.surface.frames,
      n₀ q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := fun q hq => by
    have h := hm.notMem_span (hDf.symm ▸ hUf ▸ hq) (a := 0) (b := 0) (x := 1) (y := 0)
      (Or.inl one_ne_zero)
    simpa using h
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := U.surface.exists_field hn₀ ht₀
  have hScross : S.Crosses Ball.standard roundUnknot :=
    U.crosses_standard'.congr_normal hSc hSf fun w hw hwp => by
      rw [hUn] at hw
      obtain ⟨s, rfl⟩ := hw
      rw [hSn]
      have hsC : FlatDisc.disc s ∈ U.surface.carrier := hUc ▸
        ⟨(FlatDisc.norm_plane _).trans_le s.norm_val_le,
          by simp [FlatDisc.disc, FlatDisc.plane_apply],
          by simp [FlatDisc.disc, FlatDisc.plane_apply]⟩
      have hsU : FlatDisc.disc s ∈ U.surface.boundary := by
        obtain ⟨q, hq⟩ := hwp
        rw [U.boundary_eq']
        refine Or.inl ⟨q, ?_, hq⟩
        obtain ⟨q', hq', e⟩ := U.crosses_standard'.1.subset
          ⟨hq ▸ hsC, q, rfl⟩
        rwa [← show q' = q from Subtype.ext e]
      obtain ⟨t, e⟩ := (hbd U _).1 hsU
      refine ⟨FlatDisc.disc s, hsC, ?_⟩
      show (⟨_, n₀ (FlatDisc.disc s)⟩ : TangentBundle (𝓡 4) E4) = FlatDisc.discField s
      rw [e, hrim₀, ← e]
      rfl
  let E₀ : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot :=
    { ball := fun e => e.elim
      surface := S
      disjoint' := fun e => e.elim
      inter_image' := fun e => e.elim
      crosses' := fun e => e.elim
      image_subset' := fun e => e.elim
      carrier_subset' := by rw [hSc]; exact U.carrier_subset'
      crosses_standard' := hScross
      boundary_eq' := by rw [hSb, U.boundary_eq']; simp }
  have hE₀c : E₀.surface.carrier = flatDisc := hSc.trans hUc
  have hE₀f : E₀.surface.frames = FlatDisc.discFrames := hSf.trans hUf
  -- the standard dot
  have hb : ∀ y : E4, (Ball.affine 0 (1 / 2) one_half_pos).toFun y = (1 / 2 : ℝ) • y := fun y => by
    simp [Ball.affine]
  have hfree : (Ball.affine (0 : E4) (1 / 2) one_half_pos).image ⊆ DotSlide.freeRegion E₀ := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · rw [hb, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hy]
    · obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim
  have hinter : (Ball.affine (0 : E4) (1 / 2) one_half_pos).image ∩ E₀.surface.carrier =
      (Ball.affine (0 : E4) (1 / 2) one_half_pos).toFun '' flatDisc := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      rw [hE₀c, hb] at h
      exact ⟨z, ⟨mem_closedBall_zero_iff.1 hz, by simpa using h.2.1, by simpa using h.2.2⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz.1), ?_⟩
      rw [hE₀c, hb]
      refine ⟨?_, by simp [hz.2.1], by simp [hz.2.2]⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hz.1]
  have hcirc : ∀ q : sphere (0 : E4) 1, q ∈ roundUnknot.carrier ↔ (q : E4) 2 = 0 ∧ (q : E4) 3 = 0 :=
    fun q => by
    rw [CapDiagram.carrier_roundUnknot]
    constructor
    · rintro ⟨t, rfl⟩
      simp [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
    · intro h
      obtain ⟨t, ht⟩ := DotSlide.exists_circlePoint_eq q.2 h
      refine ⟨t, Subtype.ext ?_⟩
      rw [FlatDisc.coe_greatCircle_eq_plane, ← ht, FlatDisc.plane_apply]
      simp [DotSlide.circlePoint]
  have hcross : E₀.surface.Crosses (Ball.affine 0 (1 / 2) one_half_pos) roundUnknot := by
    refine Surface.crosses_centred one_half_pos (fun q => ?_) ?_ ?_
    · rw [hE₀c, hcirc]
      show ‖(1 / 2 : ℝ) • (q : E4)‖ ≤ 1 ∧ _ ↔ _
      simp [norm_smul]
      norm_num
    · rintro _ ⟨t, a, ha, rfl⟩
      rw [hE₀f]
      refine ⟨(1 / 2 : ℝ) • !₂[Real.cos t, Real.sin t], !₂[Real.cos t, Real.sin t],
        (1 / 2 : ℝ) • a • !₂[-Real.sin t, Real.cos t], ?_, ?_, Prod.ext ?_ ?_⟩
      · rw [norm_smul]
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
        norm_num
      · simp
        nlinarith [Real.cos_sq_add_sin_sq t]
      · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
        · show (1 / 2 : ℝ) • (Knot.SphereTube.greatCircle 0 t : E4) = FlatDisc.plane _
          rw [map_smul, ← FlatDisc.coe_greatCircle_eq_plane]
        · exact FlatDisc.coe_greatCircle_eq_plane t
      · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
        · show (1 / 2 : ℝ) • (Knot.SphereTube.greatCircle 0 t : E4) = FlatDisc.plane _
          rw [map_smul, ← FlatDisc.coe_greatCircle_eq_plane]
        · show (1 / 2 : ℝ) • mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) _ _ = _
          rw [FlatDisc.mfderiv_coe_greatCircle, map_smul]
          show _ = FlatDisc.plane ((1 / 2 : ℝ) • a • !₂[-Real.sin t, Real.cos t])
          rw [map_smul, map_smul]
          rfl
    · rintro _ ⟨t, rfl⟩
      rw [show E₀.surface.normal = _ from hSn]
      have e := FlatDisc.tangentMap_coe_coreField t
      have ev : sphereVec ((Knot.SphereTube.tube 0).coreField 1 0 t) = EuclideanSpace.single 2 1 :=
        congrArg (fun w : TangentBundle (𝓡 4) E4 => (w.2 : E4)) e
      have ep : (((Knot.SphereTube.tube 0).coreField 1 0 t).proj : E4) =
          FlatDisc.plane !₂[Real.cos t, Real.sin t] := congrArg Bundle.TotalSpace.proj e
      rw [ev, ep]
      refine ⟨(1 / 2 : ℝ) • FlatDisc.plane !₂[Real.cos t, Real.sin t],
        hUc.superset ⟨?_, by simp [FlatDisc.plane_apply], by simp [FlatDisc.plane_apply]⟩,
        Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
      · rw [norm_smul, FlatDisc.norm_plane]
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
        norm_num
      · simp only [n₀, c, norm_smul, FlatDisc.norm_plane]
        rw [Real.smoothTransition.zero_of_nonpos]
        · norm_num; rfl
        · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
          norm_num
  obtain ⟨G₀, hG₀, hG₀b, -⟩ := Diagram.exists_isDottedOn_of_crosses _ hfree hinter hcross
  -- it is a cylinder
  obtain ⟨C, hCb, hCS⟩ := G₀.exists_relabel (ι' := Unit) (L' := fun _ => roundUnknot)
    { toFun := fun _ => none
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by rintro (_ | e) <;> first | rfl | exact e.elim } fun _ => rfl
  have hCc : C.surface.carrier = roundUnknot.cone (1 / 2) := by
    rw [hCS, hG₀.carrier, hG₀b, hE₀c]
    ext y
    constructor
    · rintro ⟨⟨hy, h2, h3⟩, hout⟩
      have hn : 1 / 2 ≤ ‖y‖ := not_lt.1 fun h => hout ⟨(2 : ℝ) • y, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg two_pos.le]; linarith, by
        rw [hb, smul_smul]; norm_num⟩
      have hy0 : ‖y‖ ≠ 0 := by linarith
      exact ⟨⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0]⟩, (hcirc _).2 (by simp [h2, h3]), ‖y‖,
        ⟨hn, hy⟩, (smul_inv_smul₀ hy0 y).symm⟩
    · rintro ⟨q, hq, t, ht, rfl⟩
      obtain ⟨h2, h3⟩ := (hcirc q).1 hq
      have hn : ‖t • (q : E4)‖ = t := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
      refine ⟨⟨hn.trans_le ht.2, by simp [h2], by simp [h3]⟩, fun ⟨z, hz, e⟩ => ?_⟩
      rw [hb] at e
      have e' := congrArg (‖·‖) e
      simp only [hn, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at e'
      linarith [mem_ball_zero_iff.1 hz, ht.1]
  have hcyl : C.IsCylinder := ⟨1 / 2, one_half_pos, one_half_lt_one, fun y _ => by
    rw [hCb]; exact (congrArg (fun b : Ball _ => b.toFun y) hG₀b).trans (hb y), hCc⟩
  have hval := A.of_evaluate_eq_of_subsingleton (D := C) (D' := G₀)
    { toFun := fun _ : Unit => (none : Option Empty)
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by rintro (_ | e) <;> first | rfl | exact e.elim }
    (fun i => (hCb i).symm) hCS.symm (fun _ => rfl) (d := fun _ => p)
    (d' := fun b : Option Empty => b.elim p fun e => e.elim) (fun _ => rfl) (v := fun _ => x)
    (v' := fun b => match b with
      | none => x
      | some e => e.elim) (fun _ => HEq.rfl)
  -- the homotopy of the framings
  obtain ⟨n, hnc, hn, hnt⟩ := D.surface.exists_framingField
  have hne : ∀ t, n (circlePoint t) = EuclideanSpace.single 2 1 := fun t => by
    have h := hrimN D t
    rw [hn] at h
    obtain ⟨z, -, hz⟩ := h
    obtain ⟨e1, e2⟩ := Bundle.TotalSpace.mk.inj hz
    subst e1
    exact eq_of_heq e2
  obtain ⟨g, hgc, hg⟩ := D.surface.exists_code hm hn₀.continuous.continuousOn
    continuous_const.continuousOn hnc
  have hg0 : ∀ y ∈ flatDisc, g y ≠ 0 := fun y hy => by
    obtain ⟨q, hq, rfl, -⟩ := GlTwo.exists_frame_at D.surface (hc ▸ hy)
    exact hg.ne_zero hq (hnt q hq)
  have hg1 : ∀ t, g (circlePoint t) = 1 := fun t => by
    obtain ⟨q, hq, eq', -⟩ := GlTwo.exists_frame_at D.surface
      (hbsub ((hbd D _).2 ⟨t, rfl⟩))
    obtain ⟨a, b, e⟩ := hg q hq
    rw [eq', hne] at e
    by_contra hne1
    have h' : (g (circlePoint t)).re - 1 ≠ 0 ∨ (g (circlePoint t)).im ≠ 0 := by
      by_contra! hh
      exact hne1 (Complex.ext (by simpa [sub_eq_zero] using hh.1) (by simpa using hh.2))
    refine hm.notMem_span hq (a := a) (b := b) h' ?_
    have e0 : a • fibreVec q.1 + b • fibreVec q.2 + ((g (circlePoint t)).re - 1) • n₀ q.1.proj +
        (g (circlePoint t)).im • m₀ q.1.proj = 0 := by
      rw [eq', hrim₀]
      rw [hrim₀] at e
      have e' := sub_eq_zero.2 e.symm
      rw [← e']
      module
    rw [e0]
    exact Submodule.zero_mem _
  obtain ⟨θ, hθc, hθ0, hθ⟩ := exists_angle_flatDisc (hc ▸ hgc) hg0 hg1
  obtain ⟨H, hHc, hHt, hHb, hH⟩ := hm.exists_homotopy hn₀.continuous.continuousOn
    continuous_const.continuousOn hnc hnt hgc hg (θ' := fun _ => 0) (hc.symm ▸ hθc)
    continuousOn_const (fun y hy => hθ y (hc ▸ hy)) fun y hy => by
      obtain ⟨t, rfl⟩ := (hbd D y).1 hy
      refine ⟨hθ0 t, by rw [hg1, norm_one], ?_⟩
      simp [Surface.turnField, hθ0, hne, hrim₀]
  have h0 : D.surface.normal =
      (fun y => (⟨y, H 0 y⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier :=
    hn.trans (image_congr fun y hy => by rw [(hH y hy).1])
  have h1 : E₀.surface.normal =
      (fun y => (⟨y, H 1 y⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier := by
    rw [show E₀.surface.normal = _ from hSn, hUc, ← hc]
    exact image_congr fun y hy => by simp [(hH y hy).2, Surface.turnField]
  -- the open disc
  have hZ : ∀ y ∈ flatDisc, y ∉ D.surface.boundary → ‖y‖ < 1 := fun y hy hyb => by
    refine hy.1.lt_of_ne fun e => hyb ((hbd D y).2 ?_)
    obtain ⟨t, ht⟩ := DotSlide.exists_circlePoint_eq (mem_sphere_zero_iff_norm.2 e) hy.2
    exact ⟨t, ht.symm⟩
  have hcen : (G₀.ball none).toFun 0 = 0 := by rw [hG₀b, hb, smul_zero]
  have hmv := A.of_evaluate_eq_of_dotted_homotopy (E := D) (E' := E₀) (fun e => e.elim)
    (hc.trans hE₀c.symm) (hDf.trans hE₀f.symm) hHc hHt (fun t _ y hy => hHb t y hy) h0 h1
    isOpen_univ (subset_univ _) (contDiffOn_const (c := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
    (fun y hy => by
      obtain ⟨t, rfl⟩ := (hbd D y).1 hy
      rw [(hH _ (hbsub hy)).1, hne])
    hG hG₀ (Z := ball (0 : E4) 1 ∩ {y | y 2 = 0 ∧ y 3 = 0})
    ((convex_ball _ _).inter fun y hy z hz a b _ _ _ => by simp_all).isPreconnected
    (fun y ⟨hy, h23⟩ => ⟨hc.symm ▸ ⟨(mem_ball_zero_iff.1 hy).le, h23⟩, fun hyb => by
      obtain ⟨t, rfl⟩ := (hbd D y).1 hyb
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 (DotSlide.circlePoint_mem t).1] at hy
      exact lt_irrefl _ hy⟩)
    (by
      have h0 := (hG.inter.superset (mem_image_of_mem (G.ball none).toFun
        (show (0 : E4) ∈ flatDisc from ⟨by simp, rfl, rfl⟩))).2
      have h' := DotSlide.notMem_boundary (DotSlide.dot_image_subset_freeRegion hG.ball_eq
        (mem_image_of_mem (G.ball none).toFun (mem_closedBall_self zero_le_one)))
      have h := hc ▸ h0
      exact ⟨mem_ball_zero_iff.2 (hZ _ h h'), h.2⟩)
    (by rw [hcen]; simp)
    ⟨0, by simp, (1 / 2 : ℝ) • EuclideanSpace.single 0 1, by simp [norm_smul]; norm_num,
      fun e => by simpa using congrArg (fun y : E4 => y 0) e⟩
    (fun b : Option Empty => b.elim p fun e => e.elim) (fun b => match b with
      | none => x
      | some e => e.elim)
  exact hmv.symm.trans (hval.trans (hI C hcyl p x))

end Theory

namespace StandardHandle

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)

/-- **The dotted capped handle has the value of the label.** -/
theorem of_evaluate_dotted_capped (hI : A.IgnoresFraming roundUnknot)
    {D₀ : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hc : D₀.surface.carrier = cappedSet)
    {G : Diagram (fun b : Option Empty => b.elim roundUnknot fun e => e.elim) roundUnknot}
    (hG : D₀.IsDottedOn G) {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    DirectSum.of (fun q => A.space roundUnknot q)
        (G.surface.degree N fun b : Option Empty => b.elim p fun e => e.elim)
        (A.evaluate G (fun b : Option Empty => b.elim p fun e => e.elim) fun b => match b with
          | none => x
          | some e => e.elim) =
      DirectSum.of (fun q => A.space roundUnknot q) p x := by
  obtain ⟨F, hF, hC, himg⟩ := exists_flattening
  have hproj : ∀ (w : TangentBundle (𝓡 4) E4), (tangentMap (𝓡 4) (𝓡 4) F w).proj = F w.proj :=
    fun w => rfl
  have hG' : (D₀.pushInside F hF hC).IsDottedOn (G.pushInside F hF hC) := by
    have hball : ∀ S : Set E4,
        ((G.ball none).push F hF).toFun '' S = F '' ((G.ball none).toFun '' S) := fun S =>
      (image_image F (G.ball none).toFun S).symm
    refine ⟨fun e => e.elim, ?_, ?_, ?_, ?_⟩
    · show ((G.ball none).push F hF).toFun '' closedBall 0 1 ∩ F '' D₀.surface.carrier = _
      rw [hball, ← image_inter (f := ⇑F) F.injective]
      exact (congrArg (⇑F '' ·) hG.inter).trans (hball _).symm
    · show F '' G.surface.carrier = F '' D₀.surface.carrier \ _
      rw [hG.carrier, image_sdiff (f := ⇑F) F.injective]
      exact congrArg (_ \ ·) (hball _).symm
    · show Prod.map _ _ '' G.surface.frames = {q ∈ Prod.map _ _ '' D₀.surface.frames | _}
      rw [hG.frames]
      ext q
      constructor
      · rintro ⟨q', ⟨h1, h2⟩, rfl⟩
        refine ⟨mem_image_of_mem _ h1, fun h => h2 ?_⟩
        have h' := (hball _).subset h
        exact F.injective.mem_set_image.1 h'
      · rintro ⟨⟨q', h1, rfl⟩, h2⟩
        exact mem_image_of_mem _ ⟨h1, fun h => h2 ((hball _).superset (mem_image_of_mem F h))⟩
    · show tangentMap _ _ F '' G.surface.normal = {q ∈ tangentMap _ _ F '' D₀.surface.normal | _}
      rw [hG.normal]
      ext q
      constructor
      · rintro ⟨q', ⟨h1, h2⟩, rfl⟩
        refine ⟨mem_image_of_mem _ h1, fun h => h2 ?_⟩
        have h' := (hball _).subset h
        exact F.injective.mem_set_image.1 h'
      · rintro ⟨⟨q', h1, rfl⟩, h2⟩
        exact mem_image_of_mem _ ⟨h1, fun h => h2 ((hball _).superset (mem_image_of_mem F h))⟩
  refine (DotSlide.value_pushInside A (fun b : Option Empty => b.elim p fun e => e.elim)
    (fun b => match b with
      | none => x
      | some e => e.elim) (D := G) hF hC).symm.trans ?_
  exact A.of_evaluate_dotted_flatDisc hI (show F '' D₀.surface.carrier = flatDisc by
    rw [hc, himg]) hG' x

end StandardHandle

end Lasagna

end
