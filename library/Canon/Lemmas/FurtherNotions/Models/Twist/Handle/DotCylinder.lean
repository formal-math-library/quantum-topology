/-
Dots on cylinders over framed links.
-/
import Canon.Models.StatementNotions.Shapes.DotMaps
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder
import Canon.Lemmas.Lasagna.Twist.Collar
import Canon.Lemmas.Lasagna.Twist.Handle.EndField
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.DotHomotopy
import Canon.Lemmas.Lasagna.Twist.Shells.Angles
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Models.LasagnaBall.Radial

/-!
# Dots on cylinders

An algebra which ignores the framing of a link does not see the framing of a dotted cylinder over
it: the winding of a framing round the annuli may be pushed into a collar of the inner ball, which
is missed by the dot, and is deleted there.  So two cylinders dotted in one connected part of the
interior have the same map.

## Main results

* `Lasagna.exists_coneDiagram`: radial diagrams with their bases;
* `Lasagna.Theory.dotMap_eq_of_cylinder`: dotted cylinders have one map.
-/

open scoped Manifold ContDiff Topology DirectSum RealInnerProductSpace
open Set Function Filter Metric

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K : SphereLink}

/-- A continuous function whose cosine is `1` on a closed set has a smooth extension from it. -/
private theorem exists_contDiff_of_cos_eq_one {θ : E4 → ℝ} {B : Set E4} (hB : IsClosed B)
    (hθ : ContinuousOn θ B) (h : ∀ x ∈ B, Real.cos (θ x) = 1) :
    ∃ κ : E4 → ℝ, ContDiff ℝ ∞ κ ∧ EqOn κ θ B := by
  classical
  let t : E4 → Set ℝ := fun x => if x ∈ B then {θ x} else univ
  have ht : ∀ x, Convex ℝ (t x) := fun x => by
    simp only [t]
    split_ifs
    exacts [convex_singleton _, convex_univ]
  obtain ⟨κ, hκ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 4) (n := (⊤ : ℕ∞))
    ht fun x => by
    by_cases hx : x ∈ B
    · obtain ⟨V, hV, hVd⟩ : ∃ V ∈ 𝓝 x, ∀ y ∈ V ∩ B, dist (θ y) (θ x) < Real.pi := by
        obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hθ x hx) Real.pi Real.pi_pos
        exact ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ, fun y hy => hd hy.2 hy.1⟩
      refine ⟨θ x, Filter.eventually_of_mem hV fun y hy => ?_⟩
      simp only [t]
      split_ifs with hyB
      · obtain ⟨a, ha⟩ := (Real.cos_eq_one_iff _).1 (h y hyB)
        obtain ⟨b, hb⟩ := (Real.cos_eq_one_iff _).1 (h x hx)
        have hd := hVd y ⟨hy, hyB⟩
        rw [Real.dist_eq, ← ha, ← hb, ← sub_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hd
        have hlt : |((a - b : ℤ) : ℝ)| < 1 := by
          push_cast
          nlinarith [Real.pi_pos, abs_nonneg ((a : ℝ) - b)]
        have h0 : a - b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        rw [mem_singleton_iff, ← ha, ← hb, sub_eq_zero.1 h0]
      · trivial
    · exact ⟨0, Filter.eventually_of_mem (hB.isOpen_compl.mem_nhds hx) fun y hy => by
        simp only [t, if_neg (show y ∉ B from hy), mem_univ]⟩
  refine ⟨κ, κ.contMDiff.contDiff, fun x hx => ?_⟩
  simpa [t, hx] using hκ x

/-- A radial diagram with its framing and its positive bases. -/
theorem exists_coneDiagram (K : SphereLink) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : Diagram (fun _ : Unit => K) K,
      (∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p) ∧
      C.surface.carrier = K.cone r ∧ C.surface.normal = K.coneFraming r ∧
      C.surface.frames = K.coneFrames r := by
  obtain ⟨C, hrad, hb⟩ := Diagram.exists_isRadial K hr hr1
  obtain ⟨r', hst, hb'⟩ := hrad.exists_isStraight
  obtain rfl : r' = r := by
    have hmem : (EuclideanSpace.single 0 1 : E4) ∈ closedBall (0 : E4) 1 := by simp
    exact smul_left_injective ℝ (by simp : (EuclideanSpace.single 0 1 : E4) ≠ 0)
      ((hb' _ hmem).symm.trans (hb _ hmem))
  obtain ⟨r₁, -, -, hb₁, hc, -⟩ := hrad
  obtain rfl : r₁ = r' := by
    have hmem : (EuclideanSpace.single 0 1 : E4) ∈ closedBall (0 : E4) 1 := by simp
    exact smul_left_injective ℝ (by simp : (EuclideanSpace.single 0 1 : E4) ≠ 0)
      ((hb₁ _ hmem).symm.trans (hb _ hmem))
  have hnorm : ∀ x ∈ C.surface.carrier, r₁ ≤ ‖x‖ := by
    intro x hx
    rw [hc] at hx
    obtain ⟨p, -, t, ht, rfl⟩ := hx
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.le.trans ht.1)]
    exact ht.1
  refine ⟨C, hb, hc, ?_, ?_⟩
  · rw [← hst.normal_inter]
    exact (inter_eq_left.2 fun v hv =>
      hnorm _ (C.surface.proj_mem_carrier_of_mem_normal hv)).symm
  · rw [← hst.frames_inter]
    exact (inter_eq_left.2 fun q hq =>
      hnorm _ (C.surface.proj_mem_carrier_of_mem_frames hq).1).symm

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)

/-- **A dotted cylinder has the map of the dotted radial diagram.** -/
private theorem dotMap_eq_radial (hI : A.IgnoresFraming K) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {C : Diagram (fun _ : Unit => K) K}
    (hCb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hCc : C.surface.carrier = K.cone r) (hCn : C.surface.normal = K.coneFraming r)
    (hCf : C.surface.frames = K.coneFrames r) {ρ : ℝ} (hρ : r < ρ) (hρ1 : ρ < 1)
    {F₀ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    (h₀ : C.IsDottedOn F₀) (hb₀ : F₀.ball (some ()) = C.ball ())
    (hfar : ∀ x ∈ (F₀.ball none).image, ρ < ‖x‖)
    (E : Diagram (fun _ : Unit => K) K)
    (hEb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hEc : E.surface.carrier = K.cone r)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (h : E.IsDottedOn F)
    {Z : Set E4} (hZ : IsPreconnected Z) (hZS : Z ⊆ E.surface.carrier \ E.surface.boundary)
    (hFZ : (F.ball none).toFun 0 ∈ Z) (hF₀Z : (F₀.ball none).toFun 0 ∈ Z) (hZn : Z.Nontrivial)
    {p : ℤ × ℤ} (x : A.space roundUnknot p) : A.dotMap F₀ x = A.dotMap F x := by
  have hρ0 : 0 < ρ := hr.trans hρ
  obtain ⟨n, hnc, hn, hnt⟩ := C.surface.exists_framingField
  obtain ⟨v, hvc, hv, hvt⟩ := E.surface.exists_framingField
  have hsm : (E.ball ()).sphereMap = (C.ball ()).sphereMap := funext fun q =>
    (hEb _ (sphere_subset_closedBall q.2)).trans (hCb _ (sphere_subset_closedBall q.2)).symm
  have hEf : E.surface.frames = C.surface.frames := Diagram.frames_eq_of_cone hr1.le E C hEc hCc
  have hbd : E.surface.boundary = C.surface.boundary := Diagram.boundary_eq_of_sphereMap E C hsm
  have hbsub : C.surface.boundary ⊆ C.surface.carrier := by
    obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, -, -, -, -, hc, hb, -⟩ :=
      C.surface.exists_parametrization'
    exact hb.trans_subset ((image_subset_range _ _).trans hc.symm.subset)
  have hne : ∀ y ∈ C.surface.boundary, v y = n y := fun y hy =>
    Diagram.vectorField_eq_of_mem_boundary E C hsm hv hn (hbd.symm ▸ hy)
  obtain ⟨m, hms, hm⟩ := C.surface.exists_partner hnc hnt
  have hcc : E.surface.carrier = C.surface.carrier := hEc.trans hCc.symm
  rw [hcc] at hvc
  rw [hEf] at hvt
  obtain ⟨g, hgc, hg⟩ := C.surface.exists_code hm hnc hms.continuous.continuousOn hvc
  have hg0 : ∀ y ∈ C.surface.carrier, g y ≠ 0 := fun y hy => by
    obtain ⟨q, hq, rfl, -⟩ := GlTwo.exists_frame_at C.surface hy
    exact hg.ne_zero hq (hvt q hq)
  have hg1 : ∀ y ∈ C.surface.boundary, g y = 1 := fun y hy => by
    obtain ⟨q, hq, rfl, -⟩ := GlTwo.exists_frame_at C.surface (hbsub hy)
    obtain ⟨a, b, e⟩ := hg q hq
    rw [hne _ hy] at e
    by_contra hne1
    have h' : (g q.1.proj).re - 1 ≠ 0 ∨ (g q.1.proj).im ≠ 0 := by
      by_contra! hh
      exact hne1 (Complex.ext (by simpa [sub_eq_zero] using hh.1) (by simpa using hh.2))
    refine hm.notMem_span hq (a := a) (b := b) h' ?_
    have e0 : a • fibreVec q.1 + b • fibreVec q.2 + ((g q.1.proj).re - 1) • n q.1.proj +
        (g q.1.proj).im • m q.1.proj = 0 := by
      have e' := sub_eq_zero.2 e.symm
      rw [← e']
      module
    rw [e0]
    exact Submodule.zero_mem _
  have hout : ∀ q ∈ K.carrier, (q : E4) ∈ C.surface.boundary := fun q hq => by
    rw [C.boundary_eq']
    exact Or.inl ⟨q, hq, rfl⟩
  obtain ⟨θ, hθc, hθ0, hθ⟩ := K.exists_angle_cone hr hr1 (hCc ▸ hgc)
    (fun y hy => hg0 y (hCc.symm ▸ hy)) fun q hq => hg1 _ (hout q hq)
  have hθcos : ∀ y ∈ C.surface.boundary, Real.cos (θ y) = 1 := fun y hy =>
    cos_eq_one_of_eq_one (hg1 y hy) (hθ y (hCc ▸ hbsub hy)).1
  -- a smooth angle which is zero outside the collar
  obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, -, -, -, -, -, hcar, hbdr, -⟩ :=
    C.surface.exists_parametrization'
  have hbcl : IsClosed C.surface.boundary := by
    rw [hbdr]
    exact ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := X) (n := ∞)
      (by simp)).isCompact.image hj.continuous).isClosed
  obtain ⟨κ, hκ, hκθ⟩ := exists_contDiff_of_cos_eq_one hbcl
    (hθc.mono fun y hy => hCc ▸ hbsub hy) hθcos
  let ψ : E4 → ℝ := fun y =>
    κ y * (1 - Real.smoothTransition ((‖y‖ ^ 2 - r ^ 2) / (ρ ^ 2 - r ^ 2)))
  have hden : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
  have hψ : ContDiff ℝ ∞ ψ := hκ.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)))
  have hψout : ∀ y : E4, ρ ≤ ‖y‖ → ψ y = 0 := fun y hy => by
    simp only [ψ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).2 (by nlinarith)), sub_self,
      mul_zero]
  have hψbd : ∀ y ∈ C.surface.boundary, θ y = ψ y := by
    intro y hy
    have hyθ := hκθ hy
    rw [C.boundary_eq'] at hy
    rcases hy with ⟨q, hq, rfl⟩ | hy
    · show θ (q : E4) = ψ (q : E4)
      rw [hψout _ (le_of_lt (hρ1.trans_eq (mem_sphere_zero_iff_norm.1 q.2).symm))]
      exact hθ0 q hq
    · obtain ⟨⟨⟩, q, hq, rfl⟩ := mem_iUnion.1 hy
      have hnq : ‖(C.ball ()).sphereMap q‖ = r := by
        show ‖(C.ball ()).toFun q‖ = r
        rw [hCb _ (sphere_subset_closedBall q.2), norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg hr.le]
      simp only [ψ, hnq, sub_self, zero_div, Real.smoothTransition.zero, sub_zero, mul_one, hyθ]
  have hturn : ∀ y ∈ C.surface.boundary, Surface.turnField n m ψ y = n y := fun y hy => by
    have hc1 : Real.cos (ψ y) = 1 := hψbd y hy ▸ hθcos y hy
    simp [Surface.turnField, hc1, Real.sin_eq_zero_iff_cos_eq.2 (Or.inl hc1)]
  obtain ⟨D, hDb, hDc, hDbd, hDf, hDn⟩ := C.exists_turned hm hms hn hψ hturn
  have hsame : ∀ y : E4, ρ ≤ ‖y‖ → Surface.turnField n m ψ y = n y := fun y hy => by
    simp [Surface.turnField, hψout y hy]
  -- the same dot on it
  have hmem : ∀ w ∈ C.surface.normal, ρ ≤ ‖w.proj‖ → w ∈ D.surface.normal := by
    intro w hw hwρ
    rw [hn] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    rw [hDn]
    exact ⟨y, hy, congrArg (fun u : E4 => (⟨y, u⟩ : TangentBundle (𝓡 4) E4)) (hsame y hwρ)⟩
  obtain ⟨F₁, h₁, hF₁d, hF₁s⟩ := D.exists_isDottedOn_of_crosses (F₀.ball none)
    (by
      have e : DotSlide.freeRegion D = DotSlide.freeRegion C := by
        simp only [DotSlide.freeRegion, hDb]
      rw [e]
      exact DotSlide.dot_image_subset_freeRegion h₀.ball_eq)
    (by rw [hDc]; exact h₀.inter)
    ((DotSlide.crosses_of_isDottedOn h₀).congr_normal hDc hDf fun w hw hwp => by
      obtain ⟨q, hq⟩ := hwp
      exact hmem w hw (hq ▸ (hfar _ (mem_image_of_mem _ (sphere_subset_closedBall q.2))).le))
  have hF₁b : F₁.ball = F₀.ball := funext fun b => match b with
    | none => hF₁d
    | some () => (hF₁s ()).trans ((congrFun hDb ()).trans hb₀.symm)
  let B : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 ρ hρ0
  have hBf : ∀ q, B.toFun q = ρ • q := fun q => by simp [B, Ball.affine]
  have hBimg : ∀ y ∈ B.image, ‖y‖ ≤ ρ := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hBf, norm_smul, Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.1 hq)
  have hcarB : ∀ q : sphere (0 : E4) 1, ρ • (q : E4) ∈ K.cone r ↔ q ∈ K.carrier := fun q => by
    refine ⟨fun ⟨q', hq', t, ht, e⟩ => ?_, fun hq => ⟨q, hq, ρ, ⟨hρ.le, hρ1.le⟩, rfl⟩⟩
    obtain rfl : ρ = t := by
      simpa [norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg hρ0.le,
        Real.norm_of_nonneg (hr.le.trans ht.1)] using congrArg (‖·‖) e
    obtain rfl : q = q' := Subtype.ext (smul_right_injective E4 hρ0.ne' e)
    exact hq'
  have hdotB : ∀ y ∈ (F₀.ball none).toFun '' Metric.ball 0 1, y ∉ B.image := fun y hy hyB =>
    ((hfar y (image_mono ball_subset_closedBall hy)).trans_le (hBimg y hyB)).false
  have hcross : C.surface.Crosses B K := Surface.crosses_centred hρ0
    (fun q => hCc.symm ▸ hcarB q)
    (fun w hw => hCf.symm ▸ ⟨w, hw, ρ, ⟨hρ.le, hρ1.le⟩, 1, 0, 0, ρ, by simpa using hρ0, by simp⟩)
    fun w hw => hCn.symm ▸ ⟨w, hw, ρ, ⟨hρ.le, hρ1.le⟩, rfl⟩
  have hcol : F₀.IsCollar (some ()) B (r / ρ) := by
    refine ⟨by positivity, (div_lt_one hρ0).2 hρ, fun y hy =>
      mem_ball_zero_iff.2 ((hBimg y hy).trans_lt hρ1), fun q hq => ?_, ?_, ?_⟩
    · rw [hb₀, hCb q hq, hBf, smul_smul, mul_div_cancel₀ _ hρ0.ne']
    · exact DotSlide.crosses_of_cut h₀.carrier h₀.frames h₀.normal (fun _ _ => rfl)
        (fun q hq => hdotB _ hq (mem_image_of_mem _ (sphere_subset_closedBall q.2))) hcross
    · ext y
      constructor
      · rintro ⟨hy, hyB⟩
        have hy' := (h₀.carrier.subset hy).1
        rw [hCc] at hy'
        obtain ⟨q, hq, t, ht, rfl⟩ := hy'
        have htρ : t ≤ ρ := by
          have := hBimg _ hyB
          rwa [norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg (hr.le.trans ht.1)] at this
        refine ⟨(t / ρ) • (q : E4), ⟨q, hq, t / ρ,
          ⟨by gcongr; exact ht.1, (div_le_one hρ0).2 htρ⟩, rfl⟩, ?_⟩
        rw [hBf, smul_smul, mul_div_cancel₀ _ hρ0.ne']
      · rintro ⟨_, ⟨q, hq, t, ht, rfl⟩, rfl⟩
        have hin : B.toFun (t • (q : E4)) ∈ B.image := mem_image_of_mem _ <| by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg ((div_nonneg hr.le hρ0.le).trans ht.1)]
          exact ht.2
        refine ⟨h₀.carrier.superset ⟨?_, fun hh => hdotB _ hh hin⟩, hin⟩
        rw [hCc, hBf, smul_smul]
        exact ⟨q, hq, ρ * t, ⟨by rw [mul_comm]; exact (div_le_iff₀ hρ0).1 ht.1,
          (mul_le_of_le_one_right hρ0.le ht.2).trans hρ1.le⟩, rfl⟩
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.dotMap_of]
  refine (A.of_evaluate_eq_of_collar F₀ F₁ (i := some ()) hcol (fun b hb => ?_) hF₁b
    ?_ ?_ ?_ hI _ _).symm.trans ?_
  · match b with
    | none => exact disjoint_left.2 fun y hy hyB =>
        ((hfar y hy).trans_le (hBimg y hyB)).false
    | some () => exact absurd rfl hb
  · rw [h₁.carrier, h₀.carrier, hDc, hF₁d]
  · rw [h₁.frames, h₀.frames, hDf, hF₁d]
  · have hout' : ∀ y, y ∉ B.toFun '' Metric.ball 0 1 → ρ ≤ ‖y‖ := fun y hy => by
      by_contra! hlt
      refine hy ⟨ρ⁻¹ • y, ?_, by rw [hBf, smul_inv_smul₀ hρ0.ne']⟩
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
      exact (inv_mul_lt_iff₀ hρ0).2 (by simpa using hlt)
    rw [h₁.normal, h₀.normal, hF₁d, hDn, hn]
    ext u
    constructor
    all_goals
      rintro ⟨⟨⟨y, hy, rfl⟩, hu⟩, huB⟩
      refine ⟨⟨⟨y, hy, ?_⟩, hu⟩, huB⟩
      simp only [hsame y (hout' y huB)]
  -- the homotopy of the framings
  obtain ⟨H, hHc, hHt, hHb, hH⟩ := hm.exists_homotopy hnc hms.continuous.continuousOn hvc hvt
    hgc hg (hCc.symm ▸ hθc) hψ.continuous.continuousOn (fun y hy => hθ y (hCc ▸ hy))
    fun y hy => by
      refine ⟨hψbd y hy, by rw [hg1 y hy, norm_one], ?_⟩
      rw [hne y hy]
      simp [Surface.turnField, hθcos y hy,
        Real.sin_eq_zero_iff_cos_eq.2 (Or.inl (hθcos y hy))]
  obtain ⟨O, u, hO, hu, huK⟩ := K.exists_rayField
  have hkey : ∀ y ∈ C.surface.boundary, y ∈ O ∧ u y = H 0 y := by
    intro y hy
    have hy' := hCc ▸ hbsub hy
    obtain ⟨q, hq, t, ht, rfl⟩ := hy'
    obtain ⟨hqO, v₀, hv₀, rfl, huq⟩ := huK q hq t (hr.trans_le ht.1)
    refine ⟨hqO, ?_⟩
    rw [huq, (hH _ (hbsub hy)).1, hne _ hy]
    have hmem' : (⟨t • (v₀.proj : E4), t • sphereVec v₀⟩ : TangentBundle (𝓡 4) E4) ∈
        C.surface.normal := hCn.symm ▸ ⟨v₀, hv₀, t, ht, rfl⟩
    rw [hn] at hmem'
    obtain ⟨z, -, hz⟩ := hmem'
    obtain rfl : z = t • (v₀.proj : E4) := congrArg Bundle.TotalSpace.proj hz
    exact (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hz).2).symm
  refine A.of_evaluate_eq_of_dotted_homotopy (E := E) (E' := D) (H := H) (fun i q hq => ?_)
    (hcc.trans hDc.symm) (hEf.trans hDf.symm) (hcc ▸ hHc) (hEf ▸ hHt)
    (fun t _ y hy => hHb t y (hbd ▸ hy)) ?_ ?_ hO (fun y hy => (hkey y (hbd ▸ hy)).1)
    hu (fun y hy => (hkey y (hbd ▸ hy)).2) h h₁ hZ hZS hFZ (hF₁d.symm ▸ hF₀Z) hZn _ _
  · cases i
    rw [hEb q hq, hDb, hCb q hq]
  · rw [hv, hcc]
    exact image_congr fun y hy => congrArg (fun u : E4 => (⟨y, u⟩ : TangentBundle (𝓡 4) E4))
      (hH y hy).1.symm
  · rw [hDn, hcc]
    exact image_congr fun y hy => congrArg (fun u : E4 => (⟨y, u⟩ : TangentBundle (𝓡 4) E4))
      (hH y hy).2.symm

/-- **Dotted cylinders have one map.**  If the algebra ignores the framing of the link, cylinders
over it of one radius, dotted in one connected part of the interior with at least two points,
have the same map, whatever their framings. -/
theorem Theory.dotMap_eq_of_cylinder (hI : A.IgnoresFraming K) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {E E' : Diagram (fun _ : Unit => K) K}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun p = r • p)
    (hc : E.surface.carrier = K.cone r) (hc' : E'.surface.carrier = K.cone r)
    {F F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    (h : E.IsDottedOn F) (h' : E'.IsDottedOn F') {Z : Set E4} (hZ : IsPreconnected Z)
    (hZS : Z ⊆ E.surface.carrier \ E.surface.boundary) (hF : (F.ball none).toFun 0 ∈ Z)
    (hF' : (F'.ball none).toFun 0 ∈ Z) (hZn : Z.Nontrivial) {p : ℤ × ℤ}
    (x : A.space roundUnknot p) : A.dotMap F x = A.dotMap F' x := by
  obtain ⟨C, hCb, hCc, hCn, hCf⟩ := exists_coneDiagram K hr hr1
  have hbd : ∀ (D : Diagram (fun _ : Unit => K) K),
      (∀ q ∈ closedBall (0 : E4) 1, (D.ball ()).toFun q = r • q) →
      D.surface.boundary = E.surface.boundary := fun D hD =>
    Diagram.boundary_eq_of_sphereMap D E (funext fun q =>
      (hD _ (sphere_subset_closedBall q.2)).trans (hb _ (sphere_subset_closedBall q.2)).symm)
  set z := (F.ball none).toFun 0
  have hzC : z ∈ C.surface.carrier ∧ z ∉ C.surface.boundary := by
    rw [hCc, hbd C hCb, ← hc]
    exact hZS hF
  have hz : r < ‖z‖ ∧ ‖z‖ < 1 := by
    obtain ⟨q, hq, t, ht, he⟩ := hCc.subset hzC.1
    have hn : ‖z‖ = t := by
      rw [he, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.le.trans ht.1)]
    rw [hn]
    refine ⟨ht.1.lt_of_ne fun e => hzC.2 ?_, ht.2.lt_of_ne fun e => hzC.2 ?_⟩
    · rw [C.boundary_eq']
      refine Or.inr (mem_iUnion.2 ⟨(), q, hq, ?_⟩)
      show (C.ball ()).toFun q = z
      rw [hCb _ (sphere_subset_closedBall q.2), he, e]
    · rw [C.boundary_eq']
      refine Or.inl ⟨q, hq, ?_⟩
      rw [he, e, one_smul]
      rfl
  obtain ⟨ρ, hrρ, hρz⟩ := exists_between hz.1
  obtain ⟨F₂, h₂, hF₂O, hF₂0, -⟩ := C.exists_isDottedOn hzC.1 hzC.2
    (isOpen_lt continuous_const continuous_norm : IsOpen {y : E4 | ρ < ‖y‖}) hρz
  obtain ⟨F₀, h₀, hF₀d, hF₀s⟩ := C.exists_isDottedOn_of_crosses (F₂.ball none)
    (DotSlide.dot_image_subset_freeRegion h₂.ball_eq) h₂.inter (DotSlide.crosses_of_isDottedOn h₂)
  have hfar : ∀ y ∈ (F₀.ball none).image, ρ < ‖y‖ := hF₀d ▸ fun y hy => hF₂O hy
  have hF₀Z : (F₀.ball none).toFun 0 ∈ Z := by rw [hF₀d, hF₂0]; exact hF
  rw [← dotMap_eq_radial A hI hr hr1 hCb hCc hCn hCf hrρ (hρz.trans hz.2) h₀ (hF₀s ()) hfar E hb hc
      h hZ hZS hF hF₀Z hZn x,
    dotMap_eq_radial A hI hr hr1 hCb hCc hCn hCf hrρ (hρz.trans hz.2) h₀ (hF₀s ()) hfar E' hb' hc'
      h' hZ (by rw [hc', hbd E' hb', ← hc]; exact hZS) hF' hF₀Z hZn x]

end Lasagna

end
