/-
Frames moved along a diffeomorphism that carries one diagram to another.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainFrame
import Canon.Lemmas.Lasagna.GlTwo.Coned.Restrict

/-!
# Carried frames

A diffeomorphism of four-space that carries one diagram to another takes frames of the first to
frames of the second, and setups to setups with the same width and radii.  Every frame of changes
of the ball of the second diagram comes in this way from one of the first.

## Main definitions and results

* `Carries.outerChange`, `Carries.innerChange`: the diffeomorphism undone, as changes of the ball.
* `BallFrame.IsCarriedTo f e g₀ F F'`: the frame `F'` is `F` moved along `f`.
* `Carries.isCarriedTo_frameOf`: frames of changes come from frames of changes.
* `ConeSetup.exists_carried`: the setup of the moved frame and its map.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T T' : SphereLink} {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}
  {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'} {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

namespace Carries

variable (h : Carries f e g g₀ D D')
include h

theorem norm_apply_le {y : E4} (hy : ‖y‖ ≤ 1) : ‖f y‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (h.image_closedBall ▸ mem_image_of_mem f (mem_closedBall_zero_iff.2 hy))

theorem norm_symm_le {y : E4} (hy : ‖y‖ ≤ 1) : ‖f.symm y‖ ≤ 1 := by
  obtain ⟨x, hx, e⟩ := h.image_closedBall.superset (mem_closedBall_zero_iff.2 hy)
  rw [← e, f.symm_apply_apply]
  exact mem_closedBall_zero_iff.1 hx

/-- The open ball stays open. -/
theorem norm_apply_lt {y : E4} (hy : ‖y‖ < 1) : ‖f y‖ < 1 := by
  refine (h.norm_apply_le hy.le).lt_of_ne fun hn => hy.ne ?_
  set q : S3 := g₀.symm ⟨f y, mem_sphere_zero_iff_norm.2 hn⟩
  have hq : f y = f q := by rw [h.outer, g₀.apply_symm_apply]
  rw [f.injective hq]
  exact mem_sphere_zero_iff_norm.1 q.2

/-- The point of the closed ball over a point of the carried one. -/
theorem exists_apply_eq (i : ι) {x : E4} (hx : ‖x‖ ≤ 1) :
    ∃ z, ‖z‖ ≤ 1 ∧ f ((D.ball i).toFun x) = (D'.ball (e i)).toFun z := by
  rcases hx.eq_or_lt with hx | hx
  · exact ⟨g i ⟨x, mem_sphere_zero_iff_norm.2 hx⟩, (mem_sphere_zero_iff_norm.1 (g i _).2).le,
      h.sphereMap i ⟨x, mem_sphere_zero_iff_norm.2 hx⟩⟩
  · obtain ⟨z, hz, e⟩ := (h.image_ball i).subset
      ⟨_, ⟨x, mem_ball_zero_iff.2 hx, rfl⟩, rfl⟩
    exact ⟨z, (mem_ball_zero_iff.1 hz).le, e.symm⟩

/-- The point of the closed ball under a point of the carried one. -/
theorem exists_eq_apply (i : ι) {z : E4} (hz : ‖z‖ ≤ 1) :
    ∃ x, ‖x‖ ≤ 1 ∧ f ((D.ball i).toFun x) = (D'.ball (e i)).toFun z := by
  rcases hz.eq_or_lt with hz | hz
  · refine ⟨(g i).symm ⟨z, mem_sphere_zero_iff_norm.2 hz⟩,
      (mem_sphere_zero_iff_norm.1 ((g i).symm _).2).le, ?_⟩
    exact (h.sphereMap i _).trans (congrArg (D'.ball (e i)).sphereMap ((g i).apply_symm_apply _))
  · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := (h.image_ball i).superset ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
    exact ⟨x, (mem_ball_zero_iff.1 hx).le, e⟩

/-- The diffeomorphism undone, as a change of the ball. -/
def outerChange : BallChange P :=
  BallChange.ofMaps (fun x => f.symm x.2) (fun x => f x.2) isOpen_univ isOpen_univ
    ((contMDiff_iff_contDiff.1 f.symm.contMDiff).comp contDiff_snd).contDiffOn
    ((contMDiff_iff_contDiff.1 f.contMDiff).comp contDiff_snd).contDiffOn
    (fun x _ => ⟨mem_univ _, f.apply_symm_apply x.2⟩)
    (fun x _ => ⟨mem_univ _, f.symm_apply_apply x.2⟩)
    (fun _ _ hy => ⟨mem_univ _, h.norm_symm_le hy⟩)
    (fun _ _ hy => ⟨mem_univ _, h.norm_apply_le hy⟩) fun _ => by
      have hd : ∀ (u : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) y, DifferentiableAt ℝ u y := fun u y =>
        (contMDiff_iff_contDiff.1 u.contMDiff).differentiable (by simp) y
      have e' := fderiv_comp (0 : E4) (hd f (f.symm 0)) (hd f.symm 0)
      rw [show (f : E4 → E4) ∘ f.symm = id from funext f.apply_symm_apply, fderiv_id] at e'
      have e'' := congrArg (fun A : E4 →L[ℝ] E4 => LinearMap.det A.toLinearMap) e'
      simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ContinuousLinearMap.coe_id, LinearMap.det_id] at e''
      exact pos_of_mul_pos_right (e'' ▸ one_pos) (h.det_pos _).le

omit h in
variable (f e D D') in
/-- The chart of an inner ball moved back into the coordinates of the ball under it. -/
def innerChart (i : ι) : OpenPartialHomeomorph E4 E4 :=
  (ballChart (D'.ball (e i))).trans
    (f.symm.toHomeomorph.toOpenPartialHomeomorph.trans (ballChart (D.ball i)).symm)

omit h in
theorem innerChart_spec {i : ι} {z : E4} (hz : z ∈ (innerChart D D' f e i).source) :
    z ∈ (ballChart (D'.ball (e i))).source ∧
      innerChart D D' f e i z ∈ (ballChart (D.ball i)).source ∧
      f ((D.ball i).toFun (innerChart D D' f e i z)) = (D'.ball (e i)).toFun z := by
  obtain ⟨h1, -, h2⟩ := hz
  refine ⟨h1, (ballChart (D.ball i)).map_target h2, ?_⟩
  have h2' : f.symm (ballChart (D'.ball (e i)) z) ∈ (ballChart (D.ball i)).target := h2
  show f ((D.ball i).toFun ((ballChart (D.ball i)).symm (f.symm (ballChart (D'.ball (e i)) z)))) = _
  rw [← (ballChart_spec (D.ball i)).1, (ballChart (D.ball i)).right_inv h2', f.apply_symm_apply,
    (ballChart_spec (D'.ball (e i))).1]

omit h in
theorem innerChart_eq {i : ι} {x z : E4} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hxz : f ((D.ball i).toFun x) = (D'.ball (e i)).toFun z) :
    z ∈ (innerChart D D' f e i).source ∧ innerChart D D' f e i z = x := by
  obtain ⟨he, hsub, -⟩ := ballChart_spec (D.ball i)
  obtain ⟨he', hsub', -⟩ := ballChart_spec (D'.ball (e i))
  have hx' := hsub (mem_closedBall_zero_iff.2 hx)
  have e1 : f.symm (ballChart (D'.ball (e i)) z) = ballChart (D.ball i) x := by
    rw [he', ← hxz, f.symm_apply_apply, he]
  refine ⟨⟨hsub' (mem_closedBall_zero_iff.2 hz), mem_univ _, ?_⟩, ?_⟩
  · show f.symm (ballChart (D'.ball (e i)) z) ∈ (ballChart (D.ball i)).target
    rw [e1]
    exact (ballChart (D.ball i)).map_source hx'
  · show (ballChart (D.ball i)).symm (f.symm (ballChart (D'.ball (e i)) z)) = x
    rw [e1, (ballChart (D.ball i)).left_inv hx']

omit h in
theorem contDiffOn_innerChart (i : ι) :
    ContDiffOn ℝ ∞ (innerChart D D' f e i) (innerChart D D' f e i).source ∧
      ContDiffOn ℝ ∞ (innerChart D D' f e i).symm (innerChart D D' f e i).target :=
  ⟨(ballChart_spec (D.ball i)).2.2.2.1.comp
      ((contMDiff_iff_contDiff.1 f.symm.contMDiff).comp_contDiffOn
        ((ballChart_spec (D'.ball (e i))).2.2.1.mono inter_subset_left))
      fun _ hz => hz.2.2,
    ((ballChart_spec (D'.ball (e i))).2.2.2.1.comp
      ((contMDiff_iff_contDiff.1 f.contMDiff).comp_contDiffOn
        ((ballChart_spec (D.ball i)).2.2.1.mono fun _ hy => hy.1.1))
      fun _ hy => hy.2)⟩

/-- The coordinates of an inner ball moved back. -/
def innerChange (i : ι) : BallChange P :=
  BallChange.ofMaps (fun x => innerChart D D' f e i x.2)
    (fun x => (innerChart D D' f e i).symm x.2)
    (U := Prod.snd ⁻¹' (innerChart D D' f e i).source)
    (V := Prod.snd ⁻¹' (innerChart D D' f e i).target)
    ((innerChart D D' f e i).open_source.preimage continuous_snd)
    ((innerChart D D' f e i).open_target.preimage continuous_snd)
    ((contDiffOn_innerChart i).1.comp contDiffOn_snd fun _ hx => hx)
    ((contDiffOn_innerChart i).2.comp contDiffOn_snd fun _ hx => hx)
    (fun _ hx => ⟨(innerChart D D' f e i).map_source hx, (innerChart D D' f e i).left_inv hx⟩)
    (fun _ hx => ⟨(innerChart D D' f e i).map_target hx, (innerChart D D' f e i).right_inv hx⟩)
    (fun _ z hz => by
      obtain ⟨x, hx, hxz⟩ := h.exists_eq_apply i hz
      exact ⟨(innerChart_eq hx hz hxz).1, (innerChart_eq hx hz hxz).2.symm ▸ hx⟩)
    (fun _ x hx => by
      obtain ⟨z, hz, hxz⟩ := h.exists_apply_eq i hx
      obtain ⟨hs, e1⟩ := innerChart_eq hx hz hxz
      refine ⟨e1 ▸ (innerChart D D' f e i).map_source hs, ?_⟩
      show ‖(innerChart D D' f e i).symm x‖ ≤ 1
      rw [← e1, (innerChart D D' f e i).left_inv hs]
      exact hz)
    fun _ => by
      obtain ⟨he, -, hd, -, hdet⟩ := ballChart_spec (D.ball i)
      obtain ⟨-, -, -, -, hdet'⟩ := ballChart_spec (D'.ball (e i))
      obtain ⟨x, hx, hxz⟩ := h.exists_eq_apply i (z := 0) (by simp)
      have hs := (innerChart_eq hx (by simp) hxz).1
      obtain ⟨hs', hs1, -⟩ := innerChart_spec hs
      have hK : DifferentiableAt ℝ (innerChart D D' f e i) 0 :=
        ((contDiffOn_innerChart i).1.contDiffAt
          ((innerChart D D' f e i).open_source.mem_nhds hs)).differentiableAt (by simp)
      have hb : DifferentiableAt ℝ (D.ball i).toFun (innerChart D D' f e i 0) :=
        ((he ▸ hd).contDiffAt ((ballChart (D.ball i)).open_source.mem_nhds hs1)).differentiableAt
          (by simp)
      have hf : DifferentiableAt ℝ f ((D.ball i).toFun (innerChart D D' f e i 0)) :=
        (contMDiff_iff_contDiff.1 f.contMDiff).differentiable (by simp) _
      have ev : (f ∘ (D.ball i).toFun ∘ innerChart D D' f e i) =ᶠ[𝓝 (0 : E4)]
          (D'.ball (e i)).toFun :=
        eventually_of_mem ((innerChart D D' f e i).open_source.mem_nhds hs) fun z hz =>
          (innerChart_spec hz).2.2
      have e1 := ev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp (g := (f : E4 → E4)) (f := (D.ball i).toFun ∘ innerChart D D' f e i) (0 : E4)
        hf (hb.comp (0 : E4) hK), fderiv_comp (0 : E4) hb hK] at e1
      have e2 := congrArg (fun A : E4 →L[ℝ] E4 => LinearMap.det A.toLinearMap) e1
      simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at e2
      exact pos_of_mul_pos_right (pos_of_mul_pos_right (e2.symm ▸ hdet' 0 hs') (h.det_pos _).le)
        (hdet _ hs1).le

end Carries

variable (F : BallFrame P D) (F' : BallFrame P D')

variable (f e g₀) in
/-- The frame `F'` is `F` moved along `f`, the inner balls renumbered by `e`. -/
structure BallFrame.IsCarriedTo : Prop where
  /-- The view is moved. -/
  view : ∀ q, F'.view.toFun q = f (F.view.toFun q)
  /-- So is the outer sphere. -/
  output : ∀ p x, F'.view.output p x = g₀ (F.view.output p x)
  /-- So are the coordinates. -/
  coord : ∀ i, ∀ x ∈ (F.chart i).source,
    x ∈ (F'.chart (e i)).source ∧ F'.coord (e i) x = f (F.coord i x)

variable {F F'}

/-- **A frame of changes comes from one of changes.** -/
theorem Carries.isCarriedTo_frameOf (h : Carries f e g g₀ D D') (A' : BallChange P)
    (c' : ι' → BallChange P) :
    (frameOf D (A'.trans h.outerChange) fun i => (c' (e i)).trans (h.innerChange i)).IsCarriedTo
      f e g₀ (frameOf D' A' c') where
  view q := (f.apply_symm_apply _).symm
  output p x := by
    refine Subtype.ext ?_
    rw [← h.outer]
    exact (f.apply_symm_apply _).symm
  coord i x hx := by
    obtain ⟨⟨h1, h2⟩, -⟩ := hx
    obtain ⟨h3, -, h4⟩ := Carries.innerChart_spec
      (show (c' (e i)).coord x ∈ (Carries.innerChart D D' f e i).source from h2)
    refine ⟨⟨h1, mem_univ _, h3⟩, ?_⟩
    rw [coord_frameOf, coord_frameOf]
    exact h4.symm

namespace BallFrame.IsCarriedTo

variable (hR : F.IsCarriedTo f e g₀ F')
include hR

/-- Pulled back frames are moved frames. -/
theorem comap {φ : P' → P} (hφ : ContDiff ℝ ∞ φ) :
    (F.comap hφ).IsCarriedTo f e g₀ (F'.comap hφ) :=
  ⟨fun q => hR.view (φ q.1, q.2), fun p => hR.output (φ p),
    fun i x hx => hR.coord i (φ x.1, x.2) hx⟩

theorem middle_eq (i : ι) (p : P) : F'.middle (e i) p = f (F.middle i p) :=
  (hR.coord i (p, 0) (F.mem_source_zero i p)).2

theorem place_eq (i : ι) (p : P) : F'.place (e i) p = F.place i p := by
  obtain ⟨ht, hv⟩ := F.place_spec i p
  rw [BallFrame.place, hR.middle_eq, ← hv, ← hR.view]
  exact F'.view.place_apply' p _ ht

theorem coordInv_eq (i : ι) {p : P} {y : E4} (hy : (p, y) ∈ (F.chart i).target) :
    (p, f y) ∈ (F'.chart (e i)).target ∧ F'.coordInv (e i) (p, f y) = F.coordInv i (p, y) := by
  obtain ⟨h1, h2⟩ := hR.coord i _ (F.symm_mem_source i hy)
  rw [F.coord_coordInv i hy] at h2
  exact ⟨h2 ▸ F'.mem_target _ h1, h2 ▸ F'.coordInv_coord _ h1⟩

theorem seen_eq (i : ι) (x : P × E4) : F'.seen (e i) x = (x.1, f (F.seen i x).2) := by
  rw [BallFrame.seen, hR.place_eq]
  exact Prod.ext rfl (hR.view _)

theorem chartMap_eq (i : ι) {x : P × E4} (hx : x ∈ F.chartDom i) :
    x ∈ F'.chartDom (e i) ∧ F'.chartMap (e i) x = F.chartMap i x := by
  obtain ⟨h1, h2⟩ := hR.coordInv_eq i (p := x.1) (y := (F.seen i x).2) hx.1
  have e1 : F'.chartMap (e i) x = F.chartMap i x := by
    rw [BallFrame.chartMap, hR.seen_eq]
    exact h2
  refine ⟨⟨by rw [hR.seen_eq]; exact h1, ?_⟩, e1⟩
  exact (show F'.coordInv (e i) (F'.seen (e i) x) = F.chartMap i x from e1).symm ▸ hx.2

theorem eventuallyEq_chartMap (i : ι) {x : P × E4} (hx : x ∈ F.chartDom i) :
    F'.chartMap (e i) =ᶠ[𝓝 x] F.chartMap i :=
  eventually_of_mem ((F.isOpen_chartDom i).mem_nhds hx) fun _ hy => (hR.chartMap_eq i hy).2

theorem linearPart_eq (i : ι) (p : P) :
    linearPart (F'.chartMap (e i)) p = linearPart (F.chartMap i) p := by
  rw [linearPart, linearPart, (hR.eventuallyEq_chartMap i (F.mem_chartDom_zero i p)).fderiv_eq]

theorem coneLinear_eq (i : ι) (p : P) : F'.coneLinear (e i) p = F.coneLinear i p := by
  have e1 : (F'.coneLinear (e i) p : E4 →L[ℝ] E4) = F.coneLinear i p := by
    rw [F'.coneLinear_coe, F.coneLinear_coe, ← F'.linearPart_chartMap, hR.linearPart_eq,
      F.linearPart_chartMap]
  exact ContinuousLinearEquiv.ext (funext fun v => congrArg (fun A : E4 →L[ℝ] E4 => A v) e1)

theorem sphereCoord_eq (h : Carries f e g g₀ D D') (i : ι) (p : P) (x : S3) :
    F'.sphereCoord (e i) p x = g i (F.sphereCoord i p x) := by
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := (D'.ball (e i)).exists_open'
  have hs := F.mem_source' i p x (mem_sphere_zero_iff_norm.1 x.2).le
  have e1 : (D'.ball (e i)).sphereMap (F'.sphereCoord (e i) p x) =
      (D'.ball (e i)).sphereMap (g i (F.sphereCoord i p x)) :=
    ((F'.chart_sphere' (e i) p x).symm.trans (hR.coord i _ hs).2).trans
      ((congrArg f (F.chart_sphere' i p x)).trans (h.sphereMap i _))
  exact Subtype.ext (hinj (hUc (sphere_subset_closedBall (F'.sphereCoord (e i) p x).2))
    (hUc (sphere_subset_closedBall (g i (F.sphereCoord i p x)).2)) e1)

theorem coneDir_eq (h : Carries f e g g₀ D D') (i : ι) (p : P) (x : S3) :
    F'.coneDir (e i) p x = g i (F.coneDir i p x) := by
  show F'.sphereCoord (e i) p (dirDiffeo (F'.coneLinear (e i) p) x) = _
  rw [hR.coneLinear_eq, hR.sphereCoord_eq h]
  rfl

theorem coneDir_preimage (h : Carries f e g g₀ D D') (i : ι) (p : P) :
    F'.coneDir (e i) p ⁻¹' (L' (e i)).carrier = F.coneDir i p ⁻¹' (L i).carrier := by
  ext x
  rw [mem_preimage, mem_preimage, hR.coneDir_eq h, ← h.mapped]
  exact (g i).injective.mem_set_image

theorem output_mem_carrier_iff (h : Carries f e g g₀ D D') (p : P) (x : S3) :
    F'.view.output p x ∈ T'.carrier ↔ F.view.output p x ∈ T.carrier := by
  rw [hR.output, ← h.outer_mapped]
  exact g₀.injective.mem_set_image

end BallFrame.IsCarriedTo

namespace ConeSetup

variable {Tw : ι → Twist P} {Tw' : ι' → Twist P}

/-- **A setup gives one of a moved frame, with the moved map of space-time.** -/
theorem exists_carried (X : ConeSetup F Tw) (h : Carries f e g g₀ D D')
    (hR : F.IsCarriedTo f e g₀ F') (hT : ∀ i, Tw' (e i) = Tw i) :
    ∃ X' : ConeSetup F' Tw', ∀ q,
      (IsOff F' q ↔ IsOff F q) ∧ X'.coneMap q = f (X.coneMap q) := by
  have hrad : ∀ i, IsStraightRadius (F'.chartMap (e i)) (F'.chartDom (e i)) (X.radius i) :=
    fun i => by
      have hm : ∀ p v, ‖v‖ ≤ X.radius i p → (p, v) ∈ F.chartDom i := (X.isRadius' i).mem
      refine ⟨(X.isRadius' i).pos, (X.isRadius' i).contDiff,
        fun p v hv => (hR.chartMap_eq i (hm p v hv)).1, fun p v hv => ?_, fun p => ?_⟩
      · rw [(hR.chartMap_eq i (hm p v hv)).2, hR.linearPart_eq]
        exact (X.isRadius' i).small p v hv
      · obtain ⟨m, hm0, hA, hn⟩ := (X.isRadius' i).near p
        refine ⟨m, hm0, fun w => by rw [hR.linearPart_eq]; exact hA w, fun v hv w => ?_⟩
        rw [hR.linearPart_eq, (hR.eventuallyEq_chartMap i (hm p v hv)).fderiv_eq]
        exact hn v hv w
  have hw : IsCollarWidth F' X.width := by
    refine ⟨X.isWidth'.pos, X.isWidth'.contDiff, fun j p q hq => ?_,
      fun j j' p q q' hne hq hq' he => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨h1, h2⟩ := hR.coord i _ (X.isWidth'.mem i p q hq).1
      exact ⟨h1, h2 ▸ h.norm_apply_lt (X.isWidth'.mem i p q hq).2⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨i', rfl⟩ := e.surjective j'
      rw [(hR.coord i _ (X.isWidth'.mem i p q hq).1).2,
        (hR.coord i' _ (X.isWidth'.mem i' p q' hq').1).2] at he
      exact X.isWidth'.apart i i' p q q' (fun e' => hne (e' ▸ rfl)) hq hq' (f.injective he)
  let X' : ConeSetup F' Tw' :=
    ⟨X.width, hw, fun j => X.radius (e.symm j), fun j => by
      simpa only [e.apply_symm_apply] using hrad (e.symm j)⟩
  have hr : ∀ i, X'.radius (e i) = X.radius i := fun i => congrArg X.radius (e.symm_apply_apply i)
  have hoff : ∀ i q, offset F' (e i) q = offset F i q := fun i q => by
    rw [offset, offset, hR.place_eq]
  have hnear : ∀ i q, X'.IsNear (e i) q ↔ X.IsNear i q := fun i q => by
    rw [IsNear, IsNear, hoff, hr]
  have hdom : ∀ i p y, (p, f y) ∈ collarDom F' X.width (e i) ↔ (p, y) ∈ collarDom F X.width i :=
    fun i p y => by
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · set u := F'.coordInv (e i) (p, f y)
        obtain ⟨hu, -⟩ := X.isWidth'.mem i p u hy.2.le
        have e1 : F.coord i (p, u) = y :=
          f.injective ((hR.coord i _ hu).2.symm.trans (F'.coord_coordInv _ hy.1))
        exact e1 ▸ X.isWidth'.coord_mem hy.2
      · exact ⟨(hR.coordInv_eq i hy.1).1, (hR.coordInv_eq i hy.1).2 ▸ hy.2⟩
  have hcol : ∀ p y, collapse F' X.width (p, f y) = f (collapse F X.width (p, y)) := fun p y => by
    by_cases hc : ∃ i, (p, y) ∈ collarDom F X.width i
    · obtain ⟨i, hi⟩ := hc
      rw [hw.collapse_eq ((hdom i p y).2 hi), X.isWidth'.collapse_eq hi,
        (hR.coordInv_eq i hi.1).2]
      refine (hR.coord i _ (X.isWidth'.mem i p _ ?_).1).2
      rcases eq_or_ne (F.coordInv i (p, y)) 0 with h0 | h0
      · show ‖radialPush X.width (p, F.coordInv i (p, y))‖ ≤ _
        simp [h0, radialPush]
        linarith [X.isWidth'.pos p]
      · exact (X.isWidth'.norm_push_lt hi.2 h0).le
    · have hc' : ¬∃ j, (p, f y) ∈ collarDom F' X.width j := fun ⟨j, hj⟩ => by
        obtain ⟨i, rfl⟩ := e.surjective j
        exact hc ⟨i, (hdom i p y).1 hj⟩
      rw [collapse, collapse, dif_neg hc, dif_neg hc']
  refine ⟨X', fun q => ⟨?_, ?_⟩⟩
  · simp only [IsOff, ← e.forall_congr_right (q := fun j => q.2 ≠ F'.place j q.1), hR.place_eq]
  · by_cases hn : ∃ i, X.IsNear i q
    · obtain ⟨i, hi⟩ := hn
      have hm : (q.1, spin (Tw i) (X.radius i) (q.1, offset F i q)) ∈ F.chartDom i :=
        (X.isRadius' i).mem _ _ (by rw [norm_spin]; exact hi.le)
      have hs : X'.straightMap (e i) q = X.straightMap i q := by
        simp only [straightMap, hr, hoff, hT, straight, straightWeight, hR.linearPart_eq,
          (hR.chartMap_eq i hm).2]
      rw [X'.coneMap_of_near ((hnear i q).2 hi), X.coneMap_of_near hi, hs]
      refine (hR.coord i _ (F.mem_source' i q.1 _ ?_)).2
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    · rw [X'.coneMap_of_far fun j hj => by
          obtain ⟨i, rfl⟩ := e.surjective j
          exact hn ⟨i, (hnear i q).1 hj⟩,
        X.coneMap_of_far (not_exists.1 hn), hR.view]
      exact hcol _ _

end ConeSetup

end Lasagna.GlTwo

end
