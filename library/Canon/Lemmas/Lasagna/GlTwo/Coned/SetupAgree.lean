/-
Frames that agree near the content give readings that agree near the surface.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainAgree
import Canon.Lemmas.Lasagna.GlTwo.Coned.Restrict
import Canon.Lemmas.Lasagna.GlTwo.Coned.Blend

/-!
# Readings of agreeing frames

When two frames agree near the content, with twists of one aim and scale at the two parameters,
they have setups with one width and one radius there, so small that the two maps of space-time
send the same points to the surface and agree near them.  The two readings then differ at most
away from the surface and, in the spheres, away from the links.

## Main definitions and results

* `ConeSetup.IsFine X F' p p'`: width and radii small enough for a frame that agrees.
* `ConeSetup.eventually_coneMap_eq_of_agreesAt`: the maps agree near the points sent to the surface.
* `Lasagna.GlTwo.exists_setups_agree`: such setups exist.
* `BallFrame.AgreesAt.coneDir_eventuallyEq`, `BallFrame.AgreesAt.output_eventuallyEq`: the inner
  and outer spheres are seen alike near the links.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

theorem Twist.view_comap {φ : P' → P}
    (T : Twist P) (hφ : ContDiff ℝ ∞ φ) (q : P') (r : ℝ) :
    (T.comap hφ).view q r = T.view (φ q) r := by
  unfold Twist.view Twist.comap
  rfl

theorem Twist.toDiffeo_comap {φ : P' → P}
    (T : Twist P) (hφ : ContDiff ℝ ∞ φ) (q : P') (r : ℝ) :
    (T.comap hφ).toDiffeo q r = T.toDiffeo (φ q) r := by
  unfold Twist.toDiffeo
  rw [Twist.view_comap]

/-- Twists of one aim and scale at two parameters have one path there. -/
theorem Twist.toDiffeo_eq_of_eq {T : Twist P} {T' : Twist P'} {p : P} {p' : P'} (ha : T'.aim p' = T.aim p)
    (hs : T'.scale p' = T.scale p) (r : ℝ) : T'.toDiffeo p' r = T.toDiffeo p r := by
  have e : T'.comap (φ := fun _ : P => p') contDiff_const =
      T.comap (φ := fun _ : P => p) contDiff_const := by
    simp only [Twist.comap, ha, hs]
  simpa only [Twist.toDiffeo_comap] using congrArg (fun S : Twist P => S.toDiffeo 0 r) e

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {F : BallFrame P D} {F' : BallFrame P' D} {p : P} {p' : P'}

namespace BallFrame

/-- A point of a closed ball that goes to the surface is a point over the link. -/
theorem exists_mem_of_coord_mem (F : BallFrame P D) (i : ι) {v : E4} (hv : ‖v‖ ≤ 1)
    (hS : F.coord i (p, v) ∈ D.surface.carrier) :
    ∃ u ∈ F.sphereCoord i p ⁻¹' (L i).carrier, (u : E4) = v := by
  have hball : F.coord i (p, v) ∈ (D.ball i).image :=
    (F.image_ball' i p).subset ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
  obtain ⟨x, hx, e⟩ := (D.inter_image' i).subset ⟨hS, hball⟩
  refine ⟨(F.sphereCoord i p).symm x, by simpa using hx, ?_⟩
  have e' : F.coord i (p, ((F.sphereCoord i p).symm x : E4)) = F.coord i (p, v) := by
    rw [← e]
    exact (F.chart_sphere' i p _).trans (by rw [Diffeomorph.apply_symm_apply])
  have h' := congrArg (fun y => F.coordInv i (p, y)) e'
  simp only [F.coordInv_coord i (F.mem_source' i p v hv),
    F.coordInv_coord i (F.mem_source' i p _
      (mem_sphere_zero_iff_norm.1 ((F.sphereCoord i p).symm x).2).le)] at h'
  exact h'

namespace AgreesAt

variable (h : F.AgreesAt F' p p')
include h

/-- Near a place the views in the coordinates agree. -/
theorem eventually_chartMap_eq (i : ι) :
    ∀ᶠ v in 𝓝 (0 : E4), F'.chartMap i (p', v) = F.chartMap i (p, v) := by
  obtain ⟨-, hv⟩ := F.place_spec i p
  have hc : Continuous fun v : E4 => F.place i p + spaceTime v :=
    continuous_const.add spaceTime.continuous
  have h1 : ∀ᶠ z in 𝓝 (F.place i p), F'.view.toFun (p', z) = F.view.toFun (p, z) :=
    h.view _ (Or.inr (mem_iUnion.2 ⟨i, hv ▸ F.middle_mem i p⟩))
  have h2 : ∀ᶠ y in 𝓝 (F.middle i p), F'.coordInv i (p', y) = F.coordInv i (p, y) :=
    h.coordInv_eventuallyEq i (mem_insert 0 _)
  have hcv : ContinuousAt (fun z => F.view.toFun (p, z)) (F.place i p) :=
    (F.view.hasFDerivAt p _).continuousAt
  have h3 := hcv.tendsto.eventually (p := fun y => F'.coordInv i (p', y) = F.coordInv i (p, y))
    (hv.symm ▸ h2)
  filter_upwards [(hc.tendsto' 0 (F.place i p) (by simp)).eventually (h1.and h3)] with v e
  show F'.coordInv i (p', F'.view.toFun (p', F'.place i p' + spaceTime v)) = _
  rw [h.place_eq i, e.1, e.2]
  rfl

/-- **The inner spheres are seen alike near the links.** -/
theorem coneDir_eventuallyEq (i : ι) {x : S3} (hx : F.coneDir i p x ∈ (L i).carrier) :
    ∀ᶠ x' in 𝓝 x, F'.coneDir i p' x' = F.coneDir i p x' := by
  have h1 := (dirDiffeo (F.coneLinear i p)).contMDiff.continuous.continuousAt.eventually
    (h.sphereCoord_eventuallyEq i (x := dirDiffeo (F.coneLinear i p) x) hx)
  refine h1.mono fun x' e => ?_
  show F'.sphereCoord i p' (dirDiffeo (F'.coneLinear i p') x') = _
  rw [h.coneLinear_eq i]
  exact e

/-- **The outer sphere is seen alike near the link.** -/
theorem output_eventuallyEq (hpole : F.view.output p Pole.pole ∉ T.carrier) {x : S3}
    (hx : F.view.output p x ∈ T.carrier) :
    ∀ᶠ x' in 𝓝 x, F'.view.output p' x' = F.view.output p x' := by
  have hne : x ≠ Knot.spherePole := fun e => hpole (by rwa [e, spherePole_eq_pole] at hx)
  have hsky : ∀ x' : S3, x' ≠ Knot.spherePole →
      skyPoint (Knot.mirrorMap (Knot.stereoProj (x' : E4))) = x' := fun x' hx' => by
    have hm : ∀ y : R3, Knot.mirrorMap (Knot.mirrorMap y) = y := fun y => by
      simp only [Knot.mirrorMap_apply]
      ext j
      fin_cases j <;> simp
    rw [skyPoint, hm, Knot.stereoInv_stereoProj_of_ne_spherePole hx']
  have hc : ContinuousAt
      (fun x' : S3 => ((Knot.mirrorMap (Knot.stereoProj (x' : E4)), 0) : R3 × ℝ)) x :=
    (Knot.mirrorMap.continuous.continuousAt.comp
      (Knot.contMDiffOn_stereoProj_coe.continuousOn.continuousAt
        (isOpen_ne.mem_nhds hne))).prodMk continuousAt_const
  have h0 : F.view.toFun (p, (Knot.mirrorMap (Knot.stereoProj (x : E4)), 0)) ∈ content D := by
    rw [F.view.top' p _ le_rfl, hsky x hne]
    exact Or.inl ((coe_mem_carrier_iff D _).2 hx)
  filter_upwards [hc.eventually (h.view _ h0), isOpen_ne.mem_nhds hne] with x' e hx'
  rw [F'.view.top' p' _ le_rfl, F.view.top' p _ le_rfl] at e
  have e' := Subtype.ext e
  rwa [hsky x' hx'] at e'

end AgreesAt

end BallFrame

namespace ConeSetup

variable {Tw : ι → Twist P} {Tw' : ι → Twist P'}

/-- Width and radii small enough for a frame that agrees. -/
structure IsFine (X : ConeSetup F Tw) (F' : BallFrame P' D) (p : P) (p' : P') : Prop where
  /-- Within the radii the views in the coordinates agree. -/
  chart : ∀ i v, ‖v‖ ≤ X.radius i p → F'.chartMap i (p', v) = F.chartMap i (p, v)
  /-- The views agree at the places over the collars. -/
  view : ∀ i q, ‖q‖ ≤ 1 + 2 * X.width p → ∀ᶠ z in 𝓝 (F.view.place (p, F.coord i (p, q))),
    F'.view.toFun (p', z) = F.view.toFun (p, z)
  /-- Rays through points of the collars on the surface have agreeing coordinates. -/
  coord : ∀ i (u : S3), ∀ s ∈ Icc 1 (1 + 2 * X.width p),
    F.coord i (p, s • (u : E4)) ∈ D.surface.carrier → ∀ r ∈ Icc 1 (1 + 2 * X.width p),
      ∀ᶠ v in 𝓝 (r • (u : E4)), F'.coord i (p', v) = F.coord i (p, v)

variable {X : ConeSetup F Tw} {X' : ConeSetup F' Tw'} (hA : F.AgreesAt F' p p')
include hA

theorem isOff_iff (z : R3 × ℝ) : IsOff F' (p', z) ↔ IsOff F (p, z) :=
  forall_congr' fun i => by simp only [hA.place_eq i]

/-- A point of a collar on whose ray a point of the surface lies is a point of agreement. -/
theorem IsFine.coord_ray (hF : X.IsFine F' p p') {i : ι} {y : E4} (hy : y ≠ 0)
    (hlt : ‖y‖ < 1 + 2 * X.width p)
    (hS : F.coord i (p, radialPush X.width (p, y)) ∈ D.surface.carrier) :
    (∀ᶠ v in 𝓝 y, F'.coord i (p', v) = F.coord i (p, v)) ∧
      ∀ᶠ v in 𝓝 (radialPush X.width (p, y)), F'.coord i (p', v) = F.coord i (p, v) := by
  have hw := X.isWidth'.pos p
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  set u : S3 := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
  have ey : ‖y‖ • (u : E4) = y := smul_inv_smul₀ hn.ne' y
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · rw [radialPush_of_le hw h1] at hS ⊢
    obtain ⟨u', hu', e⟩ := F.exists_mem_of_coord_mem i (v := ‖y‖⁻¹ • y)
      (mem_sphere_zero_iff_norm.1 u.2).le hS
    refine ⟨hA.coord i y (Or.inr ⟨(‖y‖, u'), ⟨⟨hn.le, h1⟩, hu'⟩, ?_⟩), ?_⟩
    · show ‖y‖ • (u' : E4) = y
      rw [e]
      exact ey
    · rw [← e]
      exact hA.coord i _ (coe_mem_segments hu')
  · set s := pushProfile (X.width p) ‖y‖
    have hs : radialPush X.width (p, y) = s • (u : E4) := by
      simp only [radialPush, s, u, smul_smul]
    have hsI : s ∈ Icc 1 (1 + 2 * X.width p) :=
      ⟨one_le_pushProfile hw _, (pushProfile_le hw _).trans (max_le (by linarith) hlt.le)⟩
    rw [hs] at hS ⊢
    refine ⟨?_, hF.coord i u s hsI hS s hsI⟩
    have h := hF.coord i u s hsI hS ‖y‖ ⟨h1.le, hlt.le⟩
    rwa [ey] at h

omit hA

/-- The collapse of a point of a collar is computed in agreeing coordinates. -/
theorem eventually_collapse_eq (hw : X'.width p' = X.width p) {i : ι} {x : E4}
    (hx : (p, x) ∈ collarDom F X.width i) (hne : F.coordInv i (p, x) ≠ 0)
    (h₁ : ∀ᶠ v in 𝓝 (F.coordInv i (p, x)), F'.coord i (p', v) = F.coord i (p, v))
    (h₂ : ∀ᶠ v in 𝓝 (radialPush X.width (p, F.coordInv i (p, x))),
      F'.coord i (p', v) = F.coord i (p, v)) :
    ∀ᶠ x' in 𝓝 x, collapse F' X'.width (p', x') = collapse F X.width (p, x') := by
  have hc : ContinuousAt (fun x' => F.coordInv i (p, x')) x :=
    (F.hasFDerivAt_coordInv i hx.1).continuousAt
  have hpush : ContinuousAt (fun x' => radialPush X.width (p, F.coordInv i (p, x'))) x :=
    (contDiffAt_radialPush X.isWidth'.contDiff (X.isWidth'.pos p) hne).continuousAt.comp
      (f := fun x' => (p, F.coordInv i (p, x'))) (continuousAt_const.prodMk hc)
  have hd : ∀ᶠ x' in 𝓝 x, (p, x') ∈ collarDom F X.width i :=
    ((X.isWidth'.isOpen_collarDom i).preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hx
  filter_upwards [hd, hc.eventually h₁, hpush.eventually h₂] with x' hd e₁ e₂
  rw [F.coord_coordInv i hd.1] at e₁
  have hlt : ‖F.coordInv i (p, x')‖ < 1 + 2 * X'.width p' := hw ▸ hd.2
  have hd' : (p', x') ∈ collarDom F' X'.width i := e₁ ▸ X'.isWidth'.coord_mem hlt
  rw [X'.isWidth'.collapse_eq hd', X.isWidth'.collapse_eq hd]
  have ei : F'.coordInv i (p', x') = F.coordInv i (p, x') := by
    conv_lhs => rw [← e₁]
    exact F'.coordInv_coord i (X'.isWidth'.mem i p' _ hlt.le).1
  have er : radialPush X'.width (p', F.coordInv i (p, x')) =
      radialPush X.width (p, F.coordInv i (p, x')) := by
    simp only [radialPush, hw]
  show F'.coord i (p', radialPush X'.width (p', F'.coordInv i (p', x'))) = _
  rw [ei, er, e₂]

include hA

/-- Near a place the maps agree near the points sent to the surface. -/
theorem eventually_coneMap_eq_near (hr : ∀ i, X'.radius i p' = X.radius i p)
    (hT : ∀ i r, (Tw' i).toDiffeo p' r = (Tw i).toDiffeo p r) (hF : X.IsFine F' p p') {i : ι}
    {z : R3 × ℝ} (hn : X.IsNear i (p, z)) (hz : IsOff F (p, z))
    (hS : X.coneMap (p, z) ∈ D.surface.carrier) :
    ∀ᶠ z' in 𝓝 z, X'.coneMap (p', z') = X.coneMap (p, z') := by
  have hoff : ∀ i z', offset F' i (p', z') = offset F i (p, z') := fun i z' => by
    simp only [offset, hA.place_eq i]
  have hnear : ∀ i z', X'.IsNear i (p', z') ↔ X.IsNear i (p, z') := fun i z' => by
    simp only [IsNear, hoff, hr]
  have hcp : Continuous fun z' : R3 × ℝ => (p, z') := continuous_const.prodMk continuous_id
  have hev : ∀ᶠ z' in 𝓝 z, X.IsNear i (p, z') :=
    ((X.isOpen_isNear i).preimage hcp).mem_nhds hn
  have hy := X.straightMap_ne_zero hn (hz i)
  rw [X.coneMap_of_near hn] at hS
  obtain ⟨u, hu, eu⟩ := F.exists_mem_of_coord_mem i (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]) hS
  have h1 : ∀ᶠ v in 𝓝 (‖X.straightMap i (p, z)‖⁻¹ • X.straightMap i (p, z)),
      F'.coord i (p', v) = F.coord i (p, v) := eu ▸ hA.coord i _ (coe_mem_segments hu)
  have hc : ContinuousAt (fun z' => X.straightMap i (p, z')) z :=
    (X.contDiffAt_straightMap hn (hz i)).continuousAt.comp (f := fun z' => (p, z'))
      hcp.continuousAt
  have hd : ContinuousAt
      (fun z' => ‖X.straightMap i (p, z')‖⁻¹ • X.straightMap i (p, z')) z :=
    (hc.norm.inv₀ (norm_ne_zero_iff.2 hy)).smul hc
  filter_upwards [hev, hd.eventually h1] with z' hz' e
  have hspin : ∀ v, spin (Tw' i) (X'.radius i) (p', v) = spin (Tw i) (X.radius i) (p, v) :=
    fun v => by simp only [spin, spinStage, spinTime, sphereWise, hr, hT]
  have hlin : linearPart (F'.chartMap i) p' = linearPart (F.chartMap i) p := by
    rw [F.linearPart_chartMap, F'.linearPart_chartMap, ← F.coneLinear_coe, ← F'.coneLinear_coe,
      hA.coneLinear_eq i]
  have hs : X'.straightMap i (p', z') = X.straightMap i (p, z') := by
    simp only [straightMap, straight, straightWeight, hr, hoff, hspin, hlin]
    rw [hF.chart i _ (by rw [norm_spin]; exact le_of_lt hz')]
  rw [X'.coneMap_of_near ((hnear i z').2 hz'), X.coneMap_of_near hz', hs, e]

/-- Away from the places the maps agree near the points sent to the surface. -/
theorem eventually_coneMap_eq_far (hw : X'.width p' = X.width p)
    (hr : ∀ i, X'.radius i p' = X.radius i p) (hF : X.IsFine F' p p')
    (hF' : X'.IsFine F p' p) {z : R3 × ℝ} (hn : ¬∃ i, X.IsNear i (p, z))
    (hz : IsOff F (p, z)) (hS : X.coneMap (p, z) ∈ D.surface.carrier) :
    ∀ᶠ z' in 𝓝 z, X'.coneMap (p', z') = X.coneMap (p, z') := by
  have hn' := not_exists.1 hn
  have hoff : ∀ i z', offset F' i (p', z') = offset F i (p, z') := fun i z' => by
    simp only [offset, hA.place_eq i]
  have hcp : Continuous fun z' : R3 × ℝ => (p, z') := continuous_const.prodMk continuous_id
  have hfar : ∀ᶠ z' in 𝓝 z, X'.coneMap (p', z') = collapse F' X'.width (p', F'.view.toFun (p', z'))
      ∧ X.coneMap (p, z') = collapse F X.width (p, F.view.toFun (p, z')) := by
    filter_upwards [hcp.continuousAt.eventually (X.eventually_far hn')] with z' hz'
    rw [coneMap, coneMap, X.bent_of_far hz',
      X'.bent_of_far (q := (p', z')) fun i => by simpa only [hoff, hr] using hz' i]
    exact ⟨rfl, rfl⟩
  rw [X.coneMap_of_far hn'] at hS
  set x := F.view.toFun (p, z)
  have hcv : ContinuousAt (fun z' => F.view.toFun (p, z')) z :=
    (F.view.hasFDerivAt p z).continuousAt
  suffices h : (∀ᶠ z' in 𝓝 z, F'.view.toFun (p', z') = F.view.toFun (p, z')) ∧
      ∀ᶠ x' in 𝓝 x, collapse F' X'.width (p', x') = collapse F X.width (p, x') by
    filter_upwards [hfar, h.1, hcv.eventually h.2] with z' e₁ e₂ e₃
    rw [e₁.1, e₁.2, e₂, e₃]
  by_cases hc : ∃ i, (p, x) ∈ collarDom F X.width i
  · obtain ⟨i, hi⟩ := hc
    have hne : F.coordInv i (p, x) ≠ 0 := IsCollarWidth.coordInv_ne_zero hi fun e => by
      refine X.bent_ne_middle hz i ?_
      rw [bent, dif_neg hn]
      exact e
    have hlt : ‖x‖ < 1 := X.isWidth'.norm_lt (x := (p, x)) hi
    have ht : z.2 < 0 := (F.view.norm_lt_one_iff p z).1 hlt
    rw [X.isWidth'.collapse_eq hi] at hS
    obtain ⟨h₁, h₂⟩ := hF.coord_ray hA hne hi.2 hS
    refine ⟨?_, eventually_collapse_eq hw hi hne h₁ h₂⟩
    have h := hF.view i _ hi.2.le
    rwa [F.coord_coordInv i hi.1, F.view.place_apply' p z ht] at h
  · have hout : (p, x) ∉ innerCollar F X.width := IsCollarWidth.notMem_innerCollar hc
    rw [X.isWidth'.collapse_of_far hout] at hS
    refine ⟨hA.view z (Or.inl hS), ?_⟩
    have hout' : (p', x) ∉ innerCollar F' X'.width := fun hmem => by
      obtain ⟨i, hi, hle⟩ := mem_iUnion.1 hmem
      set v := F'.coordInv i (p', x)
      have ev : F'.coord i (p', v) = x := F'.coord_coordInv i hi.1
      have e : F.coord i (p, v) = x := by
        rcases le_or_gt ‖v‖ 1 with h1 | h1
        · obtain ⟨u, hu, eu⟩ := F'.exists_mem_of_coord_mem i h1 (ev.symm ▸ hS)
          rw [← ev, ← eu]
          exact (hA.coord i u (coe_mem_segments (hA.preimage i ▸ hu))).self_of_nhds.symm
        · have hn : 0 < ‖v‖ := one_pos.trans h1
          have ey : ‖v‖ • ‖v‖⁻¹ • v = v := smul_inv_smul₀ hn.ne' v
          have hI : ‖v‖ ∈ Icc 1 (1 + 2 * X'.width p') := ⟨h1.le, hi.2.le⟩
          have h := hF'.coord i ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩ ‖v‖ hI
              (by rw [ey, ev]; exact hS) ‖v‖ hI
          rw [ey] at h
          rw [← ev]
          exact h.self_of_nhds
      exact hc ⟨i, e ▸ X.isWidth'.coord_mem (hw ▸ hi.2)⟩
    filter_upwards [((X.isWidth'.isClosed_innerCollar.isOpen_compl).preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hout,
      ((X'.isWidth'.isClosed_innerCollar.isOpen_compl).preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hout'] with x' h₁ h₂
    rw [X'.isWidth'.collapse_of_far (x := (p', x')) h₂,
      X.isWidth'.collapse_of_far (x := (p, x')) h₁]


/-- **The maps agree near the points sent to the surface.** -/
theorem eventually_coneMap_eq_of_agreesAt (hw : X'.width p' = X.width p)
    (hr : ∀ i, X'.radius i p' = X.radius i p)
    (hT : ∀ i r, (Tw' i).toDiffeo p' r = (Tw i).toDiffeo p r) (hF : X.IsFine F' p p')
    (hF' : X'.IsFine F p' p) {z : R3 × ℝ} (hz : IsOff F (p, z))
    (hS : X.coneMap (p, z) ∈ D.surface.carrier) :
    ∀ᶠ z' in 𝓝 z, X'.coneMap (p', z') = X.coneMap (p, z') := by
  by_cases hn : ∃ i, X.IsNear i (p, z)
  · obtain ⟨i, hn⟩ := hn
    exact eventually_coneMap_eq_near hA hr hT hF hn hz hS
  · exact eventually_coneMap_eq_far hA hw hr hF hF' hn hz hS

omit hA

/-- Small numbers are fine. -/
theorem eventually_fine (hA : F.AgreesAt F' p p') : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (∀ i v, ‖v‖ ≤ δ → F'.chartMap i (p', v) = F.chartMap i (p, v)) ∧
    (∀ i q, ‖q‖ ≤ 1 + 2 * δ → ∀ᶠ z in 𝓝 (F.view.place (p, F.coord i (p, q))),
      F'.view.toFun (p', z) = F.view.toFun (p, z)) ∧
    ∀ i (u : S3), ∀ s ∈ Icc 1 (1 + 2 * δ), F.coord i (p, s • (u : E4)) ∈ D.surface.carrier →
      ∀ r ∈ Icc 1 (1 + 2 * δ), ∀ᶠ v in 𝓝 (r • (u : E4)), F'.coord i (p', v) = F.coord i (p, v) := by
  refine (eventually_all.2 fun i => ?_).and ((eventually_all.2 fun i => ?_).and
    (eventually_all.2 fun i => ?_))
  · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hA.eventually_chartMap_eq i)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)]
      with δ hδ v hv
    exact h (by rw [dist_zero_right]; linarith)
  · -- the set of coordinates over which the views agree is open and holds the closed ball
    set O : Set E4 := {y | ∀ᶠ z in 𝓝 (F.view.place (p, y)),
      F'.view.toFun (p', z) = F.view.toFun (p, z)}
    set A : Set E4 := {q | (p, q) ∈ (F.chart i).source}
    have hA' : IsOpen A := (F.chart i).open_source.preimage (continuous_const.prodMk continuous_id)
    have hO : IsOpen (ball (0 : E4) 1 ∩ O) :=
      ContinuousOn.isOpen_inter_preimage (F.view.place_contDiffOn'.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨mem_univ _, hy⟩)
        isOpen_ball isOpen_setOfPred_eventually_nhds
    have hB : IsOpen (A ∩ (fun q => F.coord i (p, q)) ⁻¹' (ball (0 : E4) 1 ∩ O)) :=
      ContinuousOn.isOpen_inter_preimage (fun q hq =>
        (F.hasFDerivAt_coord i hq).continuousAt.continuousWithinAt) hA' hO
    obtain ⟨δ₀, hδ₀, hev⟩ := eventually_forall_norm_le (p₀ := p)
      (isOpen_univ.prod hB) fun q hq => by
        have hb : F.coord i (p, q) ∈ (D.ball i).image :=
          (F.image_ball' i p).subset ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩
        have hlt := mem_ball_zero_iff.1 (D.image_subset' i hb)
        refine ⟨mem_univ _, F.mem_source' i p q hq, mem_ball_zero_iff.2 hlt, hA.view _ ?_⟩
        rw [(F.view.place_spec' p _ hlt).2]
        exact Or.inr (mem_iUnion.2 ⟨i, hb⟩)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ₀)]
      with δ hδ q hq
    exact (hev.self_of_nhds q (by linarith)).2.2.2
  · -- rays through the link stay where the coordinates agree
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    refine (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun δ (u : S3) => ∀ s ∈ Icc 1 (1 + 2 * δ),
        F.coord i (p, s • (u : E4)) ∈ D.surface.carrier →
        ∀ r ∈ Icc 1 (1 + 2 * δ), ∀ᶠ v in 𝓝 (r • (u : E4)), F'.coord i (p', v) = F.coord i (p, v))
      (x₀ := (0 : ℝ)) fun u _ => ?_).mono fun δ h u => h u (mem_univ u)
    set O : Set E4 := {v | ∀ᶠ v' in 𝓝 v, F'.coord i (p', v') = F.coord i (p, v')}
    set A : Set E4 := {q | (p, q) ∈ (F.chart i).source} ∩
      (fun q => F.coord i (p, q)) ⁻¹' D.surface.carrierᶜ
    have hA' : IsOpen A := ContinuousOn.isOpen_inter_preimage (fun q hq =>
      (F.hasFDerivAt_coord i hq).continuousAt.continuousWithinAt)
      ((F.chart i).open_source.preimage (continuous_const.prodMk continuous_id))
      (Surface.isCompact_points D.surface).isClosed.isOpen_compl
    have hu : (u : E4) ∈ O ∪ A := by
      by_cases h : F.coord i (p, (u : E4)) ∈ D.surface.carrier
      · obtain ⟨u', hu', e⟩ := F.exists_mem_of_coord_mem i (mem_sphere_zero_iff_norm.1 u.2).le h
        exact Or.inl (e ▸ hA.coord i _ (coe_mem_segments hu'))
      · exact Or.inr ⟨F.mem_source' i p _ (mem_sphere_zero_iff_norm.1 u.2).le, h⟩
    have hc : Continuous fun x : S3 × ℝ => x.2 • (x.1 : E4) :=
      continuous_snd.smul (continuous_subtype_val.comp continuous_fst)
    rcases hu with hu | hu
    all_goals
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hc.continuousAt.preimage_mem_nhds
        (x := (u, (1 : ℝ))) (show _ ∈ 𝓝 ((1 : ℝ) • (u : E4)) by
          rw [one_smul]; exact (by first | exact isOpen_setOfPred_eventually_nhds | exact hA' :
            IsOpen _).mem_nhds hu))
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
      filter_upwards [prod_mem_nhds (eventually_lt_nhds (half_pos hε)) hU]
      rintro ⟨δ, u'⟩ ⟨hδ : δ < ε / 2, hu'⟩ s hs hS r hr
      have hin : ∀ t ∈ Icc 1 (1 + 2 * δ), t ∈ V := fun t ht => hεV (by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2])
    · exact hUV (a := (u', r)) ⟨hu', hin r hr⟩
    · exact absurd hS (hUV (a := (u', s)) ⟨hu', hin s hs⟩).2

/-- A setup with the width and the radii scaled down to given values at a parameter. -/
theorem exists_le (X : ConeSetup F Tw) (p : P) {c : ℝ} (hc : 0 < c) (hcw : c ≤ X.width p)
    {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (hρr : ∀ i, ρ i ≤ X.radius i p) :
    ∃ Y : ConeSetup F Tw, Y.width p = c ∧ ∀ i, Y.radius i p = ρ i := by
  have hle : ∀ {f : P → ℝ} {a : ℝ} (_ : ∀ q, 0 < f q) (_ : a ≤ f p) (q : P),
      f q * (a / f p) ≤ max (f q) (f q) := fun hf ha q =>
    le_max_of_le_left (mul_le_of_le_one_right (hf q).le ((div_le_one (hf p)).2 ha))
  refine ⟨⟨fun q => X.width q * (c / X.width p), X.isWidth'.of_le X.isWidth'
    (fun q => mul_pos (X.isWidth'.pos q) (div_pos hc (X.isWidth'.pos p)))
    (X.isWidth'.contDiff.mul contDiff_const) (hle X.isWidth'.pos hcw),
    fun i q => X.radius i q * (ρ i / X.radius i p), fun i => (X.isRadius' i).of_le (X.isRadius' i)
      (fun q => mul_pos ((X.isRadius' i).pos q) (div_pos (hρ i) ((X.isRadius' i).pos p)))
      ((X.isRadius' i).contDiff.mul contDiff_const) (hle (X.isRadius' i).pos (hρr i))⟩,
    mul_div_cancel₀ c (X.isWidth'.pos p).ne',
    fun i => mul_div_cancel₀ _ ((X.isRadius' i).pos p).ne'⟩

end ConeSetup

/-- **Agreeing frames have setups that agree near the surface.** -/
theorem exists_setups_agree [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']
    (hA : F.AgreesAt F' p p') {Tw : ι → Twist P} {Tw' : ι → Twist P'}
    (hT : ∀ i, (Tw' i).aim p' = (Tw i).aim p ∧ (Tw' i).scale p' = (Tw i).scale p) :
    ∃ (X : ConeSetup F Tw) (X' : ConeSetup F' Tw'),
      X'.ballRadius p' = X.ballRadius p ∧
      (∀ z, ConeSetup.IsOff F' (p', z) ∧ X'.coneMap (p', z) ∈ D.surface.carrier ↔
        ConeSetup.IsOff F (p, z) ∧ X.coneMap (p, z) ∈ D.surface.carrier) ∧
      ∀ z, ConeSetup.IsOff F (p, z) → X.coneMap (p, z) ∈ D.surface.carrier →
        ∀ᶠ z' in 𝓝 z, X'.coneMap (p', z') = X.coneMap (p, z') := by
  obtain ⟨X₀⟩ := exists_coneSetup F Tw
  obtain ⟨X₁⟩ := exists_coneSetup F' Tw'
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (δ ≤ X₀.width p ∧ δ ≤ X₁.width p') ∧ ∀ i, δ ≤ X₀.radius i p ∧ δ ≤ X₁.radius i p' :=
    eventually_nhdsWithin_of_eventually_nhds (((eventually_le_nhds (X₀.isWidth'.pos p)).and
      (eventually_le_nhds (X₁.isWidth'.pos p'))).and (eventually_all.2 fun i =>
        (eventually_le_nhds ((X₀.isRadius' i).pos p)).and
          (eventually_le_nhds ((X₁.isRadius' i).pos p'))))
  obtain ⟨δ, ⟨⟨⟨hw₀, hw₁⟩, hr⟩, ⟨hc, hv, hk⟩, ⟨hc', hv', hk'⟩⟩, hδ : δ ∈ Ioi (0 : ℝ)⟩ :=
    ((hsmall.and ((ConeSetup.eventually_fine hA).and (ConeSetup.eventually_fine hA.symm))).and
      self_mem_nhdsWithin).exists
  obtain ⟨X, hXw, hXr⟩ := X₀.exists_le p hδ hw₀ (fun _ => hδ) fun i => (hr i).1
  obtain ⟨X', hXw', hXr'⟩ := X₁.exists_le p' hδ hw₁ (fun _ => hδ) fun i => (hr i).2
  have hF : X.IsFine F' p p' :=
    ⟨fun i v h => hc i v (hXr i ▸ h), fun i q h => hv i q (hXw ▸ h),
      fun i u => by rw [hXw]; exact hk i u⟩
  have hF' : X'.IsFine F p' p :=
    ⟨fun i v h => hc' i v (hXr' i ▸ h), fun i q h => hv' i q (hXw' ▸ h),
      fun i u => by rw [hXw']; exact hk' i u⟩
  have ew : X'.width p' = X.width p := hXw'.trans hXw.symm
  have er : ∀ i, X'.radius i p' = X.radius i p := fun i => (hXr' i).trans (hXr i).symm
  have et : ∀ i r, (Tw' i).toDiffeo p' r = (Tw i).toDiffeo p r := fun i r =>
    Twist.toDiffeo_eq_of_eq (hT i).1 (hT i).2 r
  have h₁ := fun z => ConeSetup.eventually_coneMap_eq_of_agreesAt hA ew er et hF hF' (z := z)
  have h₂ := fun z => ConeSetup.eventually_coneMap_eq_of_agreesAt hA.symm ew.symm (fun i => (er i).symm)
    (fun i r => (et i r).symm) hF' hF (z := z)
  refine ⟨X, X', ?_, fun z => ⟨fun ⟨ho, hS⟩ => ?_, fun ⟨ho, hS⟩ => ?_⟩, h₁⟩
  · simp only [ConeSetup.ballRadius, er, hA.place_eq]
  · exact ⟨(ConeSetup.isOff_iff hA z).1 ho, (h₂ z ho hS).self_of_nhds.symm ▸ hS⟩
  · exact ⟨(ConeSetup.isOff_iff hA z).2 ho, (h₁ z ho hS).self_of_nhds.symm ▸ hS⟩

end Lasagna.GlTwo

end
