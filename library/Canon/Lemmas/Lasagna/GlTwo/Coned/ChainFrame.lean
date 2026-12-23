/-
Frames given by changes of the unit ball, and the standard ones.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainAgree
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Exists
import Canon.Lemmas.Lasagna.GlTwo.Coned.SpaceOrientation
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer

/-!
# Frames from changes of the ball

A change of the ball gives a view, the model of space-time followed by the change, and changes for
the inner balls give coordinates, the parametrisations after the changes; together they are a frame.
The standard frames have a moving rotation for a view and the parametrisations for coordinates.
Two such frames agree near the content once their changes agree near the points in question.

## Main definitions and results

* `BallChange.toView`, `Lasagna.GlTwo.frameOf D A c`: view and frame.
* `BallChange.rotation`, `BallChange.still`, `Lasagna.GlTwo.standardFrame`: the standard ones.
* `Lasagna.GlTwo.agreesAt_frameOf`: agreement.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

namespace BallChange

variable (A : BallChange P)

theorem hasFDerivAt_view (p : P) (z : R3 × ℝ) :
    HasFDerivAt (fun u => A.coord (p, spaceToBall u))
      ((fderiv ℝ (fun y => A.coord (p, y)) (spaceToBall z)).comp (fderiv ℝ spaceToBall z)) z :=
  (A.hasFDerivAt_coord (A.mem_source' p _ (norm_spaceToBall_le_one z))).comp z
    ((contDiff_spaceToBall.differentiable (by simp)) z).hasFDerivAt

/-- **The view of a change of the ball.** -/
def toView : BallView P where
  toFun q := A.coord (q.1, spaceToBall q.2)
  contDiff' := contDiff_iff_contDiffAt.2 fun q =>
    (A.contDiffAt_coord (A.mem_source' q.1 _ (norm_spaceToBall_le_one q.2))).comp q
      (f := fun q : P × (R3 × ℝ) => (q.1, spaceToBall q.2))
      (contDiffAt_fst.prodMk (contDiff_spaceToBall.comp contDiff_snd).contDiffAt)
  output := A.sphereDiffeo
  output_preserves' := A.preserves_sphereDiffeo
  output_contMDiff' := A.contMDiff_sphereDiffeo
  output_symm_contMDiff' := A.contMDiff_sphereDiffeo_symm
  top' p z hz := congrArg (fun y => A.coord (p, y)) (spaceToBall_of_nonneg hz)
  injective_horizontal' p z _ a b h := by
    simp only [(A.hasFDerivAt_view p z).fderiv] at h
    exact injective_horizontal z
      ((A.bijective_fderiv p (norm_spaceToBall_le_one z)).1 h)
  norm_lt' p z hz := A.norm_coord_lt_one p (norm_spaceToBall_lt_one hz)
  bijective' p z hz := by
    rw [(A.hasFDerivAt_view p z).fderiv]
    exact (A.bijective_fderiv p (norm_spaceToBall_le_one z)).comp
      (bijective_fderiv_spaceToBall hz)
  place x := ballToSpace (A.coordInv x)
  place_contDiffOn' := by
    refine contDiffOn_ballToSpace.comp (fun x hx => ?_) fun x hx =>
      mem_ball_zero_iff.2 (A.symm.norm_coord_lt_one x.1 (mem_ball_zero_iff.1 hx.2))
    exact (A.contDiffAt_coordInv
      (A.mem_target x.1 (mem_ball_zero_iff.1 hx.2).le)).contDiffWithinAt
  place_spec' p y hy := by
    obtain ⟨h1, h2⟩ := ballToSpace_spec (A.symm.norm_coord_lt_one p hy)
    exact ⟨h1, (congrArg (fun v => A.coord (p, v)) h2).trans
      (A.coord_coordInv (A.mem_target p hy.le))⟩
  place_apply' p z hz := by
    show ballToSpace (A.coordInv (p, A.coord (p, spaceToBall z))) = z
    rw [A.coordInv_coord (A.mem_source' p _ (norm_spaceToBall_le_one z))]
    obtain ⟨h1, h2⟩ := ballToSpace_spec (norm_spaceToBall_lt_one hz)
    exact injOn_spaceToBall h1 hz h2
  far' p₀ W hW := by
    have hc : ContinuousAt A.coord (p₀, (Pole.pole : E4)) :=
      (A.contDiffAt_coord (A.mem_source' p₀ _
        (mem_sphere_zero_iff_norm.1 Pole.pole.2).le)).continuousAt
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hc.preimage_mem_nhds
      (show W ∈ 𝓝 (A.coord (p₀, (Pole.pole : E4))) from hW))
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨R, hR⟩ := exists_dist_spaceToBall_lt hε
    exact ⟨U, hU, R, fun p hp z hz => hUV (a := (p, spaceToBall z)) ⟨hp, hεV (hR z hz)⟩⟩

/-- The moving rotation that takes the pole to a moving point. -/
def rotation {γ : ℝ → S3} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) : BallChange ℝ :=
  have h : ContDiff ℝ ∞ fun s => (γ s : E4) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hγ)
  have hconj : ContDiff ℝ ∞ Pole.conj := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [Pole.conj] <;> fun_prop
  ofIsometry (fun s => (Pole.turn (γ s)).symm)
    (Pole.contDiff_mulConj.comp ((hconj.comp (h.comp contDiff_fst)).prodMk contDiff_snd))
    (Pole.contDiff_mulConj.comp ((h.comp contDiff_fst).prodMk contDiff_snd))
    fun s => by
      have e := LinearEquiv.det_coe_symm (Pole.turn (γ s)).toLinearEquiv
      rw [Pole.det_turn, inv_one] at e
      exact lt_of_lt_of_eq one_pos e.symm

theorem rotation_coord {γ : ℝ → S3} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (x : ℝ × E4) :
    (rotation hγ).coord x = (Pole.turn (γ x.1)).symm x.2 :=
  rfl

theorem rotation_coordInv {γ : ℝ → S3} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (x : ℝ × E4) :
    (rotation hγ).coordInv x = Pole.turn (γ x.1) x.2 :=
  rfl

theorem sphereDiffeo_rotation_pole {γ : ℝ → S3} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (s : ℝ) :
    (rotation hγ).sphereDiffeo s Pole.pole = γ s :=
  Subtype.ext ((rotation_coord hγ _).trans
    ((LinearIsometryEquiv.symm_apply_eq _).2 (Pole.turn_self (γ s)).symm))

/-- The change that moves nothing. -/
def still : BallChange P :=
  ofMaps (fun x => x.2) (fun x => x.2) isOpen_univ isOpen_univ contDiffOn_snd contDiffOn_snd
    (fun _ _ => ⟨mem_univ _, rfl⟩) (fun _ _ => ⟨mem_univ _, rfl⟩)
    (fun _ _ hy => ⟨mem_univ _, hy⟩) (fun _ _ hy => ⟨mem_univ _, hy⟩) fun _ => by
      simp [ContinuousLinearMap.det]

end BallChange

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- A parametrised ball is a chart of `ℝ⁴`. -/
theorem exists_ballChart (b : Ball (Manifold.Orientation.euclidean 4)) :
    ∃ e : OpenPartialHomeomorph E4 E4, ⇑e = b.toFun ∧ closedBall 0 1 ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ u ∈ e.source, 0 < LinearMap.det (fderiv ℝ b.toFun u).toLinearMap := by
  obtain ⟨U, V, f, hU, hUc, hV, hVU, hb, hf, hfb, hbf, -, -⟩ := exists_ballInverse b
  obtain ⟨U', hU', hU'c, -, -, hpres, -⟩ := b.exists_open'
  let e : OpenPartialHomeomorph E4 E4 :=
    { toFun := b.toFun
      invFun := f
      source := U
      target := V
      map_source' := fun u hu => hVU ▸ mem_image_of_mem _ hu
      map_target' := fun y hy => by
        obtain ⟨u, hu, rfl⟩ := hVU ▸ hy
        rwa [hfb u hu]
      left_inv' := hfb
      right_inv' := hbf
      open_source := hU
      open_target := hV
      continuousOn_toFun := hb.continuousOn
      continuousOn_invFun := hf.continuousOn }
  exact ⟨e.restrOpen U' hU', rfl, fun u hu => ⟨hUc hu, hU'c hu⟩, hb.mono inter_subset_left,
    hf.mono inter_subset_left,
    fun u hu => det_fderiv_pos_of_euclidean_preservesAt (hpres u hu.2)⟩

/-- The chart of a parametrised ball. -/
def ballChart (b : Ball (Manifold.Orientation.euclidean 4)) : OpenPartialHomeomorph E4 E4 :=
  (exists_ballChart b).choose

theorem ballChart_spec (b : Ball (Manifold.Orientation.euclidean 4)) :
    ⇑(ballChart b) = b.toFun ∧ closedBall 0 1 ⊆ (ballChart b).source ∧
      ContDiffOn ℝ ∞ (ballChart b) (ballChart b).source ∧
      ContDiffOn ℝ ∞ (ballChart b).symm (ballChart b).target ∧
      ∀ u ∈ (ballChart b).source, 0 < LinearMap.det (fderiv ℝ b.toFun u).toLinearMap :=
  (exists_ballChart b).choose_spec

variable (D : Lasagna.Diagram L T)

/-- **The frame of changes of the ball.** -/
def frameOf (A : BallChange P) (c : ι → BallChange P) : BallFrame P D where
  view := A.toView
  chart i := (c i).chart.trans ((OpenPartialHomeomorph.refl P).prod (ballChart (D.ball i)))
  chart_contDiffOn' i :=
    (contDiffOn_fst.prodMk ((ballChart_spec (D.ball i)).2.2.1.comp contDiffOn_snd
      fun x hx => hx)).comp ((c i).chart_contDiffOn'.mono inter_subset_left)
      fun x hx => hx.2.2
  chart_symm_contDiffOn' i :=
    (c i).chart_symm_contDiffOn'.comp
      ((contDiffOn_fst.prodMk ((ballChart_spec (D.ball i)).2.2.2.1.comp contDiffOn_snd
        fun x hx => hx)).mono fun x hx => hx.1.2)
      fun x hx => hx.2
  chart_fst' i x hx := (c i).chart_fst' x hx.1
  mem_source' i p q hq :=
    ⟨(c i).mem_source' p q hq, mem_univ _,
      (ballChart_spec (D.ball i)).2.1 (mem_closedBall_zero_iff.2 ((c i).norm_coord_le p hq))⟩
  image_ball' i p := by
    show (fun q => ballChart (D.ball i) ((c i).coord (p, q))) '' _ = _
    rw [(ballChart_spec (D.ball i)).1, show (fun q => (D.ball i).toFun ((c i).coord (p, q))) =
      (D.ball i).toFun ∘ fun q => (c i).coord (p, q) from rfl, image_comp,
      show (fun q => (c i).coord (p, q)) '' closedBall 0 1 = _ from (c i).image_ball' p]
    rfl
  sphereCoord i := (c i).sphereDiffeo
  sphereCoord_preserves' i := (c i).preserves_sphereDiffeo
  sphereCoord_contMDiff' i := (c i).contMDiff_sphereDiffeo
  sphereCoord_symm_contMDiff' i := (c i).contMDiff_sphereDiffeo_symm
  chart_sphere' i p u := by
    show ballChart (D.ball i) ((c i).coord (p, u)) = _
    rw [(ballChart_spec (D.ball i)).1]
    rfl
  positive' i p := by
    obtain ⟨he, hsub, hd, -, hdet⟩ := ballChart_spec (D.ball i)
    have hs := (c i).mem_source' p 0 (by simp)
    have hm := hsub (mem_closedBall_zero_iff.2 ((c i).norm_coord_le p (y := 0) (by simp)))
    have hb : HasFDerivAt (D.ball i).toFun (fderiv ℝ (D.ball i).toFun ((c i).coord (p, 0)))
        ((c i).coord (p, 0)) :=
      (((he ▸ hd).contDiffAt ((ballChart (D.ball i)).open_source.mem_nhds hm)).differentiableAt
        (by simp)).hasFDerivAt
    have e1 : (fun q => (((c i).chart.trans
        ((OpenPartialHomeomorph.refl P).prod (ballChart (D.ball i)))) (p, q)).2) =
        (D.ball i).toFun ∘ fun q => (c i).coord (p, q) := funext fun q => congrFun he _
    have hn : ‖(((c i).chart.trans
        ((OpenPartialHomeomorph.refl P).prod (ballChart (D.ball i)))) (p, (0 : E4))).2‖ < 1 := by
      rw [show (((c i).chart.trans ((OpenPartialHomeomorph.refl P).prod (ballChart (D.ball i))))
        (p, (0 : E4))).2 = _ from congrFun e1 0]
      exact mem_ball_zero_iff.1 (D.image_subset' i ⟨_, mem_closedBall_zero_iff.2
        ((c i).norm_coord_le p (y := 0) (by simp)), rfl⟩)
    refine mul_pos ?_ ?_
    · set z := A.toView.place (p, (((c i).chart.trans
        ((OpenPartialHomeomorph.refl P).prod (ballChart (D.ball i)))) (p, (0 : E4))).2)
      rw [show fderiv ℝ (fun u => A.toView.toFun (p, u)) z = _ from
        (A.hasFDerivAt_view p z).fderiv, ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (A.det_pos p (norm_spaceToBall_le_one z))
        (det_fderiv_spaceToBall_pos (A.toView.place_spec' p _ hn).1)
    · rw [e1, (hb.comp 0 ((c i).hasFDerivAt_coord hs)).fderiv,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (hdet _ hm) ((c i).positive' p)

theorem coord_frameOf (A : BallChange P) (c : ι → BallChange P) (i : ι) (x : P × E4) :
    (frameOf D A c).coord i x = (D.ball i).toFun ((c i).coord x) :=
  congrFun (ballChart_spec (D.ball i)).1 _

/-- The standard frame of a moving point of the outer sphere. -/
def standardFrame {γ : ℝ → S3} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) : BallFrame ℝ D :=
  frameOf D (BallChange.rotation hγ) fun _ => BallChange.still

theorem content_subset : content D ⊆ closedBall 0 1 :=
  union_subset D.carrier_subset'
    (iUnion_subset fun i => (D.image_subset' i).trans ball_subset_closedBall)

variable {D}

/-- **Changes that agree near the content give frames that agree there.** -/
theorem agreesAt_frameOf {A : BallChange P} {c : ι → BallChange P} {A' : BallChange P'}
    {c' : ι → BallChange P'} {p : P} {p' : P'}
    (hA : ∀ y, ‖y‖ ≤ 1 → A.coord (p, y) ∈ content D →
      ∀ᶠ u in 𝓝 y, A'.coord (p', u) = A.coord (p, u))
    (hc : ∀ i, ∀ y ∈ segments ((c i).sphereDiffeo p ⁻¹' (L i).carrier),
      ∀ᶠ u in 𝓝 y, (c' i).coord (p', u) = (c i).coord (p, u)) :
    (frameOf D A c).AgreesAt (frameOf D A' c') p p' where
  view z hz := (contDiff_spaceToBall.continuous.tendsto z).eventually
    (hA _ (norm_spaceToBall_le_one z) hz)
  content_iff z := by
    set y := spaceToBall z
    show A'.coord (p', y) ∈ content D ↔ A.coord (p, y) ∈ content D
    refine ⟨fun h => ?_, fun h => (hA y (norm_spaceToBall_le_one z) h).self_of_nhds.symm ▸ h⟩
    have hw := mem_closedBall_zero_iff.1 (content_subset D h)
    have hx := A.norm_coordInv_le p hw
    have e := A.coord_coordInv (A.mem_target p hw)
    have e' := (hA _ hx (e.symm ▸ h)).self_of_nhds
    have : A.coordInv (p, A'.coord (p', y)) = y := by
      conv_rhs => rw [← A'.coordInv_coord (A'.mem_source' p' y (norm_spaceToBall_le_one z)),
        ← e, ← e', A'.coordInv_coord (A'.mem_source' p' _ hx)]
    rw [← this, e]
    exact h
  preimage i := by
    have key : ∀ x : S3, (c i).sphereDiffeo p x ∈ (L i).carrier →
        (c' i).sphereDiffeo p' x = (c i).sphereDiffeo p x := fun x hx =>
      Subtype.ext (hc i x (coe_mem_segments hx)).self_of_nhds
    ext x
    show (c' i).sphereDiffeo p' x ∈ (L i).carrier ↔ (c i).sphereDiffeo p x ∈ (L i).carrier
    refine ⟨fun h => ?_, fun h => (key x h).symm ▸ h⟩
    have e := key (((c i).sphereDiffeo p).symm ((c' i).sphereDiffeo p' x))
      (by rwa [Diffeomorph.apply_symm_apply])
    rw [Diffeomorph.apply_symm_apply] at e
    rw [← ((c' i).sphereDiffeo p').injective e, Diffeomorph.apply_symm_apply]
    exact h
  coord i u hu := (hc i u hu).mono fun v hv => by
    rw [coord_frameOf, coord_frameOf, hv]

/-- Changes equal near the closed ball give the same frames. -/
theorem sameAt_frameOf {A : BallChange P} {c : ι → BallChange P} {A' : BallChange P'}
    {c' : ι → BallChange P'} {p : P} {p' : P'}
    (hA : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), A'.coord (p', y) = A.coord (p, y))
    (hc : ∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), (c' i).coord (p', y) = (c i).coord (p, y)) :
    (frameOf D A c).SameAt (frameOf D A' c') p p' :=
  ⟨fun z => (eventually_nhdsSet_iff_forall.1 hA _
      (mem_closedBall_zero_iff.2 (norm_spaceToBall_le_one z))).self_of_nhds,
    fun i u hu => (eventually_nhdsSet_iff_forall.1 (hc i) u (mem_closedBall_zero_iff.2 hu)).mono
      fun v hv => by rw [coord_frameOf, coord_frameOf, hv]⟩

end Lasagna.GlTwo

end
