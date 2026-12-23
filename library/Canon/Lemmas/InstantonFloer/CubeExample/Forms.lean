/-
The forms of cone angle π along the links and the surfaces of the example.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Tube

/-!
# The forms of the example

The form of a link is the cone form of its tube in `ℝ³`, the form of a surface that of its tube
in space-time.  The tubes are natural, so at the two ends and outside the ball the form of a
surface is `dt²` plus the form of a link.

## Main definitions and results

* `InstantonFloer.CubeExample.vertexForm`, `edgeForm`: the two forms.
* `InstantonFloer.CubeExample.edgeForm_of_le`, `edgeForm_of_ge`, `edgeForm_of_outside`: where the
  form of a surface is a product.
-/

open Set Filter Topology Metric WithLp Bundle
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace InstantonFloer.CubeExample

open Manifold.ConeTube
open Manifold (branchedSquare IsConeAnglePiMetric dotForm_apply)

/-! ### Space-time with and without the Euclidean norm -/

/-- The coordinates of space-time, with the Euclidean norm. -/
def timeSpace : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3))).symm

/-- Space-time has dimension four. -/
theorem finrank_spaceTime :
    Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) = 2 + 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).finrank_eq]
  simp

/-- A field of forms on space-time read on `ℝ × ℝ³`. -/
def toCylinderForm (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (g (timeSpace x)).bilinearComp (timeSpace : _ →L[ℝ] _) (timeSpace : _ →L[ℝ] _)

/-- The value of a form read on `ℝ × ℝ³`. -/
theorem toCylinderForm_apply (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)
    (x v w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    toCylinderForm g x v w = g (timeSpace x) (timeSpace v) (timeSpace w) := rfl

/-- A form read on `ℝ × ℝ³` at the coordinates of points and vectors. -/
theorem toCylinderForm_symm (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)
    (z a b : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) :
    toCylinderForm g (timeSpace.symm z) (timeSpace.symm a) (timeSpace.symm b) = g z a b := by
  simp [toCylinderForm_apply]

/-- The differential of a map into `ℝ × ℝ³` given by its coordinates. -/
theorem mfderiv_timeSpace_symm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))} {q : X} (hd : DifferentiableAt ℝ φ q)
    (v : X) : mfderiv 𝓘(ℝ, X) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => timeSpace.symm (φ y)) q v =
      timeSpace.symm (fderiv ℝ φ q v) := by
  have h1 : DifferentiableAt ℝ (fun y => timeSpace.symm (φ y)) q :=
    timeSpace.symm.differentiableAt.comp q hd
  show mfderiv 𝓘(ℝ, X) (𝓘(ℝ, ℝ).prod (𝓡 3))
    (fun y => ((timeSpace.symm (φ y)).1, (timeSpace.symm (φ y)).2)) q v = _
  rw [mfderiv_prodMk h1.fst.mdifferentiableAt h1.snd.mdifferentiableAt, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv, fderiv.fst h1, fderiv.snd h1,
    show (fun y => timeSpace.symm (φ y)) = timeSpace.symm ∘ φ from rfl,
    timeSpace.symm.comp_fderiv]
  rfl

/-- A metric of cone angle `π` on space-time is one on the manifold `ℝ × ℝ³`. -/
theorem isConeAnglePiMetric_toCylinderForm {S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)))}
    {g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric 2 𝓘(ℝ, WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) S g)
    (hg : ContDiffOn ℝ ∞ g Sᶜ) :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeSpace ⁻¹' S) (toCylinderForm g) := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff]
    refine Manifold.contMDiffOn_cylinderSection (contDiffOn_clm_apply.2 fun v =>
      contDiffOn_clm_apply.2 fun w => ?_)
    simp only [toCylinderForm_apply]
    exact ((hg.comp timeSpace.contDiff.contDiffOn fun x hx => hx).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  · show ∀ v w : ℝ × EuclideanSpace ℝ (Fin 3), toCylinderForm g x v w = toCylinderForm g x w v
    intro v w
    exact h.symm _ ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, hx.2⟩ _ _
  · show ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < toCylinderForm g x v v
    intro v hv
    exact h.pos _ ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, hx.2⟩ _
      (fun h0 => hv (timeSpace.injective (h0.trans (map_zero timeSpace).symm)))
  obtain ⟨V, ψ, Q, hV, hV0, hψ0, -, hop, hinj, hsm, hbij, hmem, hQ, hQp, hpull⟩ :=
    h.exists_chart (timeSpace p) ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, hp.2⟩
  have hψ := contMDiffOn_iff_contDiffOn.1 hsm
  have hf : ContDiffOn ℝ ∞ (fun q => (timeSpace.symm (ψ q)).1) V :=
    contDiff_fst.comp_contDiffOn (timeSpace.symm.contDiff.comp_contDiffOn hψ)
  have hs : ContDiffOn ℝ ∞ (fun q => (timeSpace.symm (ψ q)).2) V :=
    contDiff_snd.comp_contDiffOn (timeSpace.symm.contDiff.comp_contDiffOn hψ)
  refine ⟨V, fun q => timeSpace.symm (ψ q), Q, hV, hV0, by simp [hψ0],
    by rw [ModelWithCorners.interior_eq_univ]; exact mapsTo_univ _ _, ?_,
    fun a ha b hb e => hinj ha hb (timeSpace.symm.injective e),
    (contMDiffOn_iff_contDiffOn.2 hf).prodMk (contMDiffOn_iff_contDiffOn.2 hs), fun q hq => ?_,
    fun q hq => ?_, hQ, hQp, fun q hq hq0 v w => ?_⟩
  · rw [← image_image]
    exact timeSpace.symm.toHomeomorph.isOpenMap _ hop
  · have hd := (hψ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
    have e : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun y => timeSpace.symm (ψ y)) q) = timeSpace.symm ∘ fderiv ℝ ψ q :=
      funext fun v => mfderiv_timeSpace_symm hd v
    rw [e]
    have hb := hbij q hq
    rw [mfderiv_eq_fderiv] at hb
    exact timeSpace.symm.bijective.comp hb
  · rw [mem_preimage, timeSpace.apply_symm_apply]
    exact hmem q hq
  · have hd : DifferentiableAt ℝ (fun y => ψ (branchedSquare 2 y)) q :=
      ((hψ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)).comp q
        ((contDiff_fst.prodMk (contDiff_snd.pow 2) :
          ContDiff ℝ ∞ (branchedSquare 2)).differentiable (by simp) q)
    have hp := hpull q hq hq0 v w
    rw [mfderiv_eq_fderiv] at hp
    rw [mfderiv_timeSpace_symm hd v, mfderiv_timeSpace_symm hd w]
    exact hp.trans (toCylinderForm_symm g _ _ _).symm

/-! ### The metrics -/

/-- The metric of a vertex: the cone form of the tube of its link. -/
def vertexForm (j : ZMod 3) : ∀ p : EuclideanSpace ℝ (Fin 3),
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  coneForm (exampleSet j) exampleRadius

/-- The completed metric of an edge: the cone form of the tube of its surface. -/
def edgeForm (j : ZMod 3) : ∀ x : ℝ × EuclideanSpace ℝ (Fin 3),
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x →L[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x →L[ℝ] ℝ :=
  toCylinderForm (coneForm (exampleTube j) exampleRadius)

/-- The metric of a vertex has cone angle `π` along its link. -/
theorem isConeAnglePiMetric_vertexForm (j : ZMod 3) :
    IsConeAnglePiMetric 1 (𝓡 3) (exampleSet j) (vertexForm j) :=
  isConeAnglePiMetric_coneForm (by simp) (isRegularZeroSet_exampleSet j) (isClosed_exampleSet j)
    (hasTube_exampleRadius j).1

/-- The metric of an edge has cone angle `π` along its completed surface. -/
theorem isConeAnglePiMetric_edgeForm (j : ZMod 3) :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (exampleSurface j) (edgeForm j) := by
  exact isConeAnglePiMetric_toCylinderForm (S := exampleTube j)
    (isConeAnglePiMetric_coneForm finrank_spaceTime (isRegularZeroSet_exampleTube j) (isClosed_exampleTube j)
      (hasTube_exampleRadius j).2)
    (contDiffOn_coneForm finrank_spaceTime (isRegularZeroSet_exampleTube j) (isClosed_exampleTube j)
      (hasTube_exampleRadius j).2)

/-- The metric of an edge is smooth off its completed surface. -/
theorem contDiffOn_edgeForm (j : ZMod 3) :
    ContDiffOn ℝ ∞ (toCylinderForm (coneForm (exampleTube j) exampleRadius))
      (exampleSurface j)ᶜ := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  have h := contDiffOn_coneForm finrank_spaceTime (isRegularZeroSet_exampleTube j)
    (isClosed_exampleTube j) (hasTube_exampleRadius j).2
  exact ((h.comp timeSpace.contDiff.contDiffOn fun x hx => hx).clm_apply
    contDiffOn_const).clm_apply contDiffOn_const

/-- Where a set of space-time is a cylinder over a link up to the radius, its cone form is the
cylinder of the metric of that vertex. -/
theorem toCylinderForm_coneForm_eq (S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))))
    (k : ZMod 3) (x : ℝ × EuclideanSpace ℝ (Fin 3))
    (h : ∀ y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)), dist y (timeSpace x) < exampleRadius →
      (y ∈ S ↔ y.snd ∈ exampleSet k)) (v w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    toCylinderForm (coneForm S exampleRadius) x v w =
      v.1 * w.1 + vertexForm k x.2 v.2 w.2 := by
  obtain ⟨hK, -⟩ := hasTube_exampleRadius k
  set T := {q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) | q.snd ∈ exampleSet k} with hT
  have hTc : IsClosed T := (isClosed_exampleSet k).preimage (by fun_prop)
  have e : coneTerm S exampleRadius (timeSpace x) = coneTerm T exampleRadius (timeSpace x) := by
    refine coneTerm_congr hTc ?_ hK.1 le_rfl
    ext y
    exact and_congr_left fun hy => h y hy
  show _ = v.1 * w.1 + coneForm (exampleSet k) exampleRadius x.2 v.2 w.2
  rw [toCylinderForm_apply]
  simp only [coneForm, add_apply, e, dotForm_apply]
  rw [coneTerm_prod hK (isClosed_exampleSet k), WithLp.prod_inner_apply]
  show ⟪v.1, w.1⟫_ℝ + ⟪v.2, w.2⟫_ℝ + coneTerm (exampleSet k) exampleRadius x.2 v.2 w.2 = _
  rw [real_inner_comm, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

/-- Up to the time `1/16` the metric of an edge is the cylinder of the first vertex. -/
theorem edgeForm_of_le (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : x.1 ≤ 1 / 16)
    (v w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    edgeForm j x v w = v.1 * w.1 + vertexForm j x.2 v.2 w.2 :=
  toCylinderForm_coneForm_eq _ j x (fun y hy => mem_exampleTube.trans
    (mem_exampleSurface_of_le j (by
      have := abs_le.1 ((dist_coords_le y (timeSpace x)).1.trans hy.le)
      have e : (timeSpace x).fst = x.1 := rfl
      linarith [exampleRadius_le, e]) _)) v w

/-- From the time `15/16` on the metric of an edge is the cylinder of the second vertex. -/
theorem edgeForm_of_ge (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 15 / 16 ≤ x.1)
    (v w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    edgeForm j x v w = v.1 * w.1 + vertexForm (j - 1) x.2 v.2 w.2 :=
  toCylinderForm_coneForm_eq _ (j - 1) x (fun y hy => mem_exampleTube.trans
    (mem_exampleSurface_of_ge j (by
      have := abs_le.1 ((dist_coords_le y (timeSpace x)).1.trans hy.le)
      have e : (timeSpace x).fst = x.1 := rfl
      linarith [exampleRadius_le, e]) _)) v w

/-- Outside the ball the links agree up to the radius. -/
theorem mem_exampleSet_iff_outer (j : ZMod 3) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 7 / 8 < ‖p‖ ^ 2) : p ∈ exampleSet j ↔ ballEquation (0, invPoint p) = 0 :=
  (mem_exampleSurface_of_le j (by norm_num : (0 : ℝ) ≤ 1 / 8) p).symm.trans
    (mem_exampleSurface_iff_outer j (x := ((0 : ℝ), p)) hp)

/-- Outside the ball the metric of an edge is the cylinder of the first vertex. -/
theorem edgeForm_of_outside (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x.2‖)
    (v w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    edgeForm j x v w = v.1 * w.1 + vertexForm j x.2 v.2 w.2 :=
  toCylinderForm_coneForm_eq _ j x (fun y hy => by
    have h1 := (dist_coords_le y (timeSpace x)).2
    have h2 := norm_le_norm_add_norm_sub' (timeSpace x).snd y.snd
    have e : (timeSpace x).snd = x.2 := rfl
    rw [norm_sub_rev, e] at h1
    rw [e] at h2
    have h7 : 7 / 8 < ‖y.snd‖ ^ 2 := by nlinarith [exampleRadius_le]
    rw [mem_exampleTube, mem_exampleSurface_iff_outer j (x := (y.fst, y.snd)) h7,
      mem_exampleSet_iff_outer j h7]) v w

/-- Outside the ball the metrics of the vertices agree. -/
theorem vertexForm_of_outside (j k : ZMod 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 < ‖p‖) :
    vertexForm j p = vertexForm k p := by
  show Manifold.dotForm _ + coneTerm (exampleSet j) exampleRadius p =
    Manifold.dotForm _ + coneTerm (exampleSet k) exampleRadius p
  rw [coneTerm_congr (isClosed_exampleSet k) ?_ (hasTube_exampleRadius k).1.1 le_rfl]
  ext y
  refine and_congr_left fun hy => ?_
  have h2 := norm_le_norm_add_norm_sub' p y
  rw [mem_ball, dist_comm, dist_eq_norm] at hy
  have h7 : 7 / 8 < ‖y‖ ^ 2 := by nlinarith [exampleRadius_le]
  rw [mem_exampleSet_iff_outer j h7, mem_exampleSet_iff_outer k h7]

end InstantonFloer.CubeExample
