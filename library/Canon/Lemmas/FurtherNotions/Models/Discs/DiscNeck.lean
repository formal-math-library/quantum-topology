/-
The neck of a cylinder over the boundary of a disc.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Balls
import Canon.Lemmas.FurtherNotions.Models.Discs.PinchTime

/-!
# The neck over a disc

Let a component of a link bound a disc in a chart of the sphere.  In the cone over the chart the
cylinder over the component is the model tube in a ball, and the component that dies and is born
again is the pair of model discs there.  The ball keeps the orientation in the chart or in the
chart with the height turned.

## Main results

* `StatementNotions.exists_discBall`: the ball.
* `StatementNotions.exists_discInsertions`: the two models are inserted into one diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Bundle
open Lasagna
open Lasagna.LevelSheet (Slice lift liftVec fieldVec sliceDet sliceDet_apply)
open Lasagna.TubeNeck (flat flat_apply norm_flat triple profile)
open Lasagna.FoldModel (fieldLength fieldLength_pos neckLink)
open Lasagna.Saddle (coneChart coneDomain isOpen_coneDomain contDiffOn_coneChart injOn_coneChart
  bijective_fderiv_coneChart coneChart_lift norm_coneChart traceCarrier traceFrames traceNormal
  traceLevel smul_coe_inj)
open FoamCat.KirbyColour (tubeModelFn discsModelFn modelBases frontCoords frontCoords_apply
  flat_frontCoords norm_frontCoords_le flipHeight flipHeight_apply det_flipHeight)

noncomputable section

namespace StatementNotions

/-- The space of the coordinates of a model. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-! ### The coordinates -/

/-- The linear part of the coordinates of the neck: the first axis goes to the radius. -/
def discAxes (σ : ℝ) : E4 →L[ℝ] ℂ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (⟨x 1, σ * x 2⟩, ⟨x 0 / 4, x 3 / fieldLength⟩)
      map_add' := fun _ _ => by
        apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
      map_smul' := fun _ _ => by
        apply Prod.ext <;> apply Complex.ext <;> simp <;> ring }

theorem discAxes_apply (σ : ℝ) (x : E4) :
    discAxes σ x = (⟨x 1, σ * x 2⟩, ⟨x 0 / 4, x 3 / fieldLength⟩) := rfl

/-- The coordinates of the neck, about the radius `1 / 2`. -/
def discCoord (σ : ℝ) (x : E4) : ℂ × ℂ := (0, ((1 / 2 : ℝ) : ℂ)) + discAxes σ x

theorem discCoord_apply (σ : ℝ) (x : E4) :
    discCoord σ x = (⟨x 1, σ * x 2⟩, ⟨1 / 2 + x 0 / 4, x 3 / fieldLength⟩) := by
  rw [discCoord, discAxes_apply]
  apply Prod.ext <;> apply Complex.ext <;> simp

theorem hasFDerivAt_discCoord (σ : ℝ) (x : E4) : HasFDerivAt (discCoord σ) (discAxes σ) x :=
  ((discAxes σ).hasFDerivAt.const_add _ :)

variable {σ : ℝ}

theorem injective_discCoord (hσ : σ ≠ 0) : Injective (discCoord σ) := by
  intro x y e
  rw [discCoord_apply, discCoord_apply] at e
  simp [Complex.ext_iff, hσ, fieldLength_pos.ne'] at e
  ext i
  fin_cases i <;> simp [e]

theorem injective_discAxes (hσ : σ ≠ 0) : Injective (discAxes σ) := fun _ _ e =>
  injective_discCoord hσ (congrArg (((0 : ℂ), ((1 / 2 : ℝ) : ℂ)) + ·) e)

/-! ### The ball -/

variable {q : Slice → S3}

/-- The coordinates of a point of the closed ball are in the domain of the cone. -/
theorem discCoord_mem {x : E4} (hx : x ∈ closedBall (0 : E4) 1) :
    discCoord σ x ∈ coneDomain (univ : Set Slice) := by
  have h := (PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 hx)
  rw [discCoord_apply]
  exact ⟨mem_univ _, show (0 : ℝ) < 1 / 2 + x 0 / 4 by linarith [(abs_le.1 h).1]⟩

/-- Coordinates that are positive in the middle make a ball. -/
theorem exists_discBall_of_pos (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (hσ : σ ≠ 0)
    (h0 : 0 < ((fderiv ℝ (coneChart q) (0, ((1 / 2 : ℝ) : ℂ))).comp (discAxes σ)).det) :
    ∃ b : Ball (Manifold.Orientation.euclidean 4), b.toFun = coneChart q ∘ discCoord σ := by
  have hcd := contDiffOn_coneChart (V := univ) hq.contMDiffOn
  have hW : IsOpen (coneDomain (univ : Set Slice)) := isOpen_coneDomain isOpen_univ
  set φ : E4 → E4 := coneChart q ∘ discCoord σ
  set U₀ : Set E4 := discCoord σ ⁻¹' coneDomain univ
  have hec : ContDiff ℝ ∞ (discCoord σ) := contDiff_const.add (discAxes σ).contDiff
  have hU₀ : IsOpen U₀ := hW.preimage hec.continuous
  have hsm : ContDiffOn ℝ ∞ φ U₀ := hcd.comp hec.contDiffOn fun x hx => hx
  have hd : ∀ x ∈ U₀, fderiv ℝ φ x =
      (fderiv ℝ (coneChart q) (discCoord σ x)).comp (discAxes σ) := fun x hx =>
    (((hcd.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_discCoord σ x)).fderiv
  have hne : ∀ x ∈ U₀, (fderiv ℝ φ x).det ≠ 0 := fun x hx => by
    have hi : Injective (fderiv ℝ φ x) := by
      rw [hd x hx]
      exact (bijective_fderiv_coneChart isOpen_univ hq.contMDiffOn (fun p _ => himm p) hx).1.comp
        (injective_discAxes hσ)
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)).ne_zero
  have hdc : ContinuousOn (fun x => (fderiv ℝ φ x).det) U₀ :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hsm.continuousOn_fderiv_of_isOpen hU₀ (by simp))
  have hU₀b : closedBall (0 : E4) 1 ⊆ U₀ := fun _ => discCoord_mem
  have hpos : ∀ x ∈ closedBall (0 : E4) 1, 0 < (fderiv ℝ φ x).det := by
    intro x hx
    by_contra hle
    have h0' : 0 < (fderiv ℝ φ 0).det := by
      rw [hd 0 (hU₀b (mem_closedBall_self zero_le_one))]
      simpa [discCoord] using h0
    obtain ⟨y, hy, hy0⟩ := (convex_closedBall (0 : E4) 1).isPreconnected.intermediate_value hx
      (mem_closedBall_self zero_le_one) (hdc.mono hU₀b) ⟨not_lt.1 hle, h0'.le⟩
    exact hne y (hU₀b hy) hy0
  exact ⟨{
    toFun := φ
    exists_open' := ⟨U₀ ∩ (fun x => (fderiv ℝ φ x).det) ⁻¹' Ioi 0,
      hdc.isOpen_inter_preimage hU₀ isOpen_Ioi, fun x hx => ⟨hU₀b hx, hpos x hx⟩,
      (hsm.mono inter_subset_left).contMDiffOn,
      fun x hx y hy e => injective_discCoord hσ (injOn_coneChart hinj.injOn hx.1 hy.1 e),
      fun x hx => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hx.2,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩ }, rfl⟩

/-- The height turned. -/
def turnHeight : Slice ≃L[ℝ] Slice :=
  (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.neg ℝ)

theorem turnHeight_apply (s : Slice) : turnHeight s = (s.1, -s.2) := rfl

/-- Turning the height turns the last coordinate of the cone. -/
theorem coneChart_comp_turnHeight : coneChart (q ∘ turnHeight) =
    coneChart q ∘ (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE := by
  funext p
  simp [coneChart, turnHeight_apply]

theorem contMDiff_comp_turnHeight (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) :
    ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ (q ∘ turnHeight) :=
  hq.comp turnHeight.contDiff.contMDiff

/-- The chart with the height turned is an immersion. -/
theorem injective_mfderiv_comp_turnHeight (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (p : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (q ∘ turnHeight) p) := by
  rw [mfderiv_comp p (hq.mdifferentiable (by simp) _) turnHeight.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, turnHeight.fderiv]
  exact (himm _).comp turnHeight.injective

/-- **The ball of the neck** in the chart or in the turned one. -/
theorem exists_discBall (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (hσ : σ ≠ 0) :
    ∃ q' : Slice → S3, (q' = q ∨ q' = q ∘ turnHeight) ∧
      ∃ b : Ball (Manifold.Orientation.euclidean 4), b.toFun = coneChart q' ∘ discCoord σ := by
  set A := (fderiv ℝ (coneChart q) (0, ((1 / 2 : ℝ) : ℂ))).comp (discAxes σ) with hA
  have hi : Injective A := (bijective_fderiv_coneChart isOpen_univ hq.contMDiffOn
    (fun p _ => himm p) (by simp [coneDomain])).1.comp (injective_discAxes hσ)
  have hA0 : A.det ≠ 0 := (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective A.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)).ne_zero
  rcases hA0.lt_or_gt with h | h
  swap
  · exact ⟨q, .inl rfl, exists_discBall_of_pos hq hinj himm hσ h⟩
  refine ⟨_, .inr rfl, exists_discBall_of_pos (contMDiff_comp_turnHeight hq)
    (hinj.comp turnHeight.injective) (injective_mfderiv_comp_turnHeight hq himm) hσ ?_⟩
  have e : (fderiv ℝ (coneChart (q ∘ turnHeight)) (0, ((1 / 2 : ℝ) : ℂ))).comp (discAxes σ) =
      A.comp (flipHeight.toContinuousLinearEquiv : E4 →L[ℝ] E4) := by
    rw [coneChart_comp_turnHeight, ContinuousLinearEquiv.comp_right_fderiv]
    ext1 x
    simp only [hA, ContinuousLinearMap.comp_apply]
    have e1 : ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE)
        ((0 : ℂ), ((1 / 2 : ℝ) : ℂ)) = ((0 : ℂ), ((1 / 2 : ℝ) : ℂ)) :=
      Prod.ext rfl (Complex.conj_ofReal _)
    have e2 : ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE) (discAxes σ x) =
        discAxes σ (flipHeight x) := by
      simp [discAxes_apply, flipHeight_apply, Complex.ext_iff, neg_div]
    rw [e1]
    exact congrArg _ e2
  rw [e]
  show 0 < LinearMap.det _
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos_of_neg_of_neg h (det_flipHeight.le.trans_lt (by norm_num))

/-! ### The models in the ball -/

/-- The linear part of the slice of the neck. -/
def sliceAxes (σ : ℝ) : R3 →L[ℝ] Slice :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (⟨y 1, σ * y 2⟩, y 0 / 4)
      map_add' := fun _ _ => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
      map_smul' := fun _ _ => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring }

theorem sliceAxes_apply (σ : ℝ) (y : R3) : sliceAxes σ y = (⟨y 1, σ * y 2⟩, y 0 / 4) := rfl

/-- The point and the radius of a point of the hyperplane of the models. -/
def neckSlice (σ : ℝ) (y : R3) : Slice := (0, 1 / 2) + sliceAxes σ y

theorem neckSlice_apply (σ : ℝ) (y : R3) :
    neckSlice σ y = (⟨y 1, σ * y 2⟩, 1 / 2 + y 0 / 4) := by
  rw [neckSlice, sliceAxes_apply]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp

theorem surjective_sliceAxes (hσ : σ * σ = 1) : Surjective (sliceAxes σ) := fun s =>
  ⟨!₂[4 * s.2, s.1.re, σ * s.1.im], by
    rw [sliceAxes_apply]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp [← mul_assoc, hσ]
    · simp⟩

theorem surjective_neckSlice (hσ : σ * σ = 1) : Surjective (neckSlice σ) := fun s => by
  obtain ⟨y, hy⟩ := surjective_sliceAxes hσ (s - (0, 1 / 2))
  exact ⟨y, by rw [neckSlice, hy, add_sub_cancel]⟩

theorem discAxes_flat (σ : ℝ) (u : R3) : discAxes σ (flat u) = lift (sliceAxes σ u) := by
  rw [discAxes_apply, sliceAxes_apply, LevelSheet.lift_apply]
  simp only [flat_apply]
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp

theorem discCoord_flat (σ : ℝ) (y : R3) : discCoord σ (flat y) = lift (neckSlice σ y) := by
  rw [discCoord, discAxes_flat, neckSlice, map_add]
  rfl

/-- The bases of the slice are those of the models. -/
theorem sliceDet_sliceAxes (σ : ℝ) (a b c : R3) :
    sliceDet (sliceAxes σ a) (sliceAxes σ b) (sliceAxes σ c) =
      σ / 4 * triple (flat a) (flat b) (flat c) := by
  simp only [sliceDet_apply, sliceAxes_apply, triple, flat_apply]
  ring

theorem triple_smul (σ : ℝ) (a b c : E4) : triple (σ • a) b c = σ * triple a b c := by
  simp only [triple, PiLp.smul_apply, smul_eq_mul]
  ring

variable {K : SphereLink} {b : Ball (Manifold.Orientation.euclidean 4)} {H : Slice → ℝ}
  {F : R3 → ℝ} {D D₀ : Diagram (fun _ : Unit => K) K}

/-- The ball of the diagram is the centred one of radius `1 / 8`, and its surface is the trace of
the level `H` in the chart `q`. -/
structure IsTrace (q : Slice → S3) (H : Slice → ℝ) (D : Diagram (fun _ : Unit => K) K) : Prop where
  /-- The ball. -/
  ball : ∀ p, (D.ball ()).toFun p = (1 / 8 : ℝ) • p
  /-- The points. -/
  carrier : D.surface.carrier = traceCarrier K q univ (1 / 8) H
  /-- The positive bases. -/
  frames : D.surface.frames = traceFrames K q univ (1 / 8) H
  /-- The framing. -/
  normal : D.surface.normal = traceNormal K q univ (1 / 8) H

/-- The differential of the ball. -/
theorem tangentMap_discBall (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (hb : b.toFun = coneChart q ∘ discCoord σ) {x : E4} (hx : x ∈ closedBall (0 : E4) 1) (h : E4) :
    tangentMap (𝓡 4) (𝓡 4) b.toFun (⟨x, h⟩ : TangentBundle (𝓡 4) E4) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) ⟨discCoord σ x, discAxes σ h⟩ := by
  rw [tangentMap_euclidean_apply]
  refine (FoamCat.KirbyColour.tangentMap_eq_of_fderiv _ _ _ (congrFun hb x).symm ?_).symm
  rw [hb, fderiv_comp x (((contDiffOn_coneChart (V := univ) hq.contMDiffOn).contDiffAt
      ((isOpen_coneDomain isOpen_univ).mem_nhds (discCoord_mem hx))).differentiableAt (by simp))
    (hasFDerivAt_discCoord σ x).differentiableAt, (hasFDerivAt_discCoord σ x).fderiv]
  rfl

/-- **The part of a trace in the ball** is the level set of a model, if the level of the trace is
there that of the model. -/
theorem inter_discBall (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (hb : b.toFun = coneChart q ∘ discCoord σ) (hσ : σ * σ = 1) (hD : IsTrace q H D)
    (hz : ∀ y : R3, ‖y‖ ≤ 1 → (H (neckSlice σ y) = 0 ↔ F y = 0))
    (hd : ∀ y : R3, ‖y‖ ≤ 1 → F y = 0 →
      ∀ h, fderiv ℝ H (neckSlice σ y) (sliceAxes σ h) = σ * fderiv ℝ F y h) :
    D.surface.carrier ∩ b.image = b.toFun '' (flat '' {y | ‖y‖ ≤ 1 ∧ F y = 0}) ∧
      {p | p ∈ D.surface.frames ∧ p.1.proj ∈ b.image} =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
          modelBases F ∧
      {v | v ∈ D.surface.normal ∧ v.proj ∈ b.image} = tangentMap (𝓡 4) (𝓡 4) b.toFun ''
        TubeNeck.neckNormal (flat '' {y | ‖y‖ ≤ 1 ∧ F y = 0}) := by
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  have hin : ∀ {y : R3}, ‖y‖ ≤ 1 → flat y ∈ closedBall (0 : E4) 1 := fun {y} hy => by
    rwa [mem_closedBall_zero_iff, norm_flat]
  have hbflat : ∀ y : R3, b.toFun (flat y) = coneChart q (lift (neckSlice σ y)) := fun y => by
    rw [hb, comp_apply, discCoord_flat]
  have hbmem : ∀ {y : R3}, ‖y‖ ≤ 1 → coneChart q (lift (neckSlice σ y)) ∈ b.image := fun {y} hy =>
    ⟨flat y, hin hy, hbflat y⟩
  -- points of the slice in the ball
  have hslice : ∀ s : Slice, s.2 ∈ Icc (1 / 8 : ℝ) 1 → coneChart q (lift s) ∈ b.image →
      ∃ y : R3, ‖y‖ ≤ 1 ∧ neckSlice σ y = s := by
    rintro s hs ⟨x, hx, e⟩
    rw [hb] at e
    have hs0 : 0 < s.2 := lt_of_lt_of_le (by norm_num) hs.1
    have e' : discCoord σ x = lift s := injOn_coneChart hinj.injOn (discCoord_mem hx)
      ⟨mem_univ _, by simpa [LevelSheet.lift_apply] using hs0⟩ e
    obtain ⟨y, rfl⟩ := surjective_neckSlice hσ s
    rw [← discCoord_flat] at e'
    obtain rfl := injective_discCoord hσ0 e'
    exact ⟨y, by rwa [mem_closedBall_zero_iff, norm_flat] at hx, rfl⟩
  have hlevel : ∀ {y : R3}, ‖y‖ ≤ 1 → F y = 0 → neckSlice σ y ∈ traceLevel univ (1 / 8) H :=
    fun {y} hy h0 => by
      have h := (PiLp.norm_apply_le y 0).trans hy
      refine ⟨mem_univ _, ?_, (hz y hy).2 h0⟩
      rw [neckSlice_apply]
      constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  have hoff : ∀ x ∈ b.image, x ∉ Saddle.offCone K q univ (1 / 8) := by
    rintro _ ⟨x, hx, rfl⟩ ⟨p, -, hp, t, ht, e⟩
    have h := discCoord_mem (σ := σ) hx
    rw [hb] at e
    exact hp ⟨_, mem_univ _, (smul_coe_inj h.2 ((by norm_num : (0 : ℝ) < 1 / 8).trans_le ht.1) e).2⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      rcases hD.carrier.subset hx with hx | ⟨s, hs, rfl⟩
      · exact absurd hx (hoff _ hxb)
      obtain ⟨y, hy, rfl⟩ := hslice s hs.2.1 hxb
      exact ⟨flat y, mem_image_of_mem _ ⟨hy, (hz y hy).1 hs.2.2⟩, hbflat y⟩
    · rintro ⟨_, ⟨y, ⟨hy, h0⟩, rfl⟩, rfl⟩
      rw [hbflat]
      exact ⟨hD.carrier.superset (.inr ⟨_, hlevel hy h0, rfl⟩), hbmem hy⟩
  · have hvec : ∀ y : R3, ‖y‖ ≤ 1 → ∀ u : R3,
        tangentMap (𝓡 4) (𝓡 4) b.toFun (⟨flat y, flat u⟩ : TangentBundle (𝓡 4) E4) =
          tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (liftVec (neckSlice σ y) (sliceAxes σ u)) :=
      fun y hy u => by
        rw [tangentMap_discBall hq hb (hin hy), discCoord_flat, discAxes_flat]
        rfl
    ext p
    constructor
    · rintro ⟨hp, hpb⟩
      rcases hD.frames.subset hp with ⟨-, hp⟩ | ⟨_, ⟨s, u', v', hs, -, hu, hv, ho, rfl⟩, rfl⟩
      · exact absurd hp (hoff _ hpb)
      obtain ⟨y, hy, rfl⟩ := hslice s hs.2.1 hpb
      have h0 := (hz y hy).1 hs.2.2
      obtain ⟨u, rfl⟩ := surjective_sliceAxes hσ u'
      obtain ⟨v, rfl⟩ := surjective_sliceAxes hσ v'
      rw [hd y hy h0] at hu hv
      refine ⟨_, ⟨y, u, v, hy, h0, (mul_eq_zero.1 hu).resolve_left hσ0,
        (mul_eq_zero.1 hv).resolve_left hσ0, fun n hn => ?_, rfl⟩,
        Prod.ext (hvec y hy u) (hvec y hy v)⟩
      have h := ho (sliceAxes σ (σ • n)) (by
        rwa [hd y hy h0, map_smul, smul_eq_mul, ← mul_assoc, hσ, one_mul])
      rw [sliceDet_sliceAxes, map_smul, triple_smul] at h
      linear_combination 4 * h + triple (flat n) (flat u) (flat v) * hσ
    · rintro ⟨_, ⟨y, u, v, hy, h0, hu, hv, ho, rfl⟩, rfl⟩
      have hm := hlevel hy h0
      rw [Prod.map_apply, hvec y hy u, hvec y hy v]
      refine ⟨hD.frames.superset (.inr ⟨_, ⟨neckSlice σ y, _, _, hm, hm.2.2,
        by rw [hd y hy h0, hu, mul_zero], by rw [hd y hy h0, hv, mul_zero], fun n' hn' => ?_, rfl⟩,
        rfl⟩), hbmem hy⟩
      obtain ⟨n, rfl⟩ := surjective_sliceAxes hσ n'
      rw [hd y hy h0] at hn'
      have h := ho (σ • n) (by rwa [map_smul, smul_eq_mul])
      rw [map_smul, triple_smul] at h
      rw [sliceDet_sliceAxes]
      linear_combination h / 4
  · have hvec : ∀ y : R3, ‖y‖ ≤ 1 →
        tangentMap (𝓡 4) (𝓡 4) b.toFun (⟨flat y, fieldLength •
            EuclideanSpace.single (3 : Fin 4) (1 : ℝ)⟩ : TangentBundle (𝓡 4) E4) =
          tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (fieldVec (neckSlice σ y)) := fun y hy => by
      rw [tangentMap_discBall hq hb (hin hy), discCoord_flat, fieldVec]
      congr 2
      rw [discAxes_apply]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [fieldLength_pos.ne']
    ext v
    constructor
    · rintro ⟨hv, hvb⟩
      rcases hD.normal.subset hv with ⟨-, hv⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      · exact absurd hv (hoff _ hvb)
      obtain ⟨y, hy, rfl⟩ := hslice s hs.2.1 hvb
      exact ⟨_, ⟨flat y, mem_image_of_mem _ ⟨hy, (hz y hy).1 hs.2.2⟩, rfl⟩, hvec y hy⟩
    · rintro ⟨_, ⟨_, ⟨y, ⟨hy, h0⟩, rfl⟩, rfl⟩, rfl⟩
      exact mem_of_eq_of_mem (hvec y hy)
        ⟨hD.normal.superset (.inr ⟨_, ⟨_, hlevel hy h0, rfl⟩, rfl⟩), hbmem hy⟩

/-! ### The two traces -/

/-- The circles of the profile at a time, as levels of the plane. -/
def circleLevel (σ : ℝ) (x : ℝ × ℂ) : ℝ := σ * (x.2.re ^ 2 + x.2.im ^ 2 - profile (1 / 5) x.1)

theorem contDiff_circleLevel (σ : ℝ) : ContDiff ℝ ∞ (circleLevel σ) :=
  contDiff_const.mul ((((Complex.reCLM.contDiff.comp contDiff_snd).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2)).sub
      ((TubeNeck.contDiff_profile _).comp contDiff_fst))

/-- The level of the trace of the circle that stands still. -/
def stillLevel (σ : ℝ) (s : Slice) : ℝ := circleLevel σ (0, s.1)

/-- The level of the trace of the circle that dies and is born again. -/
def pinchLevel (σ : ℝ) (s : Slice) : ℝ := circleLevel σ (pinchTime (4 * s.2 - 2), s.1)

theorem contDiff_stillLevel (σ : ℝ) : ContDiff ℝ ∞ (stillLevel σ) :=
  (contDiff_circleLevel σ).comp (contDiff_const.prodMk contDiff_fst)

theorem contDiff_pinchLevel (σ : ℝ) : ContDiff ℝ ∞ (pinchLevel σ) :=
  (contDiff_circleLevel σ).comp ((contDiff_pinchTime.comp
    ((contDiff_const.mul contDiff_snd).sub contDiff_const)).prodMk contDiff_fst)

/-- The square of the radius over a height. -/
def pinchSquare (v : ℝ) : ℝ := profile (1 / 5) (pinchTime v)

theorem contDiff_pinchSquare : ContDiff ℝ ∞ pinchSquare :=
  (TubeNeck.contDiff_profile _).comp contDiff_pinchTime

theorem stillLevel_neckSlice (hσ : σ * σ = 1) (y : R3) :
    stillLevel σ (neckSlice σ y) = σ * tubeModelFn y := by
  rw [stillLevel, circleLevel, neckSlice_apply, tubeModelFn,
    TubeNeck.profile_of_abs_le (by norm_num) (by norm_num)]
  linear_combination σ * y 2 ^ 2 * hσ

theorem pinchLevel_neckSlice (hσ : σ * σ = 1) (y : R3) :
    pinchLevel σ (neckSlice σ y) = σ * (y 1 ^ 2 + y 2 ^ 2 - pinchSquare (y 0)) := by
  rw [pinchLevel, circleLevel, neckSlice_apply, pinchSquare]
  simp only
  rw [show 4 * (1 / 2 + y 0 / 4) - 2 = y 0 by ring]
  linear_combination σ * y 2 ^ 2 * hσ

/-- The differential of a level in the coordinates. -/
theorem fderiv_neckSlice {G : R3 → ℝ} {y : R3} (hH : Differentiable ℝ H)
    (hG : DifferentiableAt ℝ G y) (h : ∀ᶠ z in 𝓝 y, H (neckSlice σ z) = σ * G z) (u : R3) :
    fderiv ℝ H (neckSlice σ y) (sliceAxes σ u) = σ * fderiv ℝ G y u := by
  have h1 : HasFDerivAt (fun z => H (neckSlice σ z)) _ y :=
    (hH (neckSlice σ y)).hasFDerivAt.comp y ((sliceAxes σ).hasFDerivAt.const_add _)
  have h2 := (hG.hasFDerivAt.const_mul σ).congr_of_eventuallyEq h
  exact DFunLike.congr_fun (h1.unique h2) u

/-- Two levels with the same zeros and differentials there, off a set, have the same trace off
it. -/
theorem trace_sdiff_subset {H' : Slice → ℝ} {B : Set E4}
    (h : ∀ s : Slice, H s = 0 → coneChart q (lift s) ∉ B →
      H' s = 0 ∧ fderiv ℝ H s = fderiv ℝ H' s) :
    traceCarrier K q univ (1 / 8) H \ B ⊆ traceCarrier K q univ (1 / 8) H' \ B ∧
      {p | p ∈ traceFrames K q univ (1 / 8) H ∧ p.1.proj ∉ B} ⊆
        {p | p ∈ traceFrames K q univ (1 / 8) H' ∧ p.1.proj ∉ B} ∧
      {v | v ∈ traceNormal K q univ (1 / 8) H ∧ v.proj ∉ B} ⊆
        {v | v ∈ traceNormal K q univ (1 / 8) H' ∧ v.proj ∉ B} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨hx | ⟨s, hs, rfl⟩, hB⟩
    exacts [⟨.inl hx, hB⟩, ⟨.inr ⟨s, ⟨hs.1, hs.2.1, (h s hs.2.2 hB).1⟩, rfl⟩, hB⟩]
  · rintro _ ⟨hx | ⟨_, ⟨s, u, v, hs, h0, hu, hv, ho, rfl⟩, rfl⟩, hB⟩
    · exact ⟨.inl hx, hB⟩
    · obtain ⟨h1, e⟩ := h s h0 hB
      rw [e] at hu hv ho
      exact ⟨.inr ⟨_, ⟨s, u, v, ⟨hs.1, hs.2.1, h1⟩, h1, hu, hv, ho, rfl⟩, rfl⟩, hB⟩
  · rintro _ ⟨hx | ⟨_, ⟨s, hs, rfl⟩, rfl⟩, hB⟩
    exacts [⟨.inl hx, hB⟩, ⟨.inr ⟨_, ⟨s, ⟨hs.1, hs.2.1, (h s hs.2.2 hB).1⟩, rfl⟩, rfl⟩, hB⟩]

/-- **The two models are inserted into one diagram.** -/
theorem exists_discInsertions (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (hb : b.toFun = coneChart q ∘ discCoord σ) (hσ : σ * σ = 1) (hD : IsTrace q (stillLevel σ) D)
    (hD₀ : IsTrace q (pinchLevel σ) D₀) :
    ∃ (W M : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink)
      (O : Diagram (fun i : Option Unit => i.elim neckLink fun _ => K) K),
      TubeNeck.IsTubeModel W ∧ TubeNeck.IsDiscsModel M ∧
      IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface ∧
      IsInsertion M O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D₀.ball) D₀.surface ∧
      O.ball none = b := by
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  have hd : Differentiable ℝ (stillLevel σ) := (contDiff_stillLevel σ).differentiable (by simp)
  have hd₀ : Differentiable ℝ (pinchLevel σ) := (contDiff_pinchLevel σ).differentiable (by simp)
  have hmodel : ∀ {y : R3}, 1 / 5 ≤ |y 0| →
      y 1 ^ 2 + y 2 ^ 2 - pinchSquare (y 0) = discsModelFn y := fun {y} h => by
    rw [pinchSquare, profile_pinchTime h, discsModelFn]
  obtain ⟨h1, h2, h3⟩ := inter_discBall (F := tubeModelFn) hq hinj hb hσ hD
    (fun y _ => by rw [stillLevel_neckSlice hσ, mul_eq_zero, or_iff_right hσ0])
    (fun y _ _ => fderiv_neckSlice hd
      (FoamCat.KirbyColour.contDiff_tubeModelFn.differentiable (by simp) y)
      (Eventually.of_forall (stillLevel_neckSlice hσ)))
  obtain ⟨h1', h2', h3'⟩ := inter_discBall (F := discsModelFn) hq hinj hb hσ hD₀
    (fun y _ => by
      rw [pinchLevel_neckSlice hσ, mul_eq_zero, or_iff_right hσ0]
      rcases le_or_gt (1 / 5) |y 0| with h | h
      · rw [hmodel h]
      · refine ⟨fun h0 => ?_, fun h0 => ?_⟩
        · have := profile_pinchTime_neg (v := y 0) (by linarith)
          unfold pinchSquare at h0
          nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
        · linarith [FoamCat.KirbyColour.three_tenths_le h0])
    (fun y _ h0 => fderiv_neckSlice hd₀
      (FoamCat.KirbyColour.contDiff_discsModelFn.differentiable (by simp) y) (by
        have ho : IsOpen {z : R3 | 1 / 5 < |z 0|} := isOpen_lt continuous_const (by fun_prop)
        filter_upwards [ho.mem_nhds (show 1 / 5 < |y 0| by
          linarith [FoamCat.KirbyColour.three_tenths_le h0])] with z hz
        rw [pinchLevel_neckSlice hσ, hmodel (le_of_lt hz)]))
  rw [← FoamCat.KirbyColour.tubeSet_eq] at h1 h3
  rw [← FoamCat.KirbyColour.tubeFrames_eq] at h2
  rw [← FoamCat.KirbyColour.discsSet_eq] at h1' h3'
  rw [← FoamCat.KirbyColour.discsFrames_eq] at h2'
  -- outside the ball the two levels agree to first order at their zeros
  have hagree : ∀ s : Slice, (stillLevel σ s = 0 ∨ pinchLevel σ s = 0) →
      coneChart q (lift s) ∉ b.toFun '' ball 0 1 →
        stillLevel σ s = pinchLevel σ s ∧
          fderiv ℝ (stillLevel σ) s = fderiv ℝ (pinchLevel σ) s := by
    intro s h0 hs
    obtain ⟨y, rfl⟩ := surjective_neckSlice hσ s
    have hy : 1 ≤ ‖y‖ := not_lt.1 fun h => hs ⟨flat y, by
      rwa [mem_ball_zero_iff, norm_flat], by rw [hb, comp_apply, discCoord_flat]⟩
    rw [stillLevel_neckSlice hσ, pinchLevel_neckSlice hσ] at h0 ⊢
    have hle : ∀ v, pinchSquare v ≤ 9 / 25 := fun v => TubeNeck.profile_le _ _
    have hr : y 1 ^ 2 + y 2 ^ 2 ≤ 9 / 25 := by
      rcases h0 with h0 | h0
      · have := (mul_eq_zero.1 h0).resolve_left hσ0
        rw [tubeModelFn] at this
        linarith
      · linarith [(mul_eq_zero.1 h0).resolve_left hσ0, hle (y 0)]
    have hy0 : 4 / 5 ≤ |y 0| := by
      have h' : 1 ≤ ‖y‖ ^ 2 := one_le_pow₀ hy
      rw [FoamCat.KirbyColour.norm_sq_R3] at h'
      by_contra hlt
      nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
    have hval : ∀ v : ℝ, 4 / 5 ≤ |v| → pinchSquare v = 9 / 25 := fun v hv => by
      rw [pinchSquare, profile_pinchTime (by linarith), FoamCat.KirbyColour.discDrop_eq_zero hv]
      ring
    refine ⟨by rw [hval _ hy0, tubeModelFn], ?_⟩
    have hder : deriv pinchSquare (y 0) = 0 := IsLocalMax.deriv_eq_zero
      (Eventually.of_forall fun v => by rw [hval _ hy0]; exact hle v)
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := surjective_sliceAxes hσ v
    have hp := (contDiff_pinchSquare.differentiable (by simp) (y 0)).hasDerivAt.comp_hasFDerivAt y
      (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt
    have ht := (FoamCat.KirbyColour.contDiff_tubeModelFn.differentiable (by simp) y).hasFDerivAt
    have hG : HasFDerivAt (fun z : R3 => z 1 ^ 2 + z 2 ^ 2 - pinchSquare (z 0)) _ y :=
      (ht.sub (hp.sub_const (9 / 25))).congr_of_eventuallyEq (Eventually.of_forall fun z => by
        simp [tubeModelFn])
    rw [fderiv_neckSlice hd ht.differentiableAt (Eventually.of_forall (stillLevel_neckSlice hσ)),
      fderiv_neckSlice hd₀ hG.differentiableAt (Eventually.of_forall (pinchLevel_neckSlice hσ)),
      hG.fderiv, hder]
    simp
  obtain ⟨s1, s2, s3⟩ := trace_sdiff_subset (K := K) (q := q) (H := stillLevel σ)
    (H' := pinchLevel σ) (B := b.toFun '' ball 0 1) fun s h0 hs =>
      ⟨(hagree s (.inl h0) hs).1.symm.trans h0, (hagree s (.inl h0) hs).2⟩
  obtain ⟨t1, t2, t3⟩ := trace_sdiff_subset (K := K) (q := q) (H := pinchLevel σ)
    (H' := stillLevel σ) (B := b.toFun '' ball 0 1) fun s h0 hs =>
      ⟨(hagree s (.inr h0) hs).1.trans h0, (hagree s (.inr h0) hs).2.symm⟩
  have hnorm : ∀ x ∈ b.image, ‖x‖ ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := abs_le.1 ((PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 hx))
    rw [hb, comp_apply, norm_coneChart (discCoord_mem hx), discCoord_apply]
    constructor <;> simp only <;> linarith [h.1, h.2]
  refine TubeNeck.exists_insertions_of_ball D D₀ b
    (fun x hx => mem_ball_zero_iff.2 ((hnorm x hx).2.trans_lt (by norm_num)))
    (fun u => disjoint_left.2 ?_) (fun u p _ => (hD₀.ball p).trans (hD.ball p).symm) h1 h2 h3
    h1' h2' h3' (by rw [hD.carrier, hD₀.carrier]; exact s1.antisymm t1)
    (by rw [hD.frames, hD₀.frames]; exact s2.antisymm t2)
    (by rw [hD.normal, hD₀.normal]; exact s3.antisymm t3)
  rintro _ ⟨p, hp, rfl⟩ hx
  have h := (hnorm _ hx).1
  rw [hD.ball p, norm_smul] at h
  norm_num at h
  linarith [mem_closedBall_zero_iff.1 hp]

end StatementNotions

end
