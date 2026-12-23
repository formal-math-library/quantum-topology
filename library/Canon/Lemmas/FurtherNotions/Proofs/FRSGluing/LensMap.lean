/-
The two gluings of a filling are homeomorphic, by a map that is smooth at the graph.
-/
import Canon.DefectTQFT.Proofs.FRS.GluingMap.LensData
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.FurtherTheory.FRSGluing.CapCobordism
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.FurtherNotions.FRSGluing.DoubleMarks

/-!
# The map between the two gluings of a filling

A filling of a twice cut surface, glued with the balls that fill the spheres, and the same filling,
glued with a gluing cobordism of the caps, are quotients of the filling and the balls with the same
fibres.  So they are homeomorphic, by a map that respects the ends.

The map of the filling and its balls to the other gluing moves the points of the filling along the
lines of its collar.  Over the marked points this is a local diffeomorphism.  In the coordinates of
the caps the balls are put linearly between the hemispheres of the filling, so the map is a local
diffeomorphism at the points of their graphs, and also across the poles of the hemispheres.

## Main results

* `FurtherNotions.FRSGluing.continuous_lensMap`, `FurtherNotions.FRSGluing.surjective_lensMap`.
* `FurtherNotions.FRSGluing.exists_homeomorph_lensMap`: the homeomorphism.
* `FurtherNotions.FRSGluing.isLocalDiffeomorphAt_lensMap_inl`: the map at the graph of the filling.
* `FurtherNotions.FRSGluing.isLocalDiffeomorphAt_lensMap_inr`: the map at the graphs of the balls.
* `FurtherNotions.FRSGluing.isLocalDiffeomorphAt_lensMap_twoSided`: the map across the poles.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set Filter Topology
open DefectTQFT.FRS DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open DefectTQFT.RoundSheets (spacePoint)
open Metric (ball)
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

/-- A map that moves every line within itself is a local diffeomorphism where it is smooth with
non-zero derivative along the line. -/
theorem isLocalDiffeomorphAt_alongLine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {L : ℝ × N → ℝ} {q : ℝ × N} (hL : ∀ᶠ x in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ L x)
    {a : ℝ} (ha : a ≠ 0) (hd : HasDerivAt (fun t => L (t, q.2)) a q.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ (fun q => (L q, q.2)) q := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (hL.mono fun x hx => hx.prodMk contMDiffAt_snd) ?_
  have hLd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) L q :=
    hL.self_of_nhds.mdifferentiableAt (by simp)
  set D : ℝ × F →L[ℝ] ℝ × F :=
    mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (fun q => (L q, q.2)) q with hD
  set DL : ℝ × F →L[ℝ] ℝ := mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) L q with hDL
  have hDeq : ∀ w, D w = (DL w, w.2) := fun w =>
    DFunLike.congr_fun (hLd.hasMFDerivAt.prodMk (hasMFDerivAt_snd q)).mfderiv w
  have hline : DL (1, 0) = a := by
    have hj : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun s : ℝ => (s, q.2)) q.1
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] F)) :=
      (hasMFDerivAt_id q.1).prodMk (hasMFDerivAt_const q.2 q.1)
    have h : HasFDerivAt (fun s : ℝ => L (s, q.2))
        (DL.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] F))) q.1 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hLd.hasMFDerivAt.comp q.1 hj)
    exact h.hasDerivAt.unique hd
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hDeq] at hw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw
    have hw' : w = w.1 • ((1, 0) : ℝ × F) := Prod.ext (by simp) (by simp [h2])
    rw [hw', map_smul, smul_eq_mul, hline] at h1
    rw [hw', (mul_eq_zero.1 h1).resolve_right ha, zero_smul]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (D : ℝ × F →ₗ[ℝ] ℝ × F)) hinj⟩

section Collar

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)

/-- Above its foot the outgoing collar is inside. -/
theorem outCollar_notMem_boundary {t : ℝ} (ht : 0 < t) (y : N.carrier) :
    W.outCollar (halfLineMk t, y) ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun h => by
  rcases W.boundary_eq.le h with ⟨z, -, e⟩ | ⟨z, hz, e⟩
  · exact W.inCollar_ne_outCollar _ _ e
  · rw [W.injective_outCollar e] at hz
    exact ht.ne' ((halfLineCoord_mk_of_nonneg ht.le).symm.trans hz)

/-- Inside, the collar is a local diffeomorphism of the depth and the point. -/
theorem isLocalDiffeomorphAt_outCollar_mk {t : ℝ} (ht : 0 < t) (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × N.carrier => W.outCollar (halfLineMk p.1, p.2)) (t, y) := by
  have h := (isLocalDiffeomorphAt_prod_halfLineMk_add (a := 0) (J := 𝓡 2) (p := (t, y))
    (by simpa using ht)).comp _ _ (W.isLocalDiffeomorph_outCollar _)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp

end Collar

/-- The signed depth and the coordinates in the caps of the points of a ball, for lenses of
depth `c`. -/
def lensCoord (c : ℝ) (hc : c ≠ 0) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (-(c * q.2.2), !₂[q.1, q.2.1])
      map_add' := fun p q => Prod.ext (by simp; ring) (by ext k; fin_cases k <;> simp)
      map_smul' := fun a q => Prod.ext (by simp; ring) (by ext k; fin_cases k <;> simp)
      invFun := fun z => (z.2 0, z.2 1, -(z.1 / c))
      left_inv := fun q => by simp [neg_div, mul_div_cancel_left₀ _ hc]
      right_inv := fun z => Prod.ext (by simp [mul_div_cancel₀ _ hc]) (by
        ext k; fin_cases k <;> simp) }

/-- The signed depth and the coordinates of a point of a ball. -/
theorem lensCoord_apply (c : ℝ) (hc : c ≠ 0) (q : ℝ × ℝ × ℝ) :
    lensCoord c hc q = (-(c * q.2.2), !₂[q.1, q.2.1]) := rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}
  {T : TwiceCut E f ε U U' S H} {P : ArcPairs S} {σ : ι ≃ Fin P.num}
  {glue : S.surface.carrier → E.surface.carrier} {coupon : ∀ i, (U' i)ᘁ ⟶ U i}
  {A : DecoratedCobordism DecoratedSurface.empty S}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {δ : ℝ}
  {X X' : DecoratedCobordism DecoratedSurface.empty E}
  {j Q : A.toBordismB.carrier → X.toBordismB.carrier} {D s d ρ : ℝ}

/-- The point of a hemisphere over a point of the ball depends continuously on it. -/
theorem continuous_lensPoint (b : Bool) : Continuous fun q : roundBall => lensPoint b q := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h : Continuous fun q : roundBall =>
      capPoint b !₂[(q : ℝ × ℝ × ℝ).1, (q : ℝ × ℝ × ℝ).2.1] := by
    simp only [capPoint]
    fun_prop
  exact (contMDiffAt_ofSpace (by
    rw [show sqLength _ = 1 from (capPoint_mem_hemisphere (b := b) q.2).1]
    exact one_pos)).continuousAt.comp h.continuousAt

/-- One side of the lenses in the collar. -/
def lensSide (T : TwiceCut E f ε U U' S H) (A : DecoratedCobordism DecoratedSurface.empty S)
    (c : ℝ) (i : ι) (b : Bool) (q : ℝ × ℝ × ℝ) : A.toBordismB.carrier :=
  A.toBordismB.outCollar (halfLineMk (c * |q.2.2|), T.cap i b (lensPoint b q))

/-- Each side of the lenses is continuous. -/
theorem continuous_lensSide (c : ℝ) (i : ι) (b : Bool) :
    Continuous fun q : roundBall => lensSide T A c i b q := by
  refine A.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp (by fun_prop)).prodMk (continuous_iff_continuousAt.2 fun q => ?_))
  exact ContinuousAt.comp (f := fun q : roundBall => lensPoint b q) (g := T.cap i b)
    (T.pieces.isLocalDiffeomorphAt_cap (mem_polarCap_of_nonneg T.pieces.width.1
      (height_lensPoint_nonneg q.2))).contMDiffAt.continuousAt (continuous_lensPoint b).continuousAt

/-- The point of a hemisphere over its first two coordinates. -/
theorem lensPoint_eq {b : Bool} {u : S2} (hu : 0 ≤ side b * height u) (z : ℝ) :
    lensPoint b ((spacePoint u).1, (spacePoint u).2.1, z) = u := by
  have h := lensPoint_spacePoint (b := b) (v := mirror u) (by simpa using hu)
  rw [mirror_mirror] at h
  refine Eq.trans ?_ h
  simp [lensPoint, spacePoint_mirror, flipZ]

/-- The poles have the height one on their side. -/
theorem side_mul_height_pole (b : Bool) : side b * height (ofSpace (pole b)) = 1 := by
  rw [height, spacePoint_ofSpace_of_sqLength (by cases b <;> simp [sqLength, pole])]
  cases b <;> simp [side, pole]

/-- The collar over a hemisphere. -/
theorem isLocalDiffeomorphAt_capLine {i : ι} {b : Bool} {t : ℝ} (ht : 0 < t) {u : S2}
    (hu : u ∈ polarCap ε b) : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × S2 => A.toBordismB.outCollar (halfLineMk p.1, T.cap i b p.2)) (t, u) :=
  ((IsLocalDiffeomorphAt.prodMap (f := id) (g := T.cap i b) (x := t) (z := u)
    ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t)
      (T.pieces.isLocalDiffeomorphAt_cap hu)).comp (𝓡∂ (2 + 1)) A.toBordismB.carrier
    (isLocalDiffeomorphAt_outCollar_mk A.toBordismB ht (T.cap i b u)))

/-- Off the disc the two sides at a signed depth are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_signedCollar {R : DecoratedSurface C} (P : ArcPairs S)
    (A : DecoratedCobordism R S) (i : Fin P.num) {x : ℝ} (hx : x ≠ 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
      (P.signedCollar A i) (x, w) := by
  obtain ⟨e, b, he, hpos, hside⟩ : ∃ (e : ℝ) (b : Bool), e ≠ 0 ∧ 0 < e * x ∧
      ∀ y : ℝ, 0 < e * y → |y| = e * y ∧ decide (0 ≤ y) = b := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · exact ⟨-1, false, by norm_num, by linarith, fun y hy => ⟨by
        rw [abs_of_neg (by linarith)]; ring, decide_eq_false (by linarith)⟩⟩
    · exact ⟨1, true, one_ne_zero, by linarith, fun y hy => ⟨by
        rw [abs_of_pos (by linarith)]; ring, decide_eq_true (by linarith)⟩⟩
  have hscale : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ => e * y) x :=
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
      (Units.mk0 e he)).toDiffeomorph).isLocalDiffeomorph x
  have hfin := ((hscale.prodMap (ArcPairs.isLocalDiffeomorphAt_capCoord (i := i) (b := b) hw)).comp
    (𝓡∂ (2 + 1)) A.toBordismB.carrier (isLocalDiffeomorphAt_outCollar_mk A.toBordismB hpos
      (P.capCoord i b w))).congr_of_eventuallyEq (f' := P.signedCollar A i) (by
    filter_upwards [continuous_fst.continuousAt.eventually
      ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hpos)] with z hz
    obtain ⟨ha, hb⟩ := hside z.1 hz
    simp [ArcPairs.signedCollar, ha, hb])
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hfin
  exact hfin

/-- Inside the balls the coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_ballCoord (hB : IsArcReading T.sphere U U' coupon B Ψ δ)
    {b : B.toBordismB.carrier} (hb : b ∉ (𝓡∂ (2 + 1)).boundary B.toBordismB.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ψ x).2) b := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
    (Eventually.of_forall fun x => hB.contMDiff x) (hB.preserves b).bijective_mfderiv
  rwa [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]

/-- The points of the graph of the balls: those of the coupons and those of the arcs. -/
theorem exists_ballCoord_of_mem_support (hB : IsArcReading T.sphere U U' coupon B Ψ δ)
    {b : B.toBordismB.carrier} (hb : b ∈ B.graph.support)
    (hb' : b ∉ (𝓡∂ (2 + 1)).boundary B.toBordismB.carrier) :
    (Ψ b).2.2.1 = 0 ∧ (((Ψ b).2.1 ∈ Icc (-(δ / 2)) (δ / 2) ∧ |(Ψ b).2.2.2| ≤ 1 / 4) ∨
      ((Ψ b).2.1 = 0 ∧ |(Ψ b).2.2.2| ∈ Ico (1 / 4 : ℝ) 1)) := by
  rcases hb with (hb | ⟨y, -⟩) | ⟨y, -, rfl⟩
  · rw [B.graph.iUnion_chart_image_support_eq] at hb
    rcases hb with ⟨z, hz, rfl⟩ | hb
    · rw [hB.figure_fst] at hz
      obtain ⟨i, c, r, hr, -, -, -, -, -, e, -⟩ := hz
      rw [e]
      refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
      show |side c * r| ∈ _
      rwa [abs_mul, show |side c| = 1 by cases c <;> simp [side], one_mul,
        abs_of_nonneg (hr.1.trans' (by norm_num))]
    · obtain ⟨w, hw, a, rfl⟩ := mem_iUnion₂.1 hb
      rw [hB.figure_snd] at hw
      obtain ⟨i, -, hw⟩ := hw
      obtain ⟨r, hr⟩ := hw.range_eq.subset ⟨a, rfl⟩
      have hr : (i, (δ * ((r : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (r : ℝ × ℝ).2))) =
        Ψ (w.1 a) := hr
      rw [← hr]
      have h0 := hB.width.1.le
      exact ⟨rfl, Or.inl ⟨⟨by nlinarith [mul_nonneg h0 r.2.1.1],
        by nlinarith [mul_le_mul_of_nonneg_left r.2.1.2 h0]⟩,
        abs_le.2 ⟨by linarith [r.2.2.2], by linarith [r.2.2.1]⟩⟩⟩
  · exact isEmptyElim y
  · exact absurd (BordismB.outEnd_mem_boundary _ y) hb'

/-- The map is that of the absorption over what is left of the old surface. -/
theorem lensMap_rest {x : E.surface.carrier} (hx : x ∉ equators f) {t : ℝ} (ht : 0 ≤ t) :
    lensMap T P σ A B Q Ψ d (4 * s) (Sum.inl (A.toBordismB.outCollar (halfLineMk t, T.rest x))) =
      Q (A.toBordismB.outCollar (halfLineMk t, T.rest x)) := by
  refine congrArg Q ((T.pieces.pushOff_outCollar A.toBordismB ht _).trans ?_)
  rw [show T.pieces.capHeight (T.rest x) = 0 from T.pieces.capHeight_rest hx,
    lensDepth_height_zero]

/-- The poles are marked points. -/
theorem pole_mem_marks (i : ι) (b : Bool) :
    T.cap i b (ofSpace (pole b)) ∈ MarkedPoint.pt '' S.marks := by
  obtain ⟨m, hm, hmp, -⟩ := T.isMarked.new i b
  exact ⟨m, hm, hmp⟩

/-- The depth of a point of a collar is the inverse of the profile. -/
theorem collarDepth_eq (z : ℝ) : collarDepth z = collarProfileInv z := rfl

/-- At negative distances the profile is the depth, with its sign changed. -/
theorem collarProfile_neg {z : ℝ} (hz : z < 0) : -collarProfile |z| = collarDepth z := by
  rw [abs_of_neg hz, collarProfile, collarDepth, ← neg_div, neg_neg]
  congr 1
  ring

variable (h : IsLensData T P σ glue coupon A B Ψ δ X j Q D s d ρ)
include h

/-- The coordinates of the balls lie in the round ball. -/
theorem ball_mem (b : B.toBordismB.carrier) : (Ψ b).2 ∈ roundBall :=
  (h.balls.range_eq.subset ⟨b, rfl⟩).2

/-- The image of a ball, side by side. -/
theorem lensMap_inr (b : B.toBordismB.carrier) : lensMap T P σ A B Q Ψ d (4 * s) (Sum.inr b) =
    if (Ψ b).2.2.2 ≤ 0 then Q (lensSide T A (4 * s) (Ψ b).1 true (Ψ b).2)
      else Q (lensSide T A (4 * s) (Ψ b).1 false (Ψ b).2) := by
  have hc : 0 < 4 * s := by linarith [h.depth_pos]
  refine (congrArg Q (h.caps.signedCollar_eq (A := A) hc (Ψ b).1 (ball_mem h b))).trans ?_
  split_ifs with h0
  · rw [decide_eq_true h0]
    rfl
  · rw [decide_eq_false h0]
    rfl

/-- On the equatorial disc both sides of a lens have one image. -/
theorem lensSide_eq {i : ι} {q : ℝ × ℝ × ℝ} (hq : q ∈ roundBall) (h0 : q.2.2 = 0) :
    Q (lensSide T A (4 * s) i true q) = Q (lensSide T A (4 * s) i false q) := by
  have hm : lensPoint false q = mirror (lensPoint true q) :=
    spacePoint_injective (by
      rw [spacePoint_mirror, spacePoint_lensPoint hq, spacePoint_lensPoint hq]
      simp [flipZ, side])
  refine (h.absorption.eq_iff _ _).2 (Or.inr ⟨T.cap i true (lensPoint true q),
    T.cap i false (mirror (lensPoint true q)), ?_, ?_, h.caps.identified_iff.2
      ⟨i, _, by simpa [side] using height_lensPoint_nonneg (b := true) hq, Or.inl ⟨rfl, rfl⟩⟩⟩)
  · rw [lensSide, h0, abs_zero, mul_zero]
    rfl
  · rw [lensSide, h0, abs_zero, mul_zero, hm]
    rfl

/-- **The map of the filling and the balls is continuous.** -/
theorem continuous_lensMap : Continuous (lensMap T P σ A B Q Ψ d (4 * s)) := by
  refine continuous_sum_dom.2 ⟨h.absorption.continuous.comp
    (T.pieces.continuous_pushOff A.toBordismB h.push_pos),
    continuous_iff_continuousAt.2 fun b => ?_⟩
  have hc : ∀ i, Continuous fun q : roundBall => if (q : ℝ × ℝ × ℝ).2.2 ≤ 0 then
      Q (lensSide T A (4 * s) i true q) else Q (lensSide T A (4 * s) i false q) := fun i =>
    Continuous.if_le (h.absorption.continuous.comp (continuous_lensSide _ i true))
      (h.absorption.continuous.comp (continuous_lensSide _ i false)) (by fun_prop) continuous_const
      fun q hq => lensSide_eq h q.2 hq
  have hb : Continuous fun b => (⟨(Ψ b).2, ball_mem h b⟩ : roundBall) :=
    h.balls.contMDiff.continuous.subtype_mk _
  refine ((hc (Ψ b).1).comp hb).continuousAt.congr ?_
  filter_upwards [(h.balls.isOpen (Ψ b).1).mem_nhds rfl] with a ha
  have ha : (Ψ a).1 = (Ψ b).1 := ha
  refine Eq.trans ?_ (lensMap_inr h a).symm
  rw [ha]
  rfl

/-- **It is onto.** -/
theorem surjective_lensMap : Function.Surjective (lensMap T P σ A B Q Ψ d (4 * s)) := by
  have hs : 0 < 4 * s := by linarith [h.depth_pos]
  -- the points of the lenses
  have key : ∀ i u (z : ℝ), |z| ≤ |height u| → 0 ≤ side (decide (z ≤ 0)) * height u →
      ∃ a, lensMap T P σ A B Q Ψ d (4 * s) a = Q (A.toBordismB.outCollar
        (halfLineMk (4 * s * |z|), T.cap i (decide (z ≤ 0)) u)) := by
    intro i u z hz hu
    have hq : (((spacePoint u).1, (spacePoint u).2.1, z) : ℝ × ℝ × ℝ) ∈ roundBall := by
      have h1 := DefectTQFT.RoundSheets.sqLength_spacePoint u
      have h2 : z ^ 2 ≤ (spacePoint u).2.2 ^ 2 := sq_le_sq.2 hz
      have h3 : (spacePoint u).1 ^ 2 + (spacePoint u).2.1 ^ 2 + (spacePoint u).2.2 ^ 2 = 1 := h1
      show (spacePoint u).1 ^ 2 + (spacePoint u).2.1 ^ 2 + z ^ 2 ≤ 1
      linarith
    obtain ⟨b, hb⟩ : ((i, ((spacePoint u).1, (spacePoint u).2.1, z)) : ι × (ℝ × ℝ × ℝ)) ∈
        range Ψ := h.balls.range_eq.superset ⟨mem_univ _, hq⟩
    refine ⟨Sum.inr b, (lensMap_inr h b).trans ?_⟩
    rw [hb]
    split_ifs with h0
    · rw [decide_eq_true h0] at hu ⊢
      rw [lensSide, lensPoint_eq hu]
    · rw [decide_eq_false h0] at hu ⊢
      rw [lensSide, lensPoint_eq hu]
  intro x
  obtain ⟨a, rfl⟩ := h.absorption.surjective x
  rcases T.pieces.exists_pushOff_eq A.toBordismB h.push_pos hs.le a with
    ⟨w, rfl⟩ | ⟨τ, y, h0, hτ, rfl⟩
  · exact ⟨Sum.inl w, rfl⟩
  rcases T.pieces.rest_or_cap y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
  · rw [T.pieces.capHeight_rest hx, mul_zero] at hτ
    exact absurd hτ (not_lt.2 h0)
  rw [T.pieces.capHeight_cap hu] at hτ
  have hz : 4 * s * |τ / (4 * s)| = τ := by
    rw [abs_of_nonneg (div_nonneg h0 hs.le), mul_div_cancel₀ _ hs.ne']
  have hz' : |τ / (4 * s)| ≤ |height u| := by
    rw [abs_of_nonneg (div_nonneg h0 hs.le), div_le_iff₀ hs, mul_comm]
    exact hτ.le
  cases b
  · rcases h0.eq_or_lt with rfl | h0
    · obtain ⟨a, ha⟩ := key i (mirror u) 0 (by simp) (by simpa [side] using hu)
      refine ⟨a, ha.trans ((h.absorption.eq_iff _ _).2 (Or.inr ⟨_, _, ?_, rfl,
        h.caps.identified_iff.2 ⟨i, mirror u, by simpa [side] using hu, Or.inl ⟨rfl, ?_⟩⟩⟩))⟩
      · rw [abs_zero, mul_zero, decide_eq_true le_rfl]
        rfl
      · rw [mirror_mirror]
        rfl
    · have hn : ¬ τ / (4 * s) ≤ 0 := not_le.2 (div_pos h0 hs)
      obtain ⟨a, ha⟩ := key i u (τ / (4 * s)) hz' (by rwa [decide_eq_false hn])
      exact ⟨a, ha.trans (by rw [hz, decide_eq_false hn]; rfl)⟩
  · have hn : -(τ / (4 * s)) ≤ 0 := neg_nonpos.2 (div_nonneg h0 hs.le)
    obtain ⟨a, ha⟩ := key i u (-(τ / (4 * s))) (by rwa [abs_neg]) (by rwa [decide_eq_true hn])
    exact ⟨a, ha.trans (by rw [abs_neg, hz, decide_eq_true hn]; rfl)⟩

/-- What is left of the old surface is kept. -/
theorem lensMap_outEnd {x : E.surface.carrier} (hx : x ∉ equators f) :
    lensMap T P σ A B Q Ψ d (4 * s) (Sum.inl (A.toBordismB.outEnd (T.rest x))) =
      X.toBordismB.outEnd x := by
  refine (lensMap_rest hx le_rfl).trans ((h.absorption.outEnd _ fun hm =>
    rest_notMem_closedCaps (T := E) T.pieces σ (fun i b u hu => (h.caps.cap_eq hu).symm) hx
      (P.openCaps_subset_closedCaps hm)).trans (congrArg X.toBordismB.outEnd (h.glue_rest x hx)))

/-- **The two gluings are homeomorphic**, by a map that respects the end. -/
theorem exists_homeomorph_lensMap
    {R : A.toBordismB.carrier ⊕ B.toBordismB.carrier → X'.toBordismB.carrier}
    (hR : IsBallAbsorption T A B X' R) : ∃ e : X'.toBordismB.carrier ≃ₜ X.toBordismB.carrier,
      (∀ a, e (R a) = lensMap T P σ A B Q Ψ d (4 * s) a) ∧
      ∀ y, e (X'.toBordismB.outEnd y) = X.toBordismB.outEnd y := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibres hR.continuous hR.surjective (continuous_lensMap h)
    (surjective_lensMap h) fun a b => (lensMap_eq_iff h.caps h.balls h.absorption.eq_iff
      (by linarith [h.depth_pos]) h.push_pos (fun t ht => (h.push_mono t ht).1) a b).trans
        (hR.eq_iff a b).symm
  have hrest : ∀ x ∉ equators f, e (X'.toBordismB.outEnd x) = X.toBordismB.outEnd x := by
    intro x hx
    rw [← hR.outEnd x hx, he, lensMap_outEnd h hx]
  refine ⟨e, he, fun x => ?_⟩
  by_cases hx : x ∈ equators f
  · obtain ⟨i, u, hu, rfl⟩ := mem_equators_iff.1 hx
    obtain ⟨w, hw, hs⟩ := exists_tendsto_of_height_eq_zero hu true
    have hu' : |height u| < ε := by
      rw [hu, abs_zero]
      exact T.first.width.1
    have hf : Tendsto (fun n => f i (w n)) atTop (𝓝 (f i u)) :=
      (T.first.collar_oriented i u hu').1.continuousAt.tendsto.comp hw
    refine tendsto_nhds_unique (((e.continuous.comp X'.toBordismB.outEnd.continuous).tendsto _).comp
      hf) (Tendsto.congr' ?_ ((X.toBordismB.outEnd.continuous.tendsto _).comp hf))
    filter_upwards [hw.eventually
      ((isOpen_lt continuous_height.abs continuous_const).mem_nhds hu')] with n hn
    exact (hrest _ (T.pieces.collar_notMem hn fun h0 => by simpa [h0] using hs n)).symm
  · exact hrest x hx

/-- The collar over a hemisphere, with the depths moved, at a pole. -/
theorem isLocalDiffeomorphAt_shiftedLine (i : ι) (b : Bool) {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ g x) {a : ℝ} (ha : 0 < a) (hga : HasDerivAt g a t)
    (ht : 0 ≤ g t) : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × S2 => A.toBordismB.outCollar
        (halfLineMk (lensDepth d (4 * s) (side b * height p.2) (g p.1)), T.cap i b p.2))
      (t, ofSpace (pole b)) := by
  have hs : 0 < 4 * s := by linarith [h.depth_pos]
  obtain ⟨hm, hder⟩ := h.push_mono 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨a', ha', hd'⟩ := hder (g t)
  have h1 := isLocalDiffeomorphAt_alongLine (J := 𝓡 2) (N := S2) (q := (t, ofSpace (pole b)))
    (L := fun p => lensDepth d (4 * s) (side b * height p.2) (g p.1)) (a := a' * a)
    (by
      filter_upwards [continuous_fst.continuousAt.eventually hg] with p hp
      exact ((contDiff_lensDepth d (4 * s)).contMDiff.contMDiffAt (x := (side b * height p.2,
        g p.1))).comp p (((contMDiff_const.mul
          (contMDiff_height.comp contMDiff_snd)) p).prodMk_space
            (hp.contMDiffAt.comp p contMDiffAt_fst)))
    (mul_pos ha' ha).ne' (by
      show HasDerivAt (fun t => lensDepth d (4 * s) (side b * height (ofSpace (pole b))) (g t)) _ _
      rw [side_mul_height_pole]
      exact hd'.comp t hga)
  refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) A.toBordismB.carrier h1
    (g := fun p : ℝ × S2 => A.toBordismB.outCollar (halfLineMk p.1, T.cap i b p.2))
    (isLocalDiffeomorphAt_capLine ?_ (pole_mem_polarCap T.first.width.1 b))
  show 0 < lensDepth d (4 * s) (side b * height (ofSpace (pole b))) (g t)
  rw [side_mul_height_pole]
  refine lt_of_lt_of_le ?_ (hm.monotone ht)
  rw [lensDepth_zero, mul_one]
  exact hs

/-- Just the marked points have the graph over them in the straight part of the collar. -/
theorem outCollar_mem_support_iff {t : ℝ} (h0 : 0 ≤ t) (ht : t < ρ) {y : S.surface.carrier} :
    A.toBordismB.outCollar (halfLineMk t, y) ∈ A.graph.support ↔ y ∈ MarkedPoint.pt '' S.marks :=
  h.straight.1 (halfLineMk t, y) (by
    show halfLineCoord (halfLineMk t) < ρ
    rwa [halfLineCoord_mk_of_nonneg h0])

/-- Over a marked point the absorption is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_absorption {t : ℝ} (h0 : 0 < t) (ht : t < ρ) {y : S.surface.carrier}
    (hy : y ∈ MarkedPoint.pt '' S.marks) : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q
      (A.toBordismB.outCollar (halfLineMk t, y)) :=
  h.absorption.isLocalDiffeomorphAt _ ((outCollar_mem_support_iff h h0.le ht).2 hy)
    (outCollar_notMem_boundary _ h0 y)

/-- The depths that are reached over a pole lie in the straight part of the collar. -/
theorem lensDepth_lt {t : ℝ} (ht : t < ρ) : lensDepth d (4 * s) 1 t < ρ := by
  rcases lt_or_ge t d with h1 | h1
  · refine lt_trans ?_ h.push_lt
    have := (h.push_mono 1 ⟨zero_le_one, le_rfl⟩).1 h1
    rwa [lensDepth_of_ge h.push_pos le_rfl] at this
  · rwa [lensDepth_of_ge h.push_pos h1]

/-- The lenses lie where the graph is straight. -/
theorem four_mul_lt : 4 * s < ρ := by
  have := lensDepth_lt h (t := 0) (h.push_pos.trans h.push_lt)
  rwa [lensDepth_zero, mul_one] at this

/-- Over the poles all points are pushed inside. -/
theorem lensDepth_pos {t : ℝ} (ht : 0 ≤ t) : 0 < lensDepth d (4 * s) 1 t := by
  refine lt_of_lt_of_le ?_ ((h.push_mono 1 ⟨zero_le_one, le_rfl⟩).1.monotone ht)
  rw [lensDepth_zero, mul_one]
  linarith [h.depth_pos]

/-- Over a pole the depths may be moved. -/
theorem isLocalDiffeomorphAt_absorption_shiftedLine (i : ι) (b : Bool) {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ g x) {a : ℝ} (ha : 0 < a) (hga : HasDerivAt g a t)
    (ht : 0 ≤ g t) (ht' : g t < ρ) : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × S2 => Q (A.toBordismB.outCollar
        (halfLineMk (lensDepth d (4 * s) (side b * height p.2) (g p.1)), T.cap i b p.2)))
      (t, ofSpace (pole b)) := by
  refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) X.toBordismB.carrier
    (isLocalDiffeomorphAt_shiftedLine h i b hg ha hga ht) (g := Q) ?_
  dsimp only
  rw [side_mul_height_pole]
  exact isLocalDiffeomorphAt_absorption h (lensDepth_pos h ht) (lensDepth_lt h ht')
    (pole_mem_marks i b)

/-- **At the points of the graph of the filling** the map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lensMap_inl {a : A.toBordismB.carrier} (ha : a ∈ A.graph.support)
    (hb : a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
      (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl) a := by
  have hQ := h.absorption.isLocalDiffeomorphAt a ha hb
  by_cases hc : a ∈ A.toBordismB.outCollar '' {p | halfLineCoord p.1 ≤ d}
  swap
  · refine hQ.congr_of_eventuallyEq ?_
    filter_upwards [T.pieces.pushOff_eventuallyEq A.toBordismB (c := 4 * s) h.push_pos hc] with x hx
    exact congrArg Q hx
  obtain ⟨⟨t, y⟩, ht, rfl⟩ := hc
  obtain ⟨t, ht0, rfl⟩ : ∃ r, 0 ≤ r ∧ halfLineMk r = t :=
    ⟨_, halfLineCoord_nonneg t, halfLineMk_coord t⟩
  have ht : t ≤ d := by
    rw [← halfLineCoord_mk_of_nonneg ht0]
    exact ht
  have htρ : t < ρ := ht.trans_lt h.push_lt
  have hpos : 0 < t := ht0.lt_of_ne fun e => hb (e ▸ BordismB.outEnd_mem_boundary _ y)
  obtain ⟨m, hm, rfl⟩ := (outCollar_mem_support_iff h ht0 htρ).1 ha
  rcases T.isMarked.only m hm with ⟨m', hm', e⟩ | ⟨i, b, e⟩
  · rw [e] at hQ ⊢
    have hn := T.isMarked.notMem m' hm'
    have hφ := (IsLocalDiffeomorphAt.prodMap (f := id) (g := T.rest) (x := t) (z := m'.pt)
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t)
        (T.pieces.isLocalDiffeomorphAt_rest hn)).comp (𝓡∂ (2 + 1)) A.toBordismB.carrier
          (isLocalDiffeomorphAt_outCollar_mk A.toBordismB hpos (T.rest m'.pt))
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (w := (t, m'.pt)) hφ
      (hφ.comp (𝓡∂ (2 + 1)) X.toBordismB.carrier (g := Q) hQ) ?_
    filter_upwards [continuousAt_fst.eventually (eventually_ge_nhds hpos),
      continuousAt_snd.eventually (T.pieces.isClosed_equators.isOpen_compl.eventually_mem hn)]
      with p hp hp'
    exact lensMap_rest hp' hp
  · rw [e] at hQ ⊢
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (w := (t, ofSpace (pole b)))
      (isLocalDiffeomorphAt_capLine hpos (pole_mem_polarCap T.first.width.1 b))
      (isLocalDiffeomorphAt_absorption_shiftedLine h i b
        (Eventually.of_forall fun _ => contDiffAt_id) one_pos (hasDerivAt_id t) ht0 htρ) ?_
    filter_upwards [continuousAt_fst.eventually (eventually_ge_nhds hpos),
      continuousAt_snd.eventually ((isOpen_lt continuous_const (continuous_const.mul
        continuous_height)).eventually_mem (show (0 : ℝ) < side b * height (ofSpace (pole b)) by
          rw [side_mul_height_pole]; exact one_pos))] with p hp hp'
    have hp' : 0 < side b * height p.2 := hp'
    refine congrArg Q ((T.pieces.pushOff_outCollar A.toBordismB hp _).trans ?_)
    rw [show T.cap i b p.2 = T.pieces.cap i b p.2 from rfl, T.pieces.capHeight_cap hp'.le,
      abs_height_eq hp'.le]
    rfl

/-- Over a centre the absorption is a local diffeomorphism at a signed depth. -/
theorem isLocalDiffeomorphAt_signed_centre (i : ι) {x : ℝ} (hx : x ≠ 0) (hx' : |x| < ρ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
      (fun z => Q (P.signedCollar A (σ i) z)) (x, 0) := by
  refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) X.toBordismB.carrier
    (isLocalDiffeomorphAt_signedCollar P A (σ i) hx (Metric.mem_ball_self one_pos)) (g := Q) ?_
  have e : P.capCoord (σ i) (decide (0 ≤ x)) 0 = T.cap i (decide (0 ≤ x))
      (ofSpace (pole (decide (0 ≤ x)))) := by
    rw [ArcPairs.capCoord_zero]
    exact h.caps i _ _ (pole_mem _)
  rw [ArcPairs.signedCollar, e]
  exact isLocalDiffeomorphAt_absorption h (abs_pos.2 hx) hx' (pole_mem_marks i _)

/-- The map of a ball in the coordinates of the caps. -/
theorem lensMap_inr_eventuallyEq (b : B.toBordismB.carrier) :
    lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inr =ᶠ[𝓝 b] fun a => Q (P.signedCollar A (σ (Ψ b).1)
      (lensCoord (4 * s) (by linarith [h.depth_pos]) (Ψ a).2)) := by
  filter_upwards [(h.balls.isOpen (Ψ b).1).mem_nhds rfl] with a ha
  have ha : (Ψ a).1 = (Ψ b).1 := ha
  rw [← ha]
  rfl

/-- **At the points of the graph of the balls** the map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lensMap_inr {b : B.toBordismB.carrier} (hb : b ∈ B.graph.support)
    (hb' : b ∉ (𝓡∂ (2 + 1)).boundary B.toBordismB.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
      (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inr) b := by
  have hs := h.depth_pos
  have hc : 4 * s ≠ 0 := by linarith
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ (lensMap_inr_eventuallyEq h b)
  refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) X.toBordismB.carrier
    ((isLocalDiffeomorphAt_ballCoord h.balls hb').comp 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) _
      ((lensCoord (4 * s) hc).toDiffeomorph.isLocalDiffeomorph (Ψ b).2))
    (g := fun z => Q (P.signedCollar A (σ (Ψ b).1) z)) ?_
  show IsLocalDiffeomorphAt _ _ _ _ (lensCoord (4 * s) hc (Ψ b).2)
  obtain ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_ballCoord_of_mem_support h.balls hb hb'
  · refine h.absorption.isLocalDiffeomorphAt_signed _ _ ?_ _ ?_
    · obtain ⟨h3, h4⟩ := abs_le.1 h2
      exact ⟨by nlinarith, by nlinarith⟩
    · exact mem_discSegment_iff.2 ⟨h0, h1⟩
  · have hz : 0 < |(Ψ b).2.2.2| := h2.1.trans_lt' (by norm_num)
    rw [lensCoord_apply, h0, h1, show (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 by
      ext k; fin_cases k <;> rfl]
    refine isLocalDiffeomorphAt_signed_centre h _ (neg_ne_zero.2 (mul_ne_zero hc
      (abs_pos.1 hz))) ?_
    rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 4 * s)]
    nlinarith [four_mul_lt h, h2.2]

/-- **Across a pole** the map follows a collar of the filling, with the depths moved. -/
theorem lensMap_twoSided_eventuallyEq (i : ι) (b : Bool) :
    lensMap T P σ A B Q Ψ d (4 * s) ∘ T.twoSided A B i b =ᶠ[𝓝 (0, ofSpace (pole b))]
      fun p => Q (A.toBordismB.outCollar (halfLineMk
        (lensDepth d (4 * s) (side b * height p.2) (collarDepth p.1)), T.cap i b p.2)) := by
  have hs := h.depth_pos
  have hc : 0 < 4 * s := by linarith
  have hcont : Tendsto (fun p : ℝ × S2 => (halfLineMk (collarDepth |p.1|), mirror p.2))
      (𝓝 (0, ofSpace (pole b))) (𝓝 (halfLineMk 0, ofSpace (pole !b))) := by
    have hm : mirror (ofSpace (pole b)) = ofSpace (pole !b) := spacePoint_injective (by
      rw [spacePoint_mirror, spacePoint_ofSpace_of_sqLength (by cases b <;> simp [sqLength, pole]),
        spacePoint_ofSpace_of_sqLength (by cases b <;> simp [sqLength, pole])]
      cases b <;> simp [flipZ, pole])
    rw [← hm]
    refine Tendsto.prodMk_nhds ?_ ((contMDiff_mirror.continuous.tendsto _).comp
      (continuous_snd.tendsto _))
    refine (continuous_halfLineMk.tendsto _).comp ?_
    have h1 : ContinuousAt (fun p : ℝ × S2 => collarDepth |p.1|) (0, ofSpace (pole b)) := by
      simp only [collarDepth]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    simpa [ContinuousAt, collarDepth] using h1
  have hsmall : ∀ᶠ p : ℝ × S2 in 𝓝 (0, ofSpace (pole b)), |p.1| < 1 / 2 ∧
      collarProfile |p.1| < 4 * s * (side b * height p.2) ∧ 0 < side b * height p.2 := by
    have h0 : ContinuousAt (fun p : ℝ × S2 => collarProfile |p.1|) (0, ofSpace (pole b)) := by
      simp only [collarProfile]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have h1 : ContinuousAt (fun p : ℝ × S2 => side b * height p.2) (0, ofSpace (pole b)) :=
      (continuous_const.mul (continuous_height.comp continuous_snd)).continuousAt
    refine ((continuous_abs.comp continuous_fst).continuousAt.eventually
      (eventually_lt_nhds (by simp))).and ((h0.eventually_lt (continuousAt_const.mul h1) ?_).and
        (h1.eventually (eventually_gt_nhds ?_)))
    · show collarProfile |(0 : ℝ)| < 4 * s * (side b * height (ofSpace (pole b)))
      rw [side_mul_height_pole, abs_zero, collarProfile_zero, mul_one]
      exact hc
    · show (0 : ℝ) < side b * height (ofSpace (pole b))
      rw [side_mul_height_pole]
      exact one_pos
  filter_upwards [hcont.eventually (h.vertical i !b), hsmall] with p hp ⟨h1, h2, h3⟩
  obtain ⟨z, u⟩ := p
  rw [Function.comp_apply, TwiceCut.twoSided]
  dsimp only at h1 h2 h3 hp ⊢
  split_ifs with hz
  · have hd0 : 0 ≤ collarDepth |z| := collarProfileInv_nonneg (abs_nonneg z) h1
    rw [halfLineCoord_mk_of_nonneg hd0, collarDepth_eq, collarProfile_collarProfileInv h1,
      spacePoint_mirror] at hp
    have hneg : collarDepth z ≤ 0 := by
      rw [← collarProfile_neg hz]
      exact neg_nonpos.2 (collarProfile_nonneg (abs_nonneg z))
    rw [collarDepth_eq |z|, lensMap_inr h, hp, lensDepth_of_nonpos h.push_pos hneg]
    set q3 : ℝ := (flipZ (spacePoint u)).2.2 - side (!b) * (4 * s)⁻¹ * collarProfile |z| with hq3
    have key : 4 * s * (side b * q3) = -(4 * s * (side b * height u) - collarProfile |z|) := by
      have e1 : (flipZ (spacePoint u)).2.2 = -height u := rfl
      have e2 : side (!b) = -side b := by cases b <;> simp [side]
      have e3 := side_mul_self b
      have e4 : 4 * s * (4 * s)⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
      rw [hq3, e1, e2]
      linear_combination (collarProfile |z|) * (4 * s * (4 * s)⁻¹ * e3 + e4)
    have hlt : side b * q3 < 0 := by
      by_contra hcon
      have := mul_nonneg hc.le (not_lt.1 hcon)
      linarith
    have habs : |q3| = -(side b * q3) := by
      rw [← abs_of_neg hlt, abs_mul]
      cases b <;> simp [side]
    have hdep : 4 * s * |q3| = collarDepth z + 4 * s * (side b * height u) := by
      rw [habs, ← collarProfile_neg hz]
      linarith
    have hside : (if q3 ≤ 0 then true else false) = b := by
      cases b
      · have : 0 < q3 := by simpa [side] using hlt
        simp [not_le.2 this]
      · have : q3 < 0 := by simpa [side] using hlt
        simp [this.le]
    have hfin : Q (lensSide T A (4 * s) i b ((flipZ (spacePoint u)).1,
        (flipZ (spacePoint u)).2.1, q3)) = Q (A.toBordismB.outCollar (halfLineMk
          (collarDepth z + 4 * s * (side b * height u)), T.cap i b u)) := by
      rw [lensSide, hdep]
      exact congrArg (fun v => Q (A.toBordismB.outCollar (_, T.cap i b v))) (lensPoint_eq h3.le q3)
    refine Eq.trans ?_ hfin
    dsimp only
    split_ifs at hside ⊢ with hq
    · rw [← hside]
    · rw [← hside]
  · have hz' : 0 ≤ z := not_lt.1 hz
    have hd0 : 0 ≤ collarDepth |z| := collarProfileInv_nonneg (abs_nonneg z) h1
    refine congrArg Q ((T.pieces.pushOff_outCollar A.toBordismB hd0 _).trans ?_)
    rw [show T.cap i b u = T.pieces.cap i b u from rfl, T.pieces.capHeight_cap h3.le,
      abs_height_eq h3.le, abs_of_nonneg hz']

/-- **Across a pole** the map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lensMap_twoSided (i : ι) (b : Bool) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (lensMap T P σ A B Q Ψ d (4 * s) ∘ T.twoSided A B i b) (0, ofSpace (pole b)) := by
  refine (isLocalDiffeomorphAt_absorption_shiftedLine h i b (g := collarDepth) (t := 0) (a := 1)
    ?_ one_pos ?_ (by simp [collarDepth]) ?_).congr_of_eventuallyEq
      (lensMap_twoSided_eventuallyEq h i b)
  · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    exact contDiffOn_collarProfileInv.contDiffAt (Iio_mem_nhds hx)
  · have h1 := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.const_sub 1)
      (by simp)
    exact h1.congr_deriv (by simp)
  · simpa [collarDepth] using h.push_pos.trans h.push_lt

end FurtherNotions.FRSGluing

end
