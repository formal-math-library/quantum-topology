/-
The ball over the disc with a straight arc at level zero.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Ball
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BallArc.Band
import Canon.Lemmas.Skein.SurfaceChart

/-!
# The ball with an arc

The closed ball is the product of a disc and an interval with its edges rounded.  The edge of
`FurtherTheorems.GraphLikeBasis.BallArc.graph` is a diameter of it, from pole to pole, whose ends are
the short arcs round the poles of the sphere.

* `FurtherTheorems.GraphLikeBasis.BallArc.points c`: these arcs as banded points that run the same way
  along the rim of the disc.
* `FurtherTheorems.GraphLikeBasis.BallArc.presentation B`: the embedding of the ball in the thickened
  plane.
* `FurtherTheorems.GraphLikeBasis.BallArc.exists_isRelLink`: a flat band joins the two points.
-/

open scoped Manifold ContDiff
open BordismB Set WRT FurtherTheory

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.BallArc

/-- The sign of a pole keeps the interval `[-1, 1]`. -/
theorem poleSign_mul_mem (i : Fin 2) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    SpherePoints.poleSign i * x ∈ Icc (-1 : ℝ) 1 := by
  fin_cases i <;> simp [SpherePoints.poleSign] <;> constructor <;> linarith [hx.1, hx.2]

/-- The velocity of the arc `i` does not vanish when it is run in the direction of the sign of its
pole. -/
theorem mfderivWithin_turned_ne_zero (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun t => SpherePoints.arc i (SpherePoints.poleSign i * t))
      (Icc (-1) 1) t ≠ 0 := by
  have hm : MapsTo (fun t => SpherePoints.poleSign i * t) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
    fun _ hx => poleSign_mul_mem i hx
  have hε := SpherePoints.poleSign_sq i
  set ε := SpherePoints.poleSign i
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
  have hd : HasDerivWithinAt (fun t => ε * t) ε (Icc (-1 : ℝ) 1) t := by
    simpa using ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt
  intro h0
  have hc := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 2) t
    (g := SpherePoints.sphereArc i) (u := Icc (-1 : ℝ) 1)
    (((SpherePoints.contMDiff_sphereArc i) _).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    hd.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt hm hu
  rw [hd.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hu] at hc
  refine SpherePoints.mfderivWithin_sphereArc_ne_zero i (hm ht) (ContinuousLinearMap.ext_ring ?_)
  have h1 := DFunLike.congr_fun (hc.symm.trans h0) ε
  change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (SpherePoints.sphereArc i) (Icc (-1) 1) (ε * t) (ε • ε) = 0
    at h1
  rwa [smul_eq_mul, hε] at h1

/-- Two banded points of the colour `c` round the poles, the second arc run backwards. -/
def points (c : ℕ) : BandedPoints SpherePoints.sphereSurface where
  count := 2
  interval i t := SpherePoints.arc i (SpherePoints.poleSign i * t)
  colour _ := c
  contMDiffOn_interval i := ((SpherePoints.contMDiff_sphereArc i).comp
    (contDiff_const.mul contDiff_id).contMDiff).contMDiffOn
  mfderivWithin_interval_ne_zero i _ ht := mfderivWithin_turned_ne_zero i ht
  interval_injective i j t ht s hs h := by
    obtain ⟨rfl, h2⟩ := SpherePoints.arc_injective (poleSign_mul_mem i ht)
      (poleSign_mul_mem j hs) h
    exact ⟨rfl, mul_left_cancel₀ (by fin_cases i <;> simp [SpherePoints.poleSign]) h2⟩

variable (B : CGP.UnitBall.Model)

/-- The presentation of the ball in the thickened plane. -/
def presentation (w : B.W.carrier) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[(B.ι w).1, (B.ι w).2.2], -(B.ι w).2.1)

/-- The quarter turn about the first axis. -/
def turn : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

/-- The quarter turn preserves the orientation of space. -/
theorem preserves_turn :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) turn := by
  intro p
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) RibbonGraphB.finrank_space
    RibbonGraphB.finrank_space (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) turn p
      ((Module.Basis.ofEquivFun RibbonGraphB.spaceCoord) i)) =
      fun i => turn ((Module.Basis.ofEquivFun RibbonGraphB.spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv, turn.fderiv]
    rfl
  have h := CGP.UnitBall.det_spaceCoord_eq_det3 fun i =>
    turn ((Module.Basis.ofEquivFun RibbonGraphB.spaceCoord) i)
  rw [CGP.UnitBall.ofEquivFun_spaceCoord_apply.1, CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.1,
    CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.2] at h
  have hd : (0 : ℝ) < RibbonGraphB.det3 (turn (1, 0, 0)) (turn (0, 1, 0)) (turn (0, 0, 1)) := by
    simp [turn, RibbonGraphB.det3]
  exact lt_of_lt_of_eq hd (h.symm.trans (congrArg
    (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord).det hfun.symm))

/-- The presentation is smooth. -/
theorem contMDiff_presentation :
    ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (presentation B) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.2] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd.comp contDiff_snd
  exact (h.contMDiff.comp B.isSpaceModel.1).prodMk
    ((contDiff_fst.comp contDiff_snd).neg.contMDiff.comp B.isSpaceModel.1)

/-- The presentation preserves the orientations. -/
theorem preserves_presentation : B.W.orientation.Preserves
    (Skein.thickenedOrientation (Manifold.Orientation.euclidean 2)) (presentation B) := by
  intro w
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι w :=
    (B.isSpaceModel.1 w).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) turn (B.ι w) :=
    turn.differentiableAt.mdifferentiableAt
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Skein.ofCoords3 (turn (B.ι w)) :=
    Skein.ofCoords3.differentiableAt.mdifferentiableAt
  have k1 := Manifold.Orientation.PreservesAt.comp (preserves_turn (B.ι w))
    (B.isSpaceModel.2.2.2 w) h2 h1
  have k2 := Manifold.Orientation.PreservesAt.comp (f := turn ∘ B.ι)
    (RibbonGraphB.preserves_ofCoords3 (turn (B.ι w))) k1 h3 (h2.comp w h1)
  exact Manifold.Orientation.PreservesAt.comp (f := Skein.ofCoords3 ∘ turn ∘ B.ι)
    (Skein.preserves_splitEuclidean (Skein.ofCoords3 (turn (B.ι w)))) k2
    (Skein.hasMFDerivAt_splitEuclidean _).mdifferentiableAt (h3.comp w (h2.comp w h1))

/-- The presentation of a point of the collar. -/
theorem presentation_outCollar {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1 / 8)
    (y : SpherePoints.sphereSurface.surface.carrier) :
    presentation B (B.W.outCollar (Manifold.halfLineMk r, y)) =
      (!₂[(1 - r) * y.1 0, (1 - r) * y.1 2], -((1 - r) * y.1 1)) := by
  have hc : (Manifold.halfLineMk r).1 0 = r := Manifold.halfLineCoord_mk_of_nonneg h0
  have h := B.ι_outCollar (Manifold.halfLineMk r) (by rwa [hc]) y
  rw [hc] at h
  rw [presentation, h]

/-- The strip of the graph in the ball. -/
theorem presentation_σ_sheet {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    presentation B (B.σ (Real.sin q.2, 0, (2 * q.1 - 1) * Real.cos q.2)) = (sheet q, 0) := by
  rw [presentation, B.ι_σ, neg_zero, sheet]
  nlinarith [Real.sin_sq_add_cos_sq q.2, hq.1, hq.2, sq_nonneg (Real.cos q.2),
    mul_nonneg (mul_nonneg hq.1 (sub_nonneg.2 hq.2)) (sq_nonneg (Real.cos q.2))]

/-- The image of the presentation is the product of the disc and an interval with its edges
rounded. -/
theorem exists_range_presentation :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧
      range (presentation B) = {q | q.2 ^ 2 ≤ ρ q.1} ∧ (∀ c, IsCompact {x | c ≤ ρ x}) ∧
        ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0 := by
  have h : range (presentation B) = range (Ball.present B 1) := by
    ext q
    have hn : ‖q.1‖ ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : B.ι w ∈ range B.ι := mem_range_self w
      rw [B.isSpaceModel.2.2.1] at hw
      have hw' : (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := hw
      refine Ball.exists_present_eq B one_pos ?_
      rw [hn]
      simp only [presentation, neg_sq, Matrix.cons_val]
      linarith
    · rintro ⟨w, hw⟩
      have h1 := Ball.norm_sq_present_le B 1 w
      rw [hw, hn] at h1
      refine ⟨B.σ (q.1 0, -q.2, q.1 1), ?_⟩
      rw [presentation, B.ι_σ (by simp only [neg_sq]; linarith), neg_neg]
      exact Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  rw [h]
  exact Ball.range_present B one_pos

/-- The short arc round a pole is an end of the strip of the graph. -/
theorem presentation_arc (i : Fin 2) (t : ℝ) :
    presentation B (B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc i t)) =
      (sheet (if i = 0 then 1 else 0, t), 0) := by
  refine (presentation_outCollar B le_rfl (by norm_num) _).trans ?_
  show (!₂[(1 - 0) * SpherePoints.curve i t 0, (1 - 0) * SpherePoints.curve i t 2],
    -((1 - 0) * SpherePoints.curve i t 1)) = _
  fin_cases i <;> simp [SpherePoints.curve, SpherePoints.poleSign, sheet]
  norm_num

/-- The presentation is injective. -/
theorem injective_presentation : Function.Injective (presentation B) := by
  intro x y h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact B.isSpaceModel.2.1 (Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1)
    (Prod.ext (neg_injective h2) (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1)))

/-- The strip of the graph lies in the ball and meets the sphere in its two ends. -/
theorem exists_presentation_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ graph.pointSurface) :
    ∃ y, presentation B y = (x, 0) ∧ (y ∈ (𝓡∂ (2 + 1)).boundary B.W.carrier →
      ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1,
        B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc i t) = y) := by
  rw [pointSurface_graph] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨_, presentation_σ_sheet B hq.1, fun hb => ?_⟩
  have hcs := Real.sin_sq_add_cos_sq q.2
  have hle : Real.sin q.2 ^ 2 + 0 ^ 2 + ((2 * q.1 - 1) * Real.cos q.2) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg hq.1.1 (sub_nonneg.2 hq.1.2)) (sq_nonneg (Real.cos q.2))]
  have hb' := (BallTangle.mem_boundary_iff B _).1 hb
  rw [B.ι_σ hle, BallTangle.sqNorm] at hb'
  have h0 : q.1 * (1 - q.1) * Real.cos q.2 ^ 2 = 0 := by
    simp only at hb'
    linear_combination (1 / 4) * hcs - (1 / 4) * hb'
  have key : ∀ i : Fin 2, q.1 = (if i = 0 then 1 else 0) → ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1,
      B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc i t) =
        B.σ (Real.sin q.2, 0, (2 * q.1 - 1) * Real.cos q.2) := fun i hi =>
    ⟨i, q.2, hq.2, injective_presentation B ((presentation_arc B i _).trans
      ((presentation_σ_sheet B hq.1).trans (by rw [← hi])).symm)⟩
  have hcos : Real.cos q.2 ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.cos_pos_of_le_one (abs_le.2 hq.2)).ne'
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hcos) with h | h
  · exact key 1 (by simpa using h)
  · exact key 0 (by simp; linarith)

/-- Next to the arcs the collar runs at level zero. -/
theorem presentation_outCollar_arc {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1 / 8) (i : Fin 2) (t : ℝ) :
    (presentation B (B.W.outCollar (Manifold.halfLineMk r, SpherePoints.arc i t))).2 = 0 := by
  rw [presentation_outCollar B h0 h1]
  show -((1 - r) * SpherePoints.curve i t 1) = 0
  simp [SpherePoints.curve]

/-- The band is flat. -/
theorem presentation_rect {g : ℝ → ℝ} (hg : IsAbsProfile g) (l : ℝ) {q : ℝ × ℝ}
    (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    presentation B (rect B g l q) = (!₂[-(g (1 - 2 * q.1) * Real.sin (l * q.2)),
      (1 - 2 * q.1) * Real.cos (l * q.2)], 0) := by
  rw [presentation, ι_rect B hg hq, band, neg_zero]

/-- **A flat band joins the two points** in either order. -/
theorem exists_isRelLink (c : ℕ) {i j : Fin 2} (hij : i ≠ j) :
    ∃ L, presentation B '' L ⊆ univ ×ˢ {0} ∧
      Skein.IsDirectedRelLink (𝓡∂ (2 + 1)) univ ![fun t => B.W.outCollar
        (Manifold.halfLineMk 0, (points c).interval i t), fun t => B.W.outCollar
        (Manifold.halfLineMk 0, (points c).interval j t)] L := by
  obtain ⟨g, hg⟩ := exists_isAbsProfile
  refine ⟨_, ?_, Skein.IsRelLinkParam.isDirectedRelLink (b := (Fin.elim0 : Fin 0 → _)) ?_
    (isTransverseToBoundary_rect B (l := 1) hg)⟩
  · rintro _ ⟨_, ⟨i, -⟩ | ⟨-, s, t, hs0, hs1, -, rfl⟩, rfl⟩
    · exact i.elim0
    exact ⟨mem_univ _, congrArg Prod.snd (presentation_rect B hg 1 (q := (s, t)) ⟨hs0, hs1⟩)⟩
  · have h0 : ∀ t, (points c).interval (0 : Fin 2) t = SpherePoints.arc 0 (1 * t) :=
      fun t => by simp [points, SpherePoints.poleSign]
    have h1 : ∀ t, (points c).interval (1 : Fin 2) t = SpherePoints.arc 1 (-(1 * t)) :=
      fun t => by simp [points, SpherePoints.poleSign]
    have hc : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hc i j hij
    · exact isRelLinkParam_rect B hg one_pos le_rfl (i₀ := 0) (i₁ := 1) (by decide)
        (fun t _ => congrArg (fun y => B.W.outCollar (Manifold.halfLineMk 0, y)) (h0 t))
        (fun t _ => congrArg (fun y => B.W.outCollar (Manifold.halfLineMk 0, y)) (h1 t))
    · exact isRelLinkParam_rect B hg one_pos le_rfl (i₀ := 1) (i₁ := 0) (by decide)
        (fun t _ => congrArg (fun y => B.W.outCollar (Manifold.halfLineMk 0, y)) (h0 t))
        (fun t _ => congrArg (fun y => B.W.outCollar (Manifold.halfLineMk 0, y)) (h1 t))

end FurtherTheorems.GraphLikeBasis.BallArc
