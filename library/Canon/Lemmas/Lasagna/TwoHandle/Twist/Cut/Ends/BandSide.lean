/-
The born band with its two balls as the strands with one ball inserted into a dotted annulus.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.FixedPush
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.BandMove
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.StrandCut

/-!
# The side of the born band

The move at the ends pushes the strand with its ball into the half ball and keeps the ball of
the band outside; cut along the half ball and straightened, the band with its ball is a dotted
born annulus.

## Main results

* `Lasagna.TwistModel.exists_bandSide`: **the band side of the cut**.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet BornSphere

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L}

/-- A dilation moves a scaled field of the sphere to the field at the product radius. -/
theorem tangentMap_smul_radialField (s r : ℝ)
    (w : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => s • x) (radialField r w) =
      radialField (s * r) w := by
  simp only [radialField, tangentMap_smul_apply]
  exact Bundle.TotalSpace.ext (smul_smul s r _) (heq_of_eq (smul_smul s r _))

/-- The image of (radially outwards, along the parallel) under a move of a parallel. -/
theorem MovesBy.map_frame {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : Differentiable ℝ F) {μ : ℝ → ℝ} {j : Fin m} {z : ℂ} (h : MovesBy T F μ j z)
    {ρ μ' : ℝ} (hμ : HasDerivAt μ μ' ρ) (hρ : 0 < ρ) (t s : ℝ) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) F) (tangentMap (𝓡 4) (𝓡 4) F)
      ((⟨ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4)),
          ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4))⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
        (⟨ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4)),
          ρ • fderiv ℝ (fun y : ℝ × ℂ => (T j y : EuclideanSpace ℝ (Fin 4))) (t, z) (s, 0)⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) =
      ((⟨μ ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4)),
          (ρ * μ') • (T j (t, z) : EuclideanSpace ℝ (Fin 4))⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
        (⟨μ ρ • (T j (t, z) : EuclideanSpace ℝ (Fin 4)),
          μ ρ • fderiv ℝ (fun y : ℝ × ℂ => (T j y : EuclideanSpace ℝ (Fin 4))) (t, z) (s, 0)⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) := by
  set V : EuclideanSpace ℝ (Fin 4) := (T j (t, z) : EuclideanSpace ℝ (Fin 4))
  have h0 : F (ρ • V) = μ ρ • V := (h t 0 ρ hρ).1
  refine Prod.ext (Bundle.TotalSpace.ext h0 (heq_of_eq ?_))
    (Bundle.TotalSpace.ext h0 (heq_of_eq ?_))
  · show mfderiv (𝓡 4) (𝓡 4) F (ρ • V) (ρ • V) = _
    rw [mfderiv_eq_fderiv]
    refine ((fderiv ℝ F (ρ • V)).map_smul ρ V).trans ?_
    rw [mul_smul]
    congr 1
    refine ((hF _).hasFDerivAt.comp_hasDerivAt ρ
      (by simpa using (hasDerivAt_id ρ).smul_const V)).unique
        ((hμ.smul_const V).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hρ] with r hr using (h t 0 r hr).1
  · show mfderiv (𝓡 4) (𝓡 4) F (ρ • V) (ρ • _) = _
    rw [mfderiv_eq_fderiv]
    have hT := (((T.contDiff_coe j).differentiable (by simp)) (t, z)).hasFDerivAt
    have hline : HasDerivAt (fun u : ℝ => ((t + u * s, z) : ℝ × ℂ)) (s, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) z)
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add t
    have hc : ∀ r : ℝ, HasDerivAt (fun u : ℝ => r • (T j (t + u * s, z) : EuclideanSpace ℝ (Fin 4)))
        (r • fderiv ℝ (fun y : ℝ × ℂ => (T j y : EuclideanSpace ℝ (Fin 4))) (t, z) (s, 0)) 0 :=
      fun r => (hT.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).const_smul r
    exact ((hF _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hc ρ) (by simp [V])).unique
      ((hc (μ ρ)).congr_of_eventuallyEq (Eventually.of_forall fun u =>
        (h (t + u * s) 0 ρ hρ).1))

variable {a : Strand k} {Φ : ℂ → ℂ} {p₀ q₀ : ℤ}
  {b : Bool → Ball (Manifold.Orientation.euclidean 4)}

/-- The ball of the band meets the strands and the band in its disc, on the band. -/
theorem IsCutBalls.inter_band (hΦ : IsPairChart a Φ) (hb : IsCutBalls T a Φ b) :
    (b true).image ∩ (strandCylinders T (fun (c : Strand k) _ => c.point) ∪
        (endPiece a Φ p₀ q₀ bandFn).points T) = (b true).toFun '' flatDisc ∧
      (b true).toFun '' flatDisc ⊆ (endPiece a Φ p₀ q₀ bandFn).points T := by
  have hflat := (hb true).2
  have hlow : ∀ q : Slice, 3 / 4 < bump q.1 → ‖q.1‖ ≤ 5 / 4 ∧ 1 ≤ ‖q.1‖ ∧
      bornTerm (‖q.1‖ ^ 2) = 0 := fun q h => by
    have h2 := norm_sq_le_of_bump (w := q.1) (by linarith)
    have h1 := (mem_band_of_bump_ne_zero (show bump q.1 ≠ 0 by linarith)).1
    have := norm_nonneg q.1
    exact ⟨by nlinarith, by nlinarith, bornTerm_eq_zero h2⟩
  have hlag : ∀ q : Slice, 3 / 4 < bump q.1 →
      bornLag (‖q.1‖ ^ 2) / (2 * (1 + bornLag (‖q.1‖ ^ 2))) = 0 := fun q h => by
    obtain ⟨h1, h2, h3⟩ := hlow q h
    rw [bornTerm, rise_eq_zero (a := 49 / 25) (by norm_num) (by nlinarith [norm_nonneg q.1])] at h3
    simpa using h3
  have hsub : (b true).toFun '' flatDisc ⊆ (endPiece a Φ p₀ q₀ bandFn).points T := by
    intro y hy
    rw [← hflat] at hy
    obtain ⟨-, -, ⟨q, ⟨hq, hx⟩, rfl⟩, rfl⟩ := hy
    obtain ⟨h1, h2, -⟩ := hlow q hq
    refine mem_image_of_mem _ (mem_image_of_mem lift ⟨bandFn_of_depth (by linarith) ?_,
      windowFun_nonneg_iff.2 ⟨h2, by linarith⟩⟩)
    rw [hlag q hq, show q.2 = 0 from hx]
    ring
  refine ⟨Subset.antisymm ?_ fun y hy => ⟨?_, Or.inr (hsub hy)⟩, hsub⟩
  swap
  · rw [← hflat] at hy
    exact hy.1
  rintro y ⟨hy, hy' | hy'⟩
  · exfalso
    obtain ⟨p, e, hdom, hn, -, -, hside⟩ := hb.exists_coord true hy
    obtain ⟨c, t, ρ, hρ, rfl⟩ := hy'
    rw [← apply_shellArg c.1 (show ρ < 2 by linarith [hρ.2]) t c.point] at e
    obtain ⟨hc, e'⟩ := (radialTube_eq_iff T c.1 (shellArg_mem_radialDomain (by linarith [hρ.1])
      (by linarith [hρ.2]) t c.point) hdom).1 e
    have hp : c.point = Φ p.2 := congrArg Prod.snd e'
    rw [if_pos rfl] at hside
    by_cases hca : c = a
    · rw [hca, ← hΦ.apply_neg_one] at hp
      rw [← hΦ.injective hp] at hside
      norm_num at hside
    · exact hΦ.ne_point p.2 c hc hca hp.symm
  · rw [← hflat]
    refine ⟨hy, ?_⟩
    obtain ⟨p, ⟨h1, h2, hbump, -, hre, hside⟩, rfl⟩ := (hb true).1 hy
    obtain ⟨-, ⟨q, hq, rfl⟩, e⟩ := hy'
    obtain rfl : lift q = p := injOn_sheetMap a.direction_eq hΦ.injective (lift_mem_radialDomain hq)
      (show p ∈ radialDomain from
        ⟨fun h0 => by rw [show p.1 = 0 from h0, norm_zero] at h1; linarith,
          show ‖p.1‖ < 2 by linarith⟩) e
    refine mem_image_of_mem _ (mem_image_of_mem lift ⟨hbump, ?_⟩)
    obtain ⟨-, hx, -, he⟩ := bandFn_eq_zero hq.1
    rw [hlag q hbump] at he
    have hre' : q.2 < 1 := hre
    show q.2 = 0
    rcases mul_eq_zero.1 he with h | h
    · exact h
    · linarith

/-- The two balls in the half ball first, then the ball of the band. -/
private def bandIndex : Option Unit ⊕ Unit ≃ Bool ⊕ Unit where
  toFun s := s.elim (fun o => o.elim (.inl false) fun _ => .inr ()) fun _ => .inl true
  invFun s := s.elim (fun β => cond β (.inr ()) (.inl none)) fun _ => .inl (some ())
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- Only the half ball and the ball of the band change places. -/
private theorem bandIndex_swaps (i j : Option Unit ⊕ Unit)
    (h : letI := optionOrder Unit; (sumOrder (Option Unit) Unit).lt i j)
    (h' : (sumOrder Bool Unit).lt (bandIndex j) (bandIndex i)) :
    i = .inl (some ()) ∧ j = .inr () := by
  let _ := optionOrder Unit
  have h1 : Sum.Lex (optionOrder Unit).lt (· < ·) i j := h
  have h2 : Sum.Lex (· < ·) (· < ·) (bandIndex j) (bandIndex i) := h'
  rcases i with (_ | u) | u <;> rcases j with (_ | u') | u' <;>
    first
      | exact ⟨rfl, rfl⟩
      | (simp [bandIndex] at h2; done)
      | (simp at h1; done)
      | (simp [bandIndex] at h2; exact absurd h2 (by decide))
      | (simp at h1; exact absurd h1 (not_lt_bot (α := WithBot Unit)))

/-- The dot first. -/
private def dotFirst : Option Unit ≃ Option Unit where
  toFun s := s.elim (some ()) fun _ => none
  invFun s := s.elim (some ()) fun _ => none
  left_inv := by rintro (_ | ⟨⟩) <;> rfl
  right_inv := by rintro (_ | ⟨⟩) <;> rfl

/-- The facts about the move that the two halves use. -/
private structure IsEndMove (T : Knot.Tube L) (a : Strand k) (Φ : ℂ → ℂ)
    (b : Bool → Ball (Manifold.Orientation.euclidean 4))
    (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) : Prop where
  differentiable : Differentiable ℝ F
  injective : Injective F
  moves : ∀ c : Strand k, MovesBy T F (endProfile a c) c.1 c.point
  band : ∀ x ∈ Icc (0 : ℝ) 1, MovesBy T F bandProfile a.1 (Φ x)
  apply_half : ∀ x ∈ (b false).image, F x = (1 / 2 : ℝ) • x
  norm_lt : ∀ x ∈ (b false).image, ‖F x‖ < 1 / 2
  le_norm : ∀ x ∈ (b true).image, 31 / 32 ≤ ‖F x‖

namespace IsEndMove

variable {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hF : IsEndMove T a Φ b F)

private theorem norm_smul_tube (j : Fin m) (q : ℝ × ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖ρ • (T j q : EuclideanSpace ℝ (Fin 4))‖ = ρ := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ]

private theorem quarter_le (a c : Strand k) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    1 / 4 ≤ endProfile a c ρ :=
  (endProfile_half a c).ge.trans ((strictMono_endProfile a c).monotone hρ.1)

include hF

private theorem apply_strand (c : Strand k) (t : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    F (ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))) =
        endProfile a c ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∧
      ‖F (ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)))‖ = endProfile a c ρ := by
  refine ⟨(hF.moves c t 0 ρ (by linarith [hρ.1])).1, ?_⟩
  rw [(hF.moves c t 0 ρ (by linarith [hρ.1])).1,
    norm_smul_tube _ _ (by linarith [quarter_le a c hρ])]

private theorem notMem_true {c : Strand k} {t ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1)
    (hle : endProfile a c ρ ≤ 1 / 2) :
    ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∉ (b true).toFun '' Metric.ball 0 1 :=
  fun h => by
    have := hF.le_norm _ (image_mono ball_subset_closedBall h)
    rw [(hF.apply_strand c t hρ).2] at this
    linarith

private theorem notMem_false {c : Strand k} {t ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1)
    (hge : 1 / 2 ≤ endProfile a c ρ) :
    ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∉ (b false).toFun '' Metric.ball 0 1 :=
  fun h => by
    have := hF.norm_lt _ (image_mono ball_subset_closedBall h)
    rw [(hF.apply_strand c t hρ).2] at this
    linarith

private theorem mem_false_iff {c : Strand k} {t ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    (2 * endProfile a c ρ) • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∈
        (b false).toFun '' Metric.ball 0 1 ↔
      ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∈
        (b false).toFun '' Metric.ball 0 1 := by
  set y := ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))
  set z := (2 * endProfile a c ρ) • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))
  have e : F y = (1 / 2 : ℝ) • z := by
    rw [(hF.apply_strand c t hρ).1, smul_smul]
    congr 1
    ring
  constructor <;> intro h
  · have : F z = F y := by rw [e, hF.apply_half z (image_mono ball_subset_closedBall h)]
    rwa [← hF.injective this]
  · rw [hF.apply_half y (image_mono ball_subset_closedBall h)] at e
    rwa [← smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e]

end IsEndMove

/-- The balls and the surface of the moved band, the two balls in the half ball first. -/
private structure IsMovedBand (T : Knot.Tube L) (a : Strand k) (Φ : ℂ → ℂ) (p q : ℤ)
    (b : Bool → Ball (Manifold.Orientation.euclidean 4))
    (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (D : Diagram (Sum.elim (fun o : Option Unit => o.elim roundUnknot fun _ => cable T k)
      fun _ : Unit => roundUnknot) (cable T (addPair k a.1))) : Prop where
  ball_false : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (D.ball (.inl none)).toFun y = (1 / 2 : ℝ) • (b false).toFun y
  ball_half : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (D.ball (.inl (some ()))).toFun y = (1 / 4 : ℝ) • y
  ball_true : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (D.ball (.inr ())).toFun y = F ((b true).toFun y)
  carrier : D.surface.carrier = F '' ((strandCylinders T (fun (c : Strand k) _ => c.point) ∪
    (endPiece a Φ p q bandFn).points T) \
      ((b false).toFun '' Metric.ball 0 1 ∪ (b true).toFun '' Metric.ball 0 1))
  normal : D.surface.normal = tangentMap (𝓡 4) (𝓡 4) F '' {x |
    ((∃ (c : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
        x = radialField ρ (T.parallelField c.point (endVec a Φ p q c ρ t) c.1 t)) ∨
      x ∈ (endPiece a Φ p q bandFn).normal T) ∧
      x.proj ∉ (b false).toFun '' Metric.ball 0 1 ∪ (b true).toFun '' Metric.ball 0 1}
  frames : ∀ (c : Strand k) (t s : ℝ), 0 < s → ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
    ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∉
      (b false).toFun '' Metric.ball 0 1 ∪ (b true).toFun '' Metric.ball 0 1 →
    ((⟨endProfile a c ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)),
        (ρ * deriv (endProfile a c) ρ) • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      (⟨endProfile a c ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)),
        endProfile a c ρ • fderiv ℝ (fun y : ℝ × ℂ => (T c.1 y : EuclideanSpace ℝ (Fin 4)))
          (t, c.point) (s * c.direction, 0)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ∈ D.surface.frames

/-- **The moved band.** -/
private theorem exists_movedBand {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (hΦ : IsPairChart a Φ) (hb : IsCutBalls T a Φ b)
    {D : Diagram (Sum.elim (fun _ : Bool => roundUnknot) fun _ : Unit => cable T k)
      (cable T (addPair k a.1))}
    (hD : IsCutDiagram T a Φ bornFn p₀ q₀ b D) :
    ∃ F, IsEndMove T a Φ b F ∧ ∃ D', IsMovedBand T a Φ p₀ q₀ b F D' ∧
      ∀ (d : Bool ⊕ Unit → ℤ × ℤ)
        (v : ∀ j, A.space (Sum.elim (fun _ : Bool => roundUnknot) (fun _ : Unit => cable T k) j)
          (d j)),
        (d (.inl true)).1 = 0 →
        letI := sumOrder Bool Unit
        letI := optionOrder Unit
        letI := sumOrder (Option Unit) Unit
        cabledValue A D d v = cabledValue A D' (Sum.elim (strandDeg d) fun _ => d (.inl true))
          (fun i => match i with
            | .inl o => strandLabel A v o
            | .inr () => v (.inl true)) := by
  classical
  obtain ⟨F, ⟨Ψ, hΨ, hΨ1⟩, hFo, hsmall, hball, hfix, hbf, hbt, hma, hmc, hmband⟩ :=
    exists_endMove hΦ hb
  obtain ⟨hDh, hDb, hDc, hDf, hDn⟩ := hD
  rw [bornFn_eq_mul] at hDc hDf hDn
  obtain ⟨eP, eF, eN⟩ := iUnion_cutPieces (T := T) (a := a) (Φ := Φ) (p₀ := p₀) (q₀ := q₀)
    (contDiff_bandFn.differentiable (by simp)) (fun q => bandFn_pos_of_axis)
    (fun q => neg_one_lt_of_bandFn)
  obtain ⟨sP, sN, sF⟩ := strandPoints (T := T) (p₀ := p₀) (q₀ := q₀) hΦ
  rw [eP, sP] at hDc
  rw [eF] at hDf
  rw [eN, sN] at hDn
  have hU : (⋃ β, (b β).toFun '' Metric.ball 0 1) =
      (b false).toFun '' Metric.ball 0 1 ∪ (b true).toFun '' Metric.ball 0 1 := by
    ext y; simp [mem_iUnion]
  rw [hU] at hDc hDf hDn
  have hFd : Differentiable ℝ F := F.contMDiff.contDiff.differentiable (by simp)
  have hmove : ∀ c : Strand k, MovesBy T F (endProfile a c) c.1 c.point := fun c => by
    by_cases hc : c = a
    · rw [endProfile, if_pos hc, hc]; exact hma
    · rw [endProfile, if_neg hc]; exact hmc c hc
  obtain ⟨D', ⟨hD'b, hD'c, hD'f, hD'n⟩, -⟩ := hΨ.exists_image_diagram 1 D
  rw [hΨ1] at hD'b hD'c hD'f hD'n
  have hv₁ : ∀ (d : Bool ⊕ Unit → ℤ × ℤ)
      (v : ∀ j, A.space (Sum.elim (fun _ : Bool => roundUnknot) (fun _ : Unit => cable T k) j)
        (d j)), letI := sumOrder Bool Unit; cabledValue A D' d v = cabledValue A D d v :=
    fun d v => by
    let _ := sumOrder Bool Unit
    refine (cabledValue_natural D D' F (Equiv.refl _) (fun _ => Diffeomorph.refl _ _ ∞)
      ⟨hD'c, hD'f, hD'n, fun i => ?_,
        fun i p => (hD'b i p (sphere_subset_closedBall p.2)).symm,
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
        fun i => SphereLink.isMappedTo_refl _⟩
      hFo hball (fun p => hfix p (norm_eq_of_mem_sphere p)) d d v v
      fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans (by simp [koszulSign_refl])
    rw [Ball.image, Ball.image, ← image_comp]
    exact image_congr fun p hp => (hD'b i p hp).symm
  let _ := sumOrder Bool Unit
  let _ := optionOrder Unit
  let _ := sumOrder (Option Unit) Unit
  obtain ⟨D'', hD''b, hD''S, hv₂⟩ := A.exists_renamed
    (L' := Sum.elim (fun o : Option Unit => o.elim roundUnknot fun _ => cable T k)
      fun _ : Unit => roundUnknot) D' bandIndex (by rintro ((_ | _) | _) <;> rfl)
  refine ⟨F, ⟨hFd, F.injective, hmove, hmband, hbf, fun y hy => ?_, hbt⟩, D'',
    ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_, ?_, fun c t s hs ρ hρ hn => ?_⟩,
    fun d v hd => ?_⟩
  · obtain ⟨-, -, -, hn, -⟩ := hb.exists_coord false hy
    rw [hbf y hy, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hn.2]
  · rw [hD''b]
    show (D'.ball (.inl false)).toFun y = _
    rw [hD'b _ y hy, hDb, hbf _ (mem_image_of_mem _ hy)]
  · rw [hD''b]
    show (D'.ball (.inr ())).toFun y = _
    rw [hD'b _ y hy, hDh y hy, hsmall _ (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hy]), smul_smul]
    norm_num
  · rw [hD''b]
    show (D'.ball (.inl true)).toFun y = _
    rw [hD'b _ y hy, hDb]
  · rw [hD''S, ← hD'c, hDc]
  · rw [hD''S, ← hD'n, hDn]
    rfl
  · rw [hD''S, ← hD'f, ← (hmove c).map_frame hFd (((isBallProfile_endProfile a c).contDiff
      |>.differentiable
      (by simp)) ρ).hasDerivAt (by linarith [hρ.1]) t (s * c.direction)]
    exact mem_image_of_mem _ (hDf.superset ⟨Or.inl (mem_of_mem_of_subset (sF c t s hs ρ hρ)
      subset_rfl), hn⟩)
  · rw [← hv₁ d v, cabledValue_eq, cabledValue_eq]
    refine congrArg (cableClass A T _) (hv₂ d v _ _ ?_ ?_ ?_).symm
    · rintro ((_ | ⟨⟩) | ⟨⟩) <;> rfl
    · rintro ((_ | ⟨⟩) | ⟨⟩) <;> rfl
    · intro i j hlt hgt
      obtain ⟨rfl, rfl⟩ := bandIndex_swaps i j hlt hgt
      simp [hd]

section Half

variable {H : Ball (Manifold.Orientation.euclidean 4)} (hH : IsHalfBall H)

include hH

private theorem half_image : H.image = closedBall 0 (1 / 2) := by
  refine (image_congr hH).trans ?_
  rw [image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero,
    Real.norm_of_nonneg (by norm_num), mul_one]

private theorem half_inside : H.toFun '' Metric.ball 0 1 = Metric.ball 0 (1 / 2) := by
  refine (image_congr fun p hp => hH p (ball_subset_closedBall hp)).trans ?_
  rw [image_smul, smul_unitBall (by norm_num), Real.norm_of_nonneg (by norm_num)]

private theorem half_sphereMap : H.sphereMap = fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) :=
  funext fun q => hH q (sphere_subset_closedBall q.2)

/-- Twice the image of a vector under the half ball. -/
private theorem double_half {u : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (hu : u.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => (2 : ℝ) • x)
      (tangentMap (𝓡 4) (𝓡 4) H.toFun u) = u := by
  rw [tangentMap_smul_apply]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show (2 : ℝ) • H.toFun u.proj = u.proj
    rw [hH _ hu, smul_smul]
    norm_num
  · show (2 : ℝ) • (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 4) (𝓡 4) H.toFun u.proj u.2) = _
    rw [mfderiv_eq_fderiv, IsHalfBall.fderiv_eq hH (mem_closedBall_zero_iff.1 hu)]
    show (2 : ℝ) • (1 / 2 : ℝ) • (show EuclideanSpace ℝ (Fin 4) from u.2) = _
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]

variable {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  {D : Diagram (Sum.elim (fun o : Option Unit => o.elim roundUnknot fun _ => cable T k)
    fun _ : Unit => roundUnknot) (cable T (addPair k a.1))}
  (hΦ : IsPairChart a Φ) (hF : IsEndMove T a Φ b F) (hD : IsMovedBand T a Φ p₀ q₀ b F D)

include hΦ hF hD

omit hH hD in
private theorem band_le_norm :
    ∀ y ∈ (endPiece a Φ p₀ q₀ bandFn).points T, 3 / 4 ≤ ‖F y‖ := fun y hy => by
  obtain ⟨t, ρ, hρ, s, -, -, e⟩ :=
    (image_band (T := T) (p₀ := p₀) (q₀ := q₀) hΦ hF.band).1.subset (mem_image_of_mem F hy)
  rw [e, IsEndMove.norm_smul_tube _ _ (by linarith [hρ.1])]
  exact hρ.1

/-- The moved band crosses the half ball in the cable. -/
private theorem crosses_movedBand : D.surface.Crosses H (cable T k) := by
  have hn : ∀ (c : Strand k) (t : ℝ), ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, endProfile a c ρ = 1 / 2 →
      ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∉
        (b false).toFun '' Metric.ball 0 1 ∪ (b true).toFun '' Metric.ball 0 1 :=
    fun c t ρ hρ e h => h.elim (hF.notMem_false hρ e.ge) (hF.notMem_true hρ e.le)
  refine ⟨?_, fun u hu => ?_, ?_⟩
  · rw [hD.carrier, half_sphereMap hH]
    ext y
    constructor
    · rintro ⟨⟨x, ⟨hx | hx, -⟩, rfl⟩, p, e⟩
      · obtain ⟨c, t, ρ, hρ, rfl⟩ := hx
        have hn' := congrArg norm e
        rw [norm_smul, norm_eq_of_mem_sphere, (hF.apply_strand c t hρ).2,
          Real.norm_of_nonneg (by norm_num), mul_one] at hn'
        refine ⟨T c.1 (t, c.point), mem_carrier_cable.2 ⟨c, t, rfl⟩, ?_⟩
        rw [(hF.apply_strand c t hρ).1, ← hn']
      · have hn' := congrArg norm e
        rw [norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg (by norm_num), mul_one] at hn'
        linarith [band_le_norm (p₀ := p₀) (q₀ := q₀) hΦ hF x hx]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨c, t, rfl⟩ := mem_carrier_cable.1 hp
      obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := 1 / 2) (by norm_num)
      refine ⟨⟨_, ⟨Or.inl ⟨c, t, ρ, hρ, rfl⟩, hn c t ρ hρ e⟩, ?_⟩, mem_range_self _⟩
      rw [(hF.apply_strand c t hρ).1, e]
  · obtain ⟨c, τ, s, hs, rfl⟩ := hu
    set t := c.direction * τ
    obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := 1 / 2) (by norm_num)
    set V : EuclideanSpace ℝ (Fin 4) := (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))
    set μ' := ρ * deriv (endProfile a c) ρ
    have hμ' : 0 < μ' := mul_pos (by linarith [hρ.1]) ((isBallProfile_endProfile a c).deriv_pos ρ)
    have hproj : ‖V‖ = 1 := norm_eq_of_mem_sphere _
    refine ⟨(2 * μ') • V, ?_, ?_⟩
    · show 0 < inner ℝ ((2 * μ') • V) V
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hproj]
      linarith
    · have hm := hD.frames c t s hs ρ hρ (hn c t ρ hρ e)
      rw [e] at hm
      convert hm using 2
      · refine Bundle.TotalSpace.ext (hH V (mem_closedBall_zero_iff.2 hproj.le)) (heq_of_eq ?_)
        show mfderiv (𝓡 4) (𝓡 4) H.toFun V ((2 * μ') • V) = μ' • V
        rw [mfderiv_eq_fderiv, IsHalfBall.fderiv_eq hH hproj.le]
        show (1 / 2 : ℝ) • (2 * μ') • V = μ' • V
        rw [smul_smul]
        congr 1
        ring
      · rw [half_sphereMap hH, tangentMap_scaled_sphere]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine (congrArg (fun y => (1 / 2 : ℝ) • y) ?_).symm
        rw [show ((s * c.direction, 0) : ℝ × ℂ) = s • (c.direction, 0) by simp, map_smul,
          fderiv_coe_tube, ← T.mfderiv_parallel_apply]
        exact (map_smul _ _ _).symm
  · rintro _ ⟨-, ⟨c, t, rfl⟩, rfl⟩
    obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := 1 / 2) (by norm_num)
    rw [hD.normal, half_sphereMap hH]
    refine ⟨radialField ρ (T.parallelField c.point Complex.I c.1 t),
      ⟨Or.inl ⟨c, t, ρ, hρ, by rw [endVec_of_half_le hΦ c e.ge hρ.2]⟩, hn c t ρ hρ e⟩, ?_⟩
    rw [(hF.moves c t Complex.I ρ (by linarith [hρ.1])).2, e, tangentMap_scaled_sphere, radialField,
      tangentMap_smul_apply]
    rfl

/-- The part in the half ball is the strands with the ball on them. -/
private theorem isStrandCut_inner {D₁ : Diagram (fun o : Option Unit => o.elim roundUnknot
      fun _ => cable T k) (cable T k)}
    (hball : ∀ o, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball (.inl o)).toFun p = (1 / 2 : ℝ) • (D₁.ball o).toFun p)
    (hc : H.toFun '' D₁.surface.carrier = D.surface.carrier ∩ H.image)
    (hf : Prod.map (tangentMap (𝓡 4) (𝓡 4) H.toFun) (tangentMap (𝓡 4) (𝓡 4) H.toFun) ''
      D₁.surface.frames = {q | q ∈ D.surface.frames ∧ q.1.proj ∈ H.image})
    (hv : tangentMap (𝓡 4) (𝓡 4) H.toFun '' D₁.surface.normal =
      {v | v ∈ D.surface.normal ∧ v.proj ∈ H.image}) :
    IsStrandCut T a Φ p₀ q₀ (b false) D₁ := by
  have hhalf : ∀ x y : EuclideanSpace ℝ (Fin 4), (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • y → x = y :=
    fun x y e => smul_right_injective _ (show (1 / 2 : ℝ) ≠ 0 by norm_num) e
  refine ⟨fun p hp => hhalf _ _ ?_, fun p hp => hhalf _ _ ?_, ?_, ?_, fun c t r hr hn => ?_⟩
  · rw [← hball _ p hp, hD.ball_half p hp, smul_smul]
    norm_num
  · rw [← hball _ p hp, hD.ball_false p hp]
  · ext z
    constructor
    · intro hz
      obtain ⟨hz', hle⟩ := hc.subset (mem_image_of_mem _ hz)
      rw [hH z (D₁.carrier_subset' hz), hD.carrier] at hz'
      rw [hH z (D₁.carrier_subset' hz), half_image hH, mem_closedBall_zero_iff] at hle
      obtain ⟨x, ⟨hx | hx, hn⟩, e⟩ := hz'
      · obtain ⟨c, t, ρ, hρ, rfl⟩ := hx
        rw [← e, (hF.apply_strand c t hρ).2] at hle
        obtain rfl : z = (2 * endProfile a c ρ) •
            (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) := hhalf _ _ (by
          rw [← e, (hF.apply_strand c t hρ).1, smul_smul]
          congr 1
          ring)
        exact ⟨⟨c, t, 2 * endProfile a c ρ,
          ⟨by linarith [IsEndMove.quarter_le a c hρ], by linarith⟩, rfl⟩,
          fun h => hn (Or.inl ((hF.mem_false_iff hρ).1 h))⟩
      · rw [← e] at hle
        linarith [band_le_norm (p₀ := p₀) (q₀ := q₀) hΦ hF x hx]
    · rintro ⟨⟨c, t, r, hr, rfl⟩, hn⟩
      obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := r / 2)
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hle : endProfile a c ρ ≤ 1 / 2 := by linarith [hr.2]
      obtain rfl : r = 2 * endProfile a c ρ := by linarith
      have hmem : F (ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))) ∈
          D.surface.carrier ∩ H.image := by
        refine ⟨?_, ?_⟩
        · rw [hD.carrier]
          exact mem_image_of_mem F ⟨Or.inl ⟨c, t, ρ, hρ, rfl⟩, fun h => h.elim
            (fun h => hn ((hF.mem_false_iff hρ).2 h)) (hF.notMem_true hρ hle)⟩
        · rw [half_image hH, mem_closedBall_zero_iff, (hF.apply_strand c t hρ).2]
          exact hle
      obtain ⟨z, hz, ez⟩ := hc.superset hmem
      rw [hH z (D₁.carrier_subset' hz), (hF.apply_strand c t hρ).1] at ez
      convert hz using 1
      refine hhalf _ _ ?_
      rw [ez, smul_smul]
      congr 1
      ring
  · ext u
    constructor
    · intro hu
      have hzc := D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hu)
      obtain ⟨hu', hle⟩ := hv.subset (mem_image_of_mem _ hu)
      rw [hD.normal] at hu'
      rw [half_image hH, mem_closedBall_zero_iff] at hle
      obtain ⟨x, ⟨hx | hx, hn⟩, e⟩ := hu'
      · obtain ⟨c, t, ρ, hρ, rfl⟩ := hx
        rw [(hF.moves c t _ ρ (by linarith [hρ.1])).2] at e
        rw [← e] at hle
        change ‖endProfile a c ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))‖ ≤ _ at hle
        rw [IsEndMove.norm_smul_tube _ _ (by linarith [IsEndMove.quarter_le a c hρ])] at hle
        obtain rfl : u = radialField (2 * endProfile a c ρ)
            (T.parallelField c.point (endVec a Φ p₀ q₀ c ρ t) c.1 t) := by
          rw [← double_half hH hzc, ← e, tangentMap_smul_radialField]
        refine ⟨fun h => hn (Or.inl ((hF.mem_false_iff hρ).1 h)), c, t, 2 * endProfile a c ρ,
          ⟨by linarith [IsEndMove.quarter_le a c hρ], by linarith⟩, ?_⟩
        rw [endVec_two_mul hΦ c hle hρ.2]
      · obtain ⟨q, hq, rfl⟩ := hx
        rw [← e] at hle
        have := band_le_norm (p₀ := p₀) (q₀ := q₀) hΦ hF _
          (mem_image_of_mem _ (mem_image_of_mem lift hq))
        exact absurd (this.trans hle) (by norm_num)
    · rintro ⟨hn, c, t, r, hr, rfl⟩
      obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := r / 2)
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hle : endProfile a c ρ ≤ 1 / 2 := by linarith [hr.2]
      obtain rfl : r = 2 * endProfile a c ρ := by linarith
      rw [endVec_two_mul hΦ c hle hρ.2] at hn ⊢
      set w := T.parallelField c.point (endVec a Φ p₀ q₀ c ρ t) c.1 t
      have hmem : radialField (endProfile a c ρ) w ∈
          {v | v ∈ D.surface.normal ∧ v.proj ∈ H.image} := by
        refine ⟨?_, ?_⟩
        · rw [hD.normal]
          exact ⟨radialField ρ w, ⟨Or.inl ⟨c, t, ρ, hρ, rfl⟩, fun h => h.elim
            (fun h => hn ((hF.mem_false_iff hρ).2 h)) (hF.notMem_true hρ hle)⟩,
            (hF.moves c t _ ρ (by linarith [hρ.1])).2⟩
        · rw [half_image hH, mem_closedBall_zero_iff]
          show ‖endProfile a c ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 / 2
          rwa [IsEndMove.norm_smul_tube _ _ (by linarith [IsEndMove.quarter_le a c hρ])]
      obtain ⟨u, hu, eu⟩ := hv.superset hmem
      convert hu using 1
      rw [← double_half hH (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hu)),
        eu, tangentMap_smul_radialField]
  · obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := r / 2)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hle : endProfile a c ρ ≤ 1 / 2 := by linarith [hr.2]
    obtain rfl : r = 2 * endProfile a c ρ := by linarith
    set μ' := ρ * deriv (endProfile a c) ρ
    have hμ' : 0 < μ' := mul_pos (by linarith [hρ.1]) ((isBallProfile_endProfile a c).deriv_pos ρ)
    refine ⟨2 * μ', by linarith, ?_⟩
    have hm := hD.frames c t 1 one_pos ρ hρ
      fun h => h.elim (fun h => hn ((hF.mem_false_iff hρ).2 h)) (hF.notMem_true hρ hle)
    rw [one_mul] at hm
    have hp : endProfile a c ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∈ H.image := by
      rw [half_image hH, mem_closedBall_zero_iff,
        IsEndMove.norm_smul_tube _ _ (by linarith [IsEndMove.quarter_le a c hρ])]
      exact hle
    obtain ⟨⟨Q₁, Q₂⟩, hQ, eQ⟩ := hf.superset ⟨hm, hp⟩
    have h1 : Q₁.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hQ).1
    have h2 : Q₂.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hQ).2
    convert hQ using 1
    rw [← double_half hH h1, ← double_half hH h2,
      show tangentMap (𝓡 4) (𝓡 4) H.toFun Q₁ = _ from congrArg Prod.fst eQ,
      show tangentMap (𝓡 4) (𝓡 4) H.toFun Q₂ = _ from congrArg Prod.snd eQ]
    refine Prod.ext ?_ ?_ <;>
    · dsimp only
      rw [tangentMap_smul_apply]
      exact Bundle.TotalSpace.ext (smul_smul _ _ _).symm (heq_of_eq (smul_smul _ _ _).symm)

end Half

/-- **The band side of the cut**: the born band with its balls has the value of the strands with
one ball inserted into a dotted born annulus. -/
theorem exists_bandSide {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (hΦ : IsPairChart a Φ) (hb : IsCutBalls T a Φ b)
    {D : Diagram (Sum.elim (fun _ : Bool => roundUnknot) fun _ : Unit => cable T k)
      (cable T (addPair k a.1))}
    (hD : IsCutDiagram T a Φ bornFn p₀ q₀ b D) :
    ∃ P, IsStrandCut T a Φ p₀ q₀ (b false) P ∧ ∃ E, E.IsDottedAnnulus T a.1 ∧
      ∀ (d : Bool ⊕ Unit → ℤ × ℤ)
        (v : ∀ j, A.space (Sum.elim (fun _ : Bool => roundUnknot) (fun _ : Unit => cable T k) j)
          (d j)),
        (d (.inl true)).1 = 0 →
        letI := sumOrder Bool Unit
        letI := optionOrder Unit
        cabledValue A D d v = cabledValue A E
          (fun o : Option Unit => o.elim (d (.inl true)) fun _ =>
            P.surface.degree N (strandDeg d))
          (fun o => match o with
            | none => v (.inl true)
            | some () => A.evaluate P (strandDeg d) (strandLabel A v)) := by
  classical
  obtain ⟨F, hF, D', hD', hv₁⟩ := exists_movedBand A hΦ hb hD
  let _ := sumOrder Bool Unit
  let _ := optionOrder Unit
  let _ := sumOrder (Option Unit) Unit
  set H := D.ball (.inr ())
  have hH : IsHalfBall H := hD.1
  have hin : ∀ o, (D'.ball (.inl o)).image ⊆ H.toFun '' Metric.ball 0 1 := fun o => by
    rw [half_inside hH]
    rintro _ ⟨p, hp, rfl⟩
    rcases o with _ | ⟨⟩
    · rw [hD'.ball_false p hp, mem_ball_zero_iff, ← hF.apply_half _ (mem_image_of_mem _ hp)]
      exact hF.norm_lt _ (mem_image_of_mem _ hp)
    · rw [hD'.ball_half p hp, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hp]
  have hout : ∀ i, Disjoint (D'.ball (.inr i)).image H.image := fun _ => by
    rw [half_image hH, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ h
    rw [hD'.ball_true p hp, mem_closedBall_zero_iff] at h
    linarith [hF.le_norm _ (mem_image_of_mem _ hp)]
  obtain ⟨D₁, D₂, hins, hD₂n, hD₂s, hD₂c, -, hD₂v, hD₁c, hD₁f, hD₁v⟩ :=
    D'.exists_insertion_of_crosses H (cable T k) (D.image_subset' _) hin hout
      (crosses_movedBand hH hΦ hF hD')
  have hball : ∀ o, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D'.ball (.inl o)).toFun p = (1 / 2 : ℝ) • (D₁.ball o).toFun p := fun o p hp => by
    rw [hins.1 o p hp, hD₂n, hH _ (ball_subset_closedBall (D₁.image_subset' o
      (mem_image_of_mem _ hp)))]
  refine ⟨D₁, isStrandCut_inner hH hΦ hF hD' hball hD₁c hD₁f hD₁v, ?_⟩
  -- the dot first
  obtain ⟨E₀, hE₀b, hE₀S, hv₂⟩ := A.exists_renamed
    (L' := fun o : Option Unit => o.elim roundUnknot fun _ => cable T k) D₂ dotFirst
      (by rintro (_ | ⟨⟩) <;> rfl)
  have hE₀h : IsHalfBall (E₀.ball (some ())) := fun p hp => by
    rw [hE₀b]
    show (D₂.ball none).toFun p = _
    rw [hD₂n]
    exact hH p hp
  have hdot : ∀ s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (E₀.ball none).toFun '' s = F '' ((b true).toFun '' s) := fun s hs => by
    rw [← image_comp]
    refine image_congr fun p hp => ?_
    rw [hE₀b]
    show (D₂.ball (some ())).toFun p = _
    rw [hD₂s]
    exact hD'.ball_true p (hs hp)
  have hflatc : flatDisc ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u hu =>
    mem_closedBall_zero_iff.2 hu.1
  obtain ⟨hbP, hbN⟩ := image_band (T := T) (p₀ := p₀) (q₀ := q₀) hΦ hF.band
  obtain ⟨hint, hflat⟩ := hb.inter_band (p₀ := p₀) (q₀ := q₀) hΦ
  set cyl := strandCylinders T fun (c : Strand k) _ => c.point
  set cylF := strandCylinderField T fun (c : Strand k) _ => c.point
  -- the cylinders come from the strands
  have hcylF : cyl ⊆ F '' cyl := by
    rintro _ ⟨c, t, r, hr, rfl⟩
    obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := r) ⟨by linarith [hr.1], hr.2⟩
    exact ⟨_, ⟨c, t, ρ, hρ, rfl⟩, by rw [(hF.apply_strand c t hρ).1, e]⟩
  have hcar : E₀.surface.carrier =
      (cyl ∪ straightAnnulus T k a.1) \ (E₀.ball none).toFun '' Metric.ball 0 1 := by
    rw [hE₀S, hD₂c, half_inside hH, hdot _ ball_subset_closedBall, hD'.carrier]
    ext y
    constructor
    · rintro ⟨⟨x, ⟨hx, hn⟩, rfl⟩, hy⟩
      refine ⟨?_, fun ⟨x', hx', e⟩ => hn (Or.inr (hF.injective e ▸ hx'))⟩
      rcases hx with ⟨c, t, ρ, hρ, rfl⟩ | hx
      · rw [mem_ball_zero_iff, (hF.apply_strand c t hρ).2, not_lt] at hy
        exact Or.inl ⟨c, t, _, ⟨hy, endProfile_le_one a c hρ.2⟩, (hF.apply_strand c t hρ).1⟩
      · exact Or.inr (hbP.subset (mem_image_of_mem F hx))
    · rintro ⟨hy | hy, hn⟩
      · obtain ⟨c, t, r, hr, rfl⟩ := hy
        obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := r) ⟨by linarith [hr.1], hr.2⟩
        have hy : F (ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))) =
            r • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) := by
          rw [(hF.apply_strand c t hρ).1, e]
        refine ⟨⟨_, ⟨Or.inl ⟨c, t, ρ, hρ, rfl⟩, fun h => h.elim
          (hF.notMem_false hρ (by linarith [hr.1])) fun h => hn ⟨_, h, hy⟩⟩, hy⟩, ?_⟩
        rw [mem_ball_zero_iff, IsEndMove.norm_smul_tube _ _ (by linarith [hr.1])]
        linarith [hr.1]
      · obtain ⟨x, hx, rfl⟩ := hbP.superset hy
        have hx34 := band_le_norm (p₀ := p₀) (q₀ := q₀) hΦ hF x hx
        refine ⟨⟨x, ⟨Or.inr hx, fun h => h.elim (fun h => ?_) fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩, ?_⟩
        · linarith [hF.norm_lt x (image_mono ball_subset_closedBall h)]
        · rw [mem_ball_zero_iff]
          linarith
  have hnor : E₀.surface.normal = {u | (u ∈ cylF ∨ u ∈ straightField T k a.1) ∧
      u.proj ∉ (E₀.ball none).toFun '' Metric.ball 0 1} := by
    rw [hE₀S, hD₂v, half_inside hH, hdot _ ball_subset_closedBall, hD'.normal]
    ext u
    constructor
    · rintro ⟨⟨x, ⟨hx, hn⟩, rfl⟩, hy⟩
      refine ⟨?_, fun ⟨x', hx', e⟩ => hn (Or.inr (hF.injective e ▸ hx'))⟩
      rcases hx with ⟨c, t, ρ, hρ, rfl⟩ | hx
      · change F (ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))) ∉ _ at hy
        rw [mem_ball_zero_iff, (hF.apply_strand c t hρ).2, not_lt] at hy
        refine Or.inl ⟨c, t, _, ⟨hy, endProfile_le_one a c hρ.2⟩, ?_⟩
        rw [(hF.moves c t _ ρ (by linarith [hρ.1])).2, endVec_of_half_le hΦ c hy hρ.2]
      · exact Or.inr (hbN.subset (mem_image_of_mem _ hx))
    · rintro ⟨hu | hu, hn⟩
      · obtain ⟨c, t, r, hr, rfl⟩ := hu
        obtain ⟨ρ, hρ, e⟩ := exists_endProfile_eq a c (r := r) ⟨by linarith [hr.1], hr.2⟩
        refine ⟨⟨radialField ρ (T.parallelField c.point Complex.I c.1 t),
          ⟨Or.inl ⟨c, t, ρ, hρ, by rw [endVec_of_half_le hΦ c (by linarith [hr.1]) hρ.2]⟩,
            fun h => h.elim (hF.notMem_false hρ (by linarith [hr.1])) fun h => hn ⟨_, h, ?_⟩⟩,
              ?_⟩, ?_⟩
        · exact ((hF.apply_strand c t hρ).1.trans (by rw [e]; rfl))
        · rw [(hF.moves c t _ ρ (by linarith [hρ.1])).2, e]
        · show r • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)) ∉ _
          rw [mem_ball_zero_iff, IsEndMove.norm_smul_tube _ _ (by linarith [hr.1])]
          linarith [hr.1]
      · obtain ⟨x, hx, rfl⟩ := hbN.superset hu
        have hx34 : 3 / 4 ≤ ‖F x.proj‖ := by
          obtain ⟨q, hq, rfl⟩ := hx
          exact band_le_norm (p₀ := p₀) (q₀ := q₀) hΦ hF _
            (mem_image_of_mem _ (mem_image_of_mem lift hq))
        refine ⟨⟨x, ⟨Or.inr hx, fun h => h.elim (fun h => ?_) fun h => hn ⟨x.proj, h, rfl⟩⟩, rfl⟩,
          ?_⟩
        · linarith [hF.norm_lt _ (image_mono ball_subset_closedBall h)]
        · show F x.proj ∉ _
          rw [mem_ball_zero_iff]
          linarith
  have hdisc : (E₀.ball none).toFun '' closedBall 0 1 ∩ (cyl ∪ straightAnnulus T k a.1) =
        (E₀.ball none).toFun '' flatDisc ∧
      (E₀.ball none).toFun '' flatDisc ⊆ straightAnnulus T k a.1 := by
    rw [hdot _ subset_rfl, hdot _ hflatc, ← hbP]
    refine ⟨Subset.antisymm ?_ ?_, image_mono hflat⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
      refine mem_image_of_mem F (hint.subset ⟨hx, ?_⟩)
      rcases hy with hy | ⟨x', hx', e⟩
      · obtain ⟨x', hx', e⟩ := hcylF hy
        exact Or.inl (hF.injective e ▸ hx')
      · exact Or.inr (hF.injective e ▸ hx')
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem F (image_mono hflatc hx), Or.inr (mem_image_of_mem F (hflat hx))⟩
  -- straightened
  obtain ⟨f, hfo, hfn, hfs, hfcyl, hfa, hfv⟩ := exists_bornTwist T k a.1
  obtain ⟨E, hEn, hEs, hES, hEv⟩ := Diagram.exists_fixedPush A E₀ hE₀h hfo hfn hfs
  have hcyl : f '' cyl = cyl := by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    obtain ⟨c, t, ρ, hρ, rfl⟩ := hz
    exact (hfcyl c t ρ hρ).1
  have hcylN : tangentMap (𝓡 4) (𝓡 4) f '' cylF = cylF := by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    obtain ⟨c, t, ρ, hρ, rfl⟩ := hz
    exact (hfcyl c t ρ hρ).2
  have hEdot : ∀ s : Set (EuclideanSpace ℝ (Fin 4)),
      (E.ball none).toFun '' s = f '' ((E₀.ball none).toFun '' s) := fun s => by
    rw [hEn]; exact image_comp f _ s
  have hcyl' : f '' cyl = strandCylinders T fun (c : Strand k) _ => c.point := hcyl
  refine ⟨E, ⟨hEs ▸ hE₀h, ?_, ?_, ?_, ?_⟩, fun d v hd => ?_⟩
  · rw [hEdot, hEdot, ← hfa,
      ← hcyl',
      ← image_union, ← image_inter (f := ⇑f) f.injective, hdisc.1]
  · rw [hEdot, ← hfa]
    exact image_mono hdisc.2
  · rw [hEdot, hES, ← hfa,
      ← hcyl',
      ← image_union, ← image_sdiff (f := ⇑f) f.injective]
    exact congrArg (fun s => f '' s) hcar
  · rw [hES, hEdot]
    show tangentMap (𝓡 4) (𝓡 4) f '' E₀.surface.normal = _
    rw [hnor]
    ext u
    constructor
    · rintro ⟨z, ⟨hz, hn'⟩, rfl⟩
      refine ⟨fun ⟨y, hy, e⟩ => hn' (f.injective e ▸ hy), ?_⟩
      rcases hz with hz | hz
      · exact Or.inl (hcylN.subset (mem_image_of_mem _ hz))
      · exact Or.inr (hfv.subset (mem_image_of_mem _ hz))
    · rintro ⟨hn', hu⟩
      obtain ⟨z, hz, rfl⟩ : u ∈ tangentMap (𝓡 4) (𝓡 4) f '' (cylF ∪ straightField T k a.1) := by
        rw [image_union, hcylN, hfv]
        exact hu
      exact ⟨z, ⟨hz, fun h' => hn' (mem_image_of_mem f h')⟩, rfl⟩
  -- the value
  rw [hv₁ d v hd]
  refine (congrArg (cabledValue A D' _) (funext fun i => ?_)).trans
    ((cabledValue_comp D₁ D₂ D' hins (strandDeg d) (fun _ => d (.inl true)) (strandLabel A v)
    fun _ => v (.inl true)).trans ?_)
  · rcases i with o | ⟨⟩ <;> rfl
  rw [cabledValue_eq, cabledValue_eq]
  refine congrArg (cableClass A T _) (((hEv _ _).trans (hv₂ _ _ _ _ ?_ ?_ ?_)).symm)
  · rintro (_ | ⟨⟩) <;> rfl
  · rintro (_ | ⟨⟩) <;> rfl
  · rintro (_ | ⟨⟩) (_ | ⟨⟩) hlt hgt
    · exact absurd hlt (lt_irrefl _)
    · simp [hd]
    · simp [hd]
    · exact absurd hlt (lt_irrefl _)

end Lasagna.TwistModel

end
