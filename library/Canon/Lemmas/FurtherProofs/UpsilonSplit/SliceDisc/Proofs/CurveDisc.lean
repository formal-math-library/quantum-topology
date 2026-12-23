/-
Immersed discs in the exterior of the thin tori that end on their faces.
-/
import Canon.Lemmas.DiscEmbedding.SubdomainDisc
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscCore
import Canon.Lemmas.Knot.AlexanderOne.FaceDisc
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveRim

/-!
# Immersed discs on the curves to be compressed

In compression data of a knot with Alexander polynomial one the disc of a generic movie from a
pushed oval with its normal, stretched to the radius of the inner face of the thin torus, is a
thickened immersed disc in the ball of that radius, bounded by that face.  This ball lies in the exterior of
the thin tori and of the pushed surface, and over the circle the thickened disc is the face up to
a squeeze of the fibres.

## Main definitions

* `Knot.AlexanderOne.CutData.faceRadius`, `Knot.AlexanderOne.CutData.IsFaceMovie`

## Main results

* `Knot.AlexanderOne.CutData.exists_faceDiscs`: the discs.
* `Knot.AlexanderOne.CutData.exists_faceImmersions`: as generic immersions with normal
  thickenings in the exterior, a manifold with boundary, with disjoint circles.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Metric Filter
open TopManifold.Compression (Coords modelAnnulus)
open Knot.AlexanderOne.Rim (IsRim rimDomain rimFun clip height exterior)

noncomputable section

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

/-- The squash has derivative one at the origin. -/
theorem hasDerivAt_squash_zero : HasDerivAt squash 1 0 := by
  have hd := (hasDerivAt_id (0 : ℝ)).div
    ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt (by norm_num)) (by simp)
  refine hd.congr_deriv ?_
  simp

namespace CutData

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)
  (k : Fin D.genus)

/-- The coordinates of width `η` around the oval in the plane of the two fields. -/
def faceCoords (η : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  D.beside k (q.1, η * squash (q.2 0 / η), η * squash (q.2 1 / η))

/-- The coordinates of width `η` are smooth. -/
theorem contDiff_faceCoords {η : ℝ} (hη : 0 < η)
    (hηw : η ≤ Surface.StandardSolid.bandWidth D.genus) : ContDiff ℝ ∞ (D.faceCoords k η) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hs : ∀ i, ContDiffAt ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => η * squash (q.2 i / η)) q := fun i =>
    (contDiff_const.mul (contDiff_squash.comp (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      contDiff_snd).div_const η))).contDiffAt
  refine (D.contDiffAt_beside k ?_).comp q (contDiffAt_fst.prodMk ((hs 0).prodMk (hs 1)))
  show |η * squash (q.2 0 / η)| < _
  rw [abs_mul, abs_of_pos hη]
  exact (mul_lt_of_lt_one_right hη (abs_squash_lt _)).trans_le hηw

/-- At the oval the coordinates have the differential of the two fields. -/
theorem fderiv_faceCoords {η : ℝ} (hη : η ≠ 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun v => D.faceCoords k η (t, v)) 0 x =
      x 0 • D.bandField k t + x 1 • D.normal (D.bandCore k t) := by
  have h0 : squash 0 = 0 := by simp [squash]
  have hφ : ∀ i, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => η * squash (v i / η))
      (EuclideanSpace.proj (𝕜 := ℝ) i) 0 := fun i => by
    have h1 : HasDerivAt (fun y => η * squash (y / η)) 1 0 := by
      have h := (HasDerivAt.comp (0 : ℝ) (h₂ := squash) (by simpa using hasDerivAt_squash_zero)
        ((hasDerivAt_id (0 : ℝ)).div_const η)).const_mul η
      simpa [hη] using h
    have h := HasFDerivAt.comp (g := fun y => η * squash (y / η))
      (0 : EuclideanSpace ℝ (Fin 2)) (by simpa using h1.hasFDerivAt)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun y => by simp)
  have hb : HasFDerivAt (D.band k) (fderiv ℝ (D.band k) (t, 0)) (t, 0) :=
    (((D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).2.1).differentiableAt
      (by simp)).hasFDerivAt
  have hB : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => D.band k (t, η * squash (v 0 / η))) _
      0 :=
    HasFDerivAt.comp (g := D.band k) (0 : EuclideanSpace ℝ (Fin 2)) (by simpa [h0] using hb)
      ((hasFDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).prodMk (hφ 0))
  obtain ⟨-, -, -, hν, -, -⟩ := D.isOriented
  have hN := ((hν.differentiable (by simp)) _).hasFDerivAt.comp
    (0 : EuclideanSpace ℝ (Fin 2)) hB
  have h := hB.add ((hφ 1).smul hN)
  have e : fderiv ℝ (fun v => D.faceCoords k η (t, v)) 0 = _ := h.fderiv
  rw [e]
  simp [h0, bandCore, bandField, ← map_smul]

/-- The radius of the inner faces of the thin tori. -/
def faceRadius : ℝ := 1 - D.level - D.rimScale / 4

/-- A disc movie from the oval with a multiple of the normal, not above the radius of the inner
face, with regular self-crossings and without triple points. -/
structure IsFaceMovie (E : Chain.DiscMovie) : Prop where
  /-- It starts at most at the radius of the face. -/
  base_le : E.base ≤ D.faceRadius
  /-- It starts at the oval. -/
  curve_zero : E.curve 0 = D.bandCore k
  /-- Its second field is that of the band. -/
  second_eq : E.second = D.bandField k
  /-- Its field starts along the normal. -/
  field_zero : ∃ e : ℝ, e ≠ 0 ∧ E.field 0 = fun t => e • D.normal (D.bandCore k t)
  /-- The crossings of the movie are regular. -/
  regular : ∀ c s t : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (s : Real.Angle) ≠ t →
    E.movie c s = E.movie c t → Chain.crossingDet E.movie E.movie (c, s, t) ≠ 0
  /-- It has no triple points. -/
  not_triple : ∀ c s t u : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (s : Real.Angle) ≠ t →
    (s : Real.Angle) ≠ u → (t : Real.Angle) ≠ u → E.movie c s = E.movie c t →
    E.movie c s ≠ E.movie c u

/-- **Immersed discs on the faces.**  In the exterior of the thin tori of the rims there are
thickened discs, one for each oval, whose cores are those of given face movies, which over the
circle are the inner faces up to squeezes of the fibres keeping the axis, are elsewhere off the
boundary, and have cores with embedded circle and only transverse double points. -/
theorem exists_faceDiscs {η : ℝ} {E : Fin D.genus → Chain.DiscMovie}
    (hE : ∀ k, D.IsFaceMovie k (E k))
    {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))} (hη : 0 < η)
    (hηw : Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus)
    (hρ : ∀ i, IsRim (ρ i) D.ballCompl)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)
    (hform : ∀ k r t s u, 0 < r → ρ k (polarPoint r t, s, u) =
      (1 - D.level + D.rimScale * (r - 1)) •
        (stereoInv (D.band k (t, η * squash s) +
          (η * squash u) • D.normal (D.band k (t, η * squash s))) :
          EuclideanSpace ℝ (Fin 4))) :
    ∃ (F : Fin D.genus → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 4))
      (r : Fin D.genus → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)), ∀ k,
      ((∀ v, ‖r k v‖ < 1) ∧ ContDiff ℝ ∞ (r k) ∧ Injective (r k) ∧ r k 0 = 0 ∧
        ∀ v, r k v 1 = 0 ↔ v 1 = 0) ∧
      ContDiff ℝ ∞ (F k) ∧ (∀ p, F k (p, 0) = (E k).core D.faceRadius p) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
        Bijective (fderiv ℝ (F k) (p, v))) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
        F k (p, v) ∈ exterior D.ballCompl ρ ∧
          (height ρ (F k (p, v)) = 0 ↔ p ∈ sphere 0 1)) ∧
      (∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
        F k (p, v) = ρ k ((3 / 4 : ℝ) • p, r k v 0, r k v 1)) ∧
      InjOn (fun p => F k (p, 0)) (sphere 0 1) ∧
      (∀ x, (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        (fun p => F k (p, 0)) ⁻¹' {x}).encard ≤ 2) ∧
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ q ∈ closedBall 0 1, p ≠ q →
        F k (p, 0) = F k (q, 0) → (p ∈ ball 0 1 ∧ q ∈ ball 0 1) ∧
          Surjective fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            fderiv ℝ (fun p => F k (p, 0)) p w.1 - fderiv ℝ (fun p => F k (p, 0)) q w.2 := by
  have hc0 := D.rimScale_pos
  have hc1 : D.rimScale ≤ D.level := min_le_left _ _
  have hc2 : D.rimScale ≤ 1 - D.level := min_le_right _ _
  set R := D.faceRadius with hR'
  have hR_def : R = 1 - D.level - D.rimScale / 4 := rfl
  have hR : 0 < R := by linarith [D.level_lt_one]
  -- points no further out than the faces
  have hoff : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ ≤ R → y ∈ D.ballCompl := fun y hy => by
    refine ⟨mem_ball_zero_iff.2 (by linarith [D.level_pos]), ?_⟩
    rintro ⟨p, ⟨_, ⟨x, hx, rfl⟩, hp⟩, rfl⟩
    rw [hp, norm_smul_sphere (by linarith [D.depth_le x hx, D.level_lt_one])] at hy
    linarith [D.depth_le x hx]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ < R → 0 < height ρ y := fun y hy => by
    by_cases ht : ∃ i, y ∈ (ρ i).target
    · obtain ⟨i, hi⟩ := ht
      rw [Rim.height_of_mem hd hi]
      refine Rim.clip_pos ?_
      set q := (ρ i).symm y
      have hq : q ∈ rimDomain := Rim.symm_mem_rimDomain hρ hi
      have hn : ‖q.1‖ < 3 / 4 := by
        have h1 : ρ i q = y := (ρ i).right_inv hi
        rw [show q = (polarPoint ‖q.1‖ (toComplex q.1).arg, q.2.1, q.2.2) by
            rw [polarPoint_norm_arg],
          hform i _ _ _ _ (lt_trans (by norm_num) hq.1)] at h1
        rw [← h1, norm_smul_sphere (by nlinarith [hq.1])] at hy
        nlinarith
      have h2 := expNegInvGlue.nonneg (q.2.1 ^ 2 + q.2.2 ^ 2 - 1)
      show 0 < (‖q.1‖ - 1) ^ 2 + _ - 1 / 16
      nlinarith
    · rw [Rim.height, dif_neg ht]
      exact one_pos
  suffices h : ∀ k, ∃ (F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 4)) (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ((∀ v, ‖r v‖ < 1) ∧ ContDiff ℝ ∞ r ∧ Injective r ∧ r 0 = 0 ∧
        ∀ v, r v 1 = 0 ↔ v 1 = 0) ∧
      ContDiff ℝ ∞ F ∧ (∀ p, F (p, 0) = (E k).core D.faceRadius p) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
        Bijective (fderiv ℝ F (p, v))) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
        F (p, v) ∈ exterior D.ballCompl ρ ∧
          (height ρ (F (p, v)) = 0 ↔ p ∈ sphere 0 1)) ∧
      (∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
        F (p, v) = ρ k ((3 / 4 : ℝ) • p, r v 0, r v 1)) ∧
      InjOn (fun p => F (p, 0)) (sphere 0 1) ∧
      (∀ x, (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        (fun p => F (p, 0)) ⁻¹' {x}).encard ≤ 2) ∧
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ q ∈ closedBall 0 1, p ≠ q →
        F (p, 0) = F (q, 0) → (p ∈ ball 0 1 ∧ q ∈ ball 0 1) ∧
          Surjective fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            fderiv ℝ (fun p => F (p, 0)) p w.1 - fderiv ℝ (fun p => F (p, 0)) q w.2 by
    choose F r h using h
    exact ⟨F, r, h⟩
  intro k
  have hbw : η ≤ Surface.StandardSolid.bandWidth D.genus := hηw k
  have hs : ∀ y, |η * squash y| < Surface.StandardSolid.bandWidth D.genus := fun y => by
    rw [abs_mul, abs_of_pos hη]
    exact (mul_lt_of_lt_one_right hη (abs_squash_lt _)).trans_le hbw
  obtain ⟨hbase, hcurve, hsecond, ⟨e₀, he₀, hfield⟩, hreg, htri⟩ := hE k
  set M := E k
  have hA := M.slope_pos
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) e₀⁻¹)
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => PiLp.ext fun i => by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp [L, he₀] at h0 h1
    fin_cases i
    exacts [h0, h1]
  let Φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (L.comp (ContinuousLinearMap.snd ℝ _ _))
  let G₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun q => depthPoint (M.stretchMap R (Φ q))
  have hG₀ : ContDiff ℝ ∞ G₀ :=
    contDiff_depthPoint.comp ((M.contDiff_stretchMap R).comp Φ.contDiff)
  have hbij₀ : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Bijective (fderiv ℝ G₀ (p, 0)) := fun p _ => by
    have hd : HasFDerivAt G₀ _ (p, 0) :=
      ((contDiff_depthPoint.differentiable (by simp)) _).hasFDerivAt.comp (p, 0)
        ((((M.contDiff_stretchMap R).differentiable (by simp)) _).hasFDerivAt.comp (p, 0)
          Φ.hasFDerivAt)
    rw [hd.fderiv]
    have hi : Injective ((fderiv ℝ depthPoint (M.stretchMap R (Φ (p, 0)))).comp
        ((fderiv ℝ (M.stretchMap R) (Φ (p, 0))).comp Φ)) := by
      have h0 : Φ (p, 0) = (p, 0) := by simp [Φ]
      simp only [h0, ContinuousLinearMap.coe_comp]
      refine (injective_fderiv_depthPoint (M.stretchMap_zero_snd_pos hbase p)).comp
        ((M.bijective_fderiv_stretchMap hbase p).1.comp fun x y h => ?_)
      have h1 : (Φ x).1 = (Φ y).1 := by rw [h]
      have h2 : (Φ x).2 = (Φ y).2 := by rw [h]
      exact Prod.ext h1 (hL h2)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (((fderiv ℝ depthPoint (M.stretchMap R (Φ (p, 0)))).comp
        ((fderiv ℝ (M.stretchMap R) (Φ (p, 0))).comp Φ)) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 4))) (by simp)).1 hi⟩
  obtain ⟨G, δ, ε, hδ, -, hε, hG, hbij, hin, hcol, hzero⟩ :=
    exists_disc_with_collar (f := D.faceCoords k η) (c := D.bandCore k) (u := D.bandField k)
      (w := fun t => D.normal (D.bandCore k t)) (δ := M.slope / 32) hG₀ (D.contDiff_bandCore k)
      (D.contDiff_bandField k) ((D.framedCurve k).contDiff_framing' 0) (D.periodic_bandCore k)
      (D.periodic_bandField k) ((D.framedCurve k).periodic_framing' 0)
      (D.linearIndependent_bandField k) (D.contDiff_faceCoords k hη hbw)
      (fun v t => D.beside_add_two_pi k t _ (hs _))
      (fun t => by simp [faceCoords, beside, squash, bandCore])
      (fun t x => D.fderiv_faceCoords k hη.ne' t x) hR (by linarith)
      (by linarith [M.slope_lt_one]) hbij₀
      (fun p hp => by
        show ‖depthPoint (M.stretchMap R (Φ (p, 0)))‖ < R
        rw [show Φ (p, 0) = (p, 0) by simp [Φ]]
        show ‖M.core R p‖ < R
        rw [M.norm_core hbase]
        refine (M.strictMono_stretch hbase (M.heightAt_lt_base (mem_ball_zero_iff.1 hp))).trans_le ?_
        rw [M.stretch_of_ge (by linarith), add_sub_cancel])
      (fun r hr t v => by
        show depthPoint (M.stretchMap R (Φ (polarPoint r t, v))) = _
        rw [show Φ (polarPoint r t, v) = (polarPoint r t, L v) from rfl, Chain.DiscMovie.stretchMap,
          M.map_polarPoint_of_ge (by linarith), hcurve, hsecond, hfield]
        simp only
        rw [M.stretch_of_ge (by linarith)]
        congr 2
        · simp [L, smul_smul, he₀]
        · ring)
  have hcore : ∀ p, G (p, 0) = M.core R p := fun p => by
    rw [hzero]
    simp [G₀, Φ, Chain.DiscMovie.core]
  have hM : ∀ s t, M.curve 0 s = M.curve 0 t → (s : Real.Angle) = t := fun s t h => by
    rw [hcurve] at h
    obtain ⟨-, n, hn⟩ := (D.framedCurve k).toLink.injective' 0 0 s t h
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n, by linarith⟩
  obtain ⟨c, hc, hcε, hcη⟩ : ∃ c, 0 < c ∧ c ≤ ε ∧ c ≤ η :=
    ⟨min ε η, lt_min hε hη, min_le_left _ _, min_le_right _ _⟩
  set σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univUnitBall
  have hσs : ContDiff ℝ ∞ σ := OpenPartialHomeomorph.contDiff_univUnitBall
  have hσ1 : ∀ v, σ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun v => σ.map_source (mem_univ v)
  have hσ0 : σ 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  have hσlt : ∀ v, ‖c • σ v‖ < ε := fun v => by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_lt_of_lt_one_right hc (mem_ball_zero_iff.1 (hσ1 v))).trans_le hcε
  have hσ' : ∀ v, Injective (fderiv ℝ σ v) := fun v => by
    have hsymm : ContDiffAt ℝ ∞ σ.symm (σ v) :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (hσ1 v))
    have h := ((hsymm.differentiableAt (by simp)).hasFDerivAt.comp v
      ((hσs.differentiable (by simp)) v).hasFDerivAt)
    have h' := h.unique ((hasFDerivAt_id v).congr_of_eventuallyEq
      (Eventually.of_forall fun w => σ.left_inv (mem_univ w)))
    exact (injective_iff_map_eq_zero _).2 fun x hx => by
      have := congrArg (fun L => L x) h'
      simpa [hx] using this.symm
  let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun q => G (q.1, c • σ q.2)
  have hF0 : ∀ p, F (p, 0) = G (p, 0) := fun p => by simp [F, hσ0]
  have hface : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
      F (p, v) = ρ k ((3 / 4 : ℝ) • p, ((c / η) • σ v) 0, ((c / η) • σ v) 1) := fun p hp v => by
    have hp1 := mem_sphere_zero_iff_norm.1 hp
    obtain ⟨t, rfl⟩ : ∃ t, p = polarPoint 1 t :=
      ⟨(toComplex p).arg, by conv_lhs => rw [← polarPoint_norm_arg p, hp1]⟩
    rw [show (3 / 4 : ℝ) • polarPoint 1 t = polarPoint (3 / 4) t from PiLp.ext fun i => by
      fin_cases i <;> simp [polarPoint], hform k _ _ _ _ (by norm_num)]
    simp only [F, hcol 1 (by linarith) t, faceCoords, beside]
    have e : ∀ i, (c • σ v) i / η = ((c / η) • σ v) i := fun i => by simp [div_mul_eq_mul_div]
    simp only [e]
    congr 1
    rw [hR_def]
    ring
  refine ⟨F, fun v => (c / η) • σ v, ⟨fun v => ?_, hσs.const_smul (c / η), fun v w h => ?_,
      by simp [hσ0], fun v => ?_⟩, hG.comp (contDiff_fst.prodMk
      ((hσs.comp contDiff_snd).const_smul c)), fun p => (hF0 p).trans (hcore p),
    fun p hp v => ?_, fun p hp v => ?_, hface, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hη).2 hcη)).trans_lt
      (mem_ball_zero_iff.1 (hσ1 v))
  · exact σ.injOn (mem_univ v) (mem_univ w) (smul_right_injective _ (by positivity) h)
  · simp [σ, OpenPartialHomeomorph.univUnitBall_apply, hc.ne', hη.ne',
      (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖v‖ ^ 2 by positivity)).ne']
  · have hd1 : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => (q.1, c • σ q.2)) _
        (p, v) :=
      (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
        ((((hσs.differentiable (by simp)) v).hasFDerivAt.comp (p, v)
          (hasFDerivAt_snd (𝕜 := ℝ))).const_smul c)
    have hd2 : HasFDerivAt F _ (p, v) :=
      ((hG.differentiable (by simp)) (p, c • σ v)).hasFDerivAt.comp (p, v) hd1
    rw [hd2.fderiv]
    have hi : Injective ((fderiv ℝ G (p, c • σ v)).comp
        ((ContinuousLinearMap.fst ℝ _ _).prod
          (c • (fderiv ℝ σ v).comp (ContinuousLinearMap.snd ℝ _ _)))) :=
      (injective_iff_map_eq_zero _).2 fun x hx => by
        have h := (hbij p hp _ (hσlt v)).1 (hx.trans (map_zero _).symm)
        obtain ⟨a, b⟩ := x
        simp [hc.ne'] at h
        have hb : b = 0 := hσ' v (h.2.trans (map_zero _).symm)
        simp [h.1, hb]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (((fderiv ℝ G (p, c • σ v)).comp ((ContinuousLinearMap.fst ℝ _ _).prod
          (c • (fderiv ℝ σ v).comp (ContinuousLinearMap.snd ℝ _ _)))) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 4))) (by simp)).1 hi⟩
  · rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
    · have hlt : ‖F (p, v)‖ < R := hin p (mem_ball_zero_iff.2 h) _ (hσlt v)
      exact ⟨⟨hoff _ hlt.le, (hinner _ hlt).le⟩,
        iff_of_false (hinner _ hlt).ne' fun h' => h.ne (mem_sphere_zero_iff_norm.1 h')⟩
    · have hps : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_sphere_zero_iff_norm.2 h
      rw [hface p hps v]
      set w := (c / η) • σ v
      have hw : ‖w‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hη).2 hcη)).trans_lt
          (mem_ball_zero_iff.1 (hσ1 v))
      have hn : ‖(3 / 4 : ℝ) • p‖ = 3 / 4 := by
        rw [norm_smul, h, mul_one, Real.norm_of_nonneg (by norm_num)]
      have hdom : ((3 / 4 : ℝ) • p, w 0, w 1) ∈ rimDomain := by
        simp only [rimDomain, mem_ofPred_eq, hn]
        norm_num
      have hw2 : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
        have h2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
        nlinarith [norm_nonneg w]
      have hz : rimFun ((3 / 4 : ℝ) • p, w 0, w 1) = 0 :=
        Rim.rimFun_eq_zero_of_face (by rw [hn]; norm_num) hw2
      have hna : ((3 / 4 : ℝ) • p, w 0, w 1) ∉ modelAnnulus := fun h' => by
        have := h'.1
        rw [hn] at this
        norm_num at this
      refine ⟨Rim.apply_mem_exterior hρ hd hdom hna hz.ge, iff_of_true ?_ hps⟩
      rw [Rim.height_apply hρ hd hdom, hz, Rim.clip_of_le (by norm_num)]
  · simp only [hF0, hcore]
    exact M.injOn_core_sphere hbase hM
  · simp only [hF0, hcore]
    exact fun x => M.encard_core_le hbase hM htri _ x
  · intro p hp q hq hpq he
    simp only [hF0, hcore] at he ⊢
    obtain ⟨c₁, a₁, b₁, hc₁, -, rfl, rfl, -⟩ :=
      M.exists_crossing hM hpq (M.map_eq_of_core_eq hbase he)
    have h0 : 0 < 1 + M.slope * c₁ := by nlinarith [hc₁.1, M.slope_lt_one]
    have h1 : ∀ a, polarPoint (1 + M.slope * c₁) a ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun a => by
        rw [mem_ball_zero_iff, norm_polarPoint h0.le]
        nlinarith [hc₁.2]
    exact ⟨⟨h1 _, h1 _⟩, M.surjective_core hbase hM hreg hpq he⟩

/-- **The discs in the exterior.**  In the exterior of the thin tori, a manifold with boundary,
there are generically immersed discs with normal thickenings, one for each oval, with the cores
of given face movies and disjoint boundary circles, which over the circle are the inner faces up
to squeezes of the fibres keeping the axis. -/
theorem exists_faceImmersions {η : ℝ} {E : Fin D.genus → Chain.DiscMovie}
    (hE : ∀ k, D.IsFaceMovie k (E k))
    {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))} (hη : 0 < η)
    (hηw : Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus)
    (hρ : ∀ i, IsRim (ρ i) D.ballCompl)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)
    (hform : ∀ k r t s u, 0 < r → ρ k (polarPoint r t, s, u) =
      (1 - D.level + D.rimScale * (r - 1)) •
        (stereoInv (D.band k (t, η * squash s) +
          (η * squash u) • D.normal (D.band k (t, η * squash s))) :
          EuclideanSpace ℝ (Fin 4))) :
    letI := Manifold.SubdomainChart.chartedSpace
      (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
    letI := Manifold.SubdomainChart.isManifold
      (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
    ∃ (f : Fin D.genus → EuclideanSpace ℝ (Fin 2) → exterior D.ballCompl ρ)
      (G : Fin D.genus → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
        exterior D.ballCompl ρ)
      (r : Fin D.genus → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (Pairwise fun i j => Disjoint (f i '' sphere 0 1) (f j '' sphere 0 1)) ∧ ∀ k,
      Manifold.IsGenericDiscImmersion (f k) ∧ Manifold.IsNormalThickening (f k) (G k) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (f k p : EuclideanSpace ℝ (Fin 4)) = (E k).core D.faceRadius p) ∧
      ((∀ v, ‖r k v‖ < 1) ∧ ContDiff ℝ ∞ (r k) ∧ Injective (r k) ∧ r k 0 = 0 ∧
        ∀ v, r k v 1 = 0 ↔ v 1 = 0) ∧
      ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
        (G k (p, v) : EuclideanSpace ℝ (Fin 4)) = ρ k ((3 / 4 : ℝ) • p, r k v 0, r k v 1) := by
  obtain ⟨F, r, h⟩ := D.exists_faceDiscs hE hη hηw hρ hd hform
  have hK := Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl
  let _ := Manifold.SubdomainChart.chartedSpace hK
  have := Manifold.SubdomainChart.isManifold hK
  have hbdry := Rim.boundary_exterior hρ hd D.isOpen_ballCompl
  choose hr hFs hcore hbij hmem hface hinj henc hdouble using h
  choose f G hf hG hGF using fun k => DiscEmbedding.exists_discImmersion_of_subdomain hK (hFs k)
    (hbij k) (fun x hx v => (hmem k x hx v).1)
    (fun x hx v => by rw [hbdry]; exact (hmem k x hx v).2) (hinj k)
    (fun y => le_trans (encard_le_encard (inter_subset_inter_left _ ball_subset_closedBall))
      (henc k y))
    fun x hx y hy hne he =>
      (hdouble k x (ball_subset_closedBall hx) y (ball_subset_closedBall hy) hne he).2
  have hcircle : ∀ k, ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (f k p : EuclideanSpace ℝ (Fin 4)) ∈ (ρ k).target := fun k p hp => by
    rw [← (hG k).apply_zero p (sphere_subset_closedBall hp),
      hGF k p (sphere_subset_closedBall hp), hface k p hp]
    refine Rim.map_mem_target hρ ?_
    show ‖(3 / 4 : ℝ) • p‖ ∈ Ioo (1 / 2 : ℝ) 2
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hp, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨f, G, r, fun i j hij => disjoint_left.2 ?_,
    fun k => ⟨hf k, hG k, fun p hp => ?_, hr k, fun p hp v => ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact disjoint_left.1 (hd hij) (hcircle i p hp) (congrArg Subtype.val he ▸ hcircle j q hq)
  · rw [← (hG k).apply_zero p hp, hGF k p hp, hcore k]
  · rw [hGF k p (sphere_subset_closedBall hp), hface k p hp]

end CutData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne
