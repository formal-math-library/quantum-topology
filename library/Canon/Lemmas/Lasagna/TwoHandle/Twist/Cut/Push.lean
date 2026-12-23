/-
The model carried by the ball of the cut.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ball
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends

/-!
# The model in the ball

A sheet which in the chart of the cut has the zeros of a model, crossed with the same sign, meets
the ball in the image of the model, with its positive bases and, for matching fields, its framing.

## Main definitions and results

* `Lasagna.TwistModel.cutSlice`: the chart on the slice.
* `Lasagna.TwistModel.MatchesModel`: the condition on a sheet.
* `Lasagna.TwistModel.tangentMap_cutBall`: the differential of the ball.
* `Lasagna.TwistModel.MatchesModel.inter_image`, `MatchesModel.map_frames_subset`,
  `Lasagna.TwistModel.map_normal_subset`: what the ball carries.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The chart of the model on the slice. -/
def cutSlice (y : Slice) : Slice := (neckPoint y.1, 4 / 3 * y.2 - 1 / 2)

theorem cutCoord_lift (ε : ℝ) (y : Slice) : cutCoord ε (lift y) = lift (cutSlice y) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [cutCoord, cutSlice, lift_apply]

theorem cutSlice_mem {y : Slice} (hy : ‖y.1‖ < 3 / 2) :
    1 < ‖(cutSlice y).1‖ ∧ ‖(cutSlice y).1‖ < 3 / 2 := by
  obtain ⟨hl, hu, -, -⟩ := neck_bounds hy
  have hn := norm_sq_neckPoint hy
  show 1 < ‖neckPoint y.1‖ ∧ ‖neckPoint y.1‖ < 3 / 2
  constructor <;> nlinarith [norm_nonneg (neckPoint y.1)]

theorem cutSlice_neckCoord {q : Slice} (hb : 3 / 5 < bump q.1) :
    cutSlice (neckCoord q.1, 3 / 4 * (q.2 + 1 / 2)) = q := by
  refine Prod.ext (neckPoint_neckCoord hb).1 ?_
  show 4 / 3 * (3 / 4 * (q.2 + 1 / 2)) - 1 / 2 = q.2
  ring

/-- The differential of the chart on the slice. -/
theorem hasFDerivAt_cutSlice {y : Slice} (hy : ‖y.1‖ < 3 / 2) :
    HasFDerivAt cutSlice (((fderiv ℝ neckPoint y.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
      ((4 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)) y :=
  (((contDiffAt_neckPoint hy).differentiableAt (by simp)).hasFDerivAt.comp y
    hasFDerivAt_fst).prodMk ((hasFDerivAt_snd.const_mul (4 / 3)).sub_const (1 / 2))

/-- A product map multiplies the determinant of three vectors by its own. -/
theorem sliceDet_map (A : ℂ →L[ℝ] ℂ) (c : ℝ) (n u v : Slice) :
    sliceDet (A n.1, c * n.2) (A u.1, c * u.2) (A v.1, c * v.2) =
      c * A.det * sliceDet n u v := by
  have hA : ∀ z : ℂ, A z = z.re • A 1 + z.im • A Complex.I := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hdet : A.det = (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI (A : ℂ →ₗ[ℝ] ℂ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    ring
  rw [sliceDet_apply, sliceDet_apply, hdet, hA n.1, hA u.1, hA v.1]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- A shear along a direction of the plane keeps the determinant of three vectors. -/
theorem sliceDet_shear (w : ℂ) (c : ℝ) (n u v : Slice) :
    sliceDet (n.1 + (c * n.2) • w, n.2) (u.1 + (c * u.2) • w, u.2) (v.1 + (c * v.2) • w, v.2) =
      sliceDet n u v := by
  rw [sliceDet_apply, sliceDet_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- In the chart the zeros of `F` are those of the model, and are crossed in the same sense. -/
structure MatchesModel (F : Slice → ℝ) (R : ℝ → ℝ) (τ : ℝ) : Prop where
  /-- The zeros. -/
  zero_iff : ∀ y : Slice, ‖y.1‖ < 1 → y.2 ^ 2 ≤ 1 →
    (F (cutSlice y) = 0 ↔ modelFn R τ y = 0)
  /-- The zeros lie on the two discs or near the tube. -/
  fixed : ∀ y ∈ modelWindow R τ, y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10
  /-- The sense of the crossing. -/
  fderiv_eq : ∀ y ∈ modelWindow R τ, ∃ c : ℝ, 0 < c ∧ ∀ v : Slice,
    fderiv ℝ F (cutSlice y) (fderiv ℝ neckPoint y.1 v.1, 4 / 3 * v.2) =
      c * fderiv ℝ (modelFn R τ) y v

theorem norm_le_of_modelCoord {p : ℂ × ℂ} (h : ‖modelCoord p‖ ≤ 1) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 :=
  (norm_sq_modelCoord p).symm.trans_le (pow_le_one₀ (norm_nonneg _) h)

theorem window_bounds {R : ℝ → ℝ} {τ : ℝ} {y : Slice} (hy : y ∈ modelWindow R τ)
    (hfix : y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10) : ‖y.1‖ < 1 ∧ y.2 ^ 2 ≤ 1 := by
  have h := norm_le_of_modelCoord hy.2
  simp only [lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have := norm_nonneg y.1
  constructor
  · rcases hfix with e | e <;> nlinarith [sq_nonneg y.2]
  · nlinarith

/-- On the fixed part the differential of the bend carries the slice to itself. -/
theorem fderiv_cutBend_lift {y : Slice} (h : y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10) (u : Slice) :
    fderiv ℝ cutBend (lift y) (lift u) = lift
      (u.1 + (64 / 55 * rise (3 / 10) (1 / 2) (‖y.1‖ ^ 2) * y.2 * u.2) • y.1, u.2) := by
  rw [fderiv_cutBend_of_fixed h]
  simp [lift_apply]

/-- The differential of the bend undoes the shift of the rim. -/
theorem fderiv_cutBend_rimShift {y : Slice} (h : y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10)
    (v : Bool → ℂ) {W : ℂ × ℂ}
    (hW : 3 / 10 < ‖y.1‖ ^ 2 → W.2.re = (sideVec v y.2).re) :
    fderiv ℝ cutBend (lift y) (W + rimShift v y) = W := by
  rw [fderiv_cutBend_of_fixed h, rimShift]
  refine Prod.ext ?_ (add_zero _)
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rcases le_or_gt (‖y.1‖ ^ 2) (3 / 10) with hu | hu
  · rw [rise_eq_zero (a := 3 / 10) (w := 1 / 2) (by norm_num) hu]
    simp
  · rw [hW hu, add_assoc, ← add_smul]
    simp

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ} {ε : ℝ}
  {b : Ball (Manifold.Orientation.euclidean 4)} {F : Slice → ℝ} {R : ℝ → ℝ} {τ : ℝ}
  (hb : b.toFun = sheetMap T a.1 a.direction Φ ∘ cutCoord ε ∘ cutBend ∘ modelInv)

include hb

theorem cutBall_apply (p : ℂ × ℂ) :
    b.toFun (modelCoord p) = sheetMap T a.1 a.direction Φ (cutCoord ε (cutBend p)) := by
  rw [hb, comp_apply, comp_apply, comp_apply, modelInv_modelCoord]

/-- **The differential of the ball.** -/
theorem tangentMap_cutBall (hΦ : IsPairChart a Φ) {p : ℂ × ℂ} (hp : ‖(cutBend p).1‖ < 3 / 2)
    (X : ℂ × ℂ) :
    tangentMap (𝓡 4) (𝓡 4) b.toFun
        (⟨modelCoord p, modelCoord X⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T a.1 a.direction Φ)
        ⟨cutCoord ε (cutBend p), (fderiv ℝ neckPoint (cutBend p).1 (fderiv ℝ cutBend p X).1,
          ⟨4 / 3 * (fderiv ℝ cutBend p X).2.re, ε * (fderiv ℝ cutBend p X).2.im⟩)⟩ := by
  set P := cutBend p with hP
  have hdom : cutCoord ε P ∈ radialDomain := by
    obtain ⟨h1, h2⟩ := cutSlice_mem (y := (P.1, 0)) hp
    exact ⟨fun h => by
        change 1 < ‖neckPoint P.1‖ at h1
        rw [show neckPoint P.1 = 0 from h, norm_zero] at h1
        linarith,
      show ‖neckPoint P.1‖ < 2 from lt_trans h2 (by norm_num)⟩
  set M : ℂ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((4 / 3 : ℝ) • Complex.reCLM).prod (ε • Complex.imCLM))
  have hcc : HasFDerivAt (cutCoord ε)
      (((fderiv ℝ neckPoint P.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (M.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) P := by
    refine (((contDiffAt_neckPoint hp).differentiableAt (by simp)).hasFDerivAt.comp _
      hasFDerivAt_fst).prodMk ?_
    exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp _
      (((((Complex.reCLM.hasFDerivAt).comp _ hasFDerivAt_snd).const_mul (4 / 3 : ℝ)).sub_const
        (1 / 2)).prodMk (((Complex.imCLM.hasFDerivAt).comp _ hasFDerivAt_snd).const_mul ε))
  have hS := ((contDiffAt_sheetMap (T := T) (i := a.1) a.direction_eq hΦ.contDiff
    hdom).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt cutBend (fderiv ℝ cutBend p) p :=
    (contDiff_cutBend.differentiable (by simp) p).hasFDerivAt
  have hq : HasFDerivAt (sheetMap T a.1 a.direction Φ ∘ cutCoord ε ∘ cutBend) _
      (modelInv (modelCoord p)) := (modelInv_modelCoord p).symm ▸ hS.comp p (hcc.comp p hB)
  have hd := hq.comp (modelCoord p) modelInv.hasFDerivAt
  refine Bundle.TotalSpace.ext (cutBall_apply hb p) (heq_of_eq ?_)
  show mfderiv (𝓡 4) (𝓡 4) b.toFun (modelCoord p) (modelCoord X) =
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T a.1 a.direction Φ) (cutCoord ε P) _
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv,
    show b.toFun = (sheetMap T a.1 a.direction Φ ∘ cutCoord ε ∘ cutBend) ∘ modelInv from hb,
    hd.fderiv]
  rw [modelInv_modelCoord p]
  show fderiv ℝ (sheetMap T a.1 a.direction Φ) (cutCoord ε P)
    ((fderiv ℝ neckPoint P.1 (fderiv ℝ cutBend p (modelInv (modelCoord X))).1,
      M (fderiv ℝ cutBend p (modelInv (modelCoord X))).2)) = _
  rw [modelInv_modelCoord]
  rfl

/-- A vector of the slice at a fixed point is carried to one of the slice. -/
theorem tangentMap_cutBall_lift (hΦ : IsPairChart a Φ) {y : Slice}
    (hfix : y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10) (hy : ‖y.1‖ < 3 / 2) (u : Slice) :
    tangentMap (𝓡 4) (𝓡 4) b.toFun (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord (liftVec y u)) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T a.1 a.direction Φ)
        (liftVec (cutSlice y) (fderiv ℝ neckPoint y.1
          (u.1 + (64 / 55 * rise (3 / 10) (1 / 2) (‖y.1‖ ^ 2) * y.2 * u.2) • y.1),
            4 / 3 * u.2)) := by
  have e : tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord (liftVec y u) =
      (⟨modelCoord (lift y), modelCoord (lift u)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) := by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord (lift y) (lift u) = _
    rw [mfderiv_eq_fderiv, modelCoord.fderiv]
    rfl
  have hP : cutBend (lift y) = lift y := by rw [cutBend_lift, bendSlice_eq_self hfix]
  rw [e, tangentMap_cutBall hb hΦ (p := lift y) (by rw [hP]; simpa [lift_apply] using hy), hP,
    fderiv_cutBend_lift hfix]
  refine congrArg (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T a.1 a.direction Φ))
    (Bundle.TotalSpace.ext (cutCoord_lift ε y) (heq_of_eq ?_))
  refine Prod.ext (by simp [lift_apply, liftVec]) (Complex.ext ?_ ?_) <;>
    simp [lift_apply, liftVec]

/-- **The ball meets the sheets in the model.** -/
theorem MatchesModel.inter_image (h : MatchesModel F R τ) (hΦ : IsPairChart a Φ)
    (hε : ε ≠ 0) (V : Slice → ℂ × ℂ) :
    (⋃ j, (cutPieces a Φ F V j).points T) ∩ b.image = b.toFun '' modelSheet R τ := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, e, he, rfl⟩
    obtain ⟨p, rfl⟩ : ∃ p, modelCoord p = e := ⟨modelInv e, modelCoord_modelInv e⟩
    have hp := norm_le_of_modelCoord (mem_closedBall_zero_iff.1 he)
    have hP := norm_cutBend_lt hp
    set P := cutBend p with hPdef
    obtain ⟨h1, h2⟩ := cutSlice_mem (y := (P.1, P.2.re))
      (show ‖P.1‖ < 3 / 2 from hP.trans (by norm_num))
    have hdom : cutCoord ε P ∈ radialDomain := ⟨fun h => by
        rw [show (cutSlice (P.1, P.2.re)).1 = (cutCoord ε P).1 from rfl, h, norm_zero] at h1
        linarith, show ‖(cutSlice (P.1, P.2.re)).1‖ < 2 by linarith⟩
    rw [cutBall_apply hb] at hx ⊢
    obtain ⟨_ | c, hj⟩ := mem_iUnion.1 hx
    · obtain ⟨-, ⟨q, hq, rfl⟩, e'⟩ := hj
      have hpq := injOn_sheetMap a.direction_eq hΦ.injective (lift_mem_radialDomain hq) hdom e'
      have him : p.2.im = 0 := by
        have := congrArg (fun z : ℂ × ℂ => z.2.im) hpq
        simp [cutCoord, lift_apply, hPdef, cutBend] at this
        exact this.resolve_left hε
      have hp' : p = lift ((p.1, p.2.re) : Slice) :=
        Prod.ext rfl (Complex.ext (by simp [lift_apply]) (by simp [lift_apply, him]))
      set y : Slice := (p.1, p.2.re) with hy
      have hPy : P = lift (bendSlice y) := by rw [hPdef, hp', cutBend_lift]
      rw [hPy, cutCoord_lift] at hpq
      have hq0 : F (cutSlice (bendSlice y)) = 0 := lift_injective hpq ▸ hq.1
      have hn : ‖modelCoord (lift y)‖ ≤ 1 := hp' ▸ mem_closedBall_zero_iff.1 he
      have hx2 : (bendSlice y).2 ^ 2 ≤ 1 := by
        show p.2.re ^ 2 ≤ 1
        have : p.2.re ^ 2 ≤ ‖p.2‖ ^ 2 := by
          rw [← sq_abs p.2.re]; gcongr; exact Complex.abs_re_le_norm _
        nlinarith [sq_nonneg ‖p.1‖]
      have hyw : y ∈ modelWindow R τ := by
        refine ⟨?_, hn⟩
        rw [← modelFn_bendSlice]
        refine (h.zero_iff _ ?_ hx2).1 hq0
        have := hP
        rw [hPy] at this
        simpa [lift_apply] using this
      refine ⟨_, ⟨_, ⟨y, hyw, rfl⟩, rfl⟩, ?_⟩
      rw [cutBall_apply hb, ← hp', ← hPdef]
    · exact absurd hj (disjoint_left.1 (disjoint_strandPiece (T := T) hΦ c.2 0)
        ⟨_, hdom, rfl⟩)
  · rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hy1, hy2⟩ := window_bounds hy (h.fixed y hy)
    obtain ⟨h1, h2⟩ := cutSlice_mem (y := y) (hy1.trans (by norm_num))
    refine ⟨mem_iUnion.2 ⟨none, ⟨_, ⟨cutSlice y, ⟨(h.zero_iff y hy1 hy2).2 hy.1,
      windowFun_nonneg_iff.2 ⟨h1.le, h2.le⟩⟩, rfl⟩, ?_⟩⟩, _, mem_closedBall_zero_iff.2 hy.2, rfl⟩
    rw [cutBall_apply hb, cutBend_lift, bendSlice_eq_self (h.fixed y hy), cutCoord_lift]
    rfl

/-- **The ball carries the positive bases of the model to those of the sheet.** -/
theorem MatchesModel.map_frames_subset (h : MatchesModel F R τ) (hΦ : IsPairChart a Φ)
    (V : Slice → ℂ × ℂ) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
      modelFrames R τ ⊆ ⋃ j, (cutPieces a Φ F V j).frames T := by
  rintro _ ⟨_, ⟨_, ⟨y, u, v, hy, h0, hu, hv, hpos, rfl⟩, rfl⟩, rfl⟩
  have hfix := h.fixed y hy
  obtain ⟨hyb, hy2⟩ := window_bounds hy hfix
  have hy1 : ‖y.1‖ < 3 / 2 := hyb.trans (by norm_num)
  obtain ⟨h1, h2⟩ := cutSlice_mem hy1
  obtain ⟨c, hc, hd⟩ := h.fderiv_eq y hy
  set A := fderiv ℝ neckPoint y.1
  set γ := 64 / 55 * rise (3 / 10) (1 / 2) (‖y.1‖ ^ 2) * y.2 with hγ
  have hA : 0 < A.det := det_fderiv_neckPoint_pos hy1
  let S : Slice → Slice := fun n => (n.1 + (γ * n.2) • y.1, n.2)
  -- the shear does not change the differential at a zero
  have hshear : ∀ n : Slice,
      fderiv ℝ (modelFn R τ) y (S n) = fderiv ℝ (modelFn R τ) y n := by
    intro n
    rcases le_or_gt (‖y.1‖ ^ 2) (3 / 10) with hu3 | hu3
    · have e : γ = 0 := by
        rw [hγ, rise_eq_zero (a := 3 / 10) (w := 1 / 2) (by norm_num) hu3]; ring
      simp [S, e]
    · have he : modelFn R τ =ᶠ[𝓝 y] fun z => 1 - R (4 * z.2) := by
        filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hu3)] with z hz
        have hz' : 3 / 10 < ‖z.1‖ ^ 2 := hz
        rw [modelFn, capFun, rise_eq_zero (by norm_num) (by linarith)]
        ring
      by_cases hR : DifferentiableAt ℝ (fun z : Slice => 1 - R (4 * z.2)) y
      · have e : S n = n + ((γ * n.2) • y.1, (0 : ℝ)) := Prod.ext rfl (add_zero n.2).symm
        rw [e, map_add, add_eq_left, he.fderiv_eq]
        have hg : HasDerivAt (fun t : ℝ => 1 - R (4 * (y + t • (((γ * n.2) • y.1,
            (0 : ℝ)) : Slice)).2)) 0 0 := by
          simpa using hasDerivAt_const (0 : ℝ) (1 - R (4 * y.2))
        exact ((hR.hasFDerivAt.hasLineDerivAt _).unique hg)
      · rw [he.fderiv_eq, fderiv_zero_of_not_differentiableAt hR]
        rfl
  refine mem_iUnion.2 ⟨none, _, ⟨cutSlice y, (A (S u).1, 4 / 3 * (S u).2),
    (A (S v).1, 4 / 3 * (S v).2),
    ⟨(h.zero_iff y hyb hy2).2 h0, windowFun_nonneg_iff.2 ⟨h1.le, h2.le⟩⟩,
    (h.zero_iff y hyb hy2).2 h0, show fderiv ℝ F _ _ = 0 by rw [hd, hshear, hu, mul_zero],
    show fderiv ℝ F _ _ = 0 by rw [hd, hshear, hv, mul_zero], fun n hn => ?_, rfl⟩, ?_⟩
  · set Ae := A.toContinuousLinearEquivOfDetNeZero hA.ne'
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Slice, ((A (S n₀).1, 4 / 3 * (S n₀).2) : Slice) = n :=
      ⟨(Ae.symm n.1 - (γ * (3 / 4 * n.2)) • y.1, 3 / 4 * n.2),
        Prod.ext (by simp only [S, sub_add_cancel]; exact Ae.apply_symm_apply n.1)
          (show 4 / 3 * (3 / 4 * n.2) = n.2 by ring)⟩
    change 0 < fderiv ℝ F _ _ at hn
    rw [← hn₀, hd, hshear] at hn
    rw [← hn₀, sliceDet_map, sliceDet_shear]
    exact mul_pos (mul_pos (by norm_num) hA) (hpos n₀ (pos_of_mul_pos_right hn hc.le))
  · exact Prod.ext (tangentMap_cutBall_lift hb hΦ hfix hy1 u).symm
      (tangentMap_cutBall_lift hb hΦ hfix hy1 v).symm

/-- **The ball carries matching fields.** -/
theorem map_normal_subset (hΦ : IsPairChart a Φ) {S : Set Slice}
    (hfix : ∀ y ∈ S, y.2 ^ 2 = 9 / 64 ∨ ‖y.1‖ ^ 2 ≤ 3 / 10)
    (hS : ∀ y ∈ S, ‖y.1‖ < 1 ∧ F (cutSlice y) = 0) (V W : Slice → ℂ × ℂ)
    (hVW : ∀ y ∈ S, V (cutSlice y) =
      (fderiv ℝ neckPoint y.1 (fderiv ℝ cutBend (lift y) (W y)).1,
        ⟨4 / 3 * (fderiv ℝ cutBend (lift y) (W y)).2.re,
          ε * (fderiv ℝ cutBend (lift y) (W y)).2.im⟩)) :
    tangentMap (𝓡 4) (𝓡 4) b.toFun '' ((fun y => (⟨modelCoord (lift y), modelCoord (W y)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' S) ⊆
      ⋃ j, (cutPieces a Φ F V j).normal T := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨hn, h0⟩ := hS y hy
  have hy1 : ‖y.1‖ < 3 / 2 := hn.trans (by norm_num)
  have hP : cutBend (lift y) = lift y := by rw [cutBend_lift, bendSlice_eq_self (hfix y hy)]
  obtain ⟨h1, h2⟩ := cutSlice_mem hy1
  refine mem_iUnion.2 ⟨none, cutSlice y, ⟨h0, windowFun_nonneg_iff.2 ⟨h1.le, h2.le⟩⟩, ?_⟩
  rw [tangentMap_cutBall hb hΦ (p := lift y) (by rw [hP]; simpa [lift_apply] using hy1), hP]
  refine congrArg (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T a.1 a.direction Φ))
    (Bundle.TotalSpace.ext (cutCoord_lift ε y).symm (heq_of_eq ?_))
  exact hVW y hy

end Lasagna.TwistModel

end
