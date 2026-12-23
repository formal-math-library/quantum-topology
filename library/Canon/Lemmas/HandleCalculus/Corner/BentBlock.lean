/-
The closing of a half space onto the block bent along a regular level.
-/
import Canon.Lemmas.HandleCalculus.Corner.BandMap
import Canon.Lemmas.HandleCalculus.Corner.GraphTurn
import Canon.Lemmas.HandleCalculus.Corner.LevelBand
import Canon.Lemmas.HandleCalculus.Corner.SectorTube
import Canon.Lemmas.HandleCalculus.Corner.TiltedGraph
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Trisection
import Canon.Lemmas.HandleCalculus.Trisection.Rigidity
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The bent block closed from the half space

For a function `G` which is the last coordinate outside a ball and regular on its zero level, a
homeomorphism of four-space with compact support carries the block `[4π/3, 2π]` to the middle
block of `G`.  After the closing of the half space it is a local diffeomorphism off the new surface,
along which it is the closing of the straight angle; on the hyperplane it carries the side of the
first block to the negative side of `G` in a changed third coordinate.

## Main definitions and results

* `HandleCalculus.closeBlock`: the closing of the half space up to a radius, on four-space.
* `HandleCalculus.exists_bentHomeomorph`: the homeomorphism.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold Real

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The closing of the half space to the block `2` up to the radius `exp a`, on four-space. -/
def closeBlock (a : ℝ) (x : E4) : E4 :=
  splitPlane.symm ((splitPlane x).1, (closeFamily a).bendPlane (splitPlane x).2)

theorem closeBlock_eq_bandMap (a : ℝ) : closeBlock a =
    bandMap (fun q => q 2) (fun s q => q + s • EuclideanSpace.single 2 1) (closeFamily a) :=
  funext fun x => (bandMap_translation _ x).symm

theorem norm_sq_splitPlane (x : E4) :
    ‖x‖ ^ 2 = ‖(splitPlane x).1‖ ^ 2 + ‖(splitPlane x).2‖ ^ 2 := by
  simp [splitPlane, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four, add_assoc]

theorem norm_splitPlane_snd_le (x : E4) : ‖(splitPlane x).2‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by rw [norm_sq_splitPlane x]; nlinarith [sq_nonneg ‖(splitPlane x).1‖])
    (norm_nonneg x)

theorem norm_closeBlock (a : ℝ) (x : E4) : ‖closeBlock a x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_splitPlane, norm_sq_splitPlane x, closeBlock,
    ContinuousLinearEquiv.apply_symm_apply, AngleFamily.norm_bendPlane]

/-- Up to the radius the closing is the corner map. -/
theorem closeBlock_eq_cornerMap {a : ℝ} {x : E4} (hx : ‖x‖ ≤ Real.exp a) (h3 : 0 ≤ x 3) :
    closeBlock a x = cornerMap 2 x := by
  set z : ℂ := ⟨x 2, x 3⟩ with hz
  have hθ : z.arg ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.2 h3, Complex.arg_le_pi _⟩
  have hw : (splitPlane x).2 = Trisection.polar ‖z‖ z.arg := by
    ext i
    fin_cases i <;> simp [splitPlane, Trisection.polar, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg, hz]
  have hn : ‖z‖ ≤ Real.exp a := by
    refine le_trans (le_of_eq ?_) ((norm_splitPlane_snd_le x).trans hx)
    rw [hw, norm_polar (norm_nonneg z)]
  rw [closeBlock, hw, bendPlane_closeFamily_polar (norm_nonneg z) hn hθ]
  ext i
  fin_cases i <;> simp [splitPlane, Trisection.polar, cornerMap, hz] <;> left <;> ring_nf

theorem bendPlane_closeFamily_eq_self (a : ℝ) {w : E2} (hw : Real.exp (a + 1) ≤ ‖w‖) :
    (closeFamily a).bendPlane w = w := by
  obtain ⟨θ, -, e⟩ := exists_eq_polar w 0
  rw [e, AngleFamily.bendPlane_polar _ (norm_nonneg w), closeFamily, AngleFamily.ofProfile_of_ge]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hw)).2 hw

/-- On the line the closing goes to the first ray exactly from the non-negative half. -/
theorem bendPlane_closeFamily_line {a x : ℝ} (hx : |x| ≤ Real.exp a) :
    (closeFamily a).bendPlane !₂[x, 0] ∈ Trisection.sector 1 ↔ 0 ≤ x := by
  have hπ := Real.pi_pos
  rcases le_or_gt 0 x with h | h
  · refine iff_of_true ?_ h
    rw [show (!₂[x, 0] : E2) = Trisection.polar |x| 0 by
        ext i; fin_cases i <;> simp [Trisection.polar, abs_of_nonneg h],
      bendPlane_closeFamily_polar (abs_nonneg x) hx ⟨le_rfl, hπ.le⟩]
    exact ⟨|x|, _, abs_nonneg x, by norm_num; linarith, by norm_num; linarith, rfl⟩
  · refine iff_of_false ?_ h.not_ge
    rw [show (!₂[x, 0] : E2) = Trisection.polar |x| π by
        ext i; fin_cases i <;> simp [Trisection.polar, abs_of_neg h],
      bendPlane_closeFamily_polar (abs_nonneg x) hx ⟨hπ.le, le_rfl⟩]
    rintro ⟨r, θ, hr, h1, h2, e⟩
    norm_num at h1 h2
    have he := congrArg (fun v : E2 => v 0) e
    simp only [Trisection.polar, Matrix.cons_val_zero, abs_of_neg h,
      show (4 * π / 3 + 2 * π / 3 : ℝ) = 2 * π by ring, Real.cos_two_pi] at he
    have := mul_nonpos_of_nonneg_of_nonpos hr
      (Real.cos_nonpos_of_pi_div_two_le_of_le (x := θ) (by linarith) (by linarith))
    linarith

/-- The composite with a shrinking is an open embedding, when the shrunk space is in the
source. -/
theorem isOpenEmbedding_comp_shrink (P : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞) {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : ball 0 ρ ⊆ P.source) :
    IsOpenEmbedding (P ∘ shrink ρ) ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (P ∘ shrink ρ) := by
  have hmem : ∀ x, shrink ρ x ∈ P.source := fun x =>
    hsub (mem_ball_zero_iff.2 (norm_shrink_lt hρ x))
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (P ∘ shrink ρ) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 4) E4 (isLocalDiffeomorph_shrink hρ x)
      ⟨P, hmem x, fun _ _ => rfl⟩
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hl.isLocalHomeomorph.continuous
    (fun x y hxy => (isOpenEmbedding_shrink hρ).injective
      (P.toPartialEquiv.injOn (hmem x) (hmem y) hxy)) hl.isLocalHomeomorph.isOpenMap, hl⟩

/-- The coordinates of a point near a regular point of the level, with the flow as the last. -/
theorem exists_levelChart {G : E3 → ℝ} {Φ : ℝ → E3 → E3} {δ : ℝ} (h : IsBand G Φ δ) {q : E3}
    (hq : G q = 0) (hreg : fderiv ℝ G q ≠ 0) :
    ∃ P : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞, q ∈ P.source ∧ P q = 0 ∧
      (∀ x ∈ P.source, P x 2 = G x) ∧
      ∀ s, ∀ x ∈ P.source, Φ s x ∈ P.source → |G x| ≤ δ → |G x + s| ≤ δ →
        P (Φ s x) = P x + s • EuclideanSpace.single 2 1 := by
  obtain ⟨i, hi⟩ : ∃ i, fderiv ℝ G q (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra! hall
    refine hreg (ContinuousLinearMap.ext fun v => ?_)
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [hall]
  set ψ : E3 → E3 := fun x => !₂[Φ (-G x) x (i + 1) - q (i + 1), Φ (-G x) x (i + 2) - q (i + 2),
    G x] with hψ
  have hproj : ∀ j : Fin 3, ContDiff ℝ ∞ fun x => Φ (-G x) x j := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.comp
      (h.contDiff_flow.comp (h.contDiff.neg.prodMk contDiff_id))
  have hψs : ContDiff ℝ ∞ ψ := contDiff_piLp' 2 fun j => by
    fin_cases j
    exacts [(hproj _).sub contDiff_const, (hproj _).sub contDiff_const, h.contDiff]
  -- the derivative is injective
  have hinj : Injective (fderiv ℝ ψ q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hψd := (hψs.differentiable (by simp) q).hasFDerivAt
    have hcomp : ∀ j, fderiv ℝ (fun x => ψ x j) q v = 0 := fun j => by
      have := ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp q hψd).fderiv
      rw [show (fun x => ψ x j) = (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) ∘ ψ from rfl, this]
      simp [hv]
    have hG : fderiv ℝ G q v = 0 := by simpa [hψ] using hcomp 2
    have hflow : ∀ j, fderiv ℝ (fun x => Φ (-G x) x j) q v = v j := fun j => by
      have hJ := (h.contDiff_flow.differentiable (by simp) ((0 : ℝ), q)).hasFDerivAt
      have hc : HasFDerivAt (fun x => Φ (-G x) x)
          ((fderiv ℝ (fun p : ℝ × E3 => Φ p.1 p.2) (0, q)).comp
            ((-fderiv ℝ G q).prod (ContinuousLinearMap.id ℝ E3))) q :=
        HasFDerivAt.comp (g := fun p : ℝ × E3 => Φ p.1 p.2) (f := fun x => (-G x, x)) q
          (by rw [hq, neg_zero]; exact hJ)
          ((h.contDiff.differentiable (by simp) q).hasFDerivAt.neg.prodMk (hasFDerivAt_id q))
      have h0 : HasFDerivAt (fun x => Φ 0 x)
          ((fderiv ℝ (fun p : ℝ × E3 => Φ p.1 p.2) (0, q)).comp
            (ContinuousLinearMap.inr ℝ ℝ E3)) q :=
        hJ.comp q ((hasFDerivAt_const (0 : ℝ) q).prodMk (hasFDerivAt_id q))
      rw [show (fun x => Φ 0 x) = id from funext h.map_zero] at h0
      have he := congrArg (fun L : E3 →L[ℝ] E3 => L v) (h0.unique (hasFDerivAt_id q))
      have := (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp q hc)).fderiv
      rw [show (fun x => Φ (-G x) x j) = (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) ∘
        fun x => Φ (-G x) x from rfl, this]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        neg_apply, hG, neg_zero]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at he
      simpa using congrArg (fun u : E3 => u j) he
    have h1 : v (i + 1) = 0 := by simpa [hψ, fderiv_sub_const, hflow] using hcomp 0
    have h2 : v (i + 2) = 0 := by simpa [hψ, fderiv_sub_const, hflow] using hcomp 1
    have hvi : v = v i • EuclideanSpace.single i 1 := by
      ext j
      have : j = i ∨ j = i + 1 ∨ j = i + 2 :=
        (by decide : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j
      have h12 : i + 1 ≠ i ∧ i + 2 ≠ i := (by decide : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i) i
      rcases this with rfl | rfl | rfl <;> simp [h1, h2, h12.1, h12.2]
    rw [hvi, map_smul, smul_eq_mul] at hG
    rw [hvi, (mul_eq_zero.1 hG).resolve_right hi, zero_smul]
  have hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) ψ q) := by
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ q).toLinearMap) hinj⟩
  obtain ⟨P, hqP, hP⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 3) (x := q))
    (Eventually.of_forall fun x => hψs.contMDiff x) hbij
  refine ⟨P, hqP, ?_, fun x hx => ?_, fun s x hx hx' hG hs => ?_⟩
  · rw [← hP hqP]
    ext j
    fin_cases j <;> simp [hψ, hq, h.map_zero]
  · rw [← hP hx]
    simp [hψ]
  · rw [← hP hx, ← hP hx']
    have hback : Φ (-G (Φ s x)) (Φ s x) = Φ (-G x) x := by
      rw [h.apply_flow s x hG hs, ← h.map_add]
      congr 1
      ring
    simp only [hψ]
    rw [hback, h.apply_flow s x hG hs]
    ext j
    fin_cases j <;> simp

/-- The turn of the half space on four-space. -/
def turnBlock (ε a : ℝ) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 where
  toFun y := splitPlane.symm ((splitPlane y).1, graphTurnDiffeo ε a (splitPlane y).2)
  invFun y := splitPlane.symm ((splitPlane y).1, (graphTurnDiffeo ε a).symm (splitPlane y).2)
  left_inv y := by
    simp only [ContinuousLinearEquiv.apply_symm_apply, Diffeomorph.symm_apply_apply]
    exact splitPlane.symm_apply_apply y
  right_inv y := by
    simp only [ContinuousLinearEquiv.apply_symm_apply, Diffeomorph.apply_symm_apply]
    exact splitPlane.symm_apply_apply y
  contMDiff_toFun := (splitPlane.symm.contDiff.comp (splitPlane.contDiff.fst.prodMk
    ((graphTurnDiffeo ε a).contMDiff.contDiff.comp splitPlane.contDiff.snd))).contMDiff
  contMDiff_invFun := (splitPlane.symm.contDiff.comp (splitPlane.contDiff.fst.prodMk
    ((graphTurnDiffeo ε a).symm.contMDiff.contDiff.comp splitPlane.contDiff.snd))).contMDiff

theorem splitPlane_turnBlock (ε a : ℝ) (y : E4) :
    splitPlane (turnBlock ε a y) = ((splitPlane y).1, (graphTurn ε a).bendPlane (splitPlane y).2) :=
  splitPlane.apply_symm_apply _

theorem turnBlock_zero (ε a : ℝ) : turnBlock ε a 0 = 0 := by
  refine splitPlane.injective ((splitPlane_turnBlock ε a 0).trans ?_)
  simp only [map_zero]
  exact Prod.ext rfl (norm_eq_zero.1 (by simp [AngleFamily.norm_bendPlane]))

/-- The sharpening of the turned half space is the closing. -/
theorem bandMap_turnBlock (ε a : ℝ) (y : E4) :
    bandMap (fun q => q 2) (fun s q => q + s • EuclideanSpace.single 2 1) (sharpenFamily ε a)
      (turnBlock ε a y) = closeBlock a y := by
  rw [bandMap_translation, splitPlane_turnBlock, bendPlane_sharpenFamily_graphTurn]
  rfl

/-- **The shift.**  A diffeomorphism of four-space which moves only the last coordinate carries the
region under `τ` of the third coordinate to the region under `τ` of `G`. -/
theorem exists_shiftDiffeo {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {R : ℝ} (hout : ∀ q, R ≤ ‖q‖ → G q = q 2) :
    ∃ (Θ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4) (T : ℝ),
      (∀ x, (spaceSplit (Θ x)).1 = (spaceSplit x).1) ∧
      (∀ x, Θ x 3 ≤ τ (G (spaceSplit x).1) ↔ x 3 ≤ τ (x 2)) ∧
      (∀ x, x 3 = τ (x 2) → Θ x 3 = τ (G (spaceSplit x).1)) ∧
      (∀ x, R ≤ ‖(spaceSplit x).1‖ → Θ x = x) ∧ ∀ x, T ≤ |x 3| → Θ x = x := by
  set q₂ : E3 → ℝ := fun q => q 2
  have hq₂ : ContDiff ℝ ∞ q₂ := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  set d : E3 → ℝ := fun q => τ (G q) - τ (q₂ q)
  have hd0 : ∀ q, R ≤ ‖q‖ → d q = 0 := fun q hq => by simp [d, q₂, hout q hq]
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    (((hτ.continuous.comp hG.continuous).abs.add
      (hτ.continuous.comp hq₂.continuous).abs).continuousOn)
  obtain ⟨S, I, T, hSs, hIs, hIS, hSI, hSmono, hShift, hSfar, hS0⟩ := exists_shift A A
  have hds : ContDiff ℝ ∞ fun x : E4 => d (spaceSplit x).1 :=
    ((hτ.comp hG).sub (hτ.comp hq₂)).comp spaceSplit.contDiff.fst
  have hx3 : ContDiff ℝ ∞ fun x : E4 => x 3 :=
    (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contDiff
  have h3 : ∀ p : E3 × ℝ, spaceSplit.symm p 3 = p.2 := fun p => by
    simp [spaceSplit_symm_apply]
  let Θ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := fun x => spaceSplit.symm ((spaceSplit x).1, S (d (spaceSplit x).1, x 3))
      invFun := fun x => spaceSplit.symm ((spaceSplit x).1, I (d (spaceSplit x).1, x 3))
      left_inv := fun x => by
        simp only [ContinuousLinearEquiv.apply_symm_apply, h3, hIS]
        exact spaceSplit.symm_apply_apply x
      right_inv := fun x => by
        simp only [ContinuousLinearEquiv.apply_symm_apply, h3, hSI]
        exact spaceSplit.symm_apply_apply x
      contMDiff_toFun := (spaceSplit.symm.contDiff.comp (spaceSplit.contDiff.fst.prodMk
        (hSs.comp (hds.prodMk hx3)))).contMDiff
      contMDiff_invFun := (spaceSplit.symm.contDiff.comp (spaceSplit.contDiff.fst.prodMk
        (hIs.comp (hds.prodMk hx3)))).contMDiff }
  have hΘ3 : ∀ x, Θ x 3 = S (d (spaceSplit x).1, x 3) := fun x => h3 _
  have hΘid : ∀ x, S (d (spaceSplit x).1, x 3) = x 3 → Θ x = x := fun x e => by
    show spaceSplit.symm ((spaceSplit x).1, S (d (spaceSplit x).1, x 3)) = x
    rw [e]
    exact spaceSplit.symm_apply_apply x
  have hΘτ : ∀ q, S (d q, τ (q₂ q)) = τ (G q) := fun q => by
    rcases le_or_gt R ‖q‖ with hq | hq
    · simp [hd0 q hq, hS0, q₂, hout q hq]
    · have h := hA q (mem_closedBall_zero_iff.2 hq.le)
      simp only [Real.norm_eq_abs, Pi.add_apply, comp_apply] at h
      rw [abs_of_nonneg (by positivity)] at h
      rw [hShift _ _ (by linarith [abs_nonneg (τ (G q))]) ((abs_sub _ _).trans h)]
      show τ (q₂ q) + (τ (G q) - τ (q₂ q)) = τ (G q)
      ring
  have e2 : ∀ x : E4, q₂ (spaceSplit x).1 = x 2 := fun _ => rfl
  refine ⟨Θ, T, fun x => show (spaceSplit (spaceSplit.symm _)).1 = _ by
    rw [ContinuousLinearEquiv.apply_symm_apply], fun x => ?_,
    fun x hx => ?_, fun x hx => hΘid x (by rw [hd0 _ hx, hS0]),
    fun x hx => hΘid x (hSfar _ _ hx)⟩
  · rw [hΘ3, ← hΘτ, e2]
    exact (hSmono _).le_iff_le
  · rw [hΘ3, hx, ← e2, hΘτ]

/-- The third coordinate of the turned line. -/
def lineCoord (ε a u : ℝ) : ℝ := graphTurnDiffeo ε a !₂[u, 0] 0

theorem contDiff_lineCoord (ε a : ℝ) : ContDiff ℝ ∞ (lineCoord ε a) :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.comp
    ((graphTurnDiffeo ε a).contMDiff.contDiff.comp (contDiff_piLp' 2 fun i => by
      fin_cases i <;> simp <;> fun_prop))

theorem lineCoord_zero (ε a : ℝ) : lineCoord ε a 0 = 0 := by
  have h0 : graphTurnDiffeo ε a (!₂[(0 : ℝ), 0] : E2) = 0 := by
    rw [coe_graphTurnDiffeo, ← norm_eq_zero, AngleFamily.norm_bendPlane, norm_eq_zero]
    ext i; fin_cases i <;> simp
  simp [lineCoord, h0]

/-- The turned line up to the radius `exp a`: on the tilted graph, its third coordinate falling,
at least half as fast as the parameter. -/
theorem lineCoord_spec {ε a u : ℝ} (hε : 0 < ε) {τ : ℝ → ℝ}
    (hτ : ∀ w : E2, ε * graphFun (upright 2 w 0 / ε) = upright 2 w 1 ↔ w 1 = τ (w 0))
    (hτsign : ∀ w : E2, w 1 = τ (w 0) → (0 < upright 2 w 0 ↔ w 0 < 0)) (hu : |u| ≤ Real.exp a) :
    (graphTurn ε a).bendPlane !₂[u, 0] 1 = τ (lineCoord ε a u) ∧
      (lineCoord ε a u < 0 ↔ 0 < u) ∧ |u| / 2 ≤ |lineCoord ε a u| := by
  set w := (graphTurn ε a).bendPlane !₂[u, 0] with hw
  obtain ⟨h0, -, h2⟩ := upright_graphTurn_line hε hu
  have hlam : lineCoord ε a u = w 0 := rfl
  have hw1 : w 1 = τ (w 0) := (hτ w).1 h2
  refine ⟨hw1, ?_, ?_⟩
  · rw [hlam, ← hτsign w hw1]
    exact h0
  · rw [hlam]
    have hn : upright 2 w 0 ^ 2 + upright 2 w 1 ^ 2 = u ^ 2 := by
      have : ‖upright 2 w‖ ^ 2 = u ^ 2 := by
        rw [norm_upright, hw, AngleFamily.norm_bendPlane, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_two]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this
    obtain ⟨e0, e1⟩ := upright_two w
    have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hq : 0 < √3 := by positivity
    have hwU : w 0 = -(√3 / 2) * upright 2 w 0 + upright 2 w 1 / 2 := by
      rw [e0, e1]; linear_combination (-(w 0) / 4) * hsq
    have hU1 : 0 ≤ upright 2 w 1 ∧ √3 * upright 2 w 1 ≤ |upright 2 w 0| := by
      rw [← h2]
      refine ⟨mul_nonneg hε.le (graphFun_nonneg _), ?_⟩
      have := mul_le_mul_of_nonneg_left (sqrt_three_mul_graphFun_le (upright 2 w 0 / ε)) hε.le
      rw [abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne'] at this
      linarith
    obtain ⟨hv0, hv1⟩ := hU1
    set U := upright 2 w 0
    set V := upright 2 w 1
    have key : |U| ≤ √3 * |w 0| := by
      rw [hwU]
      rcases abs_cases U with ⟨eU, -⟩ | ⟨eU, -⟩ <;> rw [eU] at hv1 ⊢ <;>
        nlinarith [abs_nonneg (-(√3 / 2) * U + V / 2), le_abs_self (-(√3 / 2) * U + V / 2),
          neg_abs_le (-(√3 / 2) * U + V / 2)]
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [div_pow, sq_abs, ← hn]
    have hk := mul_self_le_mul_self (abs_nonneg U) key
    have hv := mul_self_le_mul_self (mul_nonneg hq.le hv0) hv1
    rw [mul_mul_mul_comm, hsq, abs_mul_abs_self] at hk hv
    nlinarith

/-- The parameter of the turned line is regular. -/
theorem deriv_lineCoord_ne_zero {ε a u : ℝ} (hε : 0 < ε) {τ : ℝ → ℝ} (hτs : ContDiff ℝ ∞ τ)
    (hτ : ∀ w : E2, ε * graphFun (upright 2 w 0 / ε) = upright 2 w 1 ↔ w 1 = τ (w 0))
    (hτsign : ∀ w : E2, w 1 = τ (w 0) → (0 < upright 2 w 0 ↔ w 0 < 0)) (hu : |u| < Real.exp a) :
    deriv (lineCoord ε a) u ≠ 0 := by
  intro h0
  set e : E2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ E2 := graphTurnDiffeo ε a
  set γ : ℝ → E2 := fun u => e !₂[u, 0]
  have hline : HasDerivAt (fun u : ℝ => (!₂[u, 0] : E2)) (EuclideanSpace.single 0 1) u := by
    have hl := (hasDerivAt_id u).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [one_smul] at hl
    refine hl.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    ext i; fin_cases i <;> simp
  have hγ := (e.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hline
  set v := fderiv ℝ e !₂[u, 0] (EuclideanSpace.single 0 1)
  have hγ : HasDerivAt γ v u := hγ
  have hi : ∀ i, HasDerivAt (fun u => γ u i) (v i) u := fun i =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hγ
  have hv0 : v 0 = 0 := (hi 0).deriv.symm.trans h0
  have hv1 : v 1 = 0 := by
    refine (hi 1).unique ?_
    have := ((hτs.differentiable (by simp) _).hasDerivAt.comp u (hi 0))
    rw [hv0, mul_zero] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto u).eventually (eventually_lt_nhds hu)] with x hx
    exact (lineCoord_spec hε hτ hτsign hx.le).1
  have hv : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1]
  have hback := (e.symm.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    u hγ
  rw [hv, map_zero] at hback
  have := (hline.congr_of_eventuallyEq (Eventually.of_forall fun x =>
    e.symm_apply_apply !₂[x, 0])).unique hback
  simp at this

/-- **The corner along the new surface.** -/
theorem exists_bentCorner {G : E3 → ℝ} {Φ : ℝ → E3 → E3} {δ ε a : ℝ} (hband : IsBand G Φ δ)
    (hδ : 0 < δ) (hδa : δ ≤ Real.exp a)
    (Ψ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4) {y : E4}
    (hy : ‖y‖ < Real.exp a) (hy0 : levelCoord G (Ψ y) = 0)
    (hreg : fderiv ℝ G (spaceSplit (Ψ y)).1 ≠ 0)
    (hmem : ∀ x : E4, ‖x‖ ≤ Real.exp a →
      (0 ≤ x 3 ↔ (sharpenFamily ε a).bendPlane (levelCoord G (Ψ x)) ∈ Trisection.sector 2))
    {O : Set E4} (hO : O ∈ 𝓝 y) :
    ∃ b φ : E4 → E4, IsOpenEmbedding b ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ b ∧
      b 0 = y ∧ range b ⊆ O ∧ b ⁻¹' {x | 0 ≤ x 3} = {x : E4 | 0 ≤ x 3} ∧
      IsOpenEmbedding φ ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ ∧
      (∀ c, φ ⁻¹' bentBlock G c = sectorBlock c) ∧
      ∀ x : E4, 0 ≤ x 3 →
        bandMap G Φ (sharpenFamily ε a) (Ψ (b x)) = φ (cornerMap 1 x) := by
  set β := sharpenFamily ε a
  have hq0 : G (spaceSplit (Ψ y)).1 = 0 := congrArg (fun v : E2 => v 0) hy0
  have ht0 : Ψ y 3 = 0 := congrArg (fun v : E2 => v 1) hy0
  obtain ⟨P, hqP, hP0, hP2, hPΦ⟩ := exists_levelChart hband hq0 hreg
  have hx3 : ContDiff ℝ ∞ fun x : E4 => x 3 :=
    (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contDiff
  have h3 : ∀ p : E3 × ℝ, spaceSplit.symm p 3 = p.2 := fun p => by simp [spaceSplit_symm_apply]
  let J : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
    { toFun := fun x => spaceSplit.symm (P.symm (spaceSplit x).1, x 3)
      invFun := fun x => spaceSplit.symm (P (spaceSplit x).1, x 3)
      source := {x | (spaceSplit x).1 ∈ P.target}
      target := {x | (spaceSplit x).1 ∈ P.source}
      map_source' := fun x hx => by
        show (spaceSplit (spaceSplit.symm _)).1 ∈ P.source
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact P.map_target hx
      map_target' := fun x hx => by
        show (spaceSplit (spaceSplit.symm _)).1 ∈ P.target
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact P.map_source hx
      left_inv' := fun x hx => by
        simp only [ContinuousLinearEquiv.apply_symm_apply, h3]
        exact (congrArg (fun v => spaceSplit.symm (v, x 3)) (P.right_inv hx)).trans
          (spaceSplit.symm_apply_apply x)
      right_inv' := fun x hx => by
        simp only [ContinuousLinearEquiv.apply_symm_apply, h3]
        exact (congrArg (fun v => spaceSplit.symm (v, x 3)) (P.left_inv hx)).trans
          (spaceSplit.symm_apply_apply x)
      open_source := P.open_target.preimage spaceSplit.continuous.fst
      open_target := P.open_source.preimage spaceSplit.continuous.fst
      contMDiffOn_toFun := (spaceSplit.symm.contDiff.comp_contDiffOn
        ((P.contMDiffOn_invFun.contDiffOn.comp spaceSplit.contDiff.fst.contDiffOn
          fun x hx => hx).prodMk hx3.contDiffOn)).contMDiffOn
      contMDiffOn_invFun := (spaceSplit.symm.contDiff.comp_contDiffOn
        ((P.contMDiffOn_toFun.contDiffOn.comp spaceSplit.contDiff.fst.contDiffOn
          fun x hx => hx).prodMk hx3.contDiffOn)).contMDiffOn }
  have hJ : ∀ x, J x = spaceSplit.symm (P.symm (spaceSplit x).1, x 3) := fun _ => rfl
  have hJlev : ∀ x ∈ J.source, levelCoord G (J x) = (splitPlane x).2 := fun x hx => by
    have h2 : (spaceSplit x).1 2 = G (P.symm (spaceSplit x).1) :=
      (congrArg (fun v : E3 => v 2) (P.right_inv hx)).symm.trans (hP2 _ (P.map_target hx))
    rw [levelCoord, hJ, h3, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only
    rw [← h2]
    ext i
    fin_cases i <;> rfl
  let A₁ := (turnBlock ε a).toPartialDiffeomorph.trans (J.trans Ψ.symm.toPartialDiffeomorph)
  let A₂ := thirdTurn.toDiffeomorph.toPartialDiffeomorph.trans J
  have hJ0 : (0 : E4) ∈ J.source := by
    show (spaceSplit (0 : E4)).1 ∈ P.target
    rw [map_zero, Prod.fst_zero, ← hP0]
    exact P.map_source hqP
  have hJ00 : J 0 = Ψ y := by
    rw [hJ, map_zero, Prod.fst_zero, ← hP0]
    refine (congrArg (fun v => spaceSplit.symm (v, (0 : E4) 3)) (P.left_inv hqP)).trans ?_
    rw [show (0 : E4) 3 = Ψ y 3 by rw [ht0]; rfl]
    exact spaceSplit.symm_apply_apply _
  have hA0 : A₁ 0 = y := by
    show Ψ.symm (J (turnBlock ε a 0)) = y
    rw [turnBlock_zero, hJ00, Diffeomorph.symm_apply_apply]
  have hA₁ : ∀ η, A₁ η = Ψ.symm (J (turnBlock ε a η)) := fun _ => rfl
  -- a small radius
  have h1 : ∀ᶠ η in 𝓝 (0 : E4), turnBlock ε a η ∈ J.source :=
    ((turnBlock ε a).contMDiff.continuous.tendsto' 0 0 (turnBlock_zero ε a)).eventually
      (J.open_source.eventually_mem hJ0)
  have h2 : ∀ᶠ η in 𝓝 (0 : E4), thirdTurn η ∈ J.source :=
    (thirdTurn.continuous.tendsto' 0 0 (map_zero thirdTurn)).eventually
      (J.open_source.eventually_mem hJ0)
  have hJc : ContinuousAt (fun η => J (turnBlock ε a η)) 0 :=
    (J.contMDiffOn_toFun.continuousOn.continuousAt
      (J.open_source.mem_nhds (by rw [turnBlock_zero]; exact hJ0))).comp
      (turnBlock ε a).contMDiff.continuous.continuousAt
  have h4 : ∀ᶠ η in 𝓝 (0 : E4), A₁ η ∈ O ∩ ball 0 (Real.exp a) :=
    (Ψ.symm.contMDiff.continuous.continuousAt.comp hJc).eventually_mem
      (by rw [comp_apply, ← hA₁, hA0]; exact inter_mem hO (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hy)))
  have h5 : ∀ᶠ η in 𝓝 (0 : E4), ‖η‖ < δ :=
    (continuous_norm.tendsto' (0 : E4) 0 norm_zero).eventually (eventually_lt_nhds hδ)
  have h6 : ∀ᶠ η in 𝓝 (0 : E4),
      (spaceSplit (bandMap G Φ β (J (turnBlock ε a η)))).1 ∈ P.source :=
    ((spaceSplit.continuous.fst.comp (hband.continuous_bandMap β)).continuousAt.comp
      hJc).eventually_mem (by
      rw [comp_apply, comp_apply, turnBlock_zero, hJ00, hband.bandMap_eq_self (by
        rw [hy0, ← norm_eq_zero, AngleFamily.norm_bendPlane, norm_zero])]
      exact P.open_source.mem_nhds hqP)
  obtain ⟨r, hr, hrS⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and (h2.and (h4.and (h5.and h6))))
  obtain ⟨hb, hbl⟩ := isOpenEmbedding_comp_shrink A₁ hr fun η hη =>
    ⟨mem_univ _, (hrS η hη).1, mem_univ _⟩
  obtain ⟨hφ, hφl⟩ := isOpenEmbedding_comp_shrink A₂ hr fun η hη => ⟨mem_univ _, (hrS η hη).2.1⟩
  have hS : ∀ x : E4, ∃ t : ℝ, 0 < t ∧ shrink r x = t • x ∧ _ := fun x =>
    ⟨r * (√(1 + ‖x‖ ^ 2))⁻¹, by positivity, rfl,
      hrS _ (mem_ball_zero_iff.2 (norm_shrink_lt hr x))⟩
  have hlevA : ∀ η, turnBlock ε a η ∈ J.source →
      β.bendPlane (levelCoord G (J (turnBlock ε a η))) =
        (closeFamily a).bendPlane (splitPlane η).2 := fun η hη => by
    rw [hJlev _ hη, splitPlane_turnBlock, bendPlane_sharpenFamily_graphTurn]
  refine ⟨A₁ ∘ shrink r, A₂ ∘ shrink r, hb, hbl, ?_, ?_, ?_, hφ, hφl, fun c => ?_,
    fun x hx => ?_⟩
  · rw [comp_apply, show shrink r (0 : E4) = 0 by simp [shrink], hA0]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨t, -, -, -, -, hg, -⟩ := hS x
    exact hg.1
  · ext x
    obtain ⟨t, ht, e, g1, -, g4, g5, -⟩ := hS x
    set η := shrink r x
    have key : 0 ≤ A₁ η 3 ↔ 0 ≤ η 3 := by
      rw [hmem _ (mem_ball_zero_iff.1 g4.2).le, hA₁, Diffeomorph.apply_symm_apply, hlevA _ g1,
        bendPlane_closeFamily_mem_iff ((norm_splitPlane_snd_le _).trans (g5.le.trans hδa))]
      rfl
    show 0 ≤ A₁ η 3 ↔ 0 ≤ x 3
    rw [key, e, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg_iff_of_pos_left ht
  · ext x
    obtain ⟨t, ht, e, -, g2, -⟩ := hS x
    show levelCoord G (J (thirdTurn (shrink r x))) ∈ Trisection.sector (c + 1) ↔ x ∈ sectorBlock c
    rw [hJlev _ g2, ← mem_sectorBlock_iff, ← mem_preimage, thirdTurn_preimage_sectorBlock, e,
      smul_mem_sectorBlock_iff ht]
  · obtain ⟨t, ht, e, g1, -, -, g5, g6⟩ := hS x
    have hcorner : thirdTurn (shrink r (cornerMap 1 x)) = cornerMap 2 (shrink r x) := by
      rw [shrink, shrink, norm_cornerMap, cornerMap_smul (by positivity), map_smul,
        thirdTurn_cornerMap]
      rfl
    show bandMap G Φ β (Ψ (A₁ (shrink r x))) = J (thirdTurn (shrink r (cornerMap 1 x)))
    rw [hcorner, hA₁, Diffeomorph.apply_symm_apply]
    set η := shrink r x
    have hη3 : 0 ≤ η 3 := by rw [e, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg ht.le hx
    set z := turnBlock ε a η with hz
    have hw : levelCoord G (J z) = (splitPlane z).2 := hJlev _ g1
    have hn : ‖levelCoord G (J z)‖ ≤ δ := by
      rw [hw, hz, splitPlane_turnBlock, AngleFamily.norm_bendPlane]
      exact (norm_splitPlane_snd_le η).trans g5.le
    have hβw : β.bendPlane (levelCoord G (J z)) = (splitPlane (cornerMap 2 η)).2 := by
      rw [hlevA _ g1, ← closeBlock_eq_cornerMap (g5.le.trans hδa) hη3, closeBlock,
        ContinuousLinearEquiv.apply_symm_apply]
    set s := β.bendPlane (levelCoord G (J z)) 0 - G (spaceSplit (J z)).1 with hs
    have hq' : (spaceSplit (J z)).1 = P.symm (spaceSplit z).1 := by
      rw [hJ, ContinuousLinearEquiv.apply_symm_apply]
    have hflow := hPΦ s _ (P.map_target g1)
      (by
        have := g6
        rw [bandMap, ContinuousLinearEquiv.apply_symm_apply, ← hs, hq'] at this
        exact this)
      ((congrArg (fun v => |G v|) hq').symm.trans_le
        ((abs_apply_le_norm (levelCoord G (J z)) 0).trans hn))
      ((congrArg (fun v => |G v + s|) hq').symm.trans_le (by
        rw [hs, add_sub_cancel]
        exact (abs_apply_le_norm _ 0).trans ((β.norm_bendPlane _).trans_le hn)))
    have htarget : (spaceSplit z).1 + s • EuclideanSpace.single 2 1 =
        (spaceSplit (cornerMap 2 η)).1 := by
      have e0 : z 0 = η 0 ∧ z 1 = η 1 := by
        have := congrArg Prod.fst (splitPlane_turnBlock ε a η)
        exact ⟨congrArg (fun v : E2 => v 0) this, congrArg (fun v : E2 => v 1) this⟩
      have hg : G (spaceSplit (J z)).1 = z 2 := congrArg (fun v : E2 => v 0) hw
      rw [hs, hβw, hg]
      ext i
      fin_cases i <;> simp [spaceSplit_apply, splitPlane, cornerMap, e0.1, e0.2]
    rw [bandMap, hβw, hJ]
    refine congrArg spaceSplit.symm (Prod.ext ?_ rfl)
    show Φ ((splitPlane (cornerMap 2 η)).2 0 - G (spaceSplit (J z)).1) (spaceSplit (J z)).1 =
      P.symm (spaceSplit (cornerMap 2 η)).1
    have hsrc : Φ s (P.symm (spaceSplit z).1) ∈ P.source := by
      have := g6
      rw [bandMap, ContinuousLinearEquiv.apply_symm_apply, ← hs, hq'] at this
      exact this
    rw [← hβw, ← hs, hq', ← htarget]
    exact (P.left_inv hsrc).symm.trans
      (congrArg P.symm (hflow.trans (congrArg (· + _) (P.right_inv g1))))

/-- **The bent block closed from the half space.** -/
theorem exists_bentHomeomorph {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hout : ∀ q, R ≤ ‖q‖ → G q = q 2) (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0) (R₀ : ℝ) :
    ∃ (a ρ : ℝ) (h : E4 ≃ₜ E4) (lam : ℝ → ℝ), R₀ ≤ ρ ∧ R ≤ ρ ∧ 0 ≤ ρ ∧ ρ + 1 < Real.exp a ∧
      (∀ x, ρ ≤ ‖x‖ → h x = x) ∧
      (∀ x, h x ∈ bentBlock G 1 ↔ x ∈ sectorBlock 2) ∧
      (∀ y, levelCoord G (h (closeBlock a y)) ≠ 0 →
        IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (h ∘ closeBlock a) y) ∧
      (∀ y : E4, ‖y‖ < Real.exp a → levelCoord G (h (closeBlock a y)) = 0 →
        ∀ O ∈ 𝓝 y, ∃ b φ : E4 → E4, IsOpenEmbedding b ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ b ∧
          b 0 = y ∧ range b ⊆ O ∧ b ⁻¹' {x | 0 ≤ x 3} = {x : E4 | 0 ≤ x 3} ∧
          IsOpenEmbedding φ ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ ∧
          (∀ c, φ ⁻¹' bentBlock G c = sectorBlock c) ∧
          ∀ x : E4, 0 ≤ x 3 → h (closeBlock a (b x)) = φ (cornerMap 1 x)) ∧
      ContDiff ℝ ∞ lam ∧ (∀ u, |u| < Real.exp a → deriv lam u ≠ 0) ∧
      (∀ u, |u| < Real.exp a → (lam u < 0 ↔ 0 < u) ∧ (lam u ≤ 0 ↔ 0 ≤ u)) ∧
      (∀ u, |u| < Real.exp a → |u| / 2 ≤ |lam u| ∧ |lam u| ≤ |u|) ∧
      ∀ y : E4, ‖y‖ < Real.exp a → y 3 = 0 →
        (h (closeBlock a y) ∈ bentBlock G 0 ↔ G !₂[y 0, y 1, lam (y 2)] ≤ 0) := by
  obtain ⟨δ, Φ, hδ, hΦs, hΦ0, hΦadd, hΦG, hΦfar⟩ := exists_levelBand hG hout hreg
  have hband : IsBand G Φ δ := ⟨hG, hΦs, hΦ0, hΦadd, hΦG⟩
  set ε := δ / Real.exp graphSlowness with hεdef
  have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
  have hεδ : ε * Real.exp graphSlowness = δ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  obtain ⟨τ, hτs, hτ, -, hτsign, -⟩ := exists_tiltedGraph hε
  obtain ⟨Θ, T, hΘq, hΘD, hΘτ, hΘout, hΘT⟩ := exists_shiftDiffeo hG hτs hout
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  set ρ := |R₀| + |R| + 7 * δ + |T| with hρdef
  have hR0 := abs_nonneg R₀; have hRa := abs_nonneg R; have hTa := abs_nonneg T
  have hA0 := abs_nonneg A
  set a := Real.log (4 * ρ + 4 * |A| + 1) with hadef
  have hea : Real.exp a = 4 * ρ + 4 * |A| + 1 := Real.exp_log (by positivity)
  have hεa : Real.log ε + graphSlowness ≤ a := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hε, hεδ, hea]
    linarith
  set β := sharpenFamily ε a
  have hβ : ∀ w : E2, δ ≤ ‖w‖ → β.bendPlane w = w := fun w hw =>
    bendPlane_sharpenFamily_eq_self hε (hεδ.trans_le hw)
  have hD : ∀ w : E2, β.bendPlane w ∈ Trisection.sector 2 ↔ w 1 ≤ τ (w 0) := fun w =>
    (bendPlane_sharpenFamily_mem_iff hε hεa w).trans (hτ w).1
  set q₂ : E3 → ℝ := fun q => q 2
  set Φ₀ : ℝ → E3 → E3 := fun s q => q + s • EuclideanSpace.single 2 1
  have hband₀ : IsBand q₂ Φ₀ δ := isBand_translation δ
  set κ := hband.bandHomeomorph hβ
  set κ₀ := hband₀.bandHomeomorph hβ
  set h := (κ₀.symm.trans Θ.toHomeomorph).trans κ
  have hh : ∀ x, h x = bandMap G Φ β (Θ (κ₀.symm x)) := fun _ => rfl
  set Ψ := (turnBlock ε a).trans Θ
  have hC : ∀ y, h (closeBlock a y) = bandMap G Φ β (Ψ y) := fun y => by
    rw [hh, show κ₀.symm (closeBlock a y) = turnBlock ε a y from
      κ₀.symm_apply_eq.2 (bandMap_turnBlock ε a y).symm]
    rfl
  have hlev : ∀ y, levelCoord G (h (closeBlock a y)) = β.bendPlane (levelCoord G (Ψ y)) :=
    fun y => by rw [hC, hband.levelCoord_bandMap hβ]
  have hzero : ∀ y, levelCoord G (h (closeBlock a y)) = 0 ↔ levelCoord G (Ψ y) = 0 :=
    fun y => by rw [hlev, ← norm_eq_zero, AngleFamily.norm_bendPlane, norm_eq_zero]
  have himage : ∀ x, h x ∈ bentBlock G 1 ↔ x ∈ sectorBlock 2 := fun x => by
    obtain ⟨z, rfl⟩ := κ₀.surjective x
    rw [hh, Homeomorph.symm_apply_apply, show (2 : Fin 3) = 1 + 1 from rfl, ← bentBlock_proj]
    show levelCoord G (bandMap G Φ β (Θ z)) ∈ Trisection.sector 2 ↔
      levelCoord q₂ (bandMap q₂ Φ₀ β z) ∈ Trisection.sector 2
    rw [hband.levelCoord_bandMap hβ, hband₀.levelCoord_bandMap hβ, hD, hD]
    show Θ z 3 ≤ τ (G (spaceSplit (Θ z)).1) ↔ _
    rw [hΘq]
    exact hΘD z
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  refine ⟨a, ρ, h, lineCoord ε a, by linarith [le_abs_self R₀], by linarith [le_abs_self R], hρ0,
    by linarith, fun x hx => ?_, himage, fun y hy => ?_, fun y hy hy0 O hO => ?_,
    contDiff_lineCoord ε a,
    fun u hu => deriv_lineCoord_ne_zero hε hτs (fun w => (hτ w).2) hτsign hu,
    fun u hu => ?_, fun u hu => ?_,
    fun y hy hy3 => ?_⟩
  · -- the support
    set z := κ₀.symm x
    have hz : z = bandMap q₂ Φ₀ β.symm x := rfl
    have hxz : bandMap q₂ Φ₀ β z = x := κ₀.apply_symm_apply x
    have hβ' : ∀ w : E2, δ ≤ ‖w‖ → β.symm.bendPlane w = w := fun w hw =>
      IsBand.bendPlane_symm_eq_self (hβ w hw)
    rcases le_or_gt (|T| + δ) |x 3| with h3 | h3
    · have hw : ∀ F : E3 → ℝ, δ ≤ ‖levelCoord F x‖ := fun F =>
        ((le_add_of_nonneg_left hTa).trans h3).trans (abs_apply_le_norm (levelCoord F x) 1)
      have hzx : z = x := hz.trans (hband₀.bandMap_eq_self (hβ' _ (hw _)))
      rw [hh, show κ₀.symm x = x from hzx, hΘT x (by linarith [le_abs_self T]),
        hband.bandMap_eq_self (hβ _ (hw _))]
    · have hqx : R + 6 * δ ≤ ‖(spaceSplit x).1‖ := by
        linarith [norm_le_spaceSplit x, le_abs_self R]
      have hqz : R + 4 * δ ≤ ‖(spaceSplit z).1‖ := by
        rcases le_or_gt δ ‖levelCoord q₂ x‖ with hw | hw
        · rw [hz, hband₀.bandMap_eq_self (hβ' _ hw)]; linarith
        · rw [hz, bandMap, ContinuousLinearEquiv.apply_symm_apply]
          set s := β.symm.bendPlane (levelCoord q₂ x) 0 - q₂ (spaceSplit x).1
          have hs : |s| ≤ 2 * δ := (abs_sub _ _).trans (by
            have h1 := (abs_apply_le_norm _ 0).trans
              (β.symm.norm_bendPlane (levelCoord q₂ x)).le
            have h2 : |q₂ (spaceSplit x).1| ≤ ‖levelCoord q₂ x‖ :=
              abs_apply_le_norm (levelCoord q₂ x) 0
            linarith)
          have hn := norm_sub_le ((spaceSplit x).1 + s • EuclideanSpace.single 2 (1 : ℝ))
            (s • EuclideanSpace.single 2 (1 : ℝ))
          rw [add_sub_cancel_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
            Real.norm_eq_abs] at hn
          show R + 4 * δ ≤ ‖(spaceSplit x).1 + s • EuclideanSpace.single 2 (1 : ℝ)‖
          linarith
      rw [hh, show κ₀.symm x = z from rfl, hΘout z (by linarith), ← hxz]
      have hGz : G (spaceSplit z).1 = q₂ (spaceSplit z).1 := hout _ (by linarith)
      have hwz : levelCoord G z = levelCoord q₂ z := by simp only [levelCoord, hGz]
      rcases le_or_gt δ ‖levelCoord q₂ z‖ with hw | hw
      · rw [hband.bandMap_eq_self (hwz ▸ hβ _ hw), hband₀.bandMap_eq_self (hβ _ hw)]
      · simp only [bandMap, hwz, hGz]
        have h1 : |q₂ (spaceSplit z).1| ≤ δ := (abs_apply_le_norm (levelCoord q₂ z) 0).trans hw.le
        have h2 : |β.bendPlane (levelCoord q₂ z) 0| ≤ δ :=
          (abs_apply_le_norm _ 0).trans ((β.norm_bendPlane _).trans_le hw.le)
        rw [hΦfar _ _ (by linarith) h1 (by
          show |q₂ (spaceSplit z).1 + _| ≤ δ
          rwa [add_sub_cancel])]
  · -- off the surface
    rw [Ne, hzero] at hy
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 4) E4 (Ψ.isLocalDiffeomorph y)
        (hband.isLocalDiffeomorphAt_bandMap hβ hy))
      (Eventually.of_forall fun x => (hC x).symm)
  · -- along the surface
    rw [hzero] at hy0
    obtain ⟨b, φ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_bentCorner hband hδ
      (by linarith : δ ≤ Real.exp a) Ψ hy hy0
      (hreg _ (congrArg (fun v : E2 => v 0) hy0)) (fun x hx => by
        have := himage (closeBlock a x)
        rw [mem_sectorBlock_iff, closeBlock, ContinuousLinearEquiv.apply_symm_apply,
          bendPlane_closeFamily_mem_iff ((norm_splitPlane_snd_le x).trans hx)] at this
        rw [← hlev, show x 3 = (splitPlane x).2 1 from rfl, ← this]
        rfl) hO
    exact ⟨b, φ, h1, h2, h3, h4, h5, h6, h7, h8, fun x hx => (hC _).trans (h9 x hx)⟩
  · obtain ⟨-, hsgn, hhalf⟩ := lineCoord_spec hε (fun w => (hτ w).2) hτsign hu.le
    refine ⟨hsgn, fun hle => ?_, fun h0 => ?_⟩
    · by_contra! hneg
      have h2 : ¬lineCoord ε a u < 0 := fun hh => hneg.not_gt (hsgn.1 hh)
      rw [le_antisymm hle (not_lt.1 h2), abs_zero, abs_of_neg hneg] at hhalf
      linarith
    · rcases h0.eq_or_lt with rfl | hpos
      · rw [lineCoord_zero]
      · exact (hsgn.2 hpos).le
  · refine ⟨(lineCoord_spec hε (fun w => (hτ w).2) hτsign hu.le).2.2, ?_⟩
    refine (abs_apply_le_norm _ 0).trans (le_of_eq ?_)
    rw [coe_graphTurnDiffeo, AngleFamily.norm_bendPlane, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg u),
      sq_abs, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]
  · -- the sides
    have hu : |y 2| < Real.exp a :=
      ((Real.norm_eq_abs (y 2)).ge.trans (PiLp.norm_apply_le y 2)).trans_lt hy
    obtain ⟨hline, -, -⟩ := lineCoord_spec hε (fun w => (hτ w).2) hτsign hu.le
    have hz : splitPlane (turnBlock ε a y) = ((splitPlane y).1,
        (graphTurn ε a).bendPlane !₂[y 2, 0]) := by
      rw [splitPlane_turnBlock]
      congr 2
      ext i; fin_cases i <;> simp [splitPlane, hy3]
    set z := turnBlock ε a y
    have e01 := congrArg Prod.fst hz
    have e23 := congrArg Prod.snd hz
    have hz2 : z 2 = lineCoord ε a (y 2) := congrArg (fun v : E2 => v 0) e23
    have hz3 : z 3 = τ (z 2) := by
      rw [hz2]
      exact (congrArg (fun v : E2 => v 1) e23).trans hline
    have hq : (spaceSplit z).1 = !₂[y 0, y 1, lineCoord ε a (y 2)] := by
      rw [← hz2]
      ext i
      fin_cases i
      exacts [congrArg (fun v : E2 => v 0) e01, congrArg (fun v : E2 => v 1) e01, rfl]
    set g := G !₂[y 0, y 1, lineCoord ε a (y 2)] with hg
    have hw : levelCoord G (Ψ y) = !₂[g, τ g] := by
      show levelCoord G (Θ z) = _
      rw [levelCoord, hΘq, hΘτ z hz3, hq]
    -- the value is one of the line
    obtain ⟨x, hx, hxe⟩ : ∃ x, |x| ≤ Real.exp a ∧ lineCoord ε a x = g := by
      rcases le_or_gt R ‖(spaceSplit z).1‖ with hRq | hRq
      · refine ⟨y 2, hu.le, ?_⟩
        rw [hg, ← hq, hout _ hRq, ← hz2]
        rfl
      have hgA : |g| ≤ A := by
        rw [hg, ← hq]; exact (Real.norm_eq_abs _).ge.trans (hA _ (mem_closedBall_zero_iff.2 hRq.le))
      set X := 2 * |A| + 1 with hX
      have hXa : X ≤ Real.exp a := by linarith
      have hXpos : 0 < X := by positivity
      obtain ⟨-, s1, b1⟩ := lineCoord_spec hε (fun w => (hτ w).2) hτsign
        (u := X) (a := a) ((abs_of_pos hXpos).trans_le hXa)
      obtain ⟨-, s2, b2⟩ := lineCoord_spec hε (fun w => (hτ w).2) hτsign
        (u := -X) (a := a) (by rwa [abs_neg, abs_of_pos hXpos])
      rw [abs_of_neg (s1.2 hXpos), abs_of_pos hXpos] at b1
      rw [abs_of_nonneg (show 0 ≤ lineCoord ε a (-X) from
        not_lt.1 fun hh => by linarith [s2.1 hh]), abs_neg, abs_of_pos hXpos] at b2
      obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc' (by linarith : -X ≤ X)
        (contDiff_lineCoord ε a).continuous.continuousOn
        (show g ∈ Icc (lineCoord ε a X) (lineCoord ε a (-X)) from
          ⟨by linarith [neg_abs_le g, le_abs_self A], by linarith [le_abs_self g, le_abs_self A]⟩)
      exact ⟨x, (abs_le.2 hx).trans hXa, hxe⟩
    obtain ⟨hxline, hxsign, hxhalf⟩ := lineCoord_spec hε (fun w => (hτ w).2) hτsign hx
    have hwx : levelCoord G (Ψ y) = (graphTurn ε a).bendPlane !₂[x, 0] := by
      rw [hw, ← hxe, ← hxline]
      ext i
      fin_cases i <;> rfl
    show levelCoord G (h (closeBlock a y)) ∈ Trisection.sector 1 ↔ g ≤ 0
    rw [hlev, hwx, bendPlane_sharpenFamily_graphTurn, bendPlane_closeFamily_line hx]
    rw [← hxe]
    constructor
    · intro hx0
      rcases hx0.eq_or_lt with rfl | hpos
      · rw [lineCoord_zero]
      · exact (hxsign.2 hpos).le
    · intro hlx
      by_contra hneg
      rw [not_le] at hneg
      have h2 : ¬lineCoord ε a x < 0 := fun hh => hneg.not_gt (hxsign.1 hh)
      rw [le_antisymm hlx (not_lt.1 h2), abs_zero, abs_of_neg hneg] at hxhalf
      linarith

end HandleCalculus

end
