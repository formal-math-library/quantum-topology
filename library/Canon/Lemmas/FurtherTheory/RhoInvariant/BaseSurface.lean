/-
The twisted genus one surfaces in the coordinates of the cut standard torus.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TwistKnot
import Canon.Lemmas.FurtherTheory.RhoInvariant.BandCoordinates
import Canon.Lemmas.Knot.SeifertMatrixBand

/-!
# The twisted surface of genus one as a cut torus

The twists carry the two plumbed bands, in the coordinates of the cut standard torus, to a
Seifert surface on which the oval and the rim are the two cores, traversed once, with linking
numbers `b` and `n` with their push-offs and `0`, `-1` with those of one another.

Route: the explicit coordinates `FurtherTheory.Rho.exists_bandHomeomorph`, so that no
diffeomorphism realising a symplectic basis is needed.

## Main results

* `FurtherTheory.Rho.exists_twistedSurface`: the surface, its coordinates and linking numbers.
-/

open Real Set Filter Function Metric Topology
open Knot Knot.TwistModel
open FarTopology.Rank.Base (torusPoint torusPoint_mem linkingIntegral_coreCircle)
open Surface (StandardCut.carrier)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

/-- The change of parameter of the oval and of the rim onto the core circles. -/
def coreParam (i : Fin 2) (t : ℝ) : ℝ := ![(bandCoord (0, t)).2, longTurn t] i - π

/-- The changes of parameter are smooth. -/
theorem contDiff_coreParam (i : Fin 2) : ContDiff ℝ ∞ (coreParam i) := by
  have h0 : ContDiff ℝ ∞ fun t : ℝ => (bandCoord (0, t)).2 :=
    contDiff_snd.comp (contDiff_bandCoord.comp (contDiff_const.prodMk contDiff_id))
  have h1 : ContDiff ℝ ∞ longTurn := by
    have : ContDiff ℝ ∞ fun t : ℝ => (bandCoord (t - π / 2, 0)).1 :=
      contDiff_fst.comp (contDiff_bandCoord.comp
        ((contDiff_id.sub contDiff_const).prodMk contDiff_const))
    simpa [bandCoord] using this
  fin_cases i
  · exact h0.sub contDiff_const
  · exact h1.sub contDiff_const

/-- The changes of parameter advance by one period over a period. -/
theorem coreParam_add_two_pi (i : Fin 2) (t : ℝ) :
    coreParam i (t + 2 * π) = coreParam i t + 2 * π := by
  fin_cases i <;> simp [coreParam, bandCoord, longTurn, turn_add_two_pi] <;> ring

/-- The push of a core circle inwards is off the torus of the bands. -/
theorem levelFun_core_push_neg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 10) (i : Fin 2) (t : ℝ) :
    levelFun (coreCircle i t + δ • normal (coreCircle i t)) < 0 := by
  fin_cases i
  · simp only [coreCircle, Fin.zero_eta, Matrix.cons_val_zero, sideCircle_add_smul]
    have hx : 1 ≤ 2 + (1 - δ) * sin t := by nlinarith [neg_one_le_sin t, sin_le_one t]
    have hs := sq_radius (p := sidePush δ t) (by simp [sidePush]; nlinarith)
    have hr : radius (sidePush δ t) = 2 + (1 - δ) * sin t :=
      (sq_eq_sq₀ (radius_pos _).le (by linarith)).1 (by rw [hs]; simp [sidePush])
    have hk : ((1 - δ) * sin t) ^ 2 + ((1 - δ) * cos t) ^ 2 = (1 - δ) ^ 2 := by
      linear_combination (1 - δ) ^ 2 * sin_sq_add_cos_sq t
    rw [levelFun, hr]
    simp [sidePush]
    nlinarith
  · simp only [coreCircle, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      bottomCircle_add_smul]
    have hq : bottomPush δ t 0 ^ 2 + bottomPush δ t 1 ^ 2 = 2 ^ 2 := by
      simp [bottomPush]
      linear_combination 4 * sin_sq_add_cos_sq t
    have hr : radius (bottomPush δ t) = 2 :=
      (sq_eq_sq₀ (radius_pos _).le (by norm_num)).1 (by rw [sq_radius (by rw [hq]; norm_num), hq])
    rw [levelFun, hr]
    simp [bottomPush]
    rw [abs_lt]
    constructor <;> linarith

/-- **The twisted surface as a cut torus.**  For all `b`, `n` a genus one surface is the cut
standard torus by a homeomorphism smooth in the coordinates, with linking numbers `b` of the oval
with its push-off, `n` of the rim, and `0`, `-1` of the two with one another. -/
theorem exists_twistedSurface (b n : ℤ) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertMatrix.IsOrientedSurface k F ν ∧
      ∃ (e : StandardCut.carrier 1 ≃ₜ F) (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
        (∀ x : StandardCut.carrier 1, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
          (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level 1) ∧
        (∀ p (hp : torusPoint p 0 < Surface.StandardCut.level 1),
          σ p = e ⟨torusPoint p, torusPoint_mem p, hp.le⟩ ∧ ContDiffAt ℝ ∞ σ p ∧
            Injective (fderiv ℝ σ p) ∧ σ p ∉ k.carrier) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          curveLinkingNumber (fun t => σ (0, t))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (0, t)) = b ∧
          curveLinkingNumber (fun t => σ (t - π / 2, π))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (t - π / 2, π)) = n ∧
          curveLinkingNumber (fun t => σ (0, t))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (t - π / 2, π)) = -1 ∧
          curveLinkingNumber (fun t => σ (t - π / 2, π))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (0, t)) = 0 := by
  classical
  have hU := isOpen_twistDomain
  have hhU : MapsTo (twist n b) twistDomain twistDomain := fun p hp => twist_mem n b hp
  have hgU : MapsTo (twist (-n) (-b)) twistDomain twistDomain := fun p hp => twist_mem (-n) (-b) hp
  have hgh : LeftInvOn (twist (-n) (-b)) (twist n b) twistDomain :=
    fun p _ => twist_neg_twist n b p
  have hinv : ∀ p, twist n b (twist (-n) (-b) p) = p := fun p => by
    simpa only [neg_neg] using twist_neg_twist (-n) (-b) p
  have hinj : Injective (twist n b) := LeftInverse.injective (twist_neg_twist n b)
  have hh := contDiffOn_twist n b
  have hg := contDiffOn_twist (-n) (-b)
  have hFU := surface_subset_twistDomain
  have hsm : ContDiff ℝ ∞ fun t => twist n b (edgeCurve t) :=
    hh.comp_contDiff contDiff_edgeCurve fun t => hFU (edgeCurve_mem t)
  let k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ t => twist n b (edgeCurve t)) (fun _ => hsm)
      (fun _ t => congrArg (twist n b) (periodic_edgeCurve t))
      (fun _ t h => by
        have hd := (((hg.contDiffAt (hU.mem_nhds
          (hhU (hFU (edgeCurve_mem t))))).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
          ((hsm.differentiable (by simp) t).hasDerivAt)
        rw [h, map_zero, show twist (-n) (-b) ∘ (fun s => twist n b (edgeCurve s)) = edgeCurve from
          funext fun s => twist_neg_twist n b _] at hd
        exact edgeVelocity_ne_zero t ((hasDerivAt_edgeCurve t).unique hd))
      (fun i j _ _ h => ⟨Subsingleton.elim i j, edgeCurve_injective (hinj h)⟩)
  obtain ⟨ν, hF, hpos⟩ := IsSeifertMatrix.IsOrientedSurface.exists_image hU hhU hgU hgh
    (fun p _ => hinv p) hh hg (fun p hp => det_twist_pos n b hp) (L' := k)
    (fun _ _ => rfl) isOrientedSurface hFU
  have hk : ∀ p, twist n b p ∈ k.carrier ↔ p ∈ edgeKnot.carrier := fun p => by
    simp only [Link.mem_carrier, k, Link.ofContDiff_apply, edgeKnot]
    exact exists_congr fun _ => exists_congr fun t => hinj.eq_iff
  obtain ⟨e₀, he₀⟩ := exists_bandHomeomorph
  have himg : ∀ y : twist n b '' surface, twist (-n) (-b) y ∈ surface := fun y => by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, hgh (hFU hx)]
    exact hx
  let e₁ : surface ≃ₜ twist n b '' surface :=
    { toFun := fun x => ⟨twist n b x, mem_image_of_mem _ x.2⟩
      invFun := fun y => ⟨twist (-n) (-b) y, himg y⟩
      left_inv := fun x => Subtype.ext (hgh (hFU x.2))
      right_inv := fun y => Subtype.ext (hinv _)
      continuous_toFun :=
        (hh.continuousOn.comp_continuous continuous_subtype_val fun x => hFU x.2).subtype_mk _
      continuous_invFun :=
        (hg.continuousOn.comp_continuous continuous_subtype_val fun y => by
          obtain ⟨x, hx, hxy⟩ := y.2
          rw [← hxy]
          exact hhU (hFU hx)).subtype_mk himg }
  set σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => twist n b (bandPoint p) with hσdef
  refine ⟨k, _, ν, hF, e₀.trans e₁, σ, fun x => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨p, -, hpx⟩ := exists_torusPoint_eq x.2.1
    have hl : torusPoint p 0 ≤ Surface.StandardCut.level 1 := hpx.symm ▸ x.2.2
    have hx : x = ⟨torusPoint p, torusPoint_mem p, hl⟩ := Subtype.ext hpx.symm
    show twist n b (e₀ x) ∈ k.carrier ↔ _
    rw [hx, he₀ p hl, hk, bandPoint_mem_edge_iff]
  · have hmem : bandPoint p ∈ twistDomain := hFU ((bandPoint_mem_surface_iff p).2 hp.le)
    refine ⟨congrArg (twist n b) (he₀ p hp.le).symm,
      (hh.contDiffAt (hU.mem_nhds hmem)).comp p contDiff_bandPoint.contDiffAt, ?_,
      fun h => hp.ne ((bandPoint_mem_edge_iff p).1 ((hk _).1 h))⟩
    have hb := (contDiff_bandPoint.differentiable (by simp) p).hasFDerivAt
    have ht := ((hh.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have hi := ((hg.contDiffAt (hU.mem_nhds (hhU hmem))).differentiableAt (by simp)).hasFDerivAt
    have hid := (hi.comp (bandPoint p) ht).unique
        ((hasFDerivAt_id (bandPoint p)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => twist_neg_twist n b q))
    rw [show σ = twist n b ∘ bandPoint from rfl, (ht.comp p hb).fderiv]
    rw [ContinuousLinearMap.coe_comp]
    refine Injective.comp (LeftInverse.injective (g := fderiv ℝ (twist (-n) (-b))
      (twist n b (bandPoint p))) fun v => ?_) (injective_fderiv_bandPoint p)
    exact DFunLike.congr_fun hid v
  -- the linking numbers
  obtain ⟨x₀, a, bas, ha0, ha1, -⟩ := exists_basis_surface
  have hαF : ∀ i t, coreCircle i t ∈ surface := fun i t => by
    fin_cases i
    · show sideCircle t ∈ surface
      rw [← ha0 t]
      exact (a 0 (Circle.exp t)).2
    · show bottomCircle t ∈ surface
      rw [← ha1 t]
      exact (a 1 (Circle.exp t)).2
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_contDiff_eventuallyEq hU isCompact_surface.isClosed hFU hh
  obtain ⟨W, hW, hFW, hΦW⟩ := mem_nhdsSet_iff_exists.1 hΦe
  obtain ⟨r, hr, hthick⟩ := isCompact_surface.exists_thickening_subset_open hW hFW
  set α : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => coreCircle i (coreParam i t)
  have hαs : ∀ i, ContDiff ℝ ∞ (α i) := fun i => (contDiff_coreCircle i).comp (contDiff_coreParam i)
  have hαp : ∀ i, Periodic (α i) (2 * π) := fun i t => by
    show coreCircle i (coreParam i (t + 2 * π)) = _
    rw [coreParam_add_two_pi]
    exact periodic_coreCircle i _
  have hΦα : ∀ i t, Φ (α i t) = α i t := fun i t =>
    (hΦW (hFW (hαF i _))).trans (twist_coreCircle n b i _)
  have hK : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => Φ (α i s)) (fun t => Φ (α j t) + ε • ν (Φ (α j t))) =
        linkingIntegral (fun s => Φ (α i s)) (fun t => Φ (α j t + δ • normal (α j t))) := fun i j =>
    eventually_linkingIntegral_image_pushOff_eq hΦ isCompact_surface
      (image_congr fun x hx => (hΦW (hFW hx)).symm) hF.2.1 hF.2.2.1 contDiff_normal
      hF.2.2.2.1 (fun p hp => norm_normal hp.1) hF.2.2.2.2.1
      (fun γ w hγ hd => (hF.2.2.2.2.2 γ w hγ hd).1)
      (fun p hp => by
        rw [hΦW (hFW hp), Filter.EventuallyEq.fderiv_eq (f₁ := Φ) (f := twist n b)
          (by filter_upwards [hW.mem_nhds (hFW hp)] with y hy using hΦW hy)]
        exact hpos p hp)
      (hαs i) (hαs j) (hαp i) (hαp j) (fun t => hαF i _) (fun t => hαF j _)
  have hσ0 : (fun t => σ (0, t)) = α 0 := funext fun t => by
    show twist n b (bandPoint (0, t)) = _
    rw [bandPoint_oval]
    exact twist_coreCircle n b 0 _
  have hσ1 : (fun t => σ (t - π / 2, π)) = α 1 := funext fun t => by
    show twist n b (bandPoint (t - π / 2, π)) = _
    rw [bandPoint_rim]
    exact twist_coreCircle n b 1 _
  rw [hσ0, hσ1]
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hK i j]
    with ε hε
  suffices hval : ∀ i j, curveLinkingNumber (α i) (IsSeifertMatrix.pushOff ν ε (α j)) =
      (!![b, -1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ) i j from
    ⟨hval 0 0, hval 1 1, hval 0 1, hval 1 0⟩
  intro i j
  obtain ⟨δ, hδ, hδr⟩ :=
    ((hε i j).and (Ioo_mem_nhdsGT (show (0 : ℝ) < min r (1 / 10) by positivity))).exists
  have hδ1 : δ < 1 / 10 := hδr.2.trans_le (min_le_right _ _)
  have hmove : ∀ t, Φ (α j t + δ • normal (α j t)) =
      twist n b (α j t + δ • normal (α j t)) := fun t => by
    refine hΦW (hthick (Metric.mem_thickening_iff.2 ⟨α j t, hαF j _, ?_⟩))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normal (hαF j _).1, mul_one,
      Real.norm_eq_abs, abs_of_pos hδr.1]
    exact hδr.2.trans_le (min_le_left _ _)
  simp only [hΦα, hmove] at hδ
  have hdom : ∀ t, coreCircle j t + δ • normal (coreCircle j t) ∈ twistDomain := fun t => by
    fin_cases j
    · simpa [coreCircle, sideCircle_add_smul] using sidePush_mem_twistDomain hδr.1 hδ1 t
    · simpa [coreCircle, bottomCircle_add_smul] using bottomPush_mem_twistDomain hδr.1 hδ1 t
  have hcs : ContDiff ℝ ∞ fun t => twist n b (coreCircle j t + δ • normal (coreCircle j t)) :=
    hh.comp_contDiff ((contDiff_coreCircle j).add
      ((contDiff_normal.comp (contDiff_coreCircle j)).const_smul δ)) hdom
  have hne : ∀ s t, coreCircle i s ≠ twist n b (coreCircle j t + δ • normal (coreCircle j t)) :=
    fun s t h => by
      have h' := hinj ((twist_coreCircle n b i s).trans h)
      have h'' := levelFun_core_push_neg hδr.1 hδ1 j t
      rw [← h', (hαF i s).1] at h''
      exact lt_irrefl _ h''
  have hrep : linkingIntegral (α i) (fun t => twist n b (α j t + δ • normal (α j t))) =
      linkingIntegral (coreCircle i)
        (fun t => twist n b (coreCircle j t + δ • normal (coreCircle j t))) :=
    GaussLinking.gaussLinking_comp_reparam
      (c₁ := fun s => coords3 (coreCircle i s))
      (c₂ := fun t => coords3 (twist n b (coreCircle j t + δ • normal (coreCircle j t))))
      (φ₁ := coreParam i) (φ₂ := coreParam j) (T := 2 * π)
      (coords3.contDiff.comp (contDiff_infty.1 (contDiff_coreCircle i) 2))
      (coords3.contDiff.comp (contDiff_infty.1 hcs 2))
      (fun s => congrArg coords3 (periodic_coreCircle i s))
      (fun t => by simp only [periodic_coreCircle j t])
      (fun s t h => hne s t (coords3_injective h))
      (contDiff_infty.1 (contDiff_coreParam i) 2)
      (contDiff_infty.1 (contDiff_coreParam j) 2)
      (coreParam_add_two_pi i) (coreParam_add_two_pi j)
  rw [show IsSeifertMatrix.pushOff ν ε (α j) = fun t => α j t + ε • ν (α j t) from rfl,
    curveLinkingNumber, hδ, hrep, linkingIntegral_coreCircle n b hδr.1 hδ1,
    mul_div_cancel_left₀ _ (by positivity : (4 * π : ℝ) ≠ 0)]
  exact round_intCast _

end FurtherTheory.Rho

end
