/-
Coordinates of the ball around the pushed curves that are to be compressed.
-/
import Canon.Lemmas.Knot.AlexanderOne.FramedDisc
import Canon.Lemmas.Knot.AlexanderOne.Rim
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveFraming

/-!
# Rims of the curves to be compressed

In compression data of a knot with Alexander polynomial one, every pushed oval has coordinates
`(z, s, u)`, `1/2 < |z| < 2`, in the open ball: the angle of `z` runs along the oval, `s` across
it in the surface, `u` along the normal, and `|z|` is the distance from the origin, affinely.
The pushed surface is the model annulus `|z| = 1`, `u = 0`, and the coordinates of different ovals
are disjoint.  On `|z| ≤ 1` they have the radial form of the collar of a framed disc on the oval.

## Main results

* `OpenPartialHomeomorph.exists_of_injOn_bijective_fderiv`: an injective smooth map with
  bijective differential as an open partial homeomorphism smooth both ways.
* `Knot.AlexanderOne.CutData.rimMap`: the coordinates.
* `Knot.AlexanderOne.CutData.exists_rims`: they are rims for the open ball without the pushed
  surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Metric Filter TopManifold
open TopManifold.Compression (Coords modelAnnulus)
open Knot.AlexanderOne.Rim (IsRim rimDomain isOpen_rimDomain)

noncomputable section

namespace FurtherProofs.UpsilonSplit

/-- An injective smooth map of an open set with bijective differential is an open partial
homeomorphism, smooth both ways. -/
theorem OpenPartialHomeomorph.exists_of_injOn_bijective_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hinj : InjOn f U)
    (hb : ∀ x ∈ U, Bijective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E F, e.source = U ∧ e.target = f '' U ∧ (∀ x, e x = f x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd : ∀ x ∈ U, ∃ L : E ≃L[ℝ] F, HasStrictFDerivAt f (L : E →L[ℝ] F) x := fun x hx => by
    refine ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f x) (LinearMap.ker_eq_bot.2 (hb x hx).1)
      (LinearMap.range_eq_top.2 (hb x hx).2), ?_⟩
    exact (hf x hx).hasStrictFDerivAt (by simp)
  have ho : IsOpenMap (U.domRestrict f) := fun V hV => by
    rw [show U.domRestrict f '' V = f '' (Subtype.val '' V) by rw [image_image]; rfl,
      isOpen_iff_mem_nhds]
    rintro _ ⟨x, ⟨⟨x, hx⟩, hxV, rfl⟩, rfl⟩
    obtain ⟨L, hL⟩ := hd x hx
    rw [← hL.map_nhds_eq_of_equiv]
    exact image_mem_map ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨_, hxV, rfl⟩)
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ho hU, rfl, rfl, fun x => rfl,
    fun x hx => (hf x hx).contDiffWithinAt, fun y hy => ?_⟩
  set e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ho hU
  have hx : e.symm y ∈ U := e.map_target hy
  obtain ⟨L, hL⟩ := hd _ hx
  exact (e.contDiffAt_symm hy hL.hasFDerivAt (hf _ hx)).contDiffWithinAt

end FurtherProofs.UpsilonSplit

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

/-- The line squashed to the interval `(-1, 1)`. -/
def squash (x : ℝ) : ℝ := x / √(1 + x ^ 2)

/-- The squashed line lies in the interval. -/
theorem abs_squash_lt (x : ℝ) : |squash x| < 1 := by
  rw [squash, abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity)),
    div_lt_one (Real.sqrt_pos.2 (by positivity)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

/-- The squash is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x =>
    (by positivity : (0 : ℝ) < 1 + x ^ 2).ne') fun x => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The derivative of the squash does not vanish. -/
theorem deriv_squash_ne_zero (x : ℝ) : deriv squash x ≠ 0 := by
  have hp : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  have h2 := Real.sq_sqrt hp.le
  have hd := (hasDerivAt_id x).div ((((hasDerivAt_id x).pow 2).const_add 1).sqrt hp.ne') hs.ne'
  rw [show squash = id / fun y => √(1 + y ^ 2) from rfl]
  erw [hd.deriv]
  refine (div_ne_zero ?_ (pow_ne_zero _ hs.ne'))
  simp only [id, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  intro h
  field_simp at h
  nlinarith

/-- The squash is injective. -/
theorem injective_squash : Injective squash := fun x y h => by
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hy : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have h2 : x ^ 2 / (1 + x ^ 2) = y ^ 2 / (1 + y ^ 2) := by
    have := congrArg (· ^ 2) h
    simpa [squash, div_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] using this
  rw [div_eq_div_iff hx.ne' hy.ne'] at h2
  have h3 : x ^ 2 = y ^ 2 := by linarith
  simp only [squash, h3] at h
  field_simp at h
  exact h

/-- At positive distances depth points determine direction and distance. -/
theorem depthPoint_inj {q q' : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : 0 < q.2) (hq' : 0 < q'.2)
    (h : depthPoint q = depthPoint q') : q = q' := by
  have h2 : q.2 = q'.2 := by rw [← norm_depthPoint hq.le, h, norm_depthPoint hq'.le]
  refine Prod.ext (stereoInv_injective (Subtype.ext ?_)) h2
  simp only [depthPoint, h2] at h
  exact smul_right_injective _ hq'.ne' h

namespace CutData

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)
  (k : Fin D.genus)

/-- The point beside the oval with band coordinates `(t, a)`, moved by `b` along the normal. -/
def beside (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  D.band k (q.1, q.2.1) + q.2.2 • D.normal (D.band k (q.1, q.2.1))

/-- The coordinates in space are smooth in the band. -/
theorem contDiffAt_beside {q : ℝ × ℝ × ℝ}
    (hq : |q.2.1| < Surface.StandardSolid.bandWidth D.genus) :
    ContDiffAt ℝ ∞ (D.beside k) q := by
  have h := ((D.band_spec k q.1 q.2.1 hq).2.1).comp q
    (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
    (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd))
  exact h.add ((contDiffAt_snd.comp q contDiffAt_snd).smul
    ((D.isOriented.2.2.2.1.contDiffAt).comp q h))

/-- On the oval the coordinates in space are regular. -/
theorem injective_fderiv_beside (t : ℝ) : Injective (fderiv ℝ (D.beside k) (t, 0, 0)) := by
  obtain ⟨-, -, -, hν, -, -⟩ := D.isOriented
  have hb : HasFDerivAt (D.band k) (fderiv ℝ (D.band k) (t, 0)) (t, 0) :=
    (((D.band_spec k t 0 (D.abs_zero_lt_bandWidth k)).2.1).differentiableAt
      (by simp)).hasFDerivAt
  have hB : HasFDerivAt (fun q : ℝ × ℝ × ℝ => D.band k (q.1, q.2.1)) _ (t, 0, 0) :=
    hb.comp (t, (0 : ℝ), (0 : ℝ)) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
  have hN := ((hν.differentiable (by simp)) _).hasFDerivAt.comp (t, (0 : ℝ), (0 : ℝ)) hB
  have h := hB.add ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := (t, (0 : ℝ), (0 : ℝ)))).smul hN)
  have e : fderiv ℝ (D.beside k) (t, 0, 0) = _ := h.fderiv
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨x, y, z⟩ := v
  rw [e] at hv
  simp at hv
  have hli := Fintype.linearIndependent_iff.1 (D.linearIndependent_bandField k t) ![x, y, z] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [D.deriv_bandCore k, bandField, ← map_smul, ← map_smul, ← map_add, bandCore]
    simpa using hv)
  simpa [Prod.ext_iff] using ⟨hli 0, hli 1, hli 2⟩

/-- The coordinates in space have period `2π` along the oval. -/
theorem beside_add_two_pi (t : ℝ) {a : ℝ} (b : ℝ)
    (ha : |a| < Surface.StandardSolid.bandWidth D.genus) :
    D.beside k (t + 2 * π, a, b) = D.beside k (t, a, b) := by
  simp [beside, D.band_add_two_pi k t ha]

/-- A width in which the coordinates in space are regular, injective for all ovals together and
meet the surface exactly in the bands. -/
theorem exists_width : ∃ η : ℝ, 0 < η ∧
    (Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus) ∧
    (∀ k t a b, |a| < η → |b| < η → Injective (fderiv ℝ (D.beside k) (t, a, b))) ∧
    (∀ k t a b, |a| < η → |b| < η → (D.beside k (t, a, b) ∈ D.surface ↔ b = 0)) ∧
    ∀ k k' t t' a a' b b', |a| < η → |b| < η → |a'| < η → |b'| < η →
      D.beside k (t, a, b) = D.beside k' (t', a', b') →
      k = k' ∧ Circle.exp t = Circle.exp t' ∧ a = a' ∧ b = b' := by
  obtain ⟨-, hint, -, hν, hunit, ho⟩ := D.isOriented
  obtain ⟨w, hwc, hw, Φ, hΦ, hΦeq⟩ := exists_bicollar D.knot.isClosed_carrier hint hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) one_pos
  -- a lower bound for the width of the collar on the core
  have hcore : IsCompact (Surface.cutCore D.genus) := by
    have : CompactSpace D.surface := isCompact_iff_compactSpace.1 D.isSeifert.isCompact
    have : CompactSpace (Surface.StandardCut.carrier D.genus) := D.chart.symm.compactSpace
    exact (isClosed_le (by fun_prop) continuous_const).isCompact
  have hoff : ∀ x ∈ Surface.cutCore D.genus,
      (D.chart x : EuclideanSpace ℝ (Fin 3)) ∈ D.surface \ D.knot.carrier := fun x hx => by
    refine ⟨(D.chart x).2, fun h => ?_⟩
    have : (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 - 9 * Surface.StandardCut.param D.genus ^ 2 := hx
    linarith [(D.chart_mem_knot x).1 h, Surface.StandardCut.lt_level D.genus]
  obtain ⟨δ, hδ, hδw⟩ : ∃ δ, 0 < δ ∧
      ∀ (x : Surface.StandardCut.carrier D.genus) (hx : x ∈ Surface.cutCore D.genus),
        δ ≤ w ⟨_, hoff x hx⟩ := by
    have : CompactSpace (Surface.cutCore D.genus) := isCompact_iff_compactSpace.1 hcore
    have hc : Continuous fun x : Surface.cutCore D.genus => w ⟨_, hoff x x.2⟩ :=
      hwc.comp ((continuous_subtype_val.comp
        (D.chart.continuous.comp continuous_subtype_val)).subtype_mk _)
    rcases isEmpty_or_nonempty (Surface.cutCore D.genus) with h | h
    · exact ⟨1, one_pos, fun x hx => (h.false ⟨x, hx⟩).elim⟩
    obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    exact ⟨_, (hw _).1, fun x hx => hmin (mem_univ ⟨x, hx⟩)⟩
  -- regularity near the ovals
  have hreg : ∀ᶠ v : ℝ × ℝ in 𝓝 0, ∀ k, ∀ t ∈ Icc (0 : ℝ) (2 * π),
      Injective (fderiv ℝ (D.beside k) (t, v)) := by
    refine eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_
    have hc : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => fderiv ℝ (D.beside k) (q.2, q.1)) (0, t) := by
      refine ContinuousAt.comp' (g := fderiv ℝ (D.beside k)) ?_ (by fun_prop)
      exact ((D.contDiffAt_beside k (q := (t, (0, 0))) (D.abs_zero_lt_bandWidth k)).fderiv_right
        (m := ∞) (by simp)).continuousAt
    exact hc.eventually ((ContinuousLinearMap.isOpen_injective).mem_nhds
      (D.injective_fderiv_beside k t))
  obtain ⟨ε, hε, hεreg⟩ := Metric.eventually_nhds_iff.1 hreg
  obtain ⟨η, hη, hηbw, hηδ, hηε⟩ : ∃ η : ℝ, 0 < η ∧
      (Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus) ∧ η ≤ δ ∧ η ≤ ε := by
    rcases isEmpty_or_nonempty (Fin D.genus) with h | ⟨⟨k₀⟩⟩
    · exact ⟨min δ ε, lt_min hδ hε, fun k => h.elim k, min_le_left _ _, min_le_right _ _⟩
    exact ⟨min (min δ ε) (Surface.StandardSolid.bandWidth D.genus),
      lt_min (lt_min hδ hε) (Surface.StandardSolid.bandWidth_pos k₀), fun _ => min_le_right _ _,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  -- the collar coordinates of a point beside an oval
  have hcol : ∀ k t a b, |a| < η → |b| < η →
      ∃ (hx : D.band k (t, a) ∈ D.surface \ D.knot.carrier)
        (hs : b / w ⟨_, hx⟩ ∈ Ioo (-1 : ℝ) 1),
        D.beside k (t, a, b) = Φ (⟨_, hx⟩, ⟨_, hs⟩) := fun k t a b ha hb => by
    have hlt := ha.trans_le (hηbw k)
    obtain ⟨he, -, -, hoffk⟩ := D.band_spec k t a hlt
    have hx : D.band k (t, a) ∈ D.surface \ D.knot.carrier := ⟨he ▸ (D.chart _).2, hoffk⟩
    have hm := Surface.meridianPoint_mem_cutCore k t hlt.le
    have hle : δ ≤ w ⟨_, hx⟩ := by
      have h := hδw _ hm
      convert h using 3
    have hs : b / w ⟨_, hx⟩ ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (hw _).1, div_lt_one (hw _).1]
      linarith
    refine ⟨hx, hs, ?_⟩
    rw [hΦeq, div_mul_cancel₀ _ (hw _).1.ne']
    rfl
  refine ⟨η, hη, hηbw, fun k t a b ha hb => ?_, fun k t a b ha hb => ⟨fun hF => ?_, ?_⟩, ?_⟩
  · obtain ⟨t', ht', e⟩ : ∃ t' ∈ Icc (0 : ℝ) (2 * π), ∃ m : ℤ, t = t' + m * (2 * π) := by
      refine ⟨toIcoMod two_pi_pos 0 t, ?_, toIcoDiv two_pi_pos 0 t, ?_⟩
      · have := toIcoMod_mem_Ico two_pi_pos 0 t
        exact ⟨this.1, by linarith [this.2]⟩
      · rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    obtain ⟨m, rfl⟩ := e
    have hev : (fun q => D.beside k (q + (m * (2 * π), 0, 0))) =ᶠ[𝓝 (t', a, b)] D.beside k := by
      filter_upwards [(isOpen_lt continuous_snd.fst.abs continuous_const).mem_nhds
        (show |((t', a, b) : ℝ × ℝ × ℝ).2.1| < Surface.StandardSolid.bandWidth D.genus from
          ha.trans_le (hηbw k))] with q hq
      obtain ⟨u, a, b⟩ := q
      simpa using Periodic.int_mul (f := fun u => D.beside k (u, a, b))
        (fun u => D.beside_add_two_pi k u b hq) m u
    have h := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at h
    simp only [Prod.mk_add_mk, add_zero] at h
    rw [h]
    exact hεreg (y := (a, b)) (by
      rw [dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt (ha.trans_le hηε) (hb.trans_le hηε)) k t' ht'
  · obtain ⟨hx, hs, he⟩ := hcol k t a b ha hb
    have hk : D.beside k (t, a, b) ∉ D.knot.carrier := he ▸ (Φ _).2
    have h0 := hΦeq ⟨_, hF, hk⟩ ⟨0, by norm_num⟩
    simp only [zero_mul, zero_smul, add_zero] at h0
    have := congrArg Prod.snd (hΦ.injective (Subtype.ext (he.symm.trans h0.symm)))
    have := congrArg Subtype.val this
    simpa [(hw _).1.ne'] using this
  · rintro rfl
    simp only [beside, zero_smul, add_zero]
    rw [(D.band_spec k t a (ha.trans_le (hηbw k))).1]
    exact (D.chart _).2
  · intro k k' t t' a a' b b' ha hb ha' hb' heq
    obtain ⟨hx, hs, he⟩ := hcol k t a b ha hb
    obtain ⟨hx', hs', he'⟩ := hcol k' t' a' b' ha' hb'
    have hp := hΦ.injective (Subtype.ext (he.symm.trans (heq.trans he')))
    have hband : D.band k (t, a) = D.band k' (t', a') :=
      congrArg Subtype.val (congrArg Prod.fst hp)
    have hbb : b = b' := by
      have h := congrArg Subtype.val (congrArg Prod.snd hp)
      simp only at h
      rwa [show w ⟨_, hx'⟩ = w ⟨_, hx⟩ from congrArg w (Subtype.ext hband.symm),
        div_left_inj' (hw _).1.ne'] at h
    have hl := (ha.trans_le (hηbw k)).le
    have hl' := (ha'.trans_le (hηbw k')).le
    rw [(D.band_spec k t a (ha.trans_le (hηbw k))).1,
      (D.band_spec k' t' a' (ha'.trans_le (hηbw k'))).1] at hband
    have hpt : Surface.StandardSolid.meridianPoint k t a =
        Surface.StandardSolid.meridianPoint k' t' a' :=
      congrArg Subtype.val (D.chart.injective (Subtype.ext hband))
    have h0 : Surface.holeCentre D.genus k + a = Surface.holeCentre D.genus k' + a' :=
      congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hpt
    obtain rfl : k = k' := by
      by_contra hne
      have h := Surface.StandardSolid.two_radius_lt_abs_sub (Ne.symm hne)
        (x := Surface.holeCentre D.genus k + a) (by
          rw [add_sub_cancel_left]
          unfold Surface.StandardSolid.bandWidth at hl
          linarith [Surface.holeRadius_pos k])
      rw [h0, add_sub_cancel_left] at h
      unfold Surface.StandardSolid.bandWidth at hl'
      linarith [Surface.holeRadius_pos k]
    obtain rfl : a = a' := by linarith
    refine ⟨rfl, ?_, rfl, hbb⟩
    have h := congrArg (Surface.StandardSolid.discCoord k) hpt
    rw [Surface.StandardSolid.meridianPoint, Surface.StandardSolid.meridianPoint,
      Surface.StandardSolid.discCoord_discPoint k hl (Circle.norm_coe _).le,
      Surface.StandardSolid.discCoord_discPoint k hl (Circle.norm_coe _).le] at h
    exact Circle.ext (congrArg Prod.fst h)

/-- The open ball without the pushed surface. -/
def ballCompl : Set (EuclideanSpace ℝ (Fin 4)) := ball 0 1 \ Subtype.val '' D.pushed

/-- The open ball without the pushed surface is open. -/
theorem isOpen_ballCompl : IsOpen D.ballCompl :=
  isOpen_ball.sdiff (((isCompact_pushedSurface D.isPushDepth
    (isCompact_stereoInv_image D.isSeifert)).image continuous_subtype_val).isClosed)

/-- The radial scale of the rims. -/
def rimScale : ℝ := min D.level (1 - D.level)

/-- The radial scale is positive. -/
theorem rimScale_pos : 0 < D.rimScale := lt_min D.level_pos (by linarith [D.level_lt_one])

/-- The coordinates around the pushed oval in polar form, of width `η`. -/
def rimPolar (η : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  depthPoint (D.beside k (q.2.1, η * squash q.2.2.1, η * squash q.2.2.2),
    1 - D.level + D.rimScale * (q.1 - 1))

/-- The coordinates around the pushed oval of width `η`. -/
def rimMap (η : ℝ) : Coords → EuclideanSpace ℝ (Fin 4) := polarMap (D.rimPolar k η)

/-- **The rims.**  For arbitrarily small widths the coordinates are rims for the open ball without
the pushed surface, with disjoint targets in the open ball, that show the pushed surface as the
model annulus and the pushed oval as its core circle, and have radial form. -/
theorem exists_rims {η₀ : ℝ} (hη₀ : 0 < η₀) : ∃ (η : ℝ) (ρ : Fin D.genus → OpenPartialHomeomorph
      Coords (EuclideanSpace ℝ (Fin 4))),
    0 < η ∧ η ≤ η₀ ∧ (Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus) ∧
    (∀ k, IsRim (ρ k) D.ballCompl) ∧
    (Pairwise fun i j => Disjoint (ρ i).target (ρ j).target) ∧
    (∀ k, ∀ p ∈ rimDomain, ‖ρ k p‖ < 1) ∧
    (∀ k, ∀ p ∈ rimDomain, ρ k p ∈ Subtype.val '' D.pushed ↔ p ∈ modelAnnulus) ∧
    (∀ k, ρ k '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) =
      Subtype.val '' pushedSurface (stereoInv '' range (D.curve (.inr k))) D.depth) ∧
    ∀ k r t s u, 0 < r → ρ k (polarPoint r t, s, u) =
      (1 - D.level + D.rimScale * (r - 1)) •
        (stereoInv (D.band k (t, η * squash s) +
          (η * squash u) • D.normal (D.band k (t, η * squash s))) :
          EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨η₁, hη₁, hηbw₁, hreg₁, hmem₁, hinj₁⟩ := D.exists_width
  obtain ⟨η, hη, hη₁', hη₀'⟩ : ∃ η, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₀ :=
    ⟨min η₁ η₀, lt_min hη₁ hη₀, min_le_left _ _, min_le_right _ _⟩
  have hηbw : Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus := fun k =>
    hη₁'.trans (hηbw₁ k)
  have hlt₁ : ∀ {a : ℝ}, |a| < η → |a| < η₁ := fun h => h.trans_le hη₁'
  have hreg := fun k t a b ha hb => hreg₁ k t a b (hlt₁ ha) (hlt₁ hb)
  have hmem := fun k t a b ha hb => hmem₁ k t a b (hlt₁ ha) (hlt₁ hb)
  have hinj := fun k k' t t' a a' b b' ha hb ha' hb' =>
    hinj₁ k k' t t' a a' b b' (hlt₁ ha) (hlt₁ hb) (hlt₁ ha') (hlt₁ hb')
  have hsq : ∀ x, |η * squash x| < η := fun x => by
    rw [abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (abs_squash_lt x)
  have hc0 := D.rimScale_pos
  have hc1 : D.rimScale ≤ D.level := min_le_left _ _
  have hc2 : D.rimScale ≤ 1 - D.level := min_le_right _ _
  have hpos : ∀ r, 1 / 2 < r → 0 < 1 - D.level + D.rimScale * (r - 1) := fun r hr => by nlinarith
  have hlt : ∀ r, r < 2 → 1 - D.level + D.rimScale * (r - 1) < 1 := fun r hr => by nlinarith
  have hsmooth : ∀ k, ContDiff ℝ ∞ (D.rimPolar k η) := fun k => contDiff_iff_contDiffAt.2 fun q => by
    refine contDiff_depthPoint.contDiffAt.comp q (ContDiffAt.prodMk ?_ (by fun_prop))
    exact (D.contDiffAt_beside k ((hsq _).trans_le (hηbw k))).comp q
      (ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk
        (contDiffAt_const.mul (contDiff_squash.contDiffAt.comp q (by fun_prop)))
        (contDiffAt_const.mul (contDiff_squash.contDiffAt.comp q (by fun_prop)))))
  have hper : ∀ k r (v : ℝ × ℝ), Periodic (fun t => D.rimPolar k η (r, t, v)) (2 * π) :=
    fun k r v t => by
      simp only [rimPolar, D.beside_add_two_pi k t _ ((hsq _).trans_le (hηbw k))]
  have hne : ∀ p ∈ rimDomain, (p : Coords).1 ≠ 0 := fun p hp h => by
    have := hp.1
    rw [h, norm_zero] at this
    norm_num at this
  -- the differential
  have hderiv : ∀ k, ∀ r, 1 / 2 < r → ∀ (t : ℝ) (v : ℝ × ℝ),
      Injective (fderiv ℝ (D.rimPolar k η) (r, t, v)) := by
    intro k r hr t v
    let B : ℝ × ℝ × ℝ := (t, η * squash v.1, η * squash v.2)
    have hd1 : HasFDerivAt (fun y => η * squash y) _ v.1 :=
      ((contDiff_squash.differentiable (by simp) v.1).hasDerivAt.const_mul η).hasFDerivAt
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ => η * squash q.2.2.1) _ (r, t, v) :=
      HasFDerivAt.comp (g := fun y => η * squash y) (r, t, v) hd1
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => η * squash y) _ v.2 :=
      ((contDiff_squash.differentiable (by simp) v.2).hasDerivAt.const_mul η).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ => η * squash q.2.2.2) _ (r, t, v) :=
      HasFDerivAt.comp (g := fun y => η * squash y) (r, t, v) hd2
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt
    have h3 := ((D.contDiffAt_beside k (q := B) ((hsq _).trans_le (hηbw k))).differentiableAt
      (by simp)).hasFDerivAt
    have hA := h3.comp (r, t, v)
      ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt).prodMk (h1.prodMk h2))
    have hR : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ => 1 - D.level + D.rimScale * (q.1 - 1)) _
        (r, t, v) :=
      ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt).sub_const (1 : ℝ)).const_mul
        D.rimScale).const_add (1 - D.level)
    have hP := ((contDiff_depthPoint.differentiable (by simp))
      (D.beside k B, 1 - D.level + D.rimScale * (r - 1))).hasFDerivAt
    have h := (hP.comp (r, t, v) (hA.prodMk hR)).fderiv
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    change fderiv ℝ (D.rimPolar k η) (r, t, v) = _ at h
    rw [h] at hx
    have hx' := injective_fderiv_depthPoint (q := (D.beside k B, _)) (hpos r hr)
      (hx.trans (map_zero _).symm)
    obtain ⟨x₀, x₁, x₂, x₃⟩ := x
    simp [hc0.ne'] at hx'
    have hy := hreg k t _ _ (hsq v.1) (hsq v.2) (hx'.1.trans (map_zero _).symm)
    simpa [Prod.ext_iff, hx'.2, deriv_squash_ne_zero, hη.ne'] using hy
  have hpolar : ∀ k (p : Coords), p ∈ rimDomain → D.rimMap k η p =
      D.rimPolar k η (‖p.1‖, (toComplex p.1).arg, p.2) := fun k p _ => rfl
  have hexists : ∀ k, ∃ e : OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4)),
      e.source = rimDomain ∧ e.target = D.rimMap k η '' rimDomain ∧
      (∀ x, e x = D.rimMap k η x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := fun k => by
    refine OpenPartialHomeomorph.exists_of_injOn_bijective_fderiv isOpen_rimDomain
      (fun p hp => contDiffAt_polarMap (hsmooth k) (hper k) (hne p hp)) ?_ ?_
    · intro p hp p' hp' h
      have hd := depthPoint_inj (hpos _ hp.1) (hpos _ hp'.1) h
      obtain ⟨-, he, ha, hb⟩ := hinj k k _ _ _ _ _ _ (hsq _) (hsq _) (hsq _) (hsq _)
        (congrArg Prod.fst hd)
      have hn : ‖p.1‖ = ‖p'.1‖ := by
        have h := congrArg Prod.snd hd
        simp only [add_right_inj, mul_eq_mul_left_iff, hc0.ne', or_false, sub_left_inj] at h
        exact h
      refine Prod.ext ?_ (Prod.ext (injective_squash (mul_left_cancel₀ hη.ne' ha))
        (injective_squash (mul_left_cancel₀ hη.ne' hb)))
      rw [← polarPoint_norm_arg p.1, ← polarPoint_norm_arg p'.1, hn]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      rw [show (toComplex p.1).arg = (toComplex p'.1).arg + m * (2 * π) from hm]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [polarPoint]
    · intro p hp
      have h := bijective_fderiv_polarMap (hsmooth k) (hper k) (by simp) (r := ‖p.1‖)
        (norm_pos_iff.2 (hne p hp)) (hderiv k _ hp.1 (toComplex p.1).arg p.2)
      rwa [polarPoint_norm_arg, Prod.mk.eta] at h
  choose ρ hsrc htgt hρ hcd hcds using hexists
  have hball : ∀ k, ∀ p ∈ rimDomain, ‖ρ k p‖ < 1 := fun k p hp => by
    rw [hρ, hpolar k p hp, rimPolar, norm_depthPoint (hpos _ hp.1).le]
    exact hlt _ hp.2
  have hsurf : ∀ k, ∀ p ∈ rimDomain, ρ k p ∈ Subtype.val '' D.pushed ↔ p ∈ modelAnnulus := by
    intro k p hp
    have hb0 : η * squash p.2.2 = 0 ↔ p.2.2 = 0 := by
      simp [squash, hη.ne', (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + p.2.2 ^ 2 by positivity)).ne']
    have hd : ∀ a, |a| < η → D.depth (stereoInv (D.beside k ((toComplex p.1).arg, a, 0))) =
        D.level := fun a ha => by
      simpa [beside] using D.depth_band k _ (ha.trans_le (hηbw k))
    rw [hρ, hpolar k p hp]
    constructor
    · rintro ⟨y, ⟨_, ⟨x, hx, rfl⟩, hy⟩, hyp⟩
      have h1 : 0 < 1 - D.depth (stereoInv x) := by
        linarith [D.isPushDepth.lt_one _ (mem_image_of_mem _ hx)]
      have h := depthPoint_inj (q := (x, 1 - D.depth (stereoInv x))) h1 (hpos _ hp.1)
        (hy.symm.trans hyp)
      have hx' : x = D.beside k ((toComplex p.1).arg, η * squash p.2.1, η * squash p.2.2) :=
        congrArg Prod.fst h
      have hb := (hmem k _ _ _ (hsq _) (hsq _)).1 (hx' ▸ hx)
      rw [hb] at hx'
      have h2 := congrArg Prod.snd h
      simp only [hx', hd _ (hsq _)] at h2
      exact ⟨by nlinarith, hb0.1 hb⟩
    · rintro ⟨hn, ht⟩
      obtain ⟨x, hx⟩ : ∃ x, x = D.beside k ((toComplex p.1).arg, η * squash p.2.1, 0) :=
        ⟨_, rfl⟩
      have hxF : x ∈ D.surface := hx ▸ (hmem k _ _ _ (hsq _) (by simpa using hη)).2 rfl
      refine ⟨pushMap D.isPushDepth ⟨stereoInv x, mem_image_of_mem _ hxF⟩,
        ⟨_, mem_image_of_mem _ hxF, rfl⟩, ?_⟩
      show (1 - D.depth (stereoInv x)) • _ = _
      simp only [rimPolar, depthPoint, hn, sub_self, mul_zero, add_zero, hb0.2 ht, hx,
        hd _ (hsq _)]
  refine ⟨η, ρ, hη, hη₀', hηbw, fun k => ⟨hsrc k, hcd k, hcds k, fun p hp => ?_⟩,
    fun i j hij => disjoint_left.2 ?_, hball, hsurf, fun k => ?_, fun k r t s u hr => ?_⟩
  · simp [ballCompl, hball k p hp, hsurf k p hp]
  · rintro _ hi hj
    rw [htgt] at hi hj
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨q, hq, hqp⟩ := hj
    exact hij (hinj i j _ _ _ _ _ _ (hsq _) (hsq _) (hsq _) (hsq _)
      (congrArg Prod.fst (depthPoint_inj (hpos _ hq.1) (hpos _ hp.1) hqp)).symm).1
  · have h0 : squash 0 = 0 := by simp [squash]
    ext y
    constructor
    · rintro ⟨⟨z, s, u⟩, ⟨hz, rfl : s = 0, rfl : u = 0⟩, rfl⟩
      have hmemc : D.bandCore k (toComplex z).arg ∈ range (D.curve (.inr k)) :=
        ⟨_, (D.bandCore_eq k _).symm⟩
      have hxF : D.bandCore k (toComplex z).arg ∈ D.surface :=
        (D.bandCore_eq k _).symm ▸ (D.curve_mem _ _).1
      refine ⟨pushMap D.isPushDepth ⟨_, mem_image_of_mem _ hxF⟩,
        ⟨_, mem_image_of_mem _ hmemc, rfl⟩, ?_⟩
      rw [hρ]
      simp only [pushMap, rimMap, polarMap, rimPolar, depthPoint,
        mem_sphere_zero_iff_norm.1 hz, h0, mul_zero, sub_self, add_zero, beside, zero_smul,
        bandCore, D.depth_band k _ (D.abs_zero_lt_bandWidth k)]
    · rintro ⟨p, ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, hp⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      refine ⟨(polarPoint 1 t, 0, 0),
        ⟨mem_sphere_zero_iff_norm.2 (norm_polarPoint zero_le_one t), rfl, rfl⟩, ?_⟩
      rw [hρ, rimMap, polarMap_polarPoint (hper k) one_pos, hp, D.depth_curve,
        ← D.bandCore_eq k]
      simp only [rimPolar, depthPoint, h0, mul_zero, sub_self, add_zero, beside, zero_smul,
        bandCore]
  · rw [hρ, rimMap, polarMap_polarPoint (hper k) hr]
    rfl

end CutData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne
