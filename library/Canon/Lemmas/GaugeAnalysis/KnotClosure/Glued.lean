/-
The closed manifold made of the exterior of a knot and the torus piece.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.GlueMap
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Gluing the exterior of a knot to the torus piece

The complement of the closed tube and the piece of the three-torus, glued along the shell of radii
between `1` and `2`, form a closed oriented manifold.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.gluing`, `GaugeAnalysis.KnotClosure.Closed`: the gluing and the closed
  manifold, which is Hausdorff and compact.
* `GaugeAnalysis.KnotClosure.exists_orientation`: its orientation extending that of the exterior.
* `GaugeAnalysis.KnotClosure.glueFun`: functions given on the two parts.
-/

open Set Filter Topology Real Function Module
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact'

/-- A map with a left inverse near a point, up to a map with bijective differential, has bijective
differential there. -/
theorem bijective_mfderiv_of_comp {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
    {I'' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H''}
    {N N' N'' : Type*} [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace N']
    [ChartedSpace H' N'] [TopologicalSpace N''] [ChartedSpace H'' N'']
    {f : N → N'} {g : N' → N''} {h : N → N''} {x : N} (hg : MDifferentiableAt I' I'' g (f x))
    (hf : MDifferentiableAt I I' f x) (hgf : g ∘ f =ᶠ[𝓝 x] h)
    (hh : Bijective (mfderiv I I'' h x)) : Bijective (mfderiv I I' f x) := by
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv I I' f x).toLinearMap
  have hi : Injective D := fun v w e => by
    refine hh.1 ?_
    rw [← hgf.mfderiv_eq]
    refine (DFunLike.congr_fun (mfderiv_comp x hg hf) v).trans ?_
    exact (congrArg (mfderiv I' I'' g (f x)) e).trans
      (DFunLike.congr_fun (mfderiv_comp x hg hf) w).symm
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩

/-- The part of the torus where the square has level at most `c`. -/
def squareSublevel (c : ℝ) : Set T3 :=
  (fun q : Circle × ℂ => squareInTorus q.1 q.2) ''
    (univ ×ˢ {z : ℂ | z.re ^ 2 ≤ 1 ∧ z.im ^ 2 ≤ 1 ∧ squareLevel z ≤ c})

/-- The sublevels of the square are closed. -/
theorem isClosed_squareSublevel (c : ℝ) : IsClosed (squareSublevel c) := by
  have hK : IsCompact {z : ℂ | z.re ^ 2 ≤ 1 ∧ z.im ^ 2 ≤ 1 ∧ squareLevel z ≤ c} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
      (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_)
    · refine (isClosed_le (Complex.continuous_re.pow 2) continuous_const).inter
        ((isClosed_le (Complex.continuous_im.pow 2) continuous_const).inter
          (isClosed_le (f := squareLevel) ?_ continuous_const))
      unfold squareLevel
      fun_prop
    · rw [mem_closedBall_zero_iff]
      nlinarith [hz.1, hz.2.1, norm_nonneg z,
        show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by rw [← Complex.sq_norm_sub_sq_re]; ring]
  exact ((isCompact_univ.prod hK).image continuous_squareInTorus).isClosed

/-- Below the level `1` a sublevel lies in the open square. -/
theorem mem_squareSublevel_iff {c : ℝ} (hc : c < 1) {y : T3} :
    y ∈ squareSublevel c ↔ y ∈ openSquare ∧ squareLevel (squareCoord y) ≤ c := by
  constructor
  · rintro ⟨⟨p, z⟩, ⟨-, hu, hv, hl⟩, rfl⟩
    obtain ⟨hu', hv'⟩ : z.re ^ 2 < 1 ∧ z.im ^ 2 < 1 := by
      have e1 : 1 - squareLevel z = (1 - z.re ^ 2) * (1 - z.im ^ 2) := by rw [squareLevel]; ring
      constructor <;> nlinarith
    obtain ⟨hv0, hv1⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hv')
    exact ⟨squareInTorus_mem_openSquare p hu' hv',
      (squareCoord_squareInTorus p hu ⟨hv0, hv1.le⟩).symm ▸ hl⟩
  · rintro ⟨hy, hl⟩
    obtain ⟨⟨hu, hv⟩, he⟩ := squareCoord_mem hy
    exact ⟨(torusCoord 0 y, squareCoord y), ⟨trivial, hu.le, hv.le, hl⟩, he⟩

/-- The piece is the complement of the sublevel `1/4`. -/
theorem mem_piece_iff {y : T3} : y ∈ piece ↔ y ∉ squareSublevel (1 / 4) := Iff.rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The complement of the closed tube. -/
def exteriorInterior : TopologicalSpace.Opens M :=
  ⟨{y | 0 < levelFn T y}, isOpen_lt continuous_const (contMDiff_levelFn T).continuous⟩

/-- The points of the tube in the complement of its closure are those of radius above `1`. -/
theorem apply_mem_exteriorInterior_iff (t : ℝ) (w : ℂ) :
    T 0 (t, w) ∈ exteriorInterior T ↔ 1 < ‖w‖ := by
  show 0 < levelFn T _ ↔ _
  rw [levelFn_apply, profile_pos_iff, sub_pos, one_lt_sq_iff₀ (norm_nonneg w)]

/-- A point of the complement of the closed tube. -/
def basePoint : exteriorInterior T :=
  ⟨T 0 (0, 3), (apply_mem_exteriorInterior_iff T 0 3).2 (by simp)⟩

/-- A point of the piece. -/
def basePiece : piece :=
  ⟨torusPoint 1 (Circle.exp π) 1, mem_piece_of_re_nonpos (by simp)⟩

/-- The open shell in the complement of the closed tube. -/
def shellBand : TopologicalSpace.Opens (exteriorInterior T) :=
  ⟨Subtype.val ⁻¹' (T 0 '' (univ ×ˢ Metric.ball 0 2)),
    ((T.isOpenMap 0) _ (isOpen_univ.prod Metric.isOpen_ball)).preimage continuous_subtype_val⟩

/-- The square part of the piece. -/
def pieceBand : TopologicalSpace.Opens piece :=
  ⟨Subtype.val ⁻¹' openSquare, isOpen_openSquare.preimage continuous_subtype_val⟩

/-- The points of the shell. -/
theorem exists_of_mem_shellBand {x : exteriorInterior T} (hx : x ∈ shellBand T) :
    ∃ (t : ℝ) (w : ℂ), 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ T 0 (t, w) = x.1 := by
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, he⟩ := hx
  refine ⟨t, w, (apply_mem_exteriorInterior_iff T t w).1 ?_, by simpa using hw, he⟩
  rw [he]
  exact x.2

open Classical in
/-- The gluing map, into the piece. -/
def toPiece (y : M) : piece := if h : toTorus T y ∈ piece then ⟨_, h⟩ else basePiece

open Classical in
/-- The inverse gluing map, into the complement of the closed tube. -/
def fromPiece (y : piece) : exteriorInterior T :=
  if h : fromTorus T y.1 ∈ exteriorInterior T then ⟨_, h⟩ else basePoint T

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The gluing map on the shell up to the boundary. -/
theorem coe_toPiece {t : ℝ} {w : ℂ} (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ < 2) :
    (toPiece T (T 0 (t, w))).1 = toTorus T (T 0 (t, w)) := by
  rw [toPiece, dif_pos (toTorus_mem_piece T h₁ h₂)]

/-- The gluing map lands in the square part. -/
theorem toPiece_mem {x : exteriorInterior T} (hx : x ∈ shellBand T) :
    toPiece T x.1 ∈ pieceBand := by
  obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
  show (toPiece T x.1).1 ∈ openSquare
  rw [← e, coe_toPiece T h₁.le h₂]
  exact (toTorus_mem_openSquare T h₁).1

/-- The inverse gluing map lands in the shell. -/
theorem coe_fromPiece {y : piece} (hy : y ∈ pieceBand) :
    (fromPiece T y).1 = fromTorus T y.1 ∧ fromPiece T y ∈ shellBand T := by
  obtain ⟨t, w, e, h₁, h₂, -⟩ := fromTorus_spec T hy y.2
  have hm : fromTorus T y.1 ∈ exteriorInterior T := by
    rw [e]; exact (apply_mem_exteriorInterior_iff T t w).2 h₁
  rw [fromPiece, dif_pos hm]
  exact ⟨rfl, (t, w), ⟨trivial, by simpa using h₂⟩, e.symm⟩

/-- The gluing of the complement of the closed tube and the piece along the shell. -/
def gluing : Manifold.OpenGluing (exteriorInterior T) piece where
  U := shellBand T
  V := pieceBand
  σ x := toPiece T x.1
  τ := fromPiece T
  σ_mem _ hx := toPiece_mem T hx
  τ_mem _ hy := (coe_fromPiece T hy).2
  τ_σ x hx := by
    obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
    refine Subtype.ext ?_
    rw [(coe_fromPiece T (toPiece_mem T hx)).1, ← e, coe_toPiece T h₁.le h₂,
      fromTorus_toTorus T h₁]
  σ_τ y hy := by
    obtain ⟨t, w, e, h₁, h₂, -, h⟩ := fromTorus_spec T hy y.2
    refine Subtype.ext ?_
    rw [(coe_fromPiece T hy).1, e, coe_toPiece T h₁.le h₂, h]
  continuousOn_σ x hx := by
    refine ContinuousAt.continuousWithinAt (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
    have hc : ContinuousAt (toTorus T) x.1 := by
      rw [← e]; exact continuousAt_toTorus T (norm_pos_iff.1 (one_pos.trans h₁))
    refine (hc.comp continuous_subtype_val.continuousAt).congr ?_
    filter_upwards [(shellBand T).isOpen.mem_nhds hx] with z hz
    obtain ⟨s, v, g₁, g₂, g⟩ := exists_of_mem_shellBand T hz
    show toTorus T z.1 = (toPiece T z.1).1
    rw [← g, coe_toPiece T g₁.le g₂]
  continuousOn_τ y hy := by
    refine ContinuousAt.continuousWithinAt (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    have hL := (squareLevel_mem hy y.2).1
    refine (((contMDiffAt_fromSquare T (contMDiff_torusCoord 0 y.1)
      (contMDiffAt_squareCoord hy) (by linarith)).continuousAt).comp
      continuous_subtype_val.continuousAt).congr ?_
    filter_upwards [pieceBand.isOpen.mem_nhds hy] with z hz
    exact (coe_fromPiece T hz).1.symm

/-- The gluing is smooth. -/
theorem isSmooth_gluing : (gluing T).IsSmooth (𝓡 3) (∞ : WithTop ℕ∞) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
    obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
    have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (toTorus T) x.1 := by
      rw [← e]
      exact contMDiffAt_toTorus T (norm_pos_iff.1 (one_pos.trans h₁))
        (discriminant_pos (by positivity) (circle_re_sq_add _)
          (Or.inl (inv_lt_one_of_one_lt₀ (by nlinarith))))
    refine ContMDiffAt.congr_of_eventuallyEq (hs.comp x (contMDiff_subtype_val x)) ?_
    filter_upwards [(shellBand T).isOpen.mem_nhds hx] with z hz
    obtain ⟨s, v, g₁, g₂, g⟩ := exists_of_mem_shellBand T hz
    show (toPiece T z.1).1 = toTorus T z.1
    rw [← g, coe_toPiece T g₁.le g₂]
  · refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
    have hL := (squareLevel_mem hy y.2).1
    refine ContMDiffAt.congr_of_eventuallyEq ((contMDiffAt_fromSquare T
      (contMDiff_torusCoord 0 y.1) (contMDiffAt_squareCoord hy) (by linarith)).comp y
      (contMDiff_subtype_val y)) ?_
    filter_upwards [pieceBand.isOpen.mem_nhds hy] with z hz
    exact (coe_fromPiece T hz).1

/-- The closed manifold. -/
abbrev Closed : Type := (gluing T).Space

instance : IsManifold (𝓡 3) ∞ (Closed T) := (gluing T).isManifold (isSmooth_gluing T)

/-- A point of the complement of the closed tube is outside the tube up to radius `a`. -/
theorem notMem_image_closedBall {x : exteriorInterior T} (hx : x ∉ shellBand T) {a : ℝ}
    (ha : a < 2) : x.1 ∉ T 0 '' (univ ×ˢ Metric.closedBall 0 a) := fun h =>
  hx (image_mono (prod_mono_right (Metric.closedBall_subset_ball ha)) h)

instance : T2Space (Closed T) := by
  refine (gluing T).t2Space fun x y hx hy => ?_
  refine ⟨Subtype.val ⁻¹' (T 0 '' (univ ×ˢ Metric.closedBall 0 (3 / 2)))ᶜ,
    Subtype.val ⁻¹' (squareSublevel (4 / 9))ᶜ,
    ((T.isCompact_image_closedBall 0 (3 / 2)).isClosed.isOpen_compl).preimage
      continuous_subtype_val,
    (isClosed_squareSublevel _).isOpen_compl.preimage continuous_subtype_val,
    notMem_image_closedBall T hx (by norm_num),
    fun h => hy ((mem_squareSublevel_iff (by norm_num)).1 h).1, fun z hz hzU => not_not.2 ?_⟩
  obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hzU
  have hw : 3 / 2 < ‖w‖ := not_le.1 fun h => hz ⟨(t, w), ⟨trivial, by simpa using h⟩, e⟩
  show (toPiece T z.1).1 ∈ squareSublevel _
  obtain ⟨hm, -, hl⟩ := toTorus_mem_openSquare T (t := t) h₁
  rw [← e, coe_toPiece T h₁.le h₂, mem_squareSublevel_iff (by norm_num)]
  exact ⟨hm, hl.le.trans (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith)⟩

instance [CompactSpace M] : CompactSpace (Closed T) := by
  set O : Set T3 := openSquare ∩ {y | squareLevel (squareCoord y) < 4 / 9} with hO
  have hOo : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun y => squareLevel (squareCoord y))
      (fun y hy => ?_) isOpen_openSquare isOpen_Iio
    have hc : Continuous squareLevel := by unfold squareLevel; fun_prop
    exact (hc.continuousAt.comp (contMDiffAt_squareCoord hy).continuousAt).continuousWithinAt
  refine (gluing T).compactSpace
    (K₁ := Subtype.val ⁻¹' (T 0 '' (univ ×ˢ Metric.ball 0 (3 / 2)))ᶜ)
    (K₂ := Subtype.val ⁻¹' Oᶜ) ?_ ?_ (fun x => ?_) (fun y => ?_)
  · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact ((T.isOpenMap 0) _ (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl.isCompact
    · rw [Subtype.range_coe_subtype]
      intro y hy
      by_cases h : y ∈ range (T 0)
      · obtain ⟨⟨t, w⟩, rfl⟩ := h
        refine (apply_mem_exteriorInterior_iff T t w).2 (lt_of_not_ge fun hw => hy ?_)
        exact ⟨(t, w), ⟨trivial, mem_ball_zero_iff.2 (hw.trans_lt (by norm_num))⟩, rfl⟩
      · show 0 < levelFn T y
        rw [levelFn_of_notMem T h]
        exact one_pos
  · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hOo.isClosed_compl.isCompact
    · rw [Subtype.range_coe_subtype]
      intro y hy
      refine mem_piece_iff.2 fun h => hy ?_
      obtain ⟨hs, hl⟩ := (mem_squareSublevel_iff (by norm_num)).1 h
      exact ⟨hs, lt_of_le_of_lt hl (by norm_num)⟩
  · by_cases h : x.1 ∈ T 0 '' (univ ×ˢ Metric.ball 0 (3 / 2))
    · have hU : x ∈ shellBand T :=
        image_mono (prod_mono_right (Metric.ball_subset_ball (by norm_num))) h
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := h
      have h₁ : 1 < ‖w‖ := (apply_mem_exteriorInterior_iff T t w).1 (e ▸ x.2)
      refine Or.inr ⟨hU, fun hcon => ?_⟩
      have hcon' : toTorus T (T 0 (t, w)) ∈ O := by
        rwa [← coe_toPiece T h₁.le (lt_trans (mem_ball_zero_iff.1 hw) (by norm_num)), e]
      have h2 := hcon'.2
      simp only [mem_ofPred_eq, (toTorus_mem_openSquare T (t := t) h₁).2.2] at h2
      rw [inv_lt_comm₀ (by positivity) (by norm_num)] at h2
      nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w]
    · exact Or.inl h
  · by_cases h : y.1 ∈ O
    · refine Or.inr ⟨h.1, fun hcon => ?_⟩
      obtain ⟨t, w, e, h₁, h₂, hl, -⟩ := fromTorus_spec T h.1 y.2
      have h2 : (‖w‖ ^ 2)⁻¹ < 4 / 9 := by rw [hl]; exact h.2
      rw [inv_lt_comm₀ (by positivity) (by norm_num)] at h2
      obtain ⟨⟨s, v⟩, ⟨-, hv⟩, hev⟩ := hcon
      replace hev : T 0 (s, v) = (fromPiece T y).1 := hev
      rw [(coe_fromPiece T h.1).1, e] at hev
      rw [T.disc_eq_of_apply_eq hev, mem_ball_zero_iff] at hv
      nlinarith [norm_nonneg w]
    · exact Or.inl h

/-- The shell is connected. -/
theorem isPreconnected_shellBand : IsPreconnected (shellBand T : Set (exteriorInterior T)) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have e : Subtype.val '' (shellBand T : Set (exteriorInterior T)) =
      (fun a : ℝ × ℝ × ℝ => T 0 (a.1, (a.2.1 : ℂ) * Circle.exp a.2.2)) ''
        (univ ×ˢ (Ioo 1 2 ×ˢ univ)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
      refine ⟨(t, ‖w‖, Complex.arg w), ⟨trivial, ⟨h₁, h₂⟩, trivial⟩, ?_⟩
      simp only [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I, e]
    · rintro ⟨⟨t, r, s⟩, ⟨-, ⟨hr₁, hr₂⟩, -⟩, rfl⟩
      have hw : ‖(r : ℂ) * Circle.exp s‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by simp at hr₁ ⊢; linarith)]
      exact ⟨⟨_, (apply_mem_exteriorInterior_iff T _ _).2 (hw.symm ▸ hr₁)⟩,
        ⟨(t, _), ⟨trivial, mem_ball_zero_iff.2 (hw.symm ▸ hr₂)⟩, rfl⟩, rfl⟩
  refine (congrArg IsPreconnected e).mpr ?_
  refine (isPreconnected_univ.prod (isPreconnected_Ioo.prod isPreconnected_univ)).image _ ?_
  exact ((T.contMDiff_self 0).continuous.comp
    (continuous_fst.prodMk ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_snd.comp continuous_snd)))))).continuousOn

/-- The closed manifold has an orientation that extends that of the exterior. -/
theorem exists_orientation (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ oY : Manifold.Orientation (𝓡 3) (Closed T),
      (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl := by
  set oW := oM.restrictOpens (exteriorInterior T)
  have hs : (gluing T).IsSmooth (𝓡 3) 1 :=
    ⟨fun x hx => ((isSmooth_gluing T).1 x hx).of_le (by simp),
      fun y hy => ((isSmooth_gluing T).2 y hy).of_le (by simp)⟩
  have hb : ∀ x ∈ (gluing T).U, Bijective (mfderiv (𝓡 3) (𝓡 3) (gluing T).σ x) := fun x hx =>
    bijective_mfderiv_of_comp (h := id)
      (((isSmooth_gluing T).2 _ ((gluing T).σ_mem x hx)).mdifferentiableAt (by simp))
      (((isSmooth_gluing T).1 x hx).mdifferentiableAt (by simp))
      (by filter_upwards [(gluing T).U.isOpen.mem_nhds hx] with z hz
          exact (gluing T).τ_σ z hz)
      (by rw [mfderiv_id]; exact bijective_id)
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ (gluing T).U :=
    ⟨⟨T 0 (0, ((3 / 2 : ℝ) : ℂ)), (apply_mem_exteriorInterior_iff T _ _).2 (by norm_num)⟩,
      (0, ((3 / 2 : ℝ) : ℂ)), ⟨trivial, by simp; norm_num⟩, rfl⟩
  let oP := (Manifold.FlatTorus.orientation 3).restrictOpens piece
  rcases Manifold.Orientation.preservesAt_or_neg oW oP (hb x₀ hx₀) with h | h
  · obtain ⟨oY, hY, -⟩ := (gluing T).exists_orientation hs oW oP fun x hx =>
      h.of_isPreconnected (isPreconnected_shellBand T) hs.1 hb hx₀ hx
    exact ⟨oY, hY⟩
  · obtain ⟨oY, hY, -⟩ := (gluing T).exists_orientation hs oW (-oP) fun x hx =>
      h.of_isPreconnected (isPreconnected_shellBand T) hs.1 hb hx₀ hx
    exact ⟨oY, hY⟩

/-- The function on the closed manifold with given restrictions to the two parts. -/
def glueFun {β : Type*} (f : exteriorInterior T → β) (g : piece → β) : Closed T → β := fun p =>
  Sum.elim f (fun y => g y.1) p.val

/-- The glued function on the piece. -/
theorem glueFun_inr {β : Type*} {f : exteriorInterior T → β} {g : piece → β}
    (h : ∀ x ∈ shellBand T, g (toPiece T x.1) = f x) (y : piece) :
    glueFun T f g ((gluing T).inr y) = g y := by
  by_cases hy : y ∈ (gluing T).V
  · rw [(gluing T).inr_of_mem hy]
    show f ((gluing T).τ y) = g y
    rw [← h _ ((gluing T).τ_mem y hy)]
    exact congrArg g ((gluing T).σ_τ y hy)
  · rw [(gluing T).inr_of_notMem hy]
    rfl

/-- A glued function is smooth when its restrictions are. -/
theorem contMDiff_glueFun {f : exteriorInterior T → ℂ} {g : piece → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (h : ∀ x ∈ shellBand T, g (toPiece T x.1) = f x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (glueFun T f g) := by
  intro p
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · have hl := (gluing T).isLocalDiffeomorphAt_inl (isSmooth_gluing T) x
    show ContMDiffAt _ _ _ _ ((gluing T).inl x)
    refine ((hf _).comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
    conv_lhs => rw [← show (gluing T).inl (hl.localInverse z) = z from hz]
    rfl
  · have hl := (gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) y
    show ContMDiffAt _ _ _ _ ((gluing T).inr y)
    refine ((hg _).comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
    conv_lhs => rw [← show (gluing T).inr (hl.localInverse z) = z from hz]
    exact glueFun_inr T h _

end GaugeAnalysis.KnotClosure

end
