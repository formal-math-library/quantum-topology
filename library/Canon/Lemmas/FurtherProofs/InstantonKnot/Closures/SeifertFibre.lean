/-
The capped Seifert surface of the closure of a Seifert map.
-/
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.PuncturedTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure

/-!
# The capped Seifert surface

In the closure of a Seifert map the fibre over `1` of the extension is the Seifert surface, pushed
out of the tube, together with a punctured torus.  So it has one handle more than the Seifert
surface.

## Main definitions and results

* `InstantonKnot.pushTube`: the push of the tube off the knot.
* `InstantonKnot.IsSeifertMap.isOfType_cappedDual`: the genus of the capped surface.
-/

open Set Filter Topology Real Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

/-- The plane, pushed off the origin along the real axis. -/
def pushPlane (w : ℂ) : ℂ := w + (max 0 (3 / 2 * (1 - ‖w‖ / 2)) : ℝ)

/-- The push is the identity outside the disc of radius `2`. -/
theorem pushPlane_of_le {w : ℂ} (hw : 2 ≤ ‖w‖) : pushPlane w = w := by
  rw [pushPlane, max_eq_left (by linarith), Complex.ofReal_zero, add_zero]

/-- The push of a point of the positive real axis. -/
theorem pushPlane_ofReal {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) :
    pushPlane r = ((3 / 2 + r / 4 : ℝ) : ℂ) := by
  rw [pushPlane, Complex.norm_real, Real.norm_of_nonneg h0, max_eq_right (by linarith)]
  push_cast
  ring

/-- The push is continuous. -/
theorem continuous_pushPlane : Continuous pushPlane := by
  unfold pushPlane
  fun_prop

section Push

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The push of the tube off the knot. -/
def pushTube : M → M := extend (T 0) (fun p => T 0 (p.1, pushPlane p.2)) id

/-- The push in the tube. -/
theorem pushTube_apply (t : ℝ) (w : ℂ) : pushTube T (T 0 (t, w)) = T 0 (t, pushPlane w) := by
  refine FactorsThrough.extend_apply ?_ _ (t, w)
  rintro ⟨s, v⟩ ⟨s', v'⟩ h
  obtain ⟨-, rfl, k, hk⟩ := T.apply_eq_iff.1 h
  exact T.apply_eq_iff.2 ⟨rfl, rfl, k, hk⟩

/-- The push is the identity off the tube. -/
theorem pushTube_of_notMem {y : M} (hy : y ∉ range (T 0)) : pushTube T y = y :=
  extend_apply' _ _ _ hy

/-- The push is continuous. -/
theorem continuous_pushTube [IsManifold (𝓡 3) ∞ M] [T2Space M] : Continuous (pushTube T) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range (T 0)
  · obtain ⟨p, rfl⟩ := hy
    have h : Continuous fun p : ℝ × ℂ => pushTube T (T 0 p) := by
      simp only [pushTube_apply T _ _]
      exact (T.contMDiff_self 0).continuous.comp
        (continuous_fst.prodMk (continuous_pushPlane.comp continuous_snd))
    exact (tendsto_map'_iff.2 (h.tendsto p)).mono_left ((T.isOpenMap 0).nhds_le p)
  · refine continuousAt_id.congr ?_
    filter_upwards [(T.isCompact_image_closedBall 0 2).isClosed.isOpen_compl.mem_nhds
      fun h => hy (image_subset_range _ _ h)] with z hz
    by_cases hz' : z ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hz'
      rw [pushTube_apply, pushPlane_of_le]
      · rfl
      · exact (not_le.1 fun hw => hz ⟨(t, w), ⟨trivial, by simpa using hw⟩, rfl⟩).le
    · exact (pushTube_of_notMem T hz').symm

end Push

section Cap

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The points of the square in the torus are those of the chart. -/
theorem exists_squareChart {y : T3} (hy : y ∈ openSquare) :
    ∃ v, squareLevel (squareCoord y) = planeLevel ‖v‖ ∧
      squareChart v = (torusCoord 1 y, torusCoord 2 y) := by
  obtain ⟨⟨hu, hv⟩, he⟩ := squareCoord_mem hy
  obtain ⟨v, hv⟩ := exists_planeToSquare hu hv
  refine ⟨v, by rw [← hv, squareLevel_planeToSquare], ?_⟩
  rw [← hv] at he
  exact Prod.ext ((torusCoord_one _ _ _).symm.trans (congrArg _ he))
    ((torusCoord_two _ _ _).symm.trans (congrArg _ he))

/-- The punctured torus lies in the piece. -/
theorem torusPoint_mem_piece {x : Circle × Circle} (hx : x ∈ puncturedTorus) :
    torusPoint 1 x.1 x.2 ∈ piece := by
  rw [mem_piece_iff, mem_squareSublevel_iff (by norm_num)]
  rintro ⟨h1, h2⟩
  obtain ⟨v, hv, hvx⟩ := exists_squareChart h1
  rw [torusCoord_one, torusCoord_two] at hvx
  have h3 : 1 ≤ ‖v‖ := squareChart_mem_puncturedTorus_iff.1 (hvx ▸ hx)
  rw [hv, planeLevel, ← show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
    sq_le_sq₀ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) two_pos] at h2
  linarith

/-- The punctured torus in the closure. -/
def capTorus (x : puncturedTorus) : Closed T :=
  (gluing T).inr ⟨torusPoint 1 x.1.1 x.1.2, torusPoint_mem_piece x.2⟩

/-- The punctured torus is embedded in the closure. -/
theorem isClosedEmbedding_capTorus : IsClosedEmbedding (capTorus T) := by
  have hc : CompactSpace puncturedTorus := isOfType_puncturedTorus.compactSpace
  refine Continuous.isClosedEmbedding ((gluing T).continuous_inr.comp (Continuous.subtype_mk
    (continuous_torusPoint.comp (f := fun x : puncturedTorus => ((1 : Circle), x.1.1, x.1.2))
      (by fun_prop)) _)) fun x y h => ?_
  have h1 := congrArg Subtype.val ((gluing T).inr_injective h)
  exact Subtype.ext (Prod.ext (by simpa using congrArg (torusCoord 1) h1)
    (by simpa using congrArg (torusCoord 2) h1))

/-- The radius in the chart of the points of the tube at distance `r` from the knot. -/
def chartRadius (r : ℝ) : ℝ := (2 * (r - 1))⁻¹

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A point of the tube over the positive real axis as a point of the chart. -/
theorem toTorus_eq {r : ℝ} (hr : 1 < r) (t : ℝ) :
    toTorus T (T 0 (t, r)) = squareInTorus 1 (planeToSquare (chartRadius r * Circle.exp t)) := by
  have h0 : 0 < chartRadius r := inv_pos.2 (by linarith)
  have hr0 : 0 < r := by linarith
  have h1 : phase (r : ℂ) = 1 := by simpa using phase_ofReal_mul hr0 1
  have h2 : planeLevel (chartRadius r) = (r ^ 2)⁻¹ := by
    have h3 : r - 1 ≠ 0 := by linarith
    rw [planeLevel, chartRadius, ← inv_pow, show (2 * (r - 1))⁻¹ + 1 / 2 = (2 * (r - 1))⁻¹ * r by
      field_simp
      ring]
    exact congrArg (· ^ 2) (div_mul_cancel_left₀ h0.ne' r)
  rw [toTorus, (shell_data T).2, discCoord_apply, h1, planeToSquare, norm_mul, Circle.norm_coe,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
    Real.norm_of_nonneg hr0.le, h2, mul_div_cancel_left₀ _ (by exact_mod_cast h0.ne')]

/-- Where the pieces of the closure overlap, a point of the tube over the positive real axis is a
point of the chart. -/
theorem inl_eq_inr_iff_squareChart {r : ℝ} (h1 : 1 < r) (h2 : r < 2) (t : ℝ)
    (hx : T 0 (t, r) ∈ exteriorInterior T) (y : piece) :
    (gluing T).inl ⟨T 0 (t, r), hx⟩ = (gluing T).inr y ↔
      y.1 = squareInTorus 1 (planeToSquare (chartRadius r * Circle.exp t)) := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [(gluing T).inl_eq_inr_iff, ← toTorus_eq T h1, ← coe_toPiece T (by rw [hn]; exact h1.le)
    (by rw [hn]; exact h2)]
  exact ⟨fun h => congrArg Subtype.val h.2.symm, fun h =>
    ⟨⟨(t, r), ⟨trivial, mem_ball_zero_iff.2 (by rw [hn]; exact h2)⟩, rfl⟩, Subtype.ext h.symm⟩⟩

end Cap

namespace IsSeifertMap

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}
  {T : Knot.Tube K} {F : Set Z} {δ : ℝ} {θ : Z → ℂ} (h : IsSeifertMap T F δ θ oZ)
include h

/-- In the tube of radius `2` the surface is the positive real axis. -/
theorem apply_mem_iff {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 2) : T 0 (t, w) ∈ F ↔ w = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw0
  · have h0 : T 0 (t, 0) ∈ K.carrier := by
      rw [T.core, GaugeAnalysis.carrier_eq_range]
      exact mem_range_self t
    exact iff_of_true ((h.isSeifertSurface.2.2 _ h0).mem h0) (by simp)
  · have hK : T 0 (t, w) ∉ K.carrier := by
      rw [GaugeAnalysis.carrier_eq_range]
      exact T.apply_mem_compl_range 0 t hw0
    have hn : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)]
    rw [← h.eq_one_iff _ hK, h.apply_tube t w hw0 hw, collapse_eq_one_iff h.pos h.le_one hn,
      div_eq_one_iff_eq (by exact_mod_cast norm_ne_zero_iff.2 hw0)]

/-- The positive real axis of the tube lies in the surface. -/
theorem apply_ofReal_mem {t r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : T 0 (t, (r : ℂ)) ∈ F := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  rw [h.apply_mem_iff (by rwa [hn]), hn]

/-- The push moves the surface in the tube along the positive real axis, and fixes the rest. -/
theorem pushTube_cases {y : Z} (hy : y ∈ F) :
    (∃ t r : ℝ, 0 ≤ r ∧ r ≤ 2 ∧ y = T 0 (t, (r : ℂ)) ∧
      pushTube T y = T 0 (t, ((3 / 2 + r / 4 : ℝ) : ℂ))) ∨
    ((∀ t w, ‖w‖ ≤ 2 → y ≠ T 0 (t, w)) ∧ pushTube T y = y) := by
  by_cases hT : ∃ t w, ‖w‖ ≤ 2 ∧ y = T 0 (t, w)
  · obtain ⟨t, w, hw, rfl⟩ := hT
    refine Or.inl ⟨t, ‖w‖, norm_nonneg w, hw, by rw [← (h.apply_mem_iff hw).1 hy], ?_⟩
    rw [← pushPlane_ofReal (norm_nonneg w) hw, ← (h.apply_mem_iff hw).1 hy, pushTube_apply]
  · refine Or.inr ⟨fun t w hw e => hT ⟨t, w, hw, e⟩, ?_⟩
    by_cases hy' : y ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hy'
      rw [pushTube_apply, pushPlane_of_le (not_lt.1 fun hw => hT ⟨t, w, hw.le, rfl⟩)]
    · exact pushTube_of_notMem T hy'

variable [T2Space Z]

/-- The push takes the surface into its part outside the tube. -/
theorem pushTube_mem {y : Z} (hy : y ∈ F) :
    pushTube T y ∈ F ∧ pushTube T y ∈ exteriorInterior T := by
  rcases h.pushTube_cases hy with ⟨t, r, h0, h2, -, e⟩ | ⟨hn, e⟩ <;> rw [e]
  · refine ⟨h.apply_ofReal_mem (by linarith) (by linarith),
      (apply_mem_exteriorInterior_iff T _ _).2 ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · refine ⟨hy, ?_⟩
    by_cases hy' : y ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hy'
      refine (apply_mem_exteriorInterior_iff T _ _).2 (not_le.1 fun hw => ?_)
      exact hn t w (by linarith) rfl
    · show 0 < levelFn T y
      rw [levelFn_of_notMem T hy']
      exact one_pos

/-- The surface, pushed out of the tube, in the closure. -/
def capSheet (y : F) : Closed T := (gluing T).inl ⟨pushTube T y, (h.pushTube_mem y.2).2⟩

/-- The surface, pushed out of the tube, is embedded in the closure. -/
theorem isClosedEmbedding_capSheet : IsClosedEmbedding h.capSheet := by
  have hc : CompactSpace F := h.isSeifertSurface.1.choose_spec.compactSpace
  refine Continuous.isClosedEmbedding ((gluing T).continuous_inl.comp
    (((continuous_pushTube T).comp continuous_subtype_val).subtype_mk _)) fun y z hyz => ?_
  replace hyz : pushTube T y.1 = pushTube T z.1 :=
    congrArg Subtype.val ((gluing T).inl_injective hyz)
  refine Subtype.ext ?_
  have hn {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : ‖((3 / 2 + r / 4 : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  rcases h.pushTube_cases y.2 with ⟨t, r, h0, h2, e, e'⟩ | ⟨hy, e⟩ <;>
    rcases h.pushTube_cases z.2 with ⟨s, q, g0, g2, g, g'⟩ | ⟨hz, g⟩
  · rw [e', g'] at hyz
    obtain ⟨-, hrq, k, hk⟩ := T.apply_eq_iff.1 hyz
    rw [e, g]
    refine T.apply_eq_iff.2 ⟨rfl, ?_, k, hk⟩
    have : 3 / 2 + r / 4 = 3 / 2 + q / 4 := by exact_mod_cast hrq
    exact_mod_cast show r = q by linarith
  · exact absurd (g.symm.trans (hyz.symm.trans e')) (hz _ _ (hn h0 h2))
  · exact absurd (e.symm.trans (hyz.trans g')) (hy _ _ (hn g0 g2))
  · rw [← e, ← g, hyz]

omit [T2Space Z] in
/-- The points of the surface outside the tube of radius `3 / 2` are pushed there. -/
theorem exists_pushTube_eq {y : Z} (hy : y ∈ F)
    (hn : ∀ t w, ‖w‖ < 3 / 2 → y ≠ T 0 (t, w)) : ∃ x ∈ F, pushTube T x = y := by
  rcases h.pushTube_cases hy with ⟨t, r, h0, h2, rfl, -⟩ | ⟨-, e⟩
  · have hr : 3 / 2 ≤ r := not_lt.1 fun hr => hn t r (by
      rwa [Complex.norm_real, Real.norm_of_nonneg h0]) rfl
    refine ⟨T 0 (t, ((4 * (r - 3 / 2) : ℝ) : ℂ)),
      h.apply_ofReal_mem (by linarith) (by linarith), ?_⟩
    rw [pushTube_apply, pushPlane_ofReal (by linarith) (by linarith)]
    congr 3
    ring
  · exact ⟨y, hy, e⟩

/-- The circle in which the surface and the punctured torus meet. -/
def capCircle (T : Knot.Tube K) (z : Circle) : Closed T :=
  capTorus T ⟨squareChart z, squareChart_mem_puncturedTorus_iff.2 (Circle.norm_coe z).ge⟩

/-- The circle is the push of the knot. -/
theorem capSheet_core (t : ℝ) :
    h.capSheet ⟨T 0 (t, ((0 : ℝ) : ℂ)), h.apply_ofReal_mem le_rfl two_pos.le⟩ =
      capCircle T (Circle.exp t) := by
  have e : pushTube T (T 0 (t, ((0 : ℝ) : ℂ))) = T 0 (t, ((3 / 2 : ℝ) : ℂ)) := by
    rw [pushTube_apply, pushPlane_ofReal le_rfl two_pos.le, zero_div, add_zero]
  have hx : T 0 (t, ((3 / 2 : ℝ) : ℂ)) ∈ exteriorInterior T :=
    e ▸ (h.pushTube_mem (h.apply_ofReal_mem (t := t) le_rfl two_pos.le)).2
  refine (congrArg (gluing T).inl (Subtype.ext e)).trans
    ((inl_eq_inr_iff_squareChart T (by norm_num) (by norm_num) t hx _).2 ?_)
  rw [chartRadius, show (2 * ((3 / 2 : ℝ) - 1))⁻¹ = 1 by norm_num, Complex.ofReal_one, one_mul]
  rfl

/-- The fibre over `1` is the surface, pushed out of the tube, together with the punctured torus. -/
theorem setOf_cappedDual_eq :
    {p | cappedDual T δ θ p = 1} = range h.capSheet ∪ range (capTorus T) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · have hx : x.1 ∈ F := (h.eq_one_iff _ (notMem x)).1 hp
      by_cases hn : ∃ t w, ‖w‖ < 3 / 2 ∧ x.1 = T 0 (t, w)
      · obtain ⟨t, w, hw, e⟩ := hn
        have h1 : 1 < ‖w‖ := (apply_mem_exteriorInterior_iff T t w).1 (e ▸ x.2)
        have hw' : w = ‖w‖ := (h.apply_mem_iff (t := t) (by linarith)).1 (e ▸ hx)
        rw [hw'] at e
        have hv : 1 ≤ ‖(chartRadius ‖w‖ : ℂ) * Circle.exp t‖ := by
          have h0 : 0 < chartRadius ‖w‖ := inv_pos.2 (by linarith)
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
          exact (one_le_inv₀ (by linarith)).2 (by linarith)
        refine Or.inr ⟨⟨_, squareChart_mem_puncturedTorus_iff.2 hv⟩, ?_⟩
        exact ((inl_eq_inr_iff_squareChart T h1 (by linarith) t (e ▸ x.2) _).2 rfl).symm.trans
          (congrArg (gluing T).inl (Subtype.ext e.symm))
      · obtain ⟨z, hz, e⟩ := h.exists_pushTube_eq hx fun t w hw e => hn ⟨t, w, hw, e⟩
        exact Or.inl ⟨⟨z, hz⟩, congrArg (gluing T).inl (Subtype.ext e)⟩
    · have h0 := (h.cappedDual_inr_eq_one_iff y).1 hp
      by_cases hx : (torusCoord 1 y.1, torusCoord 2 y.1) ∈ puncturedTorus
      · refine Or.inr ⟨⟨_, hx⟩, congrArg (gluing T).inr (Subtype.ext ?_)⟩
        show torusPoint 1 (torusCoord 1 y.1) (torusCoord 2 y.1) = y.1
        rw [← h0, torusPoint_torusCoord]
      · obtain ⟨v, hv, e⟩ := not_not.1 hx
        have hy : y.1 = squareInTorus 1 (planeToSquare v) := by
          rw [← torusPoint_squareChart, e, ← h0, torusPoint_torusCoord]
        have hs : y.1 ∈ openSquare :=
          hy ▸ squareInTorus_mem_openSquare 1 (planeToSquare_mem v).1 (planeToSquare_mem v).2
        obtain ⟨v', hl, e'⟩ := exists_squareChart hs
        obtain rfl := isOpenEmbedding_squareChart.injective (e'.trans e.symm)
        have hl' := (squareLevel_mem hs y.2).1
        rw [hl, planeLevel, ← show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
          sq_lt_sq₀ (by norm_num) (by positivity), div_lt_div_iff₀ two_pos (by positivity)] at hl'
        have hv1 : ‖v'‖ < 1 := mem_ball_zero_iff.1 hv
        have hv0 : 1 / 2 < ‖v'‖ := by linarith
        have hr : 1 / 2 < (2 * ‖v'‖)⁻¹ ∧ (2 * ‖v'‖)⁻¹ < 1 :=
          ⟨by rw [one_div, inv_lt_inv₀ two_pos (by linarith)]; linarith,
            inv_lt_one_of_one_lt₀ (by linarith)⟩
        set r := 1 + (2 * ‖v'‖)⁻¹ with hrdef
        have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hc : (chartRadius r : ℂ) * Circle.exp (Complex.arg v') = v' := by
          rw [show chartRadius r = ‖v'‖ by
            rw [chartRadius, hrdef, add_sub_cancel_left]
            field_simp, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
        have hx : T 0 (Complex.arg v', (r : ℂ)) ∈ exteriorInterior T :=
          (apply_mem_exteriorInterior_iff T _ _).2 (by rw [hn]; linarith)
        have hp := (inl_eq_inr_iff_squareChart T (by linarith) (by linarith) _ hx y).2
          (hy.trans (by rw [hc]))
        obtain ⟨z, hz, ez⟩ := h.exists_pushTube_eq
          (h.apply_ofReal_mem (t := Complex.arg v') (r := r) (by linarith) (by linarith))
          fun t w hw e => by
            rw [← T.disc_eq_of_apply_eq e, hn] at hw
            linarith
        exact Or.inl ⟨⟨z, hz⟩, (congrArg (gluing T).inl (Subtype.ext ez)).trans hp⟩
  · rintro (⟨y, rfl⟩ | ⟨x, rfl⟩)
    · exact (h.eq_one_iff _ (notMem ⟨_, (h.pushTube_mem y.2).2⟩)).2 (h.pushTube_mem y.2).1
    · exact (h.cappedDual_inr_eq_one_iff _).2 (torusCoord_zero _ _ _)

/-- The surface and the punctured torus meet in the circle. -/
theorem range_capSheet_inter : range h.capSheet ∩ range (capTorus T) = range (capCircle T) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨y, rfl⟩, x, hx⟩
    obtain ⟨hU, -⟩ := (gluing T).inl_eq_inr_iff.1 hx.symm
    obtain ⟨t', w, -, hw, e''⟩ := exists_of_mem_shellBand T hU
    rcases h.pushTube_cases y.2 with ⟨t, r, h0, h2, e, e'⟩ | ⟨hn, e⟩
    · have hq : 3 / 2 + r / 4 < 2 := by
        rwa [T.disc_eq_of_apply_eq (e''.trans e'), Complex.norm_real,
          Real.norm_of_nonneg (by linarith)] at hw
      have hv := (inl_eq_inr_iff_squareChart T (by linarith) hq t
        (e' ▸ (h.pushTube_mem y.2).2) _).1
        ((congrArg (gluing T).inl (Subtype.ext e'.symm)).trans hx.symm)
      set v := (chartRadius (3 / 2 + r / 4) : ℂ) * Circle.exp t with hvdef
      rw [← torusPoint_squareChart] at hv
      have hxv : x.1 = squareChart v := Prod.ext (by simpa using congrArg (torusCoord 1) hv)
        (by simpa using congrArg (torusCoord 2) hv)
      have h3 : 1 ≤ ‖v‖ := squareChart_mem_puncturedTorus_iff.1 (hxv ▸ x.2)
      have h4 : 0 < chartRadius (3 / 2 + r / 4) := inv_pos.2 (by linarith)
      rw [hvdef, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h4.le,
        chartRadius, one_le_inv₀ (by linarith)] at h3
      obtain rfl : r = 0 := by linarith
      exact ⟨Circle.exp t,
        (h.capSheet_core t).symm.trans (congrArg h.capSheet (Subtype.ext e.symm))⟩
    · exact absurd (e.symm.trans e''.symm) (hn _ _ hw.le)
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, (h.capSheet_core (Complex.arg z)).trans (by rw [Circle.exp_arg])⟩, mem_range_self _⟩

/-- **The capped Seifert surface has one handle more than the Seifert surface.** -/
theorem isOfType_cappedDual {g : ℕ} (hg : Surface.IsOfType F g 1 0) :
    Surface.IsOfType {p | cappedDual T δ θ p = 1} (g + 1) 0 0 := by
  have hA : Surface.IsOfType (range h.capSheet) g 1 0 :=
    hg.of_homeomorph h.isClosedEmbedding_capSheet.isEmbedding.toHomeomorph
  have hB : Surface.IsOfType (range (capTorus T)) 1 1 0 :=
    isOfType_puncturedTorus.of_homeomorph (isClosedEmbedding_capTorus T).isEmbedding.toHomeomorph
  rw [h.setOf_cappedDual_eq]
  refine hA.union_of_inter_eq_range (n₁ := 0) (n₂ := 0) hB (γ := capCircle T) ?_ ?_
    h.range_capSheet_inter ?_ ?_
  · exact (isClosedEmbedding_capTorus T).continuous.comp
      ((isOpenEmbedding_squareChart.continuous.comp continuous_subtype_val).subtype_mk _)
  · exact fun z z' e => Circle.coe_inj.1 (isOpenEmbedding_squareChart.injective
      (congrArg Subtype.val ((isClosedEmbedding_capTorus T).injective e)))
  · rintro ⟨_, hx⟩ ⟨z, rfl⟩
    have e : (⟨capCircle T z, hx⟩ : range h.capSheet) =
        h.isClosedEmbedding_capSheet.isEmbedding.toHomeomorph
          ⟨T 0 (Complex.arg z, ((0 : ℝ) : ℂ)), h.apply_ofReal_mem le_rfl two_pos.le⟩ :=
      Subtype.ext ((congrArg (capCircle T) (Circle.exp_arg z)).symm.trans (h.capSheet_core _).symm)
    rw [e, Surface.isPlanarAt_homeomorph_iff, h.isSeifertSurface.isPlanarAt_iff, not_not]
    show T 0 (Complex.arg z, ((0 : ℝ) : ℂ)) ∈ K.carrier
    rw [Complex.ofReal_zero, T.core, GaugeAnalysis.carrier_eq_range]
    exact mem_range_self _
  · rintro ⟨_, hx⟩ ⟨z, rfl⟩
    exact fun hp => not_isPlanarAt_puncturedTorus z ((Surface.isPlanarAt_homeomorph_iff
      (isClosedEmbedding_capTorus T).isEmbedding.toHomeomorph).1 hp)

end IsSeifertMap

end FurtherProofs.InstantonKnot

end
