/-
The closure of a Seifert map as the exterior of the knot with a product attached.
-/
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertFibre
import Canon.Lemmas.Surface.TypeBoundary

/-!
# The closure of a Seifert map as an exterior with a product attached

The closure of a Seifert map is the exterior of the knot with the product of a punctured torus and a
circle attached: the circles of the product go to meridians and the boundary of the punctured torus
to a longitude on the Seifert surface.  In it the capped surface is the Seifert surface together
with one copy of the punctured torus.

## Main definitions and results

* `InstantonKnot.attachedProduct`, `InstantonKnot.thinExterior`: the two parts of the closure.
* `InstantonKnot.range_thinExterior_union`, `InstantonKnot.range_thinExterior_inter`: they cover it
  and meet in a torus.
* `InstantonKnot.IsSeifertMap.setOf_cappedDual_eq_union`: the capped surface.
-/

open Set Filter Topology Real Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- Whether a point lies in the piece of the torus does not depend on its first coordinate. -/
theorem torusPoint_mem_piece_iff {p q a b : Circle} :
    torusPoint p a b ∈ piece ↔ torusPoint q a b ∈ piece := by
  rw [mem_piece_iff, mem_piece_iff, mem_squareSublevel_iff (by norm_num),
    mem_squareSublevel_iff (by norm_num)]
  simp [openSquare, squareCoord]

/-- The product of the punctured torus and a circle in the closure. -/
def attachedProduct (x : puncturedTorus × Circle) : Closed T :=
  (gluing T).inr ⟨torusPoint x.2 x.1.1.1 x.1.1.2,
    torusPoint_mem_piece_iff.1 (torusPoint_mem_piece x.1.2)⟩

/-- The product is embedded in the closure. -/
theorem isClosedEmbedding_attachedProduct : IsClosedEmbedding (attachedProduct T) := by
  have hc : CompactSpace puncturedTorus := isOfType_puncturedTorus.compactSpace
  refine Continuous.isClosedEmbedding ((gluing T).continuous_inr.comp (Continuous.subtype_mk
    (continuous_torusPoint.comp (f := fun x : puncturedTorus × Circle => (x.2, x.1.1.1, x.1.1.2))
      (by fun_prop)) _)) fun x y h => ?_
  have h1 := congrArg Subtype.val ((gluing T).inr_injective h)
  exact Prod.ext (Subtype.ext (Prod.ext (by simpa using congrArg (torusCoord 1) h1)
    (by simpa using congrArg (torusCoord 2) h1))) (by simpa using congrArg (torusCoord 0) h1)

/-- The tube of radius `3 / 2`. -/
abbrev thickTube : Knot.Tube K := T.scale (3 / 2) (by norm_num)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A point of the tube lies in the exterior of the thicker one from the radius `3 / 2` on. -/
theorem apply_mem_exterior_thickTube_iff {t : ℝ} {w : ℂ} :
    T 0 (t, w) ∈ (thickTube T).exterior ↔ 3 / 2 ≤ ‖w‖ := by
  have h : T 0 (t, w) = thickTube T 0 (t, (2 / 3 : ℝ) * w) := by
    rw [Knot.Tube.scale_apply, ← mul_assoc, ← Complex.ofReal_mul]
    norm_num
  rw [h, Knot.Tube.apply_mem_exterior_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  constructor <;> intro h <;> linarith

/-- The exterior of the thicker tube lies in the complement of the closed tube. -/
theorem mem_exteriorInterior_of_thickTube {y : M} (hy : y ∈ (thickTube T).exterior) :
    y ∈ exteriorInterior T := by
  by_cases h : y ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := h
    have := (apply_mem_exterior_thickTube_iff T).1 hy
    exact (apply_mem_exteriorInterior_iff T t w).2 (by linarith)
  · show 0 < levelFn T y
    rw [levelFn_of_notMem T h]
    exact one_pos

/-- The exterior of the thicker tube in the closure. -/
def thinExterior (y : (thickTube T).exterior) : Closed T :=
  (gluing T).inl ⟨y, mem_exteriorInterior_of_thickTube T y.2⟩

/-- On the exterior of the thicker tube the inclusion of the exterior of the tube is that of the
closure. -/
theorem inclM_eq_thinExterior (x : Shell T) (hx : x.val ∈ (thickTube T).exterior) :
    inclM x = thinExterior T ⟨x.val, hx⟩ :=
  dif_pos (mem_exteriorInterior_of_thickTube T hx)

/-- The exterior is embedded in the closure. -/
theorem isEmbedding_thinExterior : IsEmbedding (thinExterior T) :=
  (gluing T).isOpenEmbedding_inl.isEmbedding.comp
    (IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A point of the tube as a point of the chart of the torus. -/
theorem toTorus_eq_torusPoint {w : ℂ} (hw : 1 < ‖w‖) (t : ℝ) :
    toTorus T (T 0 (t, w)) = torusPoint (phase w) (squareChart (chartRadius ‖w‖ * Circle.exp t)).1
      (squareChart (chartRadius ‖w‖ * Circle.exp t)).2 := by
  have h0 : 0 < chartRadius ‖w‖ := inv_pos.2 (by linarith)
  have h1 : phase ((‖w‖ : ℝ) : ℂ) = 1 := by
    simpa using phase_ofReal_mul (one_pos.trans hw) 1
  have h2 := toTorus_eq T hw t
  rw [toTorus, (shell_data T).2, discCoord_apply, h1, Complex.norm_real, norm_norm] at h2
  rw [torusPoint_squareChart, toTorus, (shell_data T).2, discCoord_apply]
  have h3 := congrArg (torusCoord 1) h2
  have h4 := congrArg (torusCoord 2) h2
  rw [squareInTorus, squareInTorus, torusCoord_one, torusCoord_one] at h3
  rw [squareInTorus, squareInTorus, torusCoord_two, torusCoord_two] at h4
  rw [squareInTorus, squareInTorus, h3, h4]

/-- Where the parts of the closure overlap, a point of the tube is a point of the chart. -/
theorem inl_eq_inr_iff_torusPoint {w : ℂ} (h1 : 1 < ‖w‖) (h2 : ‖w‖ < 2) (t : ℝ)
    (hx : T 0 (t, w) ∈ exteriorInterior T) (y : piece) :
    (gluing T).inl ⟨T 0 (t, w), hx⟩ = (gluing T).inr y ↔
      y.1 = torusPoint (phase w) (squareChart (chartRadius ‖w‖ * Circle.exp t)).1
        (squareChart (chartRadius ‖w‖ * Circle.exp t)).2 := by
  rw [(gluing T).inl_eq_inr_iff, ← toTorus_eq_torusPoint T h1, ← coe_toPiece T h1.le h2]
  exact ⟨fun h => congrArg Subtype.val h.2.symm, fun h =>
    ⟨⟨(t, w), ⟨trivial, mem_ball_zero_iff.2 h2⟩, rfl⟩, Subtype.ext h.symm⟩⟩

/-- The boundary circle of the punctured torus. -/
def puncturedTorusCircle (z : Circle) : puncturedTorus :=
  ⟨squareChart z, squareChart_mem_puncturedTorus_iff.2 (Circle.norm_coe z).ge⟩

/-- The norm of a point of the chart given by the radius in the tube. -/
theorem norm_chartRadius_mul {r : ℝ} (hr : 1 < r) (t : ℝ) :
    ‖(chartRadius r : ℂ) * Circle.exp t‖ = chartRadius r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
  exact Real.norm_of_nonneg (inv_nonneg.2 (by linarith))

/-- A point of the tube of radius at most `3 / 2` lies over the punctured torus. -/
theorem squareChart_chartRadius_mem_iff {r : ℝ} (hr : 1 < r) (t : ℝ) :
    squareChart (chartRadius r * Circle.exp t) ∈ puncturedTorus ↔ r ≤ 3 / 2 := by
  rw [squareChart_mem_puncturedTorus_iff, norm_chartRadius_mul hr, chartRadius,
    one_le_inv₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **The gluing**: the circles of the product are attached to meridians and the boundary circles of
the punctured tori to parallels of the tube. -/
theorem thinExterior_apply (t : ℝ) (z : Circle)
    (h : thickTube T 0 (t, z) ∈ (thickTube T).exterior) : thinExterior T ⟨thickTube T 0 (t, z), h⟩ =
      attachedProduct T (puncturedTorusCircle (Circle.exp t), z) := by
  have hn : ‖((3 / 2 : ℝ) : ℂ) * z‖ = 3 / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine (inl_eq_inr_iff_torusPoint T (hn.symm ▸ by norm_num) (hn.symm ▸ by norm_num) t
    (mem_exteriorInterior_of_thickTube T h) _).2 ?_
  rw [hn, phase_ofReal_mul (by norm_num), chartRadius,
    show (2 * ((3 / 2 : ℝ) - 1))⁻¹ = 1 by norm_num, Complex.ofReal_one, one_mul]
  rfl

/-- **The parts cover the closure.** -/
theorem range_thinExterior_union :
    range (thinExterior T) ∪ range (attachedProduct T) = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · by_cases hx : x.1 ∈ (thickTube T).exterior
    · exact Or.inl ⟨⟨x.1, hx⟩, rfl⟩
    · have hr : x.1 ∈ range (T 0) := by
        by_contra h
        exact hx fun h' => by
          obtain ⟨i, ⟨t, w⟩, -, e⟩ := mem_iUnion.1 h'
          exact h ⟨(t, (3 / 2 : ℝ) * w), by rw [← e, Fin.eq_zero i]; rfl⟩
      obtain ⟨⟨t, w⟩, e⟩ := hr
      have h1 : 1 < ‖w‖ := (apply_mem_exteriorInterior_iff T t w).1 (e ▸ x.2)
      have h2 : ‖w‖ < 3 / 2 := not_le.1 fun h => hx (e ▸ (apply_mem_exterior_thickTube_iff T).2 h)
      refine Or.inr ⟨(⟨_, (squareChart_chartRadius_mem_iff h1 t).2 h2.le⟩, phase w), ?_⟩
      exact ((inl_eq_inr_iff_torusPoint T h1 (by linarith) t (e ▸ x.2) _).2 rfl).symm.trans
        (congrArg (gluing T).inl (Subtype.ext e))
  · by_cases hy : (torusCoord 1 y.1, torusCoord 2 y.1) ∈ puncturedTorus
    · exact Or.inr ⟨(⟨_, hy⟩, torusCoord 0 y.1),
        congrArg (gluing T).inr (Subtype.ext (torusPoint_torusCoord y.1))⟩
    · obtain ⟨v, hv, e⟩ := not_not.1 hy
      have hy : y.1 = squareInTorus (torusCoord 0 y.1) (planeToSquare v) := by
        rw [← torusPoint_squareChart, e, torusPoint_torusCoord]
      have hs : y.1 ∈ openSquare :=
        hy ▸ squareInTorus_mem_openSquare _ (planeToSquare_mem v).1 (planeToSquare_mem v).2
      obtain ⟨v', hl, e'⟩ := exists_squareChart hs
      obtain rfl := isOpenEmbedding_squareChart.injective (e'.trans e.symm)
      obtain ⟨t, w, hf, h1, h2, hw, -⟩ := fromTorus_spec T hs y.2
      have h3 : 3 / 2 ≤ ‖w‖ := by
        have h4 : planeLevel ‖v'‖ < planeLevel 1 :=
          (planeLevel_lt_iff (norm_nonneg _) zero_le_one).2 (mem_ball_zero_iff.1 hv)
        rw [← hl, ← hw, show planeLevel 1 = 4 / 9 by norm_num [planeLevel],
          inv_lt_comm₀ (by positivity) (by norm_num)] at h4
        nlinarith
      have hm := (coe_fromPiece T (y := y) hs).1.trans hf
      refine Or.inl ⟨⟨fromPiece T y, hm ▸ (apply_mem_exterior_thickTube_iff T).2 h3⟩, ?_⟩
      exact ((gluing T).inr_of_mem hs).symm

/-- **The parts meet in a torus**, the boundary of the product. -/
theorem range_thinExterior_inter : range (thinExterior T) ∩ range (attachedProduct T) =
    attachedProduct T '' (range puncturedTorusCircle ×ˢ univ) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨hU, -⟩ := (gluing T).inl_eq_inr_iff.1 hy.symm
    obtain ⟨t, w, h1, h2, e⟩ := exists_of_mem_shellBand T hU
    replace e : T 0 (t, w) = x.1 := e
    have h3 := (apply_mem_exterior_thickTube_iff T).1 (e ▸ x.2)
    have h4 := (inl_eq_inr_iff_torusPoint T h1 h2 t
      (e ▸ mem_exteriorInterior_of_thickTube T x.2) _).1
      ((congrArg (gluing T).inl (Subtype.ext e)).trans hy.symm)
    have h5 : y.1.1 = squareChart (chartRadius ‖w‖ * Circle.exp t) :=
      Prod.ext (by simpa using congrArg (torusCoord 1) h4)
        (by simpa using congrArg (torusCoord 2) h4)
    have h6 := (squareChart_chartRadius_mem_iff h1 t).1 (h5 ▸ y.1.2)
    refine ⟨y, ⟨⟨Circle.exp t, Subtype.ext ?_⟩, trivial⟩, hy⟩
    rw [h5, le_antisymm h6 h3, chartRadius, show (2 * ((3 / 2 : ℝ) - 1))⁻¹ = 1 by norm_num,
      Complex.ofReal_one, one_mul]
    rfl
  · rintro _ ⟨⟨_, z⟩, ⟨⟨p, rfl⟩, -⟩, rfl⟩
    refine ⟨⟨⟨thickTube T 0 (Complex.arg p, z), Knot.Tube.apply_mem_exterior_iff _ |>.2
      (Circle.norm_coe z).ge⟩, ?_⟩, mem_range_self _⟩
    rw [thinExterior_apply, Circle.exp_arg]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] K T in
/-- The circle is the boundary of the punctured torus. -/
theorem range_puncturedTorusCircle :
    range puncturedTorusCircle = TopManifold.boundary 2 puncturedTorus := by
  rw [isOfType_puncturedTorus.topManifold_boundary_eq_setOf_not_isPlanarAt]
  refine Subset.antisymm ?_ fun s hs => ?_
  · rintro _ ⟨z, rfl⟩
    exact not_isPlanarAt_puncturedTorus z
  · by_contra h
    refine hs (.of_mem_interior ?_ (Surface.isPlanarAt_circle_prod_circle s.1))
    have hc := (isCompact_closedBall (0 : ℂ) 1).image isOpenEmbedding_squareChart.continuous
    refine mem_interior.2 ⟨_, compl_subset_compl.2 (image_mono ball_subset_closedBall),
      hc.isClosed.isOpen_compl, ?_⟩
    rintro ⟨v, hv, e⟩
    have h1 : 1 ≤ ‖v‖ := squareChart_mem_puncturedTorus_iff.1 (e ▸ s.2)
    exact h ⟨⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv) h1)⟩,
      Subtype.ext e⟩

namespace IsSeifertMap

variable {oM : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube K} {F : Set M} {δ : ℝ} {θ : M → ℂ}
  (h : IsSeifertMap T F δ θ oM)
include h

/-- **The capped surface** is the Seifert surface together with one copy of the punctured torus. -/
theorem setOf_cappedDual_eq_union : {p | cappedDual T δ θ p = 1} =
    thinExterior T '' {y | y.1 ∈ F} ∪ range fun x => attachedProduct T (x, 1) := by
  have h1 (y : (thickTube T).exterior) : cappedDual T δ θ (thinExterior T y) = 1 ↔ y.1 ∈ F :=
    h.eq_one_iff _ (notMem ⟨y.1, mem_exteriorInterior_of_thickTube T y.2⟩)
  have h2 (x : puncturedTorus × Circle) : cappedDual T δ θ (attachedProduct T x) = 1 ↔ x.2 = 1 :=
    (h.cappedDual_inr_eq_one_iff _).trans (by rw [torusCoord_zero])
  refine Subset.antisymm (fun p hp => ?_) ?_
  · rcases (range_thinExterior_union T).ge (mem_univ p) with ⟨y, rfl⟩ | ⟨⟨x, z⟩, rfl⟩
    · exact Or.inl ⟨y, (h1 y).1 hp, rfl⟩
    · obtain rfl : z = 1 := (h2 (x, z)).1 hp
      exact Or.inr ⟨x, rfl⟩
  · rintro _ (⟨y, hy, rfl⟩ | ⟨x, rfl⟩)
    exacts [(h1 y).2 hy, (h2 (x, 1)).2 rfl]

end IsSeifertMap

end FurtherProofs.InstantonKnot

end
