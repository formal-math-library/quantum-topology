/-
Gluing two annuli along a boundary circle gives an annulus again.
-/
import Canon.Lemmas.HQFT.Loop.StdParam

/-!
# Gluing two annuli

Take two annuli `ℝ/ℤ × [0, 1]`, each with a map to a pointed space, such that the map on the
outgoing circle of the first equals the map on the incoming circle of the second. Identifying
these two circles by the identity yields a single annulus. In it the first annulus occupies
`ℝ/ℤ × [0, 1/2]` and the second occupies `ℝ/ℤ × [1/2, 1]`, both compressed by a factor of two.

## Main definitions

* `HQFT.Model.halfAnn`: the self-map `(s, u) ↦ (s, (a + u) / 2)` of the annulus.
* `HQFT.Model.glueMap`: the map on the annulus assembled from one map on the lower half and
  another on the upper half.
* `HQFT.Model.annulusGluing`: the annulus with the assembled map, as a gluing of two annuli.

## Main statements

* `HQFT.Model.halfAnn_affine`: `halfAnn a` is smooth, with derivative `± diag(1/2, 1)` in the
  charts of the annulus.
* `HQFT.Model.isPreserving_halfAnn`: `halfAnn a` is orientation preserving.
* `HQFT.Model.exists_gluing_annulusX`: the result of gluing two annuli is an annulus.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus
  Bordism.HQFTBridge

universe v

variable {X : Type v}
  [TopologicalSpace X] {x : X}

/-! ### Squeezing the annulus onto its halves -/

/-- The self-map `u ↦ (a + u) / 2` of the unit interval. Its image is `[0, 1/2]` when `a = 0` and
`[1/2, 1]` when `a = 1`. -/
def halfIcc (a u : unitInterval) : unitInterval :=
  ⟨((a : ℝ) + u) / 2, by linarith [u.2.1, a.2.1], by linarith [u.2.2, a.2.2]⟩

/-- As a real number, `halfIcc a u` is `(a + u) / 2`. -/
theorem coe_halfIcc (a u : unitInterval) :
    (halfIcc a u : ℝ) = (a + u) / 2 :=
  rfl

/-- Continuity of `halfIcc a`. -/
theorem continuous_halfIcc (a : unitInterval) : Continuous (halfIcc a) := by
  have cont : Continuous fun u : unitInterval => ((a : ℝ) + u) / 2 :=
    (continuous_const.add continuous_subtype_val).div_const 2
  exact Continuous.subtype_mk cont _

/-- The self-map `(s, u) ↦ (s, (a + u) / 2)` of the annulus `ℝ/ℤ × [0, 1]`. Its image is the lower
half when `a = 0` and the upper half when `a = 1`. -/
def halfAnn (a : unitInterval) (z : Ann) : Ann :=
  (z.1, halfIcc a z.2)

/-- Continuity of `halfAnn a`. -/
theorem continuous_halfAnn (a : unitInterval) :
    Continuous (halfAnn a) :=
  Continuous.prodMk continuous_fst <|
    (continuous_halfIcc a).comp continuous_snd

/-- Distinct points of the annulus have distinct images under `halfAnn a`. -/
theorem halfAnn_injective (a : unitInterval) : Function.Injective (halfAnn a) := by
  intro y z same
  have heights : ((a : ℝ) + y.2) / 2 = (a + z.2) / 2 :=
    congrArg (fun r : Ann => (r.2 : ℝ)) same
  have angles : (halfAnn a y).1 = (halfAnn a z).1 := congrArg Prod.fst same
  exact Prod.ext angles (Subtype.ext (by linarith))

/-- Since the annulus is compact, `halfAnn a` embeds it in itself as a closed subset. -/
theorem isClosedEmbedding_halfAnn (a : unitInterval) :
    IsClosedEmbedding (halfAnn a) :=
  (continuous_halfAnn a).isClosedEmbedding (halfAnn_injective a)

/-- Squeezing onto the lower half fixes the bottom circle. -/
theorem halfAnn_zero_zero (s : Circ) : halfAnn 0 (s, 0) = (s, 0) := by
  refine Prod.ext rfl ?_
  exact Subtype.ext (by simp [coe_halfIcc, halfAnn])

/-- Squeezing onto the upper half fixes the top circle. -/
theorem halfAnn_one_one (s : Circ) : halfAnn 1 (s, 1) = (s, 1) := by
  refine Prod.ext rfl ?_
  exact Subtype.ext (by simp [coe_halfIcc, halfAnn])

/-- The top circle squeezed onto the lower half and the bottom circle squeezed onto the upper half
are the same circle, at height `1/2`. -/
theorem halfAnn_zero_one (s : Circ) : halfAnn 0 (s, 1) = halfAnn 1 (s, 0) := by
  refine Prod.ext rfl ?_
  exact Subtype.ext (by simp [coe_halfIcc, halfAnn])

/-- The image of `halfAnn 0` consists of the points of height at most `1/2`. -/
theorem range_halfAnn_zero :
    range (halfAnn 0) = {z : Ann | (z.2 : ℝ) ≤ 1 / 2} := by
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨y, rfl⟩
    have upper : (y.2 : ℝ) ≤ 1 := y.2.2.2
    show (((0 : unitInterval) : ℝ) + y.2) / 2 ≤ 1 / 2
    rw [Set.Icc.coe_zero]; linarith
  · have upper : (z.2 : ℝ) ≤ 1 / 2 := hz
    have lower : (0 : ℝ) ≤ z.2 := z.2.2.1
    refine ⟨(z.1, ⟨2 * z.2, by linarith, by linarith⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    show (((0 : unitInterval) : ℝ) + 2 * z.2) / 2 = z.2
    rw [Set.Icc.coe_zero]; linarith

/-- The image of `halfAnn 1` consists of the points of height at least `1/2`. -/
theorem range_halfAnn_one :
    range (halfAnn 1) = {z : Ann | 1 / 2 ≤ (z.2 : ℝ)} := by
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨y, rfl⟩
    have lower : (0 : ℝ) ≤ y.2 := y.2.2.1
    show 1 / 2 ≤ (((1 : unitInterval) : ℝ) + y.2) / 2
    rw [Set.Icc.coe_one]; linarith
  · have lower : 1 / 2 ≤ (z.2 : ℝ) := hz
    have upper : (z.2 : ℝ) ≤ 1 := z.2.2.2
    refine ⟨(z.1, ⟨2 * z.2 - 1, by linarith, by linarith⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    show (((1 : unitInterval) : ℝ) + (2 * z.2 - 1)) / 2 = z.2
    rw [Set.Icc.coe_one]; linarith

/-! ### The squeezing maps in charts -/

/-- The endomorphism `y ↦ (r y₀ / 2, r y₁)` of the plane, as a continuous linear map. -/
def halfCLM (r : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  r • (ContinuousLinearMap.id ℝ _ -
    (1 / 2 : ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ (vec 1 0)).comp
      (EuclideanSpace.proj 0))

/-- The formula for `halfCLM r` in coordinates. -/
theorem halfCLM_apply (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    halfCLM r y = vec (r * (y 0 / 2)) (r * y 1) := by
  ext i
  fin_cases i
  · simp [vec, halfCLM, -mul_eq_mul_left_iff, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  · simp [vec, halfCLM, ContinuousLinearMap.toSpanSingleton_apply]

/-- The linear map `halfCLM r` has determinant `r² / 2`. -/
theorem det_halfCLM (r : ℝ) :
    LinearMap.det
        (halfCLM r : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      r ^ 2 / 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [vec, halfCLM_apply, LinearMap.toMatrix_apply]
  ring

/-- Read from the chart `achart s i` to the chart `achart s j`, the map `halfAnn a` is affine. Its
linear part is `halfCLM 1` if `i = j`, and `halfCLM (-1)` if not. -/
theorem halfCLM_add_vec (i j : Bool) (a d : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    halfCLM (if i = j then 1 else -1) y + vec (fs j ((a + fs i 0) / 2)) (fl j d) =
      vec (fs j ((a + fs i (y 0)) / 2)) (fl j (fl i (y 1) + d)) := by
  rw [halfCLM_apply]
  cases i <;> cases j <;> ext k <;> fin_cases k <;> simp [fl, fs, vec] <;> ring

/-- Near any point, `halfAnn a` is affine when written in the chart at the point and the chart at
its image. -/
theorem halfAnn_written (a : unitInterval) (z : Ann) :
    ∃ d : EuclideanSpace ℝ (Fin 2),
      writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) z (halfAnn a)
        =ᶠ[𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) z z] fun y =>
          halfCLM (if side z = side (halfAnn a z) then 1 else -1) y + d := by
  rcases extChart_mem (mem_chart_source (EuclideanHalfSpace 2) z) with ⟨below, -, apart⟩
  rcases L_eventually apart with ⟨m, hm⟩
  have turn : Continuous fun y : EuclideanSpace ℝ (Fin 2) =>
      fl (side z) (y 1) - 1 + base z.1 :=
    (((continuous_fl _).comp
      (PiLp.continuous_apply 2 _ 1)).sub continuous_const).add continuous_const
  refine ⟨vec
    (fs (side (halfAnn a z)) ((a + fs (side z) 0) / 2)) (fl (side (halfAnn a z)) (-m)), ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds
      ((PiLp.continuous_apply 2 _ 0).continuousAt.eventually (gt_mem_nhds below)),
    nhdsWithin_le_nhds (turn.continuousAt.eventually hm)] with y inside small hLy
  have nonneg : 0 ≤ y 0 := by
    rw [range_eq_halfSpace] at inside
    exact inside
  have back := symm_val nonneg
  have unit : fs (side z) (y 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨nonneg, small.le⟩
  rw [halfCLM_add_vec]
  show vec
    (fs (side (halfAnn a z))
      (((a : ℝ) + (projIcc 0 1 zero_le_one (fs (side z) (((𝓡∂ 2).symm y).1 0)) : ℝ)) / 2))
    (fl (side (halfAnn a z))
      (L (base z.1) ((fl (side z) (((𝓡∂ 2).symm y).1 1) - 1 + base z.1 : ℝ) : Circ)
        + 1 - base z.1)) = _
  rw [back, projIcc_of_mem _ unit, hLy]
  congr 2
  ring

/-- The map `halfAnn a` is smooth. Its derivative, in the charts at a point and at the image of
that point, is `± diag(1/2, 1)`; the sign is `+` precisely if both charts point the same way. -/
theorem halfAnn_affine (a : unitInterval) (z : Ann) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (halfAnn a) z ∧
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (halfAnn a) z =
        halfCLM (if side z = side (halfAnn a z) then 1 else -1) := by
  obtain ⟨d, hd⟩ := halfAnn_written a z
  exact mfderiv_of_written (continuous_halfAnn a).continuousAt _ d hd

/-- The map `halfAnn a` is orientation preserving, because its derivative in the charts of the
annulus has the positive determinant `1/2`. -/
theorem isPreserving_halfAnn (a : unitInterval) :
    oddRowAnnOrientation.IsPreserving oddRowAnnOrientation (halfAnn a) := fun z => by
  have slope := (halfAnn_affine a z).2
  show 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (halfAnn a) z).toLinearMap
  rw [slope, det_halfCLM]
  split_ifs <;> norm_num

/-! ### Assembling a map from two halves -/

/-- Given maps `f` and `g` of the annulus such that `f` on the top circle equals `g` on the
bottom circle, the map that runs through `f` on the lower half and through `g` on the upper half,
at double speed in the height. -/
def glueMap (f g : C(Ann, X)) (hfg : ∀ s, f (s, 1) = g (s, 0)) : C(Ann, X) where
  toFun z := if (z.2 : ℝ) ≤ 1 / 2 then f (z.1, projIcc 0 1 zero_le_one (2 * z.2))
    else g (z.1, projIcc 0 1 zero_le_one (2 * z.2 - 1))
  continuous_toFun := by
    have height : Continuous fun z : Ann => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le ?_ ?_ height continuous_const ?_
    · exact f.continuous.comp
        (continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.mul height)))
    · exact g.continuous.comp
        (continuous_fst.prodMk (continuous_projIcc.comp
          ((continuous_const.mul height).sub continuous_const)))
    · intro z hz
      have middle : 2 * (z.2 : ℝ) = 1 := by linarith
      rw [middle, sub_self, projIcc_right, projIcc_left]
      exact hfg z.1

/-- The defining case distinction of the glued map, according to height. -/
theorem glueMap_apply (f g : C(Ann, X)) (hfg : ∀ s, f (s, 1) = g (s, 0)) (z : Ann) :
    glueMap f g hfg z =
      if (z.2 : ℝ) ≤ 1 / 2 then f (z.1, projIcc 0 1 zero_le_one (2 * z.2))
      else g (z.1, projIcc 0 1 zero_le_one (2 * z.2 - 1)) :=
  rfl

/-- Composing the glued map with the squeezing onto the lower half gives back `f`. -/
theorem glueMap_halfAnn_zero (f g : C(Ann, X)) (hfg : ∀ s, f (s, 1) = g (s, 0)) (y : Ann) :
    glueMap f g hfg (halfAnn 0 y) = f y := by
  have height : ((halfAnn 0 y).2 : ℝ) = y.2 / 2 := by
    show (((0 : unitInterval) : ℝ) + y.2) / 2 = y.2 / 2; rw [Set.Icc.coe_zero, zero_add]
  have below : (y.2 : ℝ) / 2 ≤ 1 / 2 := by linarith [y.2.2.2]
  have twice : 2 * ((y.2 : ℝ) / 2) = y.2 := by ring
  rw [glueMap_apply, height, if_pos below, twice, projIcc_val]
  rfl

/-- Composing the glued map with the squeezing onto the upper half gives back `g`. -/
theorem glueMap_halfAnn_one (f g : C(Ann, X)) (hfg : ∀ s, f (s, 1) = g (s, 0)) (y : Ann) :
    glueMap f g hfg (halfAnn 1 y) = g y := by
  have height : ((halfAnn 1 y).2 : ℝ) = (1 + y.2) / 2 := by
    show (((1 : unitInterval) : ℝ) + y.2) / 2 = (1 + y.2) / 2; rw [Set.Icc.coe_one]
  have twice : 2 * ((1 + (y.2 : ℝ)) / 2) = 1 + y.2 := by ring
  rw [glueMap_apply, height, twice, add_sub_cancel_left, projIcc_val]
  split_ifs with below
  · -- only the middle circle belongs to both halves
    have bottom : y.2 = 0 := Subtype.ext (le_antisymm (by linarith) y.2.2.1 : (y.2 : ℝ) = 0)
    rw [bottom, Set.Icc.coe_zero, add_zero, projIcc_right]
    exact (hfg y.1).trans (by rw [← bottom])
  · rfl

/-- On the bottom circle the glued map agrees with `f`. -/
theorem glueMap_zero (f g : C(Ann, X)) (hfg : ∀ s, f (s, 1) = g (s, 0)) (c : Circ) :
    glueMap f g hfg (c, 0) = f (c, 0) := by
  have lower := glueMap_halfAnn_zero f g hfg (c, 0)
  rwa [halfAnn_zero_zero] at lower

/-- On the top circle the glued map agrees with `g`. -/
theorem glueMap_one (f g : C(Ann, X)) (hfg : ∀ s, f (s, 1) = g (s, 0)) (c : Circ) :
    glueMap f g hfg (c, 1) = g (c, 1) := by
  have upper := glueMap_halfAnn_one f g hfg (c, 1)
  rwa [halfAnn_one_one] at upper

/-- If `f` and `g` both send the segment over the base point of the circle to `x`, then so does
the glued map. -/
theorem glueMap_basepoint (f g : C(Ann, X)) (hfg : ∀ s, f (s, 1) = g (s, 0))
    (hf : ∀ u, f (0, u) = x) (hg : ∀ u, g (0, u) = x) (u : unitInterval) :
    glueMap f g hfg (0, u) = x := by
  rw [glueMap_apply]; split_ifs
  exacts [hf _, hg _]

/-! ### The glued annulus -/

/-- The gluing of two annuli along the identity of the circle. The result is the annulus with the
glued characteristic map, whose lower half is the first annulus and whose upper half is the
second. -/
def annulusGluing (f g : C(Ann, X))
    (f₀ : f (0, 0) = x) (f₁ : f (0, 1) = x) (g₀ : g (0, 0) = x) (g₁ : g (0, 1) = x)
    (hfg : ∀ c, f (c, 1) = g (c, 0))
    (φ : (annulusX f f₀ f₁).xBase₁.XHomeomorph (annulusX g g₀ g₁).xBase₀)
    (hφ : ∀ c : Circ, φ.toDiffeomorph c = c) :
    XCobordism.Gluing (annulusX f f₀ f₁) (annulusX g g₀ g₁)
      (annulusX (glueMap f g hfg)
        ((glueMap_zero f g hfg 0).trans f₀) ((glueMap_one f g hfg 0).trans g₁)) φ where
  j₀ := halfAnn 0
  j₁ := halfAnn 1
  isClosedEmbedding₀ := isClosedEmbedding_halfAnn _
  isClosedEmbedding₁ := isClosedEmbedding_halfAnn _
  contMDiff₀ z := (halfAnn_affine 0 z).1
  contMDiff₁ z := (halfAnn_affine 1 z).1
  isPreserving₀ := isPreserving_halfAnn _
  isPreserving₁ := isPreserving_halfAnn _
  glue c :=
    (halfAnn_zero_one c).trans (congrArg (fun e : Circ => halfAnn 1 (e, 0)) (hφ c).symm)
  range_inter := by
    -- both halves contain exactly the circle at height `1/2`
    have middle (c : Circ) : ((halfAnn 0 (c, 1)).2 : ℝ) = 1 / 2 := by
      change (halfIcc 0 1 : ℝ) = 1 / 2
      simp [coe_halfIcc]
    change range (halfAnn 0) ∩ range (halfAnn 1) = range fun c : Circ => halfAnn 0 (c, 1)
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rw [range_halfAnn_one, range_halfAnn_zero]
      rintro ⟨low, high⟩
      have level : (z.2 : ℝ) = 1 / 2 := le_antisymm low high
      exact ⟨z.1, Prod.ext rfl (Subtype.ext ((middle z.1).trans level.symm))⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨(c, 1), rfl⟩, ⟨(c, 0), (halfAnn_zero_one c).symm⟩⟩
  range_union := by
    have cover : range (halfAnn 0) ∪ range (halfAnn 1) = univ := by
      rw [range_halfAnn_one, range_halfAnn_zero]
      refine eq_univ_of_forall fun z => ?_
      obtain low | high := le_total (z.2 : ℝ) (1 / 2)
      exacts [Or.inl low, Or.inr high]
    exact cover
  base₀ := { toDiffeomorph := Diffeomorph.refl (𝓡 1) Circ ∞,
             isPreserving := oddRowCircOrientation.isPreserving_id, image_basepoints := image_id _,
             charMap_comp := glueMap_zero f g hfg }
  base₁ := { toDiffeomorph := Diffeomorph.refl (𝓡 1) Circ ∞,
             isPreserving := oddRowCircOrientation.isPreserving_id, image_basepoints := image_id _,
             charMap_comp := glueMap_one f g hfg }
  incl₀_comp := halfAnn_zero_zero
  incl₁_comp := halfAnn_one_one
  charMap₀ := glueMap_halfAnn_zero f g hfg
  charMap₁ := glueMap_halfAnn_one f g hfg

/-- Two annuli `ℝ/ℤ × [0, 1]` whose characteristic maps match on the outgoing circle of the first
and the incoming circle of the second glue, along the identity of the circle, to a single annulus.
Its characteristic map restricts to the first map on the incoming end and to the second map on the
outgoing end. It is constant on the segment over the base point whenever both given maps are. -/
theorem exists_gluing_annulusX (f g : C(Ann, X))
    (f₀ : f (0, 0) = x) (f₁ : f (0, 1) = x) (g₀ : g (0, 0) = x) (g₁ : g (0, 1) = x)
    (hfg : ∀ c, f (c, 1) = g (c, 0))
    (φ : (annulusX f f₀ f₁).xBase₁.XHomeomorph (annulusX g g₀ g₁).xBase₀)
    (hφ : ∀ c : Circ, φ.toDiffeomorph c = c) :
    ∃ (k : C(Ann, X)) (k₀ : k (0, 0) = x) (k₁ : k (0, 1) = x),
      (∀ c, k (c, 0) = f (c, 0)) ∧ (∀ c, k (c, 1) = g (c, 1)) ∧
      ((∀ u, f (0, u) = x) → (∀ u, g (0, u) = x) → ∀ u, k (0, u) = x) ∧
      Nonempty (XCobordism.Gluing (annulusX f f₀ f₁) (annulusX g g₀ g₁)
        (annulusX k k₀ k₁) φ) :=
  ⟨glueMap f g hfg, (glueMap_zero f g hfg 0).trans f₀, (glueMap_one f g hfg 0).trans g₁,
    glueMap_zero f g hfg, glueMap_one f g hfg,
    fun hf hg => glueMap_basepoint f g hfg hf hg,
    ⟨annulusGluing f g f₀ f₁ g₀ g₁ hfg φ hφ⟩⟩

end HQFT.Model

end
