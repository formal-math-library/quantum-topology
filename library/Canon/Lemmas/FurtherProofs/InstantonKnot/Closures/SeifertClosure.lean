/-
The closure of the exterior of a knot in which the surface of a Seifert map is capped off.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Exists

/-!
# The closure of a Seifert map

A Seifert map of a knot is a map of its complement to the circle with a Seifert surface as regular
fibre over `1` that near the knot only depends on the direction.  It extends over the closure of the
exterior by an annulus, where its fibre is the Seifert surface capped off by a punctured torus.

## Main definitions and results

* `InstantonKnot.IsSeifertMap`: Seifert maps.
* `InstantonKnot.exists_isSeifertMap`: every knot of the 3-sphere has one.
* `InstantonKnot.cappedDual`: the extension.
* `InstantonKnot.seifertClosure`: the closure.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open Metric (sphere)

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}
  {T : Knot.Tube K} {F : Set Z} {δ : ℝ} {θ : Z → ℂ}

/-- **Seifert maps**: the map `θ` of the complement of the knot to the circle has the Seifert
surface `F` as regular fibre over `1`, and is a collapse of the direction in the tube `T` of radius
`2`. Without `oZ` the 3-sphere is meant. -/
structure IsSeifertMap (T : Knot.Tube K) (F : Set Z) (δ : ℝ) (θ : Z → ℂ)
    (oZ : Manifold.Orientation (𝓡 3) Z := by exact Manifold.sphereOrientation 3) : Prop where
  preservesOrientation : T.PreservesOrientation oZ
  isSeifertSurface : Knot.IsSeifertSurface K F
  pos : 0 < δ
  le_one : δ ≤ 1
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ
  norm_eq_one : ∀ y ∉ K.carrier, ‖θ y‖ = 1
  eq_one_iff : ∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F
  angularForm_ne_zero : ∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0
  apply_tube : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖)

/-- Every knot of the 3-sphere has a Seifert map. -/
theorem exists_isSeifertMap
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (T : Knot.Tube K) (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (δ : ℝ)
      (θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ), IsSeifertMap T F δ θ :=
  let ⟨F, T, δ, θ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_seifertMap K
  ⟨T, F, δ, θ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

variable [T2Space Z]

/-- The extension of a Seifert map over the closure by an annulus. -/
def cappedDual (T : Knot.Tube K) (δ : ℝ) (θ : Z → ℂ) : Closed T → ℂ :=
  cappedFun T θ (collapse δ)

namespace IsSeifertMap

variable (h : IsSeifertMap T F δ θ oZ)
include h

/-- The map is smooth at the points off the knot. -/
theorem contMDiffAt {y : Z} (hy : y ∉ K.carrier) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ y :=
  h.contMDiffOn.contMDiffAt ((GaugeAnalysis.isCompact_carrier K).isClosed.isOpen_compl.mem_nhds hy)

omit h in
/-- The complement of the closed tube misses the knot. -/
theorem notMem (y : exteriorInterior T) : y.1 ∉ K.carrier :=
  notMem_carrier ((mem_exterior_iff T _).2 (le_of_lt y.2))

/-- The extension on the piece of the torus. -/
theorem cappedDual_inr (y : piece) :
    cappedDual T δ θ ((gluing T).inr y) = collapse δ (torusCoord 0 y.1 : ℂ) :=
  cappedFun_inr T h.apply_tube y

/-- The extension on the exterior. -/
theorem cappedDual_inclM (x : Shell T) : cappedDual T δ θ (inclM x) = θ x.val := by
  rcases mem_exteriorInterior_or x with hx | ⟨t, w, hw, hx⟩
  · rw [inclM, dif_pos hx]
    rfl
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
    rw [inclM_of_norm_eq hw hx, h.cappedDual_inr, hx, coe_toPiece T hw.ge (by linarith),
      torusCoord_zero_toTorus, coe_phase hw0, h.apply_tube t w hw0 (by linarith)]

omit [T2Space Z] in
/-- The collapse of the first coordinate is smooth. -/
theorem contMDiffAt_collapse (y : T3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z : T3 => collapse δ (torusCoord 0 z : ℂ)) y :=
  (contDiffAt_collapse h.pos h.le_one (Circle.norm_coe _)).contMDiffAt.comp y
    ((contMDiff_coe_sphere.comp (contMDiff_torusCoord 0)) y)

/-- The extension is smooth. -/
theorem contMDiff_cappedDual : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (cappedDual T δ θ) :=
  contMDiff_glueFun T (fun x => (h.contMDiffAt (notMem x)).comp x (contMDiff_subtype_val x))
    (fun y => (h.contMDiffAt_collapse y.1).comp y (contMDiff_subtype_val y)) fun x hx => by
      obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
      have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h₁)
      show collapse δ (torusCoord 0 (toPiece T x.1).1 : ℂ) = θ x.1
      rw [← e, coe_toPiece T h₁.le h₂, torusCoord_zero_toTorus, coe_phase hw,
        h.apply_tube t w hw h₂.le]

/-- The extension has values in the circle. -/
theorem norm_cappedDual (p : Closed T) : ‖cappedDual T δ θ p‖ = 1 := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · exact h.norm_eq_one x.1 (notMem x)
  · exact (congrArg norm (h.cappedDual_inr y)).trans
      (norm_collapse h.pos h.le_one (Circle.norm_coe _))

/-- The fibre over `1` on the piece of the torus. -/
theorem cappedDual_inr_eq_one_iff (y : piece) :
    cappedDual T δ θ ((gluing T).inr y) = 1 ↔ torusCoord 0 y.1 = 1 := by
  rw [h.cappedDual_inr, collapse_eq_one_iff h.pos h.le_one (Circle.norm_coe _), Circle.coe_eq_one]

/-- The fibre over `1` is regular. -/
theorem angularForm_cappedDual_ne_zero {p : Closed T} (hp : cappedDual T δ θ p = 1) :
    Manifold.angularForm (𝓡 3) (cappedDual T δ θ) p ≠ 0 := by
  have hd := (h.contMDiff_cappedDual p).mdifferentiableAt (by simp)
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · have hx := h.contMDiffAt (notMem x)
    refine angularForm_ne_zero_of_comp (f := (gluing T).inl) (G := θ ∘ Subtype.val) (x := x) hd
      (((gluing T).contMDiff_inl (isSmooth_gluing T) x).mdifferentiableAt (by simp))
      (Eventually.of_forall fun _ => rfl) ?_
    exact angularForm_comp_ne_zero (hx.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
      (fun v => ⟨v, by rw [Manifold.mfderiv_opens_subtype_val]; rfl⟩)
      (h.angularForm_ne_zero _ (notMem x) hp)
  · refine angularForm_ne_zero_of_comp (f := (gluing T).inr)
      (G := (fun z => collapse δ (torusCoord 0 z : ℂ)) ∘ Subtype.val) (x := y) hd
      (((gluing T).contMDiff_inr (isSmooth_gluing T) y).mdifferentiableAt (by simp))
      (Eventually.of_forall h.cappedDual_inr) ?_
    exact angularForm_comp_ne_zero ((h.contMDiffAt_collapse y.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
      (fun v => ⟨v, by rw [Manifold.mfderiv_opens_subtype_val]; rfl⟩)
      (angularForm_collapse_torusCoord_ne_zero h.pos h.le_one
        ((h.cappedDual_inr_eq_one_iff y).1 hp))

end IsSeifertMap

/-- The arc of the annulus that caps off the surface. -/
private def cappingArc : C(unitInterval, Circle × unitInterval) :=
  ⟨fun s => (1, s), continuous_const.prodMk continuous_id⟩

/-- In the closure by an annulus the two edges of an annulus of the exterior are one curve. -/
theorem inclM_collar_meridianSutures (i : Fin 2) (z : Circle) :
    inclM (collar (T := T) i (z, 1)) = inclM (collar i (z, -1)) := by
  refine ((inclT_edge i z ⟨1, by norm_num⟩).symm.trans ?_).trans (inclT_edge i z ⟨-1, by norm_num⟩)
  exact congrArg (gluing T).inr (Subtype.ext (congrArg (torusPoint _ _)
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)))

variable [CompactSpace Z]

/-- **The closure of a Seifert map**: the closure of the exterior of the tube by an annulus, with
the Seifert surface capped off. -/
def seifertClosure (h : IsSeifertMap T F δ θ oZ) : Sutured.KnotClosure K oZ where
  M := Shell T
  orientationM := shellOrientation T oZ
  sutures := meridianSutures T oZ h.preservesOrientation
  inclusion := Shell.val
  Y := Closed T
  orientation := (exists_orientation T oZ).choose
  closure := annulusClosure h.preservesOrientation
    (exists_orientation T oZ).choose_spec
  seifertSurface := F
  cappedDual := cappedDual T δ θ
  isKnotExterior := isKnotExterior_meridianSutures h.preservesOrientation
  genus_pos := by rw [genus_annulusClosure]; exact one_pos
  hasNonseparatingCurve := hasNonseparatingCurve_annulusClosure h.preservesOrientation _
  isSeifertCapping := by
    refine ⟨T, cappingArc, ⟨Shell.range_val, h.preservesOrientation⟩,
      ⟨⟨isKnotExterior_meridianSutures h.preservesOrientation, h.isSeifertSurface⟩,
        meetsTubeInRadii_of_seifertMap h.isSeifertSurface h.pos h.le_one h.eq_one_iff h.apply_tube⟩,
      ⟨?_, fun s => ?_, (0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one,
        ⟨turnPoint 0 1, Prod.ext (turnPoint_turnPoint 0 1) rfl⟩,
        ⟨turnPoint 1 1, Prod.ext (turnPoint_turnPoint 1 1) rfl⟩⟩,
      ⟨h.contMDiff_cappedDual, h.norm_cappedDual, fun p => ?_,
        fun p => h.angularForm_cappedDual_ne_zero⟩, ?_⟩
    · exact (cappingArc.continuous.isClosedEmbedding fun s s' h => congrArg Prod.snd h).isEmbedding
    · show (((1 : Circle), s) : Circle × unitInterval) ∈
        TopManifold.boundary 2 (Circle × unitInterval) ↔ _
      rw [TopManifold.boundary_circle_prod_unitInterval]
      exact Iff.rfl
    · constructor
      · intro hp
        rcases (range_union_range (T := T)).ge (mem_univ p) with ⟨x, rfl⟩ | ⟨⟨r, c, s⟩, rfl⟩
        · rw [h.cappedDual_inclM] at hp
          exact Or.inl ⟨x, (h.eq_one_iff _ (notMem_carrier (x : ↥T.exterior).2)).1 hp, rfl⟩
        · have hc := (h.cappedDual_inr_eq_one_iff _).1 hp
          exact Or.inr ⟨_, ⟨s, Prod.ext ((torusCoord_zero _ _ _).symm.trans hc).symm rfl⟩, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨q, ⟨s, hs⟩, rfl⟩)
        · exact (h.cappedDual_inclM x).trans
            ((h.eq_one_iff _ (notMem_carrier (x : ↥T.exterior).2)).2 hx)
        · exact (h.cappedDual_inr_eq_one_iff _).2
            ((torusCoord_zero _ _ _).trans (congrArg Prod.fst hs).symm)
    · show Sutured.SuturedManifold.TurnsPositively T Shell.val
        fun x : Shell T => cappedDual T δ θ (inclM x)
      rw [funext h.cappedDual_inclM]
      exact turnsPositively_of_seifertMap Shell.val h.pos h.le_one h.apply_tube
  eq_empty hF := absurd h.isSeifertSurface (hF F)

/-- The orientation of the closure extends that of the exterior. -/
theorem preserves_seifertClosure (h : IsSeifertMap T F δ θ oZ) :
    (oZ.restrictOpens (exteriorInterior T)).Preserves
      (seifertClosure h).orientation (gluing T).inl :=
  (exists_orientation T oZ).choose_spec

/-- The surface of the closure has genus one. -/
theorem genus_seifertClosure (h : IsSeifertMap T F δ θ oZ) : (seifertClosure h).closure.genus = 1 :=
  genus_annulusClosure h.preservesOrientation (preserves_seifertClosure h)

/-- In the closure of a Seifert map the two edges of an annulus are one curve. -/
theorem inclM_collar_seifertClosure (h : IsSeifertMap T F δ θ oZ)
    (i : Fin (seifertClosure h).sutures.numAnnuli) (z : Circle) :
    (seifertClosure h).closure.inclM ((seifertClosure h).sutures.collar i (z, 1)) =
      (seifertClosure h).closure.inclM ((seifertClosure h).sutures.collar i (z, -1)) :=
  inclM_collar_meridianSutures i z

end FurtherProofs.InstantonKnot

end
