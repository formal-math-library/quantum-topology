/-
Maps of the hyperbolic line, of its open ray and of the hyperbolic circle of length one.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Realized
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Hyperbolic.GeodesicCircle
import Canon.Lemmas.Hyperbolic.GeometricNearness.Isometry
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.SegmentPath
import Canon.Lemmas.Hyperbolic.SpaceStructure
import Canon.Topology.MetricSpace.LinearDilatation

/-!
# Maps of hyperbolic manifolds of dimension one

Examples for quasiconformal maps and for isometries with given action on fundamental groups: in
the coordinate `logHeight` the hyperbolic line is the real line, its part above height one is the
ray of the positive numbers, and the circle of length one is `ℝ / ℤ`.

## Main definitions

* `Hyperbolic.AdmissibleExamples.lineMap f`: the map of the line read as `f` in `logHeight`.
* `Hyperbolic.AdmissibleExamples.ray`, `rayShift`: the ray and its shift by one into itself.
* `Hyperbolic.AdmissibleExamples.flip`: the reflection of the circle of length one.

## Main results

* `Hyperbolic.AdmissibleExamples.pathEDist_selfStructure`: the distance of the line.
* `Hyperbolic.AdmissibleExamples.pathEDist_rayShift`: the shift of the ray keeps distances.
* `Hyperbolic.AdmissibleExamples.pathEDist_flip`: the reflection keeps distances.
* `Hyperbolic.AdmissibleExamples.not_exists_isRealizedBy_id_flip`: no isomorphism of fundamental
  groups is realised both by the identity and by the reflection.
-/

noncomputable section

namespace Hyperbolic.AdmissibleExamples

open Set Topology Filter GeodesicCircle ManifoldStructure
open scoped ENNReal

/-- The hyperbolic structure of the line, as a structure on `U¹`. -/
abbrev line : ManifoldStructure 1 (HalfSpaceModel 0) :=
  Space.selfStructure 1

/-- In hyperbolic space the distance along paths is the hyperbolic distance. -/
theorem pathEDist_selfStructure {n : ℕ} (x y : HalfSpaceModel n) :
    (Space.selfStructure (n + 1)).pathEDist x y = edist x y := by
  refine le_antisymm ?_ (edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
    (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph x y)
  obtain ⟨γ, hγ⟩ := HalfSpaceModel.exists_path_eVariationOn_eq x y
  exact (pathEDist_ofLocalHomeomorph_le_eVariationOn (d := n + 1)
    (Homeomorph.refl (Space (n + 1))).isOpenEmbedding γ).trans_eq hγ

/-- The linear dilatation for the distance along paths of the line is that of the line. -/
theorem linearDilatation_line (f : HalfSpaceModel 0 → HalfSpaceModel 0) (p : HalfSpaceModel 0) :
    Quasiconformal.linearDilatation (X := line.Metrized) (Y := line.Metrized) f p =
      Quasiconformal.linearDilatation f p := by
  have h : ∀ a b : HalfSpaceModel 0, line.pathEDist a b = edist a b := pathEDist_selfStructure
  refine congrArg (fun F : ℝ → ℝ≥0∞ => limsup F (𝓝[>] 0)) (funext fun s => ?_)
  exact congrArg₂ (· / ·)
    (iSup_congr fun q => iSup_congr_Prop (Iff.of_eq (congrArg (· = _) (h p q))) fun _ => h _ _)
    (iInf_congr fun q => iInf_congr_Prop (Iff.of_eq (congrArg (· = _) (h p q))) fun _ => h _ _)

/-- The map of the line that is `f` in the coordinate `logHeight`. -/
def lineMap (f : ℝ → ℝ) (p : HalfSpaceModel 0) : HalfSpaceModel 0 :=
  linePoint (f (logHeight p))

/-- The value of `lineMap f`. -/
theorem lineMap_linePoint (f : ℝ → ℝ) (u : ℝ) : lineMap f (linePoint u) = linePoint (f u) := by
  rw [lineMap, logHeight_linePoint]

/-- A homeomorphism of the real line gives one of the hyperbolic line. -/
def lineHomeomorph (f : ℝ ≃ₜ ℝ) : HalfSpaceModel 0 ≃ₜ HalfSpaceModel 0 where
  toFun := lineMap f
  invFun := lineMap f.symm
  left_inv p := by simp [lineMap, logHeight_linePoint, linePoint_logHeight]
  right_inv p := by simp [lineMap, logHeight_linePoint, linePoint_logHeight]
  continuous_toFun :=
    isometry_linePoint.continuous.comp (f.continuous.comp isometry_logHeight.continuous)
  continuous_invFun :=
    isometry_linePoint.continuous.comp (f.symm.continuous.comp isometry_logHeight.continuous)

/-- The translation of the hyperbolic line by one. -/
def shiftLine : HalfSpaceModel 0 ≃ₜ HalfSpaceModel 0 :=
  lineHomeomorph (Homeomorph.addRight 1)

/-- The translation moves every point by one. -/
theorem edist_shiftLine (p q : HalfSpaceModel 0) :
    edist (shiftLine p) (shiftLine q) = edist p q := by
  change edist (linePoint _) (linePoint _) = _
  rw [isometry_linePoint.edist_eq, GeodesicCircle.edist_eq]
  simp [Homeomorph.addRight]

/-- The stretch of the hyperbolic line by the factor two. -/
def doubleLine : HalfSpaceModel 0 ≃ₜ HalfSpaceModel 0 :=
  lineHomeomorph (Homeomorph.mulLeft₀ 2 two_ne_zero)

/-- The stretch does not keep distances. -/
theorem exists_edist_doubleLine_ne :
    ∃ p q : HalfSpaceModel 0, edist (doubleLine p) (doubleLine q) ≠ edist p q := by
  refine ⟨linePoint 0, linePoint 1, ?_⟩
  change edist (linePoint (2 * logHeight (linePoint 0))) (linePoint (2 * logHeight (linePoint 1))) ≠
    edist (linePoint 0) (linePoint 1)
  simp only [logHeight_linePoint, isometry_linePoint.edist_eq, edist_dist, Real.dist_eq]
  norm_num

/-- The bend of the real line: `x` on the left of `0`, `3 x` on the right. -/
def bend (x : ℝ) : ℝ :=
  if x ≤ 0 then x else 3 * x

/-- A bend stretches by factors between `1` and `3`. -/
theorem abs_bend_sub_le (a b : ℝ) :
    |a - b| ≤ |bend a - bend b| ∧ |bend a - bend b| ≤ 3 * |a - b| := by
  unfold bend
  split_ifs with ha hb hb <;> constructor <;>
    rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    first
      | linarith
      | (refine abs_le.2 ⟨?_, ?_⟩ <;> linarith)
      | (rw [le_abs]; first | (left; linarith) | (right; linarith))

/-- The bend of the hyperbolic line has dilatation at most three. -/
theorem linearDilatation_lineMap_bend_le (p : HalfSpaceModel 0) :
    Quasiconformal.linearDilatation (lineMap bend) p ≤ ENNReal.ofReal 3 := by
  refine limsup_le_of_le (h := eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)
  have he : ∀ q, edist p q = ENNReal.ofReal s →
      edist (lineMap bend p) (lineMap bend q) ≤ ENNReal.ofReal (3 * s) ∧
        ENNReal.ofReal s ≤ edist (lineMap bend p) (lineMap bend q) := fun q hq => by
    rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hs.le, GeodesicCircle.dist_eq] at hq
    obtain ⟨h1, h2⟩ := abs_bend_sub_le (logHeight p) (logHeight q)
    simp only [lineMap, isometry_linePoint.edist_eq, edist_dist, Real.dist_eq]
    exact ⟨ENNReal.ofReal_le_ofReal (by rw [hq] at h2; exact h2),
      ENNReal.ofReal_le_ofReal (by rw [hq] at h1; exact h1)⟩
  refine le_trans (ENNReal.div_le_div (iSup₂_le fun q hq => (he q hq).1)
    (le_iInf₂ fun q hq => (he q hq).2)) ?_
  rw [← ENNReal.ofReal_div_of_pos hs, mul_div_assoc, div_self hs.ne', mul_one]

/-- Two points on all small spheres bound the dilatation from below. -/
theorem le_linearDilatation_lineMap {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < |f 0 - f s| ∧ c * |f 0 - f s| ≤ |f 0 - f (-s)| ∨
        0 < |f 0 - f (-s)| ∧ c * |f 0 - f (-s)| ≤ |f 0 - f s|) :
    ENNReal.ofReal c ≤ Quasiconformal.linearDilatation (lineMap f) (linePoint 0) := by
  refine le_limsup_of_frequently_le ((h.and eventually_mem_nhdsWithin).frequently.mono ?_)
  rintro s ⟨hs, hs0 : 0 < s⟩
  have key : ∀ a b : ℝ, |a| = s → |b| = s → 0 < |f 0 - f b| →
      c * |f 0 - f b| ≤ |f 0 - f a| → ENNReal.ofReal c ≤
        (⨆ (q : HalfSpaceModel 0) (_ : edist (linePoint 0) q = ENNReal.ofReal s),
          edist (lineMap f (linePoint 0)) (lineMap f q)) /
        ⨅ (q : HalfSpaceModel 0) (_ : edist (linePoint 0) q = ENNReal.ofReal s),
          edist (lineMap f (linePoint 0)) (lineMap f q) := by
    intro a b ha hb hpos hle
    have hd : ∀ x, edist (linePoint 0) (linePoint x) = ENNReal.ofReal |x| := fun x => by
      rw [isometry_linePoint.edist_eq, edist_dist, Real.dist_eq, zero_sub, abs_neg]
    refine le_trans ?_ (ENNReal.div_le_div
      (le_iSup₂_of_le (linePoint a) (by rw [hd, ha]) le_rfl)
      (iInf₂_le_of_le (linePoint b) (by rw [hd, hb]) le_rfl))
    simp only [lineMap_linePoint, isometry_linePoint.edist_eq, edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_div_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpos).2 hle)
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key (-s) s (by rw [abs_neg, abs_of_pos hs0]) (abs_of_pos hs0) h1 h2
  · exact key s (-s) (abs_of_pos hs0) (by rw [abs_neg, abs_of_pos hs0]) h1 h2

/-- The bend has dilatation at least three at its corner. -/
theorem three_le_linearDilatation_lineMap_bend :
    ENNReal.ofReal 3 ≤ Quasiconformal.linearDilatation (lineMap bend) (linePoint 0) := by
  refine le_linearDilatation_lineMap (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)
  refine Or.inr ?_
  simp [bend, hs.le, not_le.2 hs, abs_of_pos hs]
  exact hs

/-- The map `x` on the left of `0`, `x²` on the right. -/
def squareRight (x : ℝ) : ℝ :=
  if x ≤ 0 then x else x ^ 2

/-- The dilatation of this map of the line is not bounded by a number. -/
theorem linearDilatation_lineMap_squareRight :
    Quasiconformal.linearDilatation (lineMap squareRight) (linePoint 0) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine le_linearDilatation_lineMap ?_
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / ((c : ℝ) + 1) by positivity))] with s
    (hs : 0 < s) (hsc : s < 1 / ((c : ℝ) + 1))
  left
  rw [lt_div_iff₀ (by positivity)] at hsc
  have hc : (0 : ℝ) ≤ c := c.2
  simp [squareRight, hs.le, not_le.2 hs, abs_of_pos hs]
  exact ⟨by positivity, by nlinarith⟩

/-- The open ray of the hyperbolic line above the height one. -/
def ray : Set (HalfSpaceModel 0) :=
  {p | 1 < p.height}

/-- The ray is open. -/
theorem isOpen_ray : IsOpen ray :=
  isOpen_lt continuous_const HalfSpaceModel.continuous_height

/-- The structure of the ray. -/
abbrev rayStructure : ManifoldStructure 1 ray :=
  Space.openStructure (d := 1) isOpen_ray

/-- A point of the line is on the ray when its coordinate is positive. -/
theorem mem_ray_iff {p : HalfSpaceModel 0} : p ∈ ray ↔ 0 < logHeight p :=
  (Real.log_pos_iff p.2.le).symm

/-- The distance of the ray is that of the coordinates. -/
theorem pathEDist_rayStructure (x y : ray) :
    rayStructure.pathEDist x y = edist (logHeight x.1) (logHeight y.1) := by
  refine le_antisymm ?_ ((GeodesicCircle.edist_eq x.1 y.1).symm.trans_le
    (edist_le_pathEDist_ofLocalHomeomorph (d := 1)
      isOpen_ray.isOpenEmbedding_subtypeVal.isLocalHomeomorph x y))
  have hseg : ∀ t, HalfSpaceModel.segment x.1 y.1 t ∈ ray := fun t =>
    lt_of_lt_of_le (lt_min x.2 y.2) (HalfSpaceModel.min_height_le_segment x.1 y.1 t)
  let γ : Path x y :=
    { toFun := fun t => ⟨HalfSpaceModel.segment x.1 y.1 t, hseg t⟩
      continuous_toFun := (HalfSpaceModel.segment x.1 y.1).continuous.subtype_mk hseg
      source' := Subtype.ext (HalfSpaceModel.segment x.1 y.1).source
      target' := Subtype.ext (HalfSpaceModel.segment x.1 y.1).target }
  exact (pathEDist_ofLocalHomeomorph_le_eVariationOn (d := 1)
    isOpen_ray.isOpenEmbedding_subtypeVal γ).trans
    (HalfSpaceModel.eVariationOn_segment_le_edist_log x.1 y.1)

/-- The ray is a copy of the positive numbers. -/
def rayHomeomorph : ray ≃ₜ Ioi (0 : ℝ) where
  toFun p := ⟨logHeight p.1, mem_ray_iff.1 p.2⟩
  invFun u := ⟨linePoint u, mem_ray_iff.2 (by rw [logHeight_linePoint]; exact u.2)⟩
  left_inv p := Subtype.ext (linePoint_logHeight p.1)
  right_inv u := Subtype.ext (logHeight_linePoint u)
  continuous_toFun := (isometry_logHeight.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (isometry_linePoint.continuous.comp continuous_subtype_val).subtype_mk _

/-- The ray is simply connected. -/
theorem simplyConnectedSpace_ray : SimplyConnectedSpace ray :=
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace nonempty_Ioi
  have : ContractibleSpace ray := rayHomeomorph.contractibleSpace
  inferInstance

/-- The shift of the ray by one into itself. -/
def rayShift : C(ray, ray) :=
  ⟨fun p => ⟨linePoint (logHeight p.1 + 1), mem_ray_iff.2 (by
      rw [logHeight_linePoint]
      linarith [mem_ray_iff.1 p.2])⟩,
    (isometry_linePoint.continuous.comp
      ((isometry_logHeight.continuous.comp continuous_subtype_val).add
        continuous_const)).subtype_mk _⟩

/-- The shift keeps distances. -/
theorem pathEDist_rayShift (x y : ray) :
    rayStructure.pathEDist (rayShift x) (rayShift y) = rayStructure.pathEDist x y := by
  rw [pathEDist_rayStructure, pathEDist_rayStructure]
  simp [rayShift, logHeight_linePoint]

/-- The shift is not onto. -/
theorem not_surjective_rayShift : ¬ Function.Surjective rayShift := fun h => by
  obtain ⟨x, hx⟩ := h ⟨linePoint (1 / 2), mem_ray_iff.2 (by rw [logHeight_linePoint]; norm_num)⟩
  have h1 := congrArg (fun p : ray => logHeight p.1) hx
  simp [rayShift, logHeight_linePoint] at h1
  linarith [mem_ray_iff.1 x.2]

/-- The circle of length one. -/
abbrev CircleOne : Type :=
  QuotientManifold (group 1)

/-- The structure of the circle of length one. -/
abbrev circleStructure : ManifoldStructure 1 CircleOne :=
  hypStructure (L := 1) one_pos

/-- The reflection of the hyperbolic line. -/
def reflectLine : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0 where
  toEquiv := (lineHomeomorph (Homeomorph.neg ℝ)).toEquiv
  isometry_toFun p q := by
    change edist (linePoint _) (linePoint _) = _
    rw [isometry_linePoint.edist_eq, GeodesicCircle.edist_eq]
    simp [edist_neg_neg]

/-- The reflection `u ↦ -u` of the circle. -/
def flipMap : CircleOne → CircleOne :=
  Quotient.lift (fun p => proj 1 (-logHeight p)) fun p q hpq => by
    obtain ⟨⟨g, hg⟩, hgq⟩ := hpq
    obtain ⟨k, hk⟩ := mem_group_iff.1 hg
    have hgq : g q = p := hgq
    refine proj_eq_proj_iff.2 ⟨-k, ?_⟩
    rw [← hgq, hk]
    push_cast
    ring

/-- The reflection on representatives. -/
theorem flipMap_mk (p : HalfSpaceModel 0) :
    flipMap (QuotientManifold.mk _ p) = QuotientManifold.mk _ (reflectLine p) :=
  rfl

/-- The reflection of the circle, a homeomorphism. -/
def flip : CircleOne ≃ₜ CircleOne where
  toFun := flipMap
  invFun := flipMap
  left_inv x := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    change proj 1 (-logHeight (linePoint (-logHeight p))) = QuotientManifold.mk _ p
    rw [logHeight_linePoint, neg_neg, proj, linePoint_logHeight]
  right_inv x := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    change proj 1 (-logHeight (linePoint (-logHeight p))) = QuotientManifold.mk _ p
    rw [logHeight_linePoint, neg_neg, proj, linePoint_logHeight]
  continuous_toFun := (continuous_proj.comp isometry_logHeight.continuous.neg).quotient_lift _
  continuous_invFun := (continuous_proj.comp isometry_logHeight.continuous.neg).quotient_lift _

/-- The reflection of the circle keeps distances. -/
theorem pathEDist_flip (x y : CircleOne) :
    circleStructure.pathEDist (flip x) (flip y) = circleStructure.pathEDist x y := by
  refine pathEDist_map (fun ψ hψ => circleStructure.maximal _ fun χ hχ x hx => ?_) x y
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨e, he, hes, hev⟩ := QuotientManifold.exists_chart_mk (free (L := 1))
    (finite_setOf one_pos) a
  obtain ⟨e', he', hes', hev'⟩ := QuotientManifold.exists_chart_mk (free (L := 1))
    (finite_setOf one_pos) (reflectLine a)
  obtain ⟨g₁, hg₁⟩ := circleStructure.compatible χ hχ e he _ ⟨hx.2, hes⟩
  obtain ⟨g₂, hg₂⟩ := circleStructure.compatible e' he' ψ hψ _ ⟨hes', hx.1⟩
  refine ⟨g₂ * (show Space 1 ≃ᵢ Space 1 from reflectLine) * g₁, ?_⟩
  have hnhds : QuotientManifold.mk (group 1) '' ({b | e (QuotientManifold.mk _ b) = b} ∩
      reflectLine ⁻¹' {c | e' (QuotientManifold.mk _ c) = c}) ∈
      𝓝 (QuotientManifold.mk (group 1) a) :=
    (QuotientManifold.isQuotientCoveringMap_mk (free (L := 1))
      (finite_setOf one_pos)).isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds
        (Filter.inter_mem hev (reflectLine.continuous.continuousAt.preimage_mem_nhds hev'))
  filter_upwards [hg₁, flip.continuous.continuousAt.eventually hg₂, hnhds] with z hz hz₂ hz'
  obtain ⟨b, ⟨hb₁, hb₂⟩, rfl⟩ := hz'
  change ψ (flip (QuotientManifold.mk _ b)) = _
  rw [hz₂, show flip (QuotientManifold.mk _ b) = QuotientManifold.mk _ (reflectLine b) from rfl,
    show e' (QuotientManifold.mk _ (reflectLine b)) = reflectLine b from hb₂, mul_smul, mul_smul,
    ← hz, hb₁]
  rfl

/-- The circle of length one as `ℝ / ℤ`. -/
def toAddCircle : C(CircleOne, AddCircle (1 : ℝ)) :=
  ⟨Quotient.lift (fun p => (logHeight p : AddCircle (1 : ℝ))) fun p q hpq => by
      obtain ⟨⟨g, hg⟩, hgq⟩ := hpq
      obtain ⟨k, hk⟩ := mem_group_iff.1 hg
      have hgq : g q = p := hgq
      rw [← hgq, hk, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, zero_add],
    ((AddCircle.continuous_mk' 1).comp isometry_logHeight.continuous).quotient_lift _⟩

/-- No isomorphism of fundamental groups of the circle is realised both by the identity and by
the reflection. -/
theorem not_exists_isRealizedBy_id_flip :
    ¬ ∃ (x y : CircleOne) (φ : FundamentalGroup CircleOne x ≃* FundamentalGroup CircleOne y),
      FundamentalGroup.IsRealizedBy φ.toMonoidHom (ContinuousMap.id CircleOne) ∧
        FundamentalGroup.IsRealizedBy φ.toMonoidHom (flip : C(CircleOne, CircleOne)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rintro ⟨x, y, φ, ⟨γ, hγ⟩, δ, hδ⟩
  obtain ⟨u, rfl⟩ := proj_surjective (L := 1) x
  let α : Path (proj 1 u) (proj 1 u) :=
    { toFun := fun t => proj 1 (u + t)
      continuous_toFun := continuous_proj.comp (by fun_prop)
      source' := by simp
      target' := by
        simp only [Icc.coe_one]
        exact proj_eq_proj_iff.2 ⟨1, by push_cast; ring⟩ }
  let F : C(CircleOne, AddCircle (1 : ℝ)) := toAddCircle
  let w {z : AddCircle (1 : ℝ)} (β : Path z z) : Multiplicative ℤ :=
    AddCircle.fundamentalGroupEquiv 1 z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β))
  have hconj : ∀ {z z' : AddCircle (1 : ℝ)} (q : Path z z') (β : Path z z),
      w ((q.symm.trans β).trans q) = w β := fun {z z'} q β => by
    refine Eq.trans ?_ (AddCircle.fundamentalGroupEquiv_mulEquivOfPath 1 q
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)))
    refine congrArg (AddCircle.fundamentalGroupEquiv 1 z') ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
    exact @CategoryTheory.Category.assoc (FundamentalGroupoid (AddCircle (1 : ℝ))) _
      ⟨z'⟩ ⟨z⟩ ⟨z⟩ ⟨z'⟩
      (Path.Homotopic.Quotient.mk q.symm) (Path.Homotopic.Quotient.mk β)
      (Path.Homotopic.Quotient.mk q)
  have h : Path.Homotopic ((γ.symm.trans (α.map (ContinuousMap.id CircleOne).continuous)).trans γ)
      ((δ.symm.trans (α.map flip.continuous)).trans δ) :=
    Path.Homotopic.Quotient.exact ((hγ α).symm.trans (hδ α))
  have h' : w ((γ.map F.continuous).symm.trans
        ((α.map (ContinuousMap.id CircleOne).continuous).map F.continuous)
      |>.trans (γ.map F.continuous)) =
      w ((δ.map F.continuous).symm.trans ((α.map flip.continuous).map F.continuous)
        |>.trans (δ.map F.continuous)) := by
    refine congrArg (fun c => AddCircle.fundamentalGroupEquiv 1 (F y) (FundamentalGroup.fromPath c))
      (Quotient.sound ?_)
    have := h.map F
    rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans] at this
    exact this
  rw [hconj, hconj] at h'
  have h1 : w ((α.map (ContinuousMap.id CircleOne).continuous).map F.continuous) =
      Multiplicative.ofAdd 1 :=
    (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 _ ⟨fun t => u + t, by fun_prop⟩ (fun t => by
      change ((u + (t : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        ((logHeight (linePoint (u + t)) : ℝ) : AddCircle (1 : ℝ))
      rw [logHeight_linePoint]) 1).2 (by simp)
  have h2 : w ((α.map flip.continuous).map F.continuous) = Multiplicative.ofAdd (-1) :=
    (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 _ ⟨fun t => -(u + t), by fun_prop⟩ (fun t => by
      change ((-(u + (t : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
        ((logHeight (linePoint (-logHeight (linePoint (u + t)))) : ℝ) : AddCircle (1 : ℝ))
      rw [logHeight_linePoint, logHeight_linePoint]) (-1)).2
      (by simp; ring)
  rw [h1, h2] at h'
  exact absurd (congrArg Multiplicative.toAdd h') (by decide)

end Hyperbolic.AdmissibleExamples

end
