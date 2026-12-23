/-
The four-torus as a bifold with a singular two-torus.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Canon.Lemmas.TopologicalTheories.Excision.FourTorus
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularTorus.Cone

/-!
# The four-torus singular along a two-torus

The two-torus where the last two coordinates vanish is the singular locus of a bifold on the
four-torus: off it the charts are those of the covering by space, and along it the chart squares
the complex coordinate of the last two.

## Main results

* `GaugeAnalysis.Excision.SingularTorus.singularAtlas`: the atlas.
* `GaugeAnalysis.Excision.SingularTorus.eventually_branch_lift`: a change of charts is a translation
  below the squaring.
-/

noncomputable section

namespace GaugeAnalysis.Excision.SingularTorus

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision
open _root_.Manifold.FlatTorus (proj proj_eq_proj_iff exists_translation)

/-- The torus. -/
abbrev Torus : Type := FourTorus.Torus

/-- The singular two-torus. -/
def singularTorus : Set Torus := proj '' {x : Coord 4 | x 2 = 0 ∧ x 3 = 0}

/-- A point lies on it when the last two coordinates are integers. -/
theorem proj_mem_iff (x : Coord 4) : proj x ∈ singularTorus ↔ ¬ IsOffPlanes x := by
  rw [IsOffPlanes, not_not]
  constructor
  · rintro ⟨y, ⟨h2, h3⟩, e⟩
    obtain ⟨a, ha⟩ := proj_eq_proj_iff.1 e 2
    obtain ⟨b, hb⟩ := proj_eq_proj_iff.1 e 3
    exact ⟨⟨a, by linarith⟩, b, by linarith⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨PlaneModel.pt (x 0) (x 1) 0 0, ⟨rfl, rfl⟩, proj_eq_proj_iff.2 fun k => ?_⟩
    fin_cases k
    exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨a, by simp [ha]⟩, ⟨b, by simp [hb]⟩]

/-- The singular two-torus is closed. -/
theorem isClosed_singularTorus : IsClosed singularTorus := by
  rw [← _root_.Manifold.FlatTorus.isQuotientMap_proj.isClosed_preimage]
  have e : proj ⁻¹' singularTorus =
      (fun x : Coord 4 => x 2) ⁻¹' range ((↑) : ℤ → ℝ) ∩
        (fun x : Coord 4 => x 3) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    simp [proj_mem_iff, IsOffPlanes, eq_comm]
  rw [e]
  have h := Int.isClosedEmbedding_coe_real.isClosed_range
  exact (h.preimage (PiLp.continuous_apply 2 _ 2)).inter (h.preimage (PiLp.continuous_apply 2 _ 3))

/-- The charts: off the two-torus and along it, by their centres. -/
abbrev Place : Type := Coord 4 ⊕ Coord 4

/-- The local groups. -/
abbrev placeAxes : Place → Finset (Fin 4)
  | .inl _ => ∅
  | .inr _ => {2, 3}

/-- The map below a chart. -/
def branch : Place → Coord 4 → Coord 4
  | .inl _ => id
  | .inr _ => PlaneModel.square

/-- The domains: balls off the two-torus, and boxes along it. -/
def placeDomain : Place → Set (Coord 4)
  | .inl c => Metric.ball c (1 / 4) ∩ Metric.ball c (Metric.infDist c (proj ⁻¹' singularTorus))
  | .inr c => {x | |x 0 - c 0| < 1 / 8 ∧ |x 1 - c 1| < 1 / 8 ∧ x 2 ^ 2 + x 3 ^ 2 < 1 / 8}

/-- The domains are open. -/
theorem isOpen_placeDomain : ∀ i, IsOpen (placeDomain i)
  | .inl _ => Metric.isOpen_ball.inter Metric.isOpen_ball
  | .inr c => by
    have hc : ∀ k : Fin 4, Continuous fun x : Coord 4 => x k := PiLp.continuous_apply 2 _
    exact ((isOpen_lt ((hc 0).sub continuous_const).abs continuous_const).inter
      ((isOpen_lt ((hc 1).sub continuous_const).abs continuous_const).inter
        (isOpen_lt (((hc 2).pow 2).add ((hc 3).pow 2)) continuous_const)))

/-- The domains are convex. -/
theorem convex_placeDomain : ∀ i, Convex ℝ (placeDomain i)
  | .inl c => (convex_ball c _).inter (convex_ball c _)
  | .inr c => by
    have hb : ∀ k : Fin 4, Convex ℝ {x : Coord 4 | |x k - c k| < 1 / 8} := fun k =>
      (convex_ball (c k) (1 / 8)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap
    have hq : ConvexOn ℝ univ fun x : Coord 4 => x 2 ^ 2 + x 3 ^ 2 := by
      have h2 : ∀ k : Fin 4, ConvexOn ℝ univ fun x : Coord 4 => x k ^ 2 := fun k =>
        (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
          (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap
      exact (h2 2).add (h2 3)
    have h3 : Convex ℝ {x : Coord 4 | x 2 ^ 2 + x 3 ^ 2 < 1 / 8} := by
      simpa using hq.convex_lt (1 / 8)
    exact (hb 0).inter ((hb 1).inter h3)

/-- The balls miss the two-torus. -/
theorem proj_notMem {c x : Coord 4} (hx : x ∈ placeDomain (.inl c)) : proj x ∉ singularTorus :=
  show x ∉ proj ⁻¹' singularTorus from
    Metric.notMem_of_dist_lt_infDist (dist_comm x c ▸ Metric.mem_ball.1 hx.2)

/-- The maps below the charts are smooth. -/
theorem contDiff_branch : ∀ i, ContDiff ℝ ∞ (branch i)
  | .inl _ => contDiff_id
  | .inr _ => PlaneModel.contDiff_square

/-- Along the two-torus squaring stays within an eighth of the plane. -/
theorem square_small {c x : Coord 4} (hx : x ∈ placeDomain (.inr c)) :
    PlaneModel.square x 2 ^ 2 + PlaneModel.square x 3 ^ 2 = (x 2 ^ 2 + x 3 ^ 2) ^ 2 ∧
      (x 2 ^ 2 + x 3 ^ 2) ^ 2 < 1 / 64 := by
  obtain ⟨-, -, h⟩ := hx
  refine ⟨by simp [PlaneModel.square]; ring, ?_⟩
  nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]

/-- Two points of one chart lie less than half a period apart below it. -/
theorem dist_branch : ∀ i, ∀ x ∈ placeDomain i, ∀ y ∈ placeDomain i,
    dist (branch i x) (branch i y) < 1 / 2
  | .inl c, x, hx, y, hy => calc
      dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
      _ < 1 / 2 := by linarith [Metric.mem_ball.1 hx.1, Metric.mem_ball.1 hy.1]
  | .inr c, x, hx, y, hy => by
    obtain ⟨a0, a1, -⟩ := id hx
    obtain ⟨b0, b1, -⟩ := id hy
    obtain ⟨ex, ex'⟩ := square_small hx
    obtain ⟨ey, ey'⟩ := square_small hy
    show dist (PlaneModel.square x) (PlaneModel.square y) < 1 / 2
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_four]
    simp only [Real.dist_eq, sq_abs]
    rw [abs_lt] at a0 a1 b0 b1
    have h0 : (PlaneModel.square x 0 - PlaneModel.square y 0) ^ 2 ≤ 1 / 16 := by
      show (x 0 - y 0) ^ 2 ≤ 1 / 16
      nlinarith [a0.1, a0.2, b0.1, b0.2]
    have h1 : (PlaneModel.square x 1 - PlaneModel.square y 1) ^ 2 ≤ 1 / 16 := by
      show (x 1 - y 1) ^ 2 ≤ 1 / 16
      nlinarith [a1.1, a1.2, b1.1, b1.2]
    nlinarith [sq_nonneg (PlaneModel.square x 2 + PlaneModel.square y 2),
      sq_nonneg (PlaneModel.square x 3 + PlaneModel.square y 3)]

/-- So their images in the torus agree only where the maps below agree. -/
theorem branch_eq_of_proj_eq {i : Place} {x y : Coord 4} (hx : x ∈ placeDomain i)
    (hy : y ∈ placeDomain i) (h : proj (branch i x) = proj (branch i y)) :
    branch i x = branch i y :=
  FourTorus.eq_of_proj_eq h (dist_branch i x hx y hy)

/-- A point of a chart is free exactly off the two-torus. -/
theorem mem_singularTorus_iff : ∀ i, ∀ x ∈ placeDomain i,
    proj (branch i x) ∈ singularTorus ↔ ¬ IsFree (placeAxes i) x
  | .inl _, x, hx => iff_of_false (proj_notMem hx) (not_not.2 (isFree_empty x))
  | .inr c, x, hx => by
    rw [PlaneModel.isFree_iff, not_not, proj_mem_iff, IsOffPlanes, not_not]
    obtain ⟨e, e'⟩ := square_small hx
    constructor
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      have small : ∀ n : ℤ, ((n : ℝ)) ^ 2 < 1 / 64 → n = 0 := fun n hn => by
        by_contra h0
        have h1 : (1 : ℤ) ≤ n ^ 2 := by
          have := pow_two_pos_of_ne_zero h0
          omega
        have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h1
        linarith
      have hb2 : PlaneModel.square x 2 ^ 2 + PlaneModel.square x 3 ^ 2 < 1 / 64 := e ▸ e'
      change PlaneModel.square x 2 = _ at ha
      change PlaneModel.square x 3 = _ at hb
      rw [ha, hb] at e hb2
      rw [small a (by nlinarith), small b (by nlinarith)] at e
      have : (x 2 ^ 2 + x 3 ^ 2) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using e.symm)
      constructor <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    · rintro ⟨h2, h3⟩
      exact ⟨⟨0, by simp [branch, PlaneModel.square, h2, h3]⟩,
        0, by simp [branch, PlaneModel.square, h2, h3]⟩

/-- At a free point the map below a chart has a bijective derivative. -/
theorem bijective_fderiv_branch : ∀ i x, IsFree (placeAxes i) x →
    Function.Bijective (fderiv ℝ (branch i) x)
  | .inl _, x, _ => by
    rw [branch, fderiv_id]
    exact Function.bijective_id
  | .inr _, x, hx => by
    have h := PlaneModel.planeAtlas.bijective_mfderiv () x trivial hx
    rw [mfderiv_eq_fderiv] at h
    exact h

/-- The derivative as an equivalence. -/
def branchEquiv (i : Place) (x : Coord 4) (h : IsFree (placeAxes i) x) : Coord 4 ≃L[ℝ] Coord 4 :=
  (LinearEquiv.ofBijective (fderiv ℝ (branch i) x).toLinearMap
    (bijective_fderiv_branch i x h)).toContinuousLinearEquiv

/-- It is the derivative. -/
theorem hasFDerivAt_branchEquiv (i : Place) (x : Coord 4) (h : IsFree (placeAxes i) x) :
    HasFDerivAt (branch i) (branchEquiv i x h : Coord 4 →L[ℝ] Coord 4) x := by
  have e : (branchEquiv i x h : Coord 4 →L[ℝ] Coord 4) = fderiv ℝ (branch i) x :=
    ContinuousLinearMap.ext fun v => rfl
  rw [e]
  exact ((contDiff_branch i).differentiable (by simp) x).hasFDerivAt

/-- Below a chart through a free point a translation lifts. -/
theorem exists_lift_free (i j : Place) {x y : Coord 4} (hx : x ∈ placeDomain i)
    (hy : y ∈ placeDomain j) (hfy : IsFree (placeAxes j) y)
    (h : proj (branch i x) = proj (branch j y)) :
    ∃ (U : Set (Coord 4)) (ψ : Coord 4 → Coord 4), IsOpen U ∧ x ∈ U ∧ U ⊆ placeDomain i ∧
      ψ x = y ∧ MapsTo ψ U (placeDomain j) ∧ ContDiffOn ℝ ∞ ψ U ∧
      ∀ r ∈ U, proj (branch j (ψ r)) = proj (branch i r) := by
  have hd := hasFDerivAt_branchEquiv j y hfy
  have hs := (contDiff_branch j).contDiffAt (x := y)
  let P := hs.toOpenPartialHomeomorph (branch j) hd (by simp)
  have hyP : y ∈ P.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  let φ : Coord 4 → Coord 4 := fun r => branch i r + (branch j y - branch i x)
  have hφ : ContDiff ℝ ∞ φ := (contDiff_branch i).add contDiff_const
  let G : Set (Coord 4) := placeDomain j ∩ {z | IsFree (placeAxes j) z}
  have hG : IsOpen G := (isOpen_placeDomain j).inter (isOpen_setOf_isFree _)
  have hφx : φ x = P y := add_sub_cancel _ _
  refine ⟨placeDomain i ∩ φ ⁻¹' (P.target ∩ P.symm ⁻¹' G), fun r => P.symm (φ r),
    (isOpen_placeDomain i).inter ((P.isOpen_inter_preimage_symm hG).preimage hφ.continuous),
    ⟨hx, by rw [hφx]; exact P.map_source hyP, ?_⟩, inter_subset_left, ?_, fun r hr => hr.2.2.1,
    fun r hr => ?_, fun r hr => ?_⟩
  · show P.symm (φ x) ∈ G
    rw [hφx, P.left_inv hyP]
    exact ⟨hy, hfy⟩
  · show P.symm (φ x) = y
    rw [hφx, P.left_inv hyP]
  · refine (ContDiffAt.comp r ?_ hφ.contDiffAt).contDiffWithinAt
    exact P.contDiffAt_symm hr.2.1 (hasFDerivAt_branchEquiv j _ hr.2.2.2)
      (contDiff_branch j).contDiffAt
  · show proj (P (P.symm (φ r))) = proj (branch i r)
    rw [P.right_inv hr.2.1]
    exact exists_translation h (branch i r)

/-- Changes of charts lift. -/
theorem exists_lift_places (i j : Place) (x : Coord 4) (hx : x ∈ placeDomain i) (y : Coord 4)
    (hy : y ∈ placeDomain j) (h : proj (branch i x) = proj (branch j y)) :
    ∃ (U : Set (Coord 4)) (ψ : Coord 4 → Coord 4), IsOpen U ∧ x ∈ U ∧ U ⊆ placeDomain i ∧
      ψ x = y ∧ MapsTo ψ U (placeDomain j) ∧ ContDiffOn ℝ ∞ ψ U ∧
      ∀ r ∈ U, proj (branch j (ψ r)) = proj (branch i r) := by
  by_cases hfy : IsFree (placeAxes j) y
  · exact exists_lift_free i j hx hy hfy h
  have hfx : ¬ IsFree (placeAxes i) x :=
    (mem_singularTorus_iff i x hx).1 (h ▸ (mem_singularTorus_iff j y hy).2 hfy)
  rcases j with _ | d
  · exact absurd (isFree_empty y) hfy
  rcases i with _ | c
  · exact absurd (isFree_empty x) hfx
  rw [PlaneModel.isFree_iff, not_not] at hfx hfy
  let v : Coord 4 := PlaneModel.pt (y 0 - x 0) (y 1 - x 1) 0 0
  have hv : ∀ r, PlaneModel.square (r + v) = PlaneModel.square r + v := fun r =>
    coord_ext fun k => by fin_cases k <;> simp [PlaneModel.square, v]
  refine ⟨placeDomain (.inr c) ∩ (fun r => r + v) ⁻¹' placeDomain (.inr d), fun r => r + v,
    (isOpen_placeDomain _).inter ((isOpen_placeDomain _).preimage (by fun_prop)), ⟨hx, ?_⟩,
    inter_subset_left, ?_, fun r hr => hr.2, by fun_prop, fun r _ => ?_⟩
  · have e : x + v = y := coord_ext fun k => by
      fin_cases k <;> simp [v, hfx.1, hfx.2, hfy.1, hfy.2]
    show x + v ∈ placeDomain (Sum.inr d)
    rw [e]
    exact hy
  · exact coord_ext fun k => by fin_cases k <;> simp [v, hfx.1, hfx.2, hfy.1, hfy.2]
  · show proj (PlaneModel.square (r + v)) = _
    have e : v = branch (.inr d) y - branch (.inr c) x := coord_ext fun k => by
      fin_cases k <;> simp [v, branch, PlaneModel.square, hfx.1, hfx.2, hfy.1, hfy.2]
    rw [hv, e]
    exact exists_translation h _

/-- Squaring is open. -/
theorem isOpenMap_branch : ∀ i, IsOpenMap (branch i)
  | .inl _ => IsOpenMap.id
  | .inr _ => fun U hU => PlaneModel.planeAtlas.isOpen_image () U hU (subset_univ _)

/-- The domains along the two-torus are stable under the half turn. -/
theorem stable_placeDomain : ∀ i, ∀ s ∈ signGroup (placeAxes i),
    MapsTo (signAct s) (placeDomain i) (placeDomain i)
  | .inl _, s, hs => fun x hx => by simpa [mem_signGroup_empty.1 hs] using hx
  | .inr c, s, hs => fun x hx => by
    rcases PlaneModel.mem_signGroup_iff.1 hs with rfl | rfl
    · simpa using hx
    · simpa [placeDomain, PlaneModel.turn] using hx

/-- The fibres of the maps below the charts are the orbits. -/
theorem branch_eq_iff : ∀ i (x y : Coord 4),
    branch i x = branch i y ↔ ∃ s ∈ signGroup (placeAxes i), y = signAct s x
  | .inl _, x, y => ⟨fun h => ⟨1, one_mem_signGroup _, by simpa [branch] using h.symm⟩,
      fun ⟨s, hs, e⟩ => by simp [branch, e, mem_signGroup_empty.1 hs]⟩
  | .inr _, x, y => PlaneModel.planeAtlas.chart_eq_iff () x trivial y trivial

/-- Every point of the torus is in a chart. -/
theorem exists_place (m : Torus) : ∃ i, ∃ x ∈ placeDomain i, proj (branch i x) = m := by
  obtain ⟨x, rfl⟩ := _root_.Manifold.FlatTorus.proj_surjective m
  by_cases hm : proj x ∈ singularTorus
  · obtain ⟨y, ⟨h2, h3⟩, e⟩ := hm
    refine ⟨.inr y, y, ⟨by simp, by simp, by simp [h2, h3]⟩, ?_⟩
    rw [← e]
    congr 1
    exact coord_ext fun k => by fin_cases k <;> simp [branch, PlaneModel.square, h2, h3]
  · refine ⟨.inl x, x, ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self ?_⟩, rfl⟩
    exact ((isClosed_singularTorus.preimage
      _root_.Manifold.FlatTorus.continuous_proj).notMem_iff_infDist_pos ⟨0, 0, ⟨rfl, rfl⟩, rfl⟩).1 hm

/-- The four-torus singular along the two-torus. -/
def singularAtlas : BifoldAtlas 4 (𝓡 4) Torus singularTorus where
  Index := Place
  axes := placeAxes
  card_axes i := by cases i <;> simp [placeAxes]
  domain := placeDomain
  isOpen_domain := isOpen_placeDomain
  stable_domain := stable_placeDomain
  chart i x := proj (branch i x)
  continuousOn_chart i := (_root_.Manifold.FlatTorus.continuous_proj.comp
    (contDiff_branch i).continuous).continuousOn
  isOpen_image i U hU _ := by
    rw [← image_image]
    exact _root_.Manifold.FlatTorus.isOpenMap_proj _ (isOpenMap_branch i U hU)
  chart_eq_iff i x hx y hy :=
    ⟨fun h => (branch_eq_iff i x y).1 (branch_eq_of_proj_eq hx hy h),
      fun h => congrArg proj ((branch_eq_iff i x y).2 h)⟩
  chart_mem_iff := mem_singularTorus_iff
  exists_chart := exists_place
  contMDiffAt_chart i x _ _ := (_root_.Manifold.FlatTorus.contMDiff_proj ∞).contMDiffAt.comp x
    (contMDiffAt_iff_contDiffAt.2 (contDiff_branch i).contDiffAt)
  bijective_mfderiv i x _ hx := by
    have h1 : MDifferentiableAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (branch i) x :=
      mdifferentiableAt_iff_differentiableAt.2 ((contDiff_branch i).differentiable (by simp) x)
    have h2 : MDifferentiableAt 𝓘(ℝ, Coord 4) (𝓡 4) (proj : Coord 4 → Torus) (branch i x) :=
      ((_root_.Manifold.FlatTorus.contMDiff_proj ∞) _).mdifferentiableAt (by simp)
    show Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (proj ∘ branch i) x)
    rw [mfderiv_comp x h2 h1, mfderiv_eq_fderiv, _root_.Manifold.FlatTorus.mfderiv_proj]
    exact bijective_fderiv_branch i x hx
  exists_lift := exists_lift_places

/-- Below the charts a change of charts is, near each point, a translation by periods. -/
theorem eventually_branch_lift {i j : singularAtlas.Index} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : singularAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    (∀ k, ∃ n : ℤ, (branch j (ψ r) - branch i r) k = n) ∧
      branch j ∘ ψ =ᶠ[𝓝 r] fun q => branch i q + (branch j (ψ r) - branch i r) := by
  have h0 : proj (branch i r) = proj (branch j (ψ r)) := (hl.2.2.2.2 r hr).symm
  refine ⟨fun k => by simpa using proj_eq_proj_iff.1 h0 k, ?_⟩
  have hψ : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr)
  have hn : ∀ᶠ q in 𝓝 r,
      dist (branch j (ψ q)) (branch i q + (branch j (ψ r) - branch i r)) < 1 / 2 := by
    have : ContinuousAt (fun q => dist (branch j (ψ q))
        (branch i q + (branch j (ψ r) - branch i r))) r :=
      ((contDiff_branch j).continuous.continuousAt.comp hψ).dist
        ((contDiff_branch i).continuous.continuousAt.add continuousAt_const)
    exact this.eventually_lt continuousAt_const (by simp)
  filter_upwards [hl.1.mem_nhds hr, hn] with q hq hq'
  refine FourTorus.eq_of_proj_eq ?_ hq'
  rw [exists_translation h0 (branch i q)]
  exact hl.2.2.2.2 q hq

end GaugeAnalysis.Excision.SingularTorus

end
