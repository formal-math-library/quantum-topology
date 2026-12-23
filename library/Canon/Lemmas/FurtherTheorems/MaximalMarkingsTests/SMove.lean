/-
The S-move of the one-holed torus in classes of loops.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.ChartSeam
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.TwistClass

/-!
# Twists and the marking of the one-holed torus

The standard chart draws the marking of the one-holed torus below the holes.  In every other chart
which does so, the segment between the lowest points of the holes closes up to a curve of class
`(1, 0)`, up to sign, so that the twists about it act in the same way.

## Main results

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.starMarking_drawn`: the standard chart.
* `FurtherTheorems.MaximalMarkings.OneHoledTorus.torusClass_inv_triple_drawn`: products of twists.
* `FurtherTheorems.MaximalMarkings.OneHoledTorus.torusClass_eq_or_neg`: the class of a cut, up to sign.
-/

open scoped Manifold ContDiff
open Metric Set Function Surface.Planar FurtherTheory BordismPresentation.OneHoledTorus
open Surface hiding Marking

noncomputable section

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

/-- The lowest points of the holes lie on the cut. -/
theorem chart_vertices : chart leftPoint ∈ curve ∧ chart rightPoint ∈ curve := by
  rw [chart_ends.1, chart_ends.2]
  exact ⟨mem_curve_basePoint, mem_curve_basePoint⟩

/-- No cut of the marking lies inside the piece. -/
theorem sep_curves_chart :
    {c ∈ starMarking.curves | c ⊆ chart '' openHoledDisc 2 pantsHoles} = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨rfl, h⟩
  exact image_chart_open.subset (h mem_curve_basePoint) (.inr ⟨curve, rfl, mem_curve_basePoint⟩)

/-- If no cut lies inside a piece, then the curve is the cut outside. -/
theorem sep_curves {U : Set Body} (h : {c ∈ starMarking.curves | c ⊆ U} = ∅) :
    {c ∈ starMarking.curves | ¬ c ⊆ U} = {curve} :=
  sep_eq_self_iff_mem_true.2 fun _ hc hU => (h.subset ⟨hc, hU⟩).elim

/-- An edge of the star ends on the outer circle exactly when it is the distinguished one. -/
theorem chart_segment_eq_iff {p : ℂ} (hp : p ∈ vertices 2 pantsHoles) :
    chart '' segment ℝ starVertex p = chart '' segment ℝ starVertex (-(2 : ℝ) * Complex.I) ↔
      -2 * Complex.I ∈ segment ℝ starVertex p := by
  have h2 : (-(2 : ℝ) * Complex.I : ℂ) = -2 * Complex.I := by norm_num
  have hout : -2 * Complex.I ∈ sphere (0 : ℂ) 2 := by simp
  rw [h2]
  constructor
  · intro h
    obtain ⟨z, hz, hzo⟩ := h.symm.subset (mem_image_of_mem chart (right_mem_segment ℝ _ _))
    have hb : chart z ∈ (𝓡∂ 2).boundary Body := hzo ▸ image_chart_outer ▸ mem_image_of_mem _ hout
    have hz2 : z ∈ sphere (0 : ℂ) 2 := by
      rcases mem_open_or_circle (leg_subset hp hz).1.1 with h | h | h | h
      · exact (image_chart_open.subset (mem_image_of_mem chart h) (.inl hb)).elim
      · exact h
      · exact (disjoint_left.1 disjoint_curve ((image_chart_hole (-1) (by simp [pantsHoles])).subset
          (mem_image_of_mem chart h)) hb).elim
      · exact (disjoint_left.1 disjoint_curve ((image_chart_hole 1 (by simp [pantsHoles])).subset
          (mem_image_of_mem chart h)) hb).elim
    rwa [← (isPieceChart_chart.2.2.2.2.1 _ (mem_insert _ _)).1 hz2 hout hzo]
  · intro h
    rcases PantsModel.vertices_eq ▸ hp with rfl | hp
    · congr 2
    · refine absurd ((convex_ball (0 : ℂ) 2).segment_subset ?_ ?_ h) (by simp)
      · exact mem_ball_zero_iff.2 norm_starVertex_lt
      · refine mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im p).trans_lt ?_)
        rcases hp with rfl | rfl <;> norm_num [leftPoint, rightPoint, abs_div]

/-- The distinguished edge does not meet the cut. -/
theorem disjoint_distinguished_curve :
    Disjoint (chart '' segment ℝ starVertex (-(2 : ℝ) * Complex.I)) curve := by
  have hv : -(2 : ℝ) * Complex.I ∈ vertices 2 pantsHoles := .inl rfl
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hc
  exact off_curve_of_im ((convex_halfSpace_im_lt (-(1 / 2))).segment_subset
    (starVertex_im_lt.trans_eq (neg_div _ _)) (by norm_num) hz)
    ((chart_fst_eq_iff (leg_subset hv hz).1.1).1 hc)

/-- The standard chart draws the marking below the holes, with the distinguished edge at the outer
circle. -/
theorem starMarking_drawn : (∃ G D, IsStandardGraph 2 pantsHoles G D) ∧
    IsPieceChart eSurface {c ∈ starMarking.curves | ¬ c ⊆ chart '' openHoledDisc 2 pantsHoles}
      (starMarking.points ∪ eSurface.markedPoints) 2 pantsHoles chart ∧
    ⋃₀ (∅ : Set (Set ℂ)) ⊆ openHoledDisc 2 pantsHoles ∧
    {c ∈ starMarking.curves | c ⊆ chart '' openHoledDisc 2 pantsHoles} =
      (fun c => chart '' c) '' (∅ : Set (Set ℂ)) ∧
    ∀ A ∈ seamsIn starMarking.edges (chart '' openHoledDisc 2 pantsHoles),
      ∃ s ⊆ holedDisc 2 pantsHoles ∩ {z | z.im ≤ 0}, IsPreconnected s ∧ chart '' s = A ∧
        (A ∈ starMarking.distinguished ↔ s ∈ {s : Set ℂ | -2 * Complex.I ∈ s}) := by
  refine ⟨⟨_, _, isStandardGraph_star⟩, (sep_curves sep_curves_chart).symm ▸ isPieceChart_chart,
    by simp, sep_curves_chart.trans (image_empty _).symm, ?_⟩
  rintro _ ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, -⟩
  exact ⟨_, fun z hz => (leg_subset hp hz).1, (convex_segment _ _).isPreconnected, rfl,
    (image_singleton ▸ mem_singleton_iff).trans (chart_segment_eq_iff hp)⟩

/-- All edges of the star meet the piece. -/
theorem mem_seamsIn_drawn {φ : ℂ → Body} {V : Set Body}
    (hφ : IsPieceChart eSurface
      {c ∈ starMarking.curves | ¬ c ⊆ φ '' openHoledDisc 2 pantsHoles} V 2 pantsHoles φ)
    (hc : {c ∈ starMarking.curves | c ⊆ φ '' openHoledDisc 2 pantsHoles} = ∅) {A : Set Body}
    (hA : A ∈ starMarking.edges) :
    A ∈ seamsIn starMarking.edges (φ '' openHoledDisc 2 pantsHoles) := by
  rw [sep_curves hc] at hφ
  obtain ⟨x, hx, hU⟩ := hφ.2.2.1
  have h := isPreconnected_image_chart_open
  rw [image_chart_open] at h
  refine ⟨hA, ?_⟩
  rw [hU, h.connectedComponentIn hx]
  exact starMarking.edge_meets A hA

/-- **The closed seam.**  In a chart which draws the marking below the holes, with the cut at two of
them, the segment between their lowest points closes up to a curve of class `(1, 0)`, up to sign. -/
theorem exists_drawn_seam {φ : ℂ → Body}
    (hφ : IsPieceChart eSurface
      {c ∈ starMarking.curves | ¬ c ⊆ φ '' openHoledDisc 2 pantsHoles}
      (starMarking.points ∪ eSurface.markedPoints) 2 pantsHoles φ)
    (hc : {c ∈ starMarking.curves | c ⊆ φ '' openHoledDisc 2 pantsHoles} = ∅)
    (hE : ∀ A ∈ seamsIn starMarking.edges (φ '' openHoledDisc 2 pantsHoles),
      ∃ s ⊆ lowerHalf, IsPreconnected s ∧ φ '' s = A)
    (hl : φ leftPoint ∈ curve) (hr : φ rightPoint ∈ curve) :
    ∃ γ : C(Circle, Body), Injective γ ∧ range γ = φ '' segment ℝ leftPoint rightPoint ∧
      (torusClass γ = ![1, 0] ∨ torusClass γ = ![-1, 0]) := by
  have hA := fun A => mem_seamsIn_drawn (A := A) hφ hc
  rw [sep_curves hc] at hφ
  have hcirc : ∀ C ∈ circles 2 pantsHoles, ∀ p ∈ C, φ p ∈ curve → φ '' C = curve := by
    intro C hC p hp hpc
    rcases (hφ.2.2.2.2.1 C hC).2 with h | ⟨x, -, h⟩
    · exact h
    · exact (disjoint_left.1 disjoint_curve hpc (connectedComponentIn_subset _ _
        (h.subset (mem_image_of_mem φ hp)))).elim
  refine exists_closedSeam hφ ?_ (fun A h => hE A (hA A h))
    (hcirc _ (.inr ⟨-1, by simp [pantsHoles], rfl⟩) leftPoint
      (by simp [leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)]) hl)
    (hcirc _ (.inr ⟨1, by simp [pantsHoles], rfl⟩) rightPoint (by simp [rightPoint]) hr)
  rintro p ⟨hp | hp, hpc⟩
  · exact hp
  · exact (disjoint_left.1 disjoint_curve hpc (eSurface.markedPoints_subset hp)).elim

/-- A left-handed twist about such a closed segment takes the class `(a, b)` to `(a - b, b)`. -/
theorem torusClass_twist_drawn {β : C(Circle, Body)} (hβ : Injective β)
    (hk : torusClass β = ![1, 0] ∨ torusClass β = ![-1, 0])
    {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation (range β) (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 0 - torusClass γ 1, torusClass γ 1] := by
  have h0 : torusClass β ≠ 0 := by
    rcases hk with h | h <;> rw [h] <;> exact fun h => by simpa using congrFun h 0
  rw [torusClass_leftTwist hβ h0 ht]
  ext i
  rcases hk with h | h <;> rw [h] <;> fin_cases i <;> simp <;> ring

/-- If `s` and `t` are left-handed twists about the cut and about such a closed segment, then the
inverse of `s t s` takes the class `(a, b)` to `(b, -a)`. -/
theorem torusClass_inv_triple_drawn {β : C(Circle, Body)} (hβ : Injective β)
    (hk : torusClass β = ![1, 0] ∨ torusClass β = ![-1, 0])
    {s t : homeoGroup orientation (∅ : Set Body)}
    (hs : IsLeftDehnTwist orientation curve (HomeoMod.mk s))
    (ht : IsLeftDehnTwist orientation (range β) (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass (((((s * t * s)⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ) = ![torusClass γ 1, -torusClass γ 0] := by
  set δ : C(Circle, Body) := ((((s * t * s)⁻¹ : homeoGroup orientation (∅ : Set Body)) :
    Body ≃ₜ Body) : C(Body, Body)).comp γ
  have e : ((s : Body ≃ₜ Body) : C(Body, Body)).comp (((t : Body ≃ₜ Body) : C(Body, Body)).comp
      (((s : Body ≃ₜ Body) : C(Body, Body)).comp δ)) = γ :=
    ContinuousMap.ext fun z => ((s * t * s : homeoGroup orientation (∅ : Set Body)) :
      Body ≃ₜ Body).apply_symm_apply (γ z)
  rw [← e, torusClass_twist_curve hs, torusClass_twist_drawn hβ hk ht, torusClass_twist_curve hs]
  ext i
  fin_cases i <;> simp

/-- The classes of two simple loops with the same image agree up to sign. -/
theorem torusClass_eq_or_neg {γ δ : C(Circle, Body)} (hγ : Injective γ) (hδ : Injective δ)
    (h : range γ = range δ) : torusClass γ = torusClass δ ∨ torusClass γ = -torusClass δ := by
  obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq
    (δ.continuous.isClosedEmbedding hδ).isEmbedding (γ.continuous.isClosedEmbedding hγ).isEmbedding
    h.symm
  obtain rfl : γ = δ.comp (s : C(Circle, Circle)) := ContinuousMap.ext hs
  exact Torus.loopClass_comp_homeomorph (BordismPresentation.OneHoledTorus.inclusion.comp δ) s

/-- The cuts of two images of the marking agree only if their classes do, up to sign. -/
theorem torusClass_eq_or_neg_of_isImage {g h : homeoGroup orientation (∅ : Set Body)}
    {M : Marking eSurface} (hg : Marking.IsImage (g : Body ≃ₜ Body) starMarking M)
    (hh : Marking.IsImage (h : Body ≃ₜ Body) starMarking M) {γ : C(Circle, Body)}
    (hγ : Injective γ) (hr : range γ = curve) :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
        torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) ∨
      torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
        -torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) := by
  refine torusClass_eq_or_neg ((g : Body ≃ₜ Body).injective.comp hγ)
    ((h : Body ≃ₜ Body).injective.comp hγ) ?_
  have e : ∀ {k : homeoGroup orientation (∅ : Set Body)},
      Marking.IsImage (k : Body ≃ₜ Body) starMarking M → M.curves = {(k : Body ≃ₜ Body) '' curve} :=
    fun hk => hk.1.trans image_singleton
  rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp, hr]
  exact singleton_injective ((e hg).symm.trans (e hh))

end FurtherTheorems.MaximalMarkings.OneHoledTorus
