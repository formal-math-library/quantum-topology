/-
Every planar tangle is the tangle of a picture.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.GeneralPosition
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Position
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Tangles

/-!
# Every planar tangle is the tangle of a picture

The discs and strings of a planar tangle are brought into normal position and closed up to a sketch,
which is carried onto the drawing of a picture. So the pictures up to isotopy are the elements of
the planar operad.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsPlaced`: strings in normal position.
* `FurtherNotions.PlanarIsotopy.closing`: the strings closed up.
* `FurtherNotions.PlanarIsotopy.IsPlacement`: a diffeomorphism makes the discs of a tangle round.

## Main results

* `FurtherNotions.PlanarIsotopy.IsPlaced.hasRoundDiscs`, `FurtherNotions.PlanarIsotopy.IsPlaced.isSketch`:
  strings in normal position, closed up, are a sketch with discs about its vertices.
* `FurtherNotions.PlanarIsotopy.exists_isPlacement`: a planar tangle is carried onto a drawing of a
  picture.
* `FurtherNotions.PlanarIsotopy.exists_tangleClass_eq`: every tangle is the tangle of a picture.
-/

open Set Metric Filter Topology ShadedPlanar
open PlanarAlgebra hiding Colour
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Closing up the strings of a tangle

The strings of a tangle in normal position end on round discs in the directions of their marked
points, and on the unit circle they are vertical. Rays from the centres of the discs and vertical
half lines above the unit disc make a sketch out of them. -/

section Closing

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {ρ : ι → ℝ} {n m : ℕ} {A : Set ℂ} {z : ℂ}

/-- The strings `A` of a tangle with `n` marked points on the unit circle are in normal position:
the discs are round, with centres `v` and radii `ρ`, the strings are straight near them and end in
the directions of the marked points, and in the outer half of the unit disc they are vertical. -/
structure IsPlaced (X : ι → Colour) (v : ι → ℂ) (ρ : ι → ℝ) (n : ℕ) (A : Set ℂ) : Prop where
  isClosed : IsClosed A
  subset : A ⊆ holed v ρ
  pos : ∀ i, 0 < ρ i
  disjoint : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j))
  subset_ball : ∀ i, closedBall (v i) (2 * ρ i) ⊆ ball 0 (1 / 2)
  outer : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 2 ≤ ‖z‖ → (z ∈ A ↔ 0 < z.im ∧ z.re ∈ ends n)
  inner : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i) \ ball (v i) (ρ i),
    z ∈ A ↔ z - v i ∈ cone (2 * (X i).2)
  curve : ∀ z ∈ A, ‖z‖ < 1 → (∀ i, z ∉ closedBall (v i) (ρ i)) → IsCurveAt A z

/-- The strings `A`, closed up by rays in the discs and by vertical half lines. -/
def closing (X : ι → Colour) (v : ι → ℂ) (ρ : ι → ℝ) (n : ℕ) (A : Set ℂ) : Set ℂ :=
  A ∪ (⋃ i, closedBall (v i) (ρ i) ∩ {z | z - v i ∈ cone (2 * (X i).2)}) ∪
    {z | 1 / 2 ≤ z.im ∧ z.re ∈ ends n}

/-- The rays to the marked points form a closed set. -/
theorem isClosed_cone (m : ℕ) : IsClosed (cone m) := by
  have h : cone m = {0} ∪ ⋃ j ∈ Iio m, (fun t : ℝ => t • markDir m j) '' Ici 0 := by
    ext z
    simp only [cone, mem_ofPred_eq, mem_union, mem_singleton_iff, mem_iUnion, mem_image, mem_Ici,
      mem_Iio, exists_prop, Complex.real_smul]
    refine or_congr_right (exists_congr fun j => and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => eq_comm)
  rw [h]
  exact isClosed_singleton.union ((finite_Iio m).isClosed_biUnion fun j _ =>
    isClosedMap_smul_left _ _ isClosed_Ici)

/-- A set that is a straight line near a point is a curve there. -/
theorem isCurveAt_of_line {S : Set ℂ} {z d : ℂ} (hd : d ≠ 0)
    (h : ∀ᶠ a in 𝓝 z, (a ∈ S ↔ ∃ t : ℝ, z + t * d = a)) : IsCurveAt S z := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => z + t * d :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t * d) d t := fun t => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add z
  have h3 : IsEmbedding fun t : ℝ => z + t * d := by
    simp only [← Complex.real_smul]
    exact (Homeomorph.addLeft z).isEmbedding.comp (isClosedEmbedding_smul_left hd).isEmbedding
  refine ⟨_, 0, h1, by rwa [(h2 0).deriv], by simp, ?_⟩
  rw [h3.map_nhds_eq, Complex.ofReal_zero, zero_mul, add_zero]
  exact nhdsWithin_eq_iff_eventuallyEq.2 (h.mono fun a ha => propext ha.symm)

/-- Whether a set is a curve at a point depends only on the set near this point. -/
theorem IsCurveAt.congr {S S' : Set ℂ} {z : ℂ} (h : IsCurveAt S z)
    (hS : ∀ᶠ a in 𝓝 z, (a ∈ S' ↔ a ∈ S)) : IsCurveAt S' z :=
  let ⟨c, u, hc, hu, hcu, hm⟩ := h
  ⟨c, u, hc, hu, hcu, hm.trans (nhdsWithin_eq_iff_eventuallyEq.2
    (hS.mono fun _ ha => propext ha.symm))⟩

/-- Rays from a point are curves away from this point. -/
theorem isCurveAt_of_cone {S : Set ℂ} {z c : ℂ} {m : ℕ}
    (h : ∀ᶠ a in 𝓝 z, (a ∈ S ↔ a - c ∈ cone m)) (hz : z ∈ S) (hc : c ≠ z) : IsCurveAt S z := by
  have h3 : z - c ≠ 0 := sub_ne_zero.2 hc.symm
  have h4 := eventually_mem_cone (h.self_of_nhds.1 hz) h3
  have h5 : Tendsto (fun a => a - c) (𝓝 z) (𝓝 (z - c)) := tendsto_id.sub_const _
  refine isCurveAt_of_line h3 ?_
  filter_upwards [h, h5.eventually h4] with a h6 h7
  rw [h6, h7]
  constructor
  · intro h8
    have h9 : (z - c).re * (z - c).re + (z - c).im * (z - c).im ≠ 0 := (Complex.normSq_pos.2 h3).ne'
    refine ⟨((a - c).re * (z - c).re + (a - c).im * (z - c).im) /
      ((z - c).re * (z - c).re + (z - c).im * (z - c).im) - 1, ?_⟩
    have h10 : ∀ t : ℝ, z + (t - 1 : ℝ) * (z - c) = c + t * (z - c) := fun t => by
      push_cast
      ring
    rw [h10, ← eq_sub_iff_add_eq']
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, div_mul_eq_mul_div, div_eq_iff h9]
      linear_combination -(z - c).im * h8
    · rw [Complex.im_ofReal_mul, div_mul_eq_mul_div, div_eq_iff h9]
      linear_combination (z - c).re * h8
  · rintro ⟨t, rfl⟩
    rw [add_sub_right_comm]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring

/-- Finitely many vertical lines are curves. -/
theorem isCurveAt_of_re_mem {S : Set ℂ} {z : ℂ} {V : Set ℝ} (hV : V.Finite)
    (h : ∀ᶠ a in 𝓝 z, (a ∈ S ↔ a.re ∈ V)) (hz : z ∈ S) : IsCurveAt S z := by
  have h4 : ∀ᶠ a in 𝓝 z, a.re ∈ (V \ {z.re})ᶜ :=
    Complex.continuous_re.continuousAt.eventually_mem
      (hV.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  refine isCurveAt_of_line Complex.I_ne_zero ?_
  filter_upwards [h, h4] with a h5 h6
  rw [h5]
  constructor
  · intro h8
    have h9 : a.re = z.re := by_contra fun h9 => h6 ⟨h8, h9⟩
    exact ⟨a.im - z.im, Complex.ext (by simp [h9]) (by simp)⟩
  · rintro ⟨t, rfl⟩
    simpa using h.self_of_nhds.1 hz

/-- Away from its vertices a drawing is a smooth curve. -/
theorem IsDrawing.isCurveAt {a b r : ℝ} {B C : Set ℝ} {w : List (Slice ι)} {S : Set ℂ}
    (h : IsDrawing X v a b r B w C S) (hz : z ∈ S) (hv : ∀ i, v i ≠ z) : IsCurveAt S z := by
  have hre : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re) →
      IsCurveAt S z := fun g hg hS => by
    have hc : ContDiff ℝ ∞ fun x => (⟨x, g x⟩ : ℂ) := contDiff_mk contDiff_id hg
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re
      (hc.differentiable (by simp) z.re).hasDerivAt
    refine ⟨_, z.re, hc, fun h0 => ?_, Complex.ext rfl (hS.self_of_nhds.1 hz).symm,
      map_graph_re hg hz hS⟩
    rw [h0, map_zero] at h1
    exact one_ne_zero ((hasDerivAt_id z.re).unique h1)
  obtain ⟨e, -, he, hr⟩ := h.events
  rcases hr z hz with h1 | ⟨g, hg, hS⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
    have hj' : j < w.length := he.length_eq ▸ hj
    obtain ⟨-, -, h3⟩ := (List.forall₂_iff_get.1 he).2 j hj' hj
    simp only [List.get_eq_getElem] at h3
    generalize w[j] = g at h3
    rcases g with ⟨p, (_ | _) | i⟩
    · exact let ⟨g, hg, _, _, hS⟩ := h3; hre g hg hS
    · exact let ⟨g, hg, _, _, hS⟩ := h3; hre g hg hS
    · exact absurd h3.1 (hv i)
  · have hc : ContDiff ℝ ∞ fun y => (⟨g y, y⟩ : ℂ) := contDiff_mk hg contDiff_id
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.im
      (hc.differentiable (by simp) z.im).hasDerivAt
    refine ⟨_, z.im, hc, fun h0 => ?_, Complex.ext (hS.self_of_nhds.1 hz).symm rfl,
      map_graph_im hg hz hS⟩
    rw [h0, map_zero] at h1
    exact one_ne_zero ((hasDerivAt_id z.im).unique h1)

/-- Fewer points are removed with the open discs. -/
theorem punctured_subset_holed (v : ι → ℂ) (ρ : ι → ℝ) : punctured v ρ ⊆ holed v ρ :=
  sdiff_subset_sdiff ball_subset_closedBall (iUnion_mono fun _ => ball_subset_closedBall)

namespace IsPlaced

variable (h : IsPlaced X v ρ n A)
include h

/-- The points of norm at least one half lie outside the discs of twice the radius. -/
theorem notMem_closedBall {i : ι} (hz : 1 / 2 ≤ ‖z‖) : z ∉ closedBall (v i) (2 * ρ i) := fun h1 =>
  (mem_ball_zero_iff.1 (h.subset_ball i h1)).not_ge hz

/-- Each disc lies in the disc of twice the radius. -/
theorem closedBall_subset (i : ι) : closedBall (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) :=
  closedBall_subset_closedBall (by linarith [h.pos i])

/-- The closed-up strings in the discs. -/
theorem mem_closing_disc {i : ι} (hz : z ∈ closedBall (v i) (2 * ρ i)) :
    z ∈ closing X v ρ n A ↔ z - v i ∈ cone (2 * (X i).2) := by
  have h0 : ∀ j, z ∈ closedBall (v j) (ρ j) → j = i := fun j hj => by
    by_contra hji
    exact disjoint_left.1 (h.disjoint hji) (h.closedBall_subset j hj) hz
  have h1 : z ∉ {z : ℂ | 1 / 2 ≤ z.im ∧ z.re ∈ ends n} := fun h1 =>
    h.notMem_closedBall (h1.1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))) hz
  rw [closing, mem_union, or_iff_left h1, mem_union]
  constructor
  · rintro (hA | hA)
    · refine (h.inner i z ⟨hz, fun h2 => (h.subset hA).2 (mem_iUnion_of_mem i h2)⟩).1 hA
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion.1 hA
      obtain rfl := h0 j hj
      exact hj'
  · intro h2
    by_cases h3 : z ∈ closedBall (v i) (ρ i)
    · exact Or.inr (mem_iUnion_of_mem i ⟨h3, h2⟩)
    · exact Or.inl ((h.inner i z ⟨hz, fun h4 => h3 (ball_subset_closedBall h4)⟩).2 h2)

/-- The closed-up strings in the outer half of the unit disc and outside. -/
theorem mem_closing_outer (hz : 1 / 2 ≤ ‖z‖) :
    z ∈ closing X v ρ n A ↔ 0 < z.im ∧ z.re ∈ ends n := by
  have h1 : z ∉ ⋃ i, closedBall (v i) (ρ i) ∩ {z | z - v i ∈ cone (2 * (X i).2)} := fun h1 => by
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 h1
    exact h.notMem_closedBall hz (h.closedBall_subset i hi)
  rw [closing, mem_union, mem_union, or_iff_left h1]
  constructor
  · rintro (hA | hA)
    · exact (h.outer z (mem_closedBall_zero_iff.1 (h.subset hA).1) hz).1 hA
    · exact ⟨one_half_pos.trans_le hA.1, hA.2⟩
  · rintro ⟨h2, h3⟩
    rcases le_or_gt ‖z‖ 1 with h4 | h4
    · exact Or.inl ((h.outer z h4 hz).2 ⟨h2, h3⟩)
    · refine Or.inr ⟨?_, h3⟩
      have h5 := abs_lt.1 (abs_lt_of_mem_ends h3)
      have h6 := Complex.sq_norm z
      rw [Complex.normSq_apply] at h6
      nlinarith

/-- The discs are discs about the vertices of the closed-up strings. -/
theorem hasRoundDiscs : HasRoundDiscs X v ρ (closing X v ρ n A) where
  pos := h.pos
  mem_iff _ _ := h.mem_closing_disc
  subset_ball i := (h.subset_ball i).trans (ball_subset_ball (by norm_num))
  disjoint := h.disjoint

/-- Outside the discs the strings have not been changed. -/
theorem closing_inter_holed : closing X v ρ n A ∩ holed v ρ = A := by
  refine Subset.antisymm ?_ fun z hz => ⟨Or.inl (Or.inl hz), h.subset hz⟩
  rintro z ⟨(hz | hz) | hz, hz'⟩
  · exact hz
  · obtain ⟨i, hi, hi'⟩ := mem_iUnion.1 hz
    exact (h.inner i z ⟨h.closedBall_subset i hi, fun h1 => hz'.2 (mem_iUnion_of_mem i h1)⟩).2 hi'
  · exact (h.outer z (mem_closedBall_zero_iff.1 hz'.1) (hz.1.trans ((le_abs_self _).trans
      (Complex.abs_im_le_norm z)))).2 ⟨one_half_pos.trans_le hz.1, hz.2⟩

/-- The closed-up strings are a smooth curve at every point but the vertices. -/
theorem isCurveAt_closing [Finite ι] (hz : z ∈ closing X v ρ n A) (hv : ∀ i, v i ≠ z) :
    IsCurveAt (closing X v ρ n A) z := by
  by_cases h1 : ∃ i, z ∈ closedBall (v i) (ρ i)
  · obtain ⟨i, hi⟩ := h1
    have h2 : closedBall (v i) (2 * ρ i) ∈ 𝓝 z := closedBall_mem_nhds_of_mem
      (closedBall_subset_ball (by linarith [h.pos i]) hi)
    exact isCurveAt_of_cone (eventually_of_mem h2 fun a ha => h.mem_closing_disc ha) hz (hv i)
  push Not at h1
  rcases lt_or_ge ‖z‖ 1 with h2 | h2
  · have h3 : ∀ᶠ a in 𝓝 z, (a ∈ closing X v ρ n A ↔ a ∈ A) := by
      filter_upwards [(isOpen_punctured v ρ).mem_nhds ⟨mem_ball_zero_iff.2 h2, by simpa using h1⟩]
        with a h4
      rw [← and_iff_left (a := a ∈ closing X v ρ n A) (punctured_subset_holed v ρ h4),
        ← mem_inter_iff, h.closing_inter_holed]
    exact (h.curve z (h3.self_of_nhds.1 hz) h2 h1).congr h3
  · refine isCurveAt_of_re_mem (finite_ends n) ?_ hz
    filter_upwards [Complex.continuous_im.continuousAt.eventually_const_lt
      ((h.mem_closing_outer (by linarith)).1 hz).1,
      continuous_norm.continuousAt.eventually_const_lt (show 1 / 2 < ‖z‖ by linarith)] with a h6 h7
    rw [h.mem_closing_outer h7.le, and_iff_right h6]

/-- **The closed-up strings are a sketch.** -/
theorem isSketch [Finite ι] : IsSketch X v n (closing X v ρ n A) where
  isClosed := (h.isClosed.union (isClosed_iUnion_of_finite fun i => isClosed_closedBall.inter
    ((isClosed_cone _).preimage (continuous_sub_right (v i))))).union
    ((isClosed_le continuous_const Complex.continuous_im).inter
      ((finite_ends n).isClosed.preimage Complex.continuous_re))
  abs_re_lt z hz := by
    rcases lt_or_ge ‖z‖ (1 / 2) with h1 | h1
    · exact (Complex.abs_re_le_norm z).trans_lt h1
    · exact abs_lt_of_mem_ends ((h.mem_closing_outer h1).1 hz).2
  below z hz hz' := by
    have h1 : 1 / 2 ≤ ‖z‖ := (le_abs.2 (Or.inr (by linarith))).trans (Complex.abs_im_le_norm z)
    linarith [((h.mem_closing_outer h1).1 hz').1]
  above z hz := (h.mem_closing_outer (hz.trans ((le_abs_self _).trans
    (Complex.abs_im_le_norm z)))).trans (and_iff_right (one_half_pos.trans_le hz))
  injective i j hij := by
    by_contra hne
    refine disjoint_left.1 (h.disjoint hne) (mem_closedBall_self (by linarith [h.pos i])) ?_
    rw [hij]
    exact mem_closedBall_self (by linarith [h.pos j])
  vertex i := by
    filter_upwards [closedBall_mem_nhds (v i) (show 0 < 2 * ρ i by linarith [h.pos i])] with z hz
    exact h.mem_closing_disc hz
  curve z hz := by
    rw [or_iff_not_imp_left]
    exact fun h1 => h.isCurveAt_closing hz (by simpa using h1)

end IsPlaced

end Closing

/-! ### Planar tangles in normal position

The discs and strings of a planar tangle are brought into normal position and closed up to a sketch.
In general position the sketch is a drawing of a picture. -/

section NormalPosition

variable {ι : Type} {D D' : PlanarDiagram} {e : ι ≃ Fin D.n} {φ ψ : ℂ ≃ₜ ℂ} {v v' : ι → ℂ}
  {ρ ρ' : ι → ℝ} {A B S : Set ℂ}

/-- The boundary circle of a disc of a tangle. -/
theorem circle_eq (D : PlanarDiagram) (j : Fin (D.n + 1)) :
    D.chart j '' sphere 0 1 = frontier (D.disc j) := by
  rw [PlanarDiagram.disc, ← Homeomorph.image_frontier, frontier_closedBall (0 : ℂ) one_ne_zero]

/-- A diffeomorphism carries smooth curves onto smooth curves. -/
theorem IsCurveAt.image {z : ℂ} (h : IsCurveAt S z) (hφ : IsOrientedDiffeo φ) :
    IsCurveAt (φ '' S) (φ z) := by
  obtain ⟨c, u, hc, hu, rfl, hm⟩ := h
  refine ⟨φ ∘ c, u, hφ.1.comp hc, fun h0 => hu ?_, rfl, ?_⟩
  · have h1 : φ.symm ∘ φ ∘ c = c := funext fun t => φ.symm_apply_apply _
    rw [← h1, fderiv_comp_deriv u (hφ.2.1.differentiable (by simp) _)
      ((hφ.1.comp hc).differentiable (by simp) _), h0, map_zero]
  · rw [← Filter.map_map, hm, φ.isEmbedding.map_nhdsWithin_eq]

/-- A homeomorphism that carries the strings onto the strings and a disc onto a disc carries the
boundary circle and the marked points of the disc onto those of the other one. -/
theorem image_circle {j : Fin (D.n + 1)} {j' : Fin (D'.n + 1)}
    (hs : φ '' D.curves.support = D'.curves.support) (hd : φ '' D.disc j = D'.disc j') :
    φ '' (D.chart j '' sphere 0 1) = D'.chart j' '' sphere 0 1 ∧
      φ '' ↑(D.marks j) = ↑(D'.marks j') := by
  have h1 : φ '' (D.chart j '' sphere 0 1) = D'.chart j' '' sphere 0 1 := by
    rw [circle_eq, circle_eq, φ.image_frontier, hd]
  exact ⟨h1, by rw [coe_marks, coe_marks, image_inter φ.injective, hs, h1]⟩

/-- The diffeomorphism `φ` of the plane carries the discs of a tangle, the disc `i` being the disc
number `e i`, onto round discs with centres `v` and radii `ρ`, and the strings onto the set `A`. -/
structure IsPlacement (e : ι ≃ Fin D.n) (φ : ℂ ≃ₜ ℂ) (v : ι → ℂ) (ρ : ι → ℝ) (A : Set ℂ) :
    Prop where
  isOrientedDiffeo : IsOrientedDiffeo φ
  image_closedBall : φ '' closedBall 0 1 = closedBall 0 1
  image_disc : ∀ i, φ '' D.disc (e i).succ = closedBall (v i) (ρ i)
  image_support : φ '' D.curves.support = A

namespace IsPlacement

variable (h : IsPlacement e φ v ρ A)
include h

/-- What is left of the unit disc is carried onto what is left of it. -/
theorem image_complement : φ '' D.complement = punctured v ρ \ A := by
  have h1 : φ '' ball 0 1 = ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, φ.image_interior, h.image_closedBall]
  have h2 : ⋃ i : Fin D.n, φ '' D.disc i.succ = ⋃ i, closedBall (v i) (ρ i) := by
    simp_rw [← h.image_disc]
    exact (e.surjective.iUnion_comp fun i => φ '' D.disc i.succ).symm
  rw [PlanarDiagram.complement, image_sdiff φ.injective, image_union, image_iUnion, h1, h2,
    h.image_support, union_comm, ← Set.sdiff_sdiff, punctured]

/-- **The shading of a tangle that is carried onto a drawing of a picture** is that of the picture,
if it is so at one point below the drawing. -/
theorem mem_image_iff [Finite ι] {X : ι → Colour} {Y : Colour} {T : Picture X Y}
    (hA : A = S ∩ holed v ρ) (hT : IsRoundDrawing T v ρ S) (hB : B ⊆ D.complement)
    (hB' : ∀ x ∈ B, connectedComponentIn D.complement x ⊆ B)
    (halt : ∀ x ∈ D.complement, ∀ y ∈ D.complement,
      connectedComponentIn D.complement x ≠ connectedComponentIn D.complement y →
      (closure (connectedComponentIn D.complement x) ∩
        closure (connectedComponentIn D.complement y)).Nonempty → (x ∈ B ↔ y ∉ B))
    {a : ℂ} (ha : a ∈ punctured v ρ) (ha' : a.im < -1 / 2) (haB : a ∈ φ '' B ↔ Y.1 = true) {z : ℂ}
    (hz : z ∈ punctured v ρ \ S) : z ∈ φ '' B ↔ IsShadedAt Y.1 S z := by
  have hcompl : φ '' D.complement = punctured v ρ \ S := by
    rw [h.image_complement, hA, sdiff_inter,
      sdiff_eq_empty.2 (punctured_subset_holed v ρ), union_empty]
  have hregion : ∀ x ∈ D.complement, φ '' connectedComponentIn D.complement x =
      connectedComponentIn (punctured v ρ \ S) (φ x) := fun x hx => by
    rw [φ.image_connectedComponentIn hx, hcompl]
  refine hT.mem_iff_isShadedAt ?_ ?_ ⟨ha, fun h1 => (hT.isDrawing.below a ha'.le).1 h1⟩
    (haB.trans (hT.isDrawing.isShadedAt_of_im_lt ha').symm) hz
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hregion x (hB hx)]
    exact image_mono (hB' x hx)
  · rw [← hcompl]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hcompl, ← hregion x hx, ← hregion y hy, φ.injective.mem_set_image,
      φ.injective.mem_set_image, ← φ.image_closure, ← φ.image_closure,
      ← image_inter φ.injective, image_nonempty, φ.injective.image_injective.ne_iff]
    exact halt x hx y hy

/-- A diffeomorphism that fixes all points outside the unit disc carries the discs and the strings
on. -/
theorem trans (hψ : IsOrientedDiffeo ψ) (hψ1 : ∀ z, 1 ≤ ‖z‖ → ψ z = z)
    (hd : ∀ i, ψ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i)) :
    IsPlacement e (φ.trans ψ) v' ρ' (ψ '' A) where
  isOrientedDiffeo := isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 h.isOrientedDiffeo).trans
    (isOrientedDiffeo_iff.1 hψ))
  image_closedBall := (image_comp ψ φ _).trans (by
    rw [h.image_closedBall, (image_ball_of_forall_eq hψ1).2])
  image_disc i := (image_comp ψ φ _).trans (by rw [h.image_disc, hd i])
  image_support := (image_comp ψ φ _).trans (by rw [h.image_support])

/-- If the strings are straight near the discs and near the outer circle, they are in normal
position. -/
theorem isPlaced (hpos : ∀ i, 0 < ρ i)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j)))
    (hsub : ∀ i, closedBall (v i) (2 * ρ i) ⊆ ball 0 (1 / 2))
    (hout : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 2 ≤ ‖z‖ → (z ∈ A ↔ 0 < z.im ∧ z.re ∈ ends (2 * D.colour 0)))
    (hin : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i) \ ball (v i) (ρ i),
      (z ∈ A ↔ z - v i ∈ cone (2 * D.colour (e i).succ))) :
    IsPlaced (fun i => (false, D.colour (e i).succ)) v ρ (2 * D.colour 0) A where
  isClosed := h.image_support ▸ φ.isClosedMap _ (isCompact_support _).isClosed
  subset := by
    rw [← h.image_support]
    rintro _ ⟨y, hy, rfl⟩
    have h1 := mem_closedBall_zero_iff.2 (norm_le_one_of_mem_support _ hy)
    refine ⟨h.image_closedBall ▸ mem_image_of_mem φ h1, fun h2 => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    rw [← interior_closedBall _ (hpos i).ne', ← h.image_disc, ← φ.image_interior,
      φ.injective.mem_set_image, PlanarDiagram.disc, ← Homeomorph.image_interior,
      interior_closedBall (0 : ℂ) one_ne_zero] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    exact (one_le_norm_of_mem_support _ hy).not_gt (mem_ball_zero_iff.1 hw)
  pos := hpos
  disjoint := hdisj
  subset_ball := hsub
  outer := hout
  inner := hin
  curve := by
    rw [← h.image_support]
    rintro _ ⟨y, hy, rfl⟩ hy1 hyd
    refine (isCurveAt_support _ hy ?_).image h.isOrientedDiffeo
    rintro ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := D.ends.mapsTo (mem_univ x)
    have hk' := D.marks_sub k hk
    cases k using Fin.cases with
    | zero =>
      rw [circle_eq, disc_zero] at hk'
      have h1 := mem_image_of_mem φ hk'
      rw [φ.image_frontier, h.image_closedBall, frontier_closedBall (0 : ℂ) one_ne_zero] at h1
      exact hy1.ne (mem_sphere_zero_iff_norm.1 h1)
    | succ i =>
      obtain ⟨i, rfl⟩ := e.surjective i
      refine hyd i ?_
      rw [← h.image_disc]
      exact mem_image_of_mem φ (image_mono sphere_subset_closedBall hk')

end IsPlacement

/-- **Every planar tangle is carried onto a drawing of a picture in standard form.** On every circle
a point that is not marked may be chosen; it becomes the lowest point. -/
theorem exists_isPlacement (D : PlanarDiagram) (e : ι ≃ Fin D.n) (hB : B ⊆ D.complement)
    (hB' : ∀ x ∈ B, connectedComponentIn D.complement x ⊆ B)
    (halt : ∀ x ∈ D.complement, ∀ y ∈ D.complement,
      connectedComponentIn D.complement x ≠ connectedComponentIn D.complement y →
      (closure (connectedComponentIn D.complement x) ∩
        closure (connectedComponentIn D.complement y)).Nonempty → (x ∈ B ↔ y ∉ B))
    {p : Fin (D.n + 1) → ℂ} (hp : ∀ j, p j ∈ D.chart j '' sphere 0 1 \ ↑(D.marks j)) :
    ∃ (X : ι → Colour) (Y : Colour) (T : Picture X Y) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ)
      (φ : ℂ ≃ₜ ℂ), IsRoundDrawing T v ρ S ∧ IsPlacement e φ v ρ (S ∩ holed v ρ) ∧
      (∀ i, (X i).2 = D.colour (e i).succ) ∧ Y.2 = D.colour 0 ∧ φ (p 0) = -Complex.I ∧
      (∀ i, φ (p (e i).succ) = v i - ρ i * Complex.I) ∧
      ∀ z ∈ punctured v ρ \ S, z ∈ φ '' B ↔ IsShadedAt Y.1 S z := by
  classical
  have : Finite ι := .of_equiv _ e.symm
  obtain ⟨φ, v, ρ, hφ, hb, hp0, hout, hdisj, hin⟩ := exists_position D hp
  have h : IsPlacement e φ (v ∘ e) (ρ ∘ e) (φ '' D.curves.support) :=
    ⟨hφ, hb, fun i => (hin (e i)).2.2.1, rfl⟩
  have hA := h.isPlaced (fun i => (hin (e i)).1) (hdisj.comp_of_injective e.injective)
    (fun i => (hin (e i)).2.1) hout fun i => (hin (e i)).2.2.2.2
  obtain ⟨w, v', S, hc, hD, hw, hi⟩ := hA.isSketch.exists_isDrawing
  obtain ⟨ρ', hS⟩ := hA.hasRoundDiscs.exists_of_isCarried hc
  obtain ⟨ψ, hψ, hψ1, hψS, hψd⟩ := hA.hasRoundDiscs.exists_image_eq hS
    (hc.mono (by norm_num) (by norm_num) (by norm_num) le_rfl)
  have hA' : ψ '' (φ '' D.curves.support) = S ∩ holed v' ρ' := by
    rw [← hψS, ← hA.hasRoundDiscs.image_holed hS (image_ball_of_forall_eq hψ1).2
      fun i => (hψd i).1, ← image_inter ψ.injective, hA.closing_inter_holed]
  obtain ⟨a, ha', ha⟩ := mem_closure_iff_nhds.1 (hS.sphere_zero_subset_closure
    (show -Complex.I ∈ sphere 0 1 by simp)) _ ((isOpen_lt Complex.continuous_im
      (continuous_const (y := -1 / 2))).mem_nhds (by norm_num))
  obtain ⟨T, rfl, hT⟩ := hD.exists_picture (ncard_ends _) hw hi (decide (a ∈ φ.trans ψ '' B))
  have hT' : IsRoundDrawing T v' ρ' S := ⟨⟨hS.pos, hS.mem_iff, hS.subset_ball, hS.disjoint⟩, hT⟩
  have h' := h.trans hψ hψ1 fun i => (hψd i).1
  refine ⟨_, _, T, v', ρ', S, φ.trans ψ, hT', hA' ▸ h', fun _ => rfl, rfl, ?_, fun i => ?_,
    fun z hz => h'.mem_image_iff hA' hT' hB hB' halt ha ha' decide_eq_true_iff.symm hz⟩
  · rw [Homeomorph.trans_apply, hp0, hψ1 _ (by simp)]
  · have h1 := (hψd i).2 (-Complex.I) (by simp)
    rw [Homeomorph.trans_apply, (hin (e i)).2.2.2.1]
    simpa [sub_eq_add_neg] using h1

end NormalPosition

/-! ### Every planar tangle is the tangle of a picture

Every tangle of the planar operad is carried onto a drawing of a picture, with the stars of its
discs at the bottom. So it is the tangle of the picture. Pictures have equal tangles when they are
isotopic, so the pictures up to isotopy are the elements of the planar operad. -/

section AllTangles

variable {ι : Type} {R R' : PlanarTangle} {φ : ℂ ≃ₜ ℂ}

/-- A homeomorphism that carries the strings of one tangle onto those of another one, a disc onto a
disc and a point of its star into the star carries all data of the disc onto the other ones. -/
theorem image_disc_data {j : Fin (R.diagram.n + 1)} {j' : Fin (R'.diagram.n + 1)}
    (hs : φ '' R.diagram.curves.support = R'.diagram.curves.support)
    (hd : φ '' R.diagram.disc j = R'.diagram.disc j')
    (hp : R.diagram.colour j ≠ 0 → (φ '' R.star j ∩ R'.star j').Nonempty) :
    φ '' R.diagram.disc j = R'.diagram.disc j' ∧ R.diagram.colour j = R'.diagram.colour j' ∧
      φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') ∧ φ '' R.star j = R'.star j' := by
  obtain ⟨h1, hm⟩ := image_circle hs hd
  have hc := StarTensor.colour_eq_of_marks hm
  refine ⟨hd, hc, hm, ?_⟩
  by_cases h2 : R.diagram.colour j = 0
  · rw [R.star_zero j h2, R'.star_zero j' (hc ▸ h2), image_empty]
  · obtain ⟨_, ⟨p, hp, rfl⟩, hp'⟩ := hp h2
    rw [(star_eq R hp).2, (star_eq R' hp').2, φ.image_connectedComponentIn (star_eq R hp).1,
      image_sdiff φ.injective, h1, hm]

/-- **Every tangle of the planar operad is the tangle of a picture in standard form.** -/
theorem exists_tangleClass_eq (R : PlanarTangle) (e : ι ≃ Fin R.diagram.n) :
    ∃ (X : ι → Colour) (Y : Colour) (T : Picture X Y), tangleClass T e = Quot.mk _ R := by
  have hp : ∀ j, ∃ p ∈ R.diagram.chart j '' sphere 0 1 \ ↑(R.diagram.marks j),
      R.diagram.colour j ≠ 0 → p ∈ R.star j := fun j => by
    by_cases hj : R.diagram.colour j = 0
    · have h1 := R.diagram.card_marks j
      rw [hj, mul_zero, Finset.card_eq_zero] at h1
      exact ⟨R.diagram.chart j 1, by simp [h1], fun h => absurd hj h⟩
    · obtain ⟨p, hp⟩ := StarTensor.star_nonempty hj
      exact ⟨p, (star_eq R hp).1, fun _ => hp⟩
  choose p hp hps using hp
  obtain ⟨X, Y, T, v, ρ, S, φ, hT, h, hX, hY, hp0, hpi, hblack⟩ :=
    exists_isPlacement R.diagram e R.black_sub R.black_union R.alternate hp
  have : Finite ι := .of_equiv _ e.symm
  have hσ : IsShaded X Y.1 T.word := (valid_iff.1 T.valid).2
  obtain ⟨R', hR'⟩ := hT.exists_isCutOut e
  have hcompl : φ '' R.diagram.complement = punctured v ρ \ S := by
    rw [h.image_complement, sdiff_inter,
      sdiff_eq_empty.2 (punctured_subset_holed v ρ), union_empty]
  have hwhite : ∀ j, R.diagram.colour j ≠ 0 → φ (p j) ∉ S → ¬IsShadedAt Y.1 S (φ (p j)) := by
    intro j hj hqS
    obtain ⟨-, x, hx, hx'⟩ := R.star_spec j hj
    have h1 := mem_image_of_mem φ (hx' (hps j hj))
    rw [φ.image_closure, φ.image_connectedComponentIn hx.1, hcompl] at h1
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff_nhds.1 h1 _ (hT.isDrawing.eventually_isShadedAt hσ hqS)
    have h3 := (hblack _ (hcompl ▸ mem_image_of_mem φ hx.1)).trans
      (hT.isDrawing.isShadedAt_iff hσ disjoint_sdiff_left hb')
    rw [φ.injective.mem_set_image] at h3
    exact fun h4 => hx.2 (h3.2 (hb.2 h4))
  have hs : φ '' R.diagram.curves.support = R'.diagram.curves.support := by
    rw [h.image_support, hR'.support_eq]
  refine ⟨X, Y, T, (tangleClass_eq ⟨v, ρ, S, hR'⟩).trans (mk_eq_iff.2 ⟨φ, h.isOrientedDiffeo,
    h.image_closedBall, hR'.card_eq.symm, fun j j' hj => ?_, hs, ?_⟩).symm⟩
  · cases j using Fin.cases with
    | zero =>
      obtain rfl : j' = 0 := Fin.ext hj.symm
      have hI : (-Complex.I).im < -1 / 2 := by norm_num
      refine image_disc_data hs (by rw [disc_zero, disc_zero, h.image_closedBall]) fun hc =>
        ⟨_, ⟨_, hps 0 hc, hp0⟩, hR'.bottom_mem_outer_star (hY ▸ hc)
          (Bool.eq_false_iff.2 fun h1 => ?_)⟩
      have h2 := hwhite 0 hc
      rw [hp0] at h2
      exact h2 (fun h3 => (hT.isDrawing.below _ hI.le).1 h3)
        ((hT.isDrawing.isShadedAt_of_im_lt hI).2 h1)
    | succ i =>
      obtain ⟨i, rfl⟩ := e.surjective i
      have hj' : (j' : ℕ) = e i + 1 := hj.symm
      refine image_disc_data hs ((h.image_disc i).trans (hR'.disc_eq i j' hj').symm) fun hc =>
        ⟨_, ⟨_, hps _ hc, hpi i⟩, hR'.bottom_mem_star hj' (hX i ▸ hc)
          (Bool.eq_false_iff.2 fun h1 => ?_)⟩
      have h2 := hwhite _ hc
      rw [hpi i] at h2
      exact h2 (hT.bottom_notMem i) ((hT.isShadedAt_bottom i).2 h1)
  · have h1 : R'.diagram.complement = punctured v ρ \ S := by
      rw [hR'.complement_eq, union_comm, ← Set.sdiff_sdiff, punctured]
    ext p
    by_cases hp : p ∈ punctured v ρ \ S
    · rw [hblack p hp, hR'.mem_black p (h1 ▸ hp)]
    · refine iff_of_false (fun h2 => hp ?_) fun h2 => hp (h1 ▸ R'.black_sub h2)
      exact hcompl ▸ image_mono R.black_sub h2

end AllTangles

end FurtherNotions.PlanarIsotopy
