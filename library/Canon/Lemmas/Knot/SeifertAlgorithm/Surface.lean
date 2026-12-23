/-
The surface of a Seifert picture is smooth, with edge the knot of the picture.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Cups
import Canon.Lemmas.Knot.SeifertAlgorithm.Window
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Knot.SeifertLevelSet
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The surface of a Seifert picture

The surface of a Seifert picture is the union of a system of cups under the Seifert circles and
of the bands of the model in the windows of the crossings.  It is a smooth surface whose edge is
the knot of the picture.

Below the plane `z = 0` the surface is a cup, above it a band, carried from the model by the
window of its crossing.  Near a point at height `0` the cup under the Seifert circle through
the projection of the point is the part `z ≤ 0` of the zero set of a smooth function `f` whose
zero set in `z ≥ 0` is the vertical cylinder over the circle.  Inside a window the band is the
part of this cylinder below the over strand, so the surface is the part of `f = 0` below the
graph of the height of the over strand: the whole zero set where that height is positive, and a
surface with edge at the end points of the strands.  Off the windows the surface is the cup
alone, the part of `f = 0` below the plane.

## Main statements

* `Knot.SeifertAlgorithm.SeifertPicture.surface`: the surface.
* `Knot.SeifertAlgorithm.SeifertPicture.IsValid.isSurfaceAt_surface`: it is a smooth surface off
  the knot.
* `Knot.SeifertAlgorithm.SeifertPicture.IsValid.isSurfaceWithEdgeAt_surface`: along the knot it
  is a smooth surface with edge.
* `Knot.SeifertAlgorithm.isSurfaceWithEdgeAt_of_le_height`: the part of a vertical level set
  below a graph is a surface with edge.
-/

open Set
open scoped ContDiff Manifold

namespace Knot.SeifertAlgorithm

/-! ### The model near the plane -/

/-- The height of the over strand of the model is nowhere negative. -/
theorem BandModel.ζo_nonneg (M : BandModel) (y : ℝ) : 0 ≤ M.ζo y := by
  rcases lt_or_ge |y| (3 / 4) with h | h
  · exact (M.ζo_pos y h).le
  · exact (M.ζo_eq_zero y h).ge

/-- The band of the model lies over the square `[-3/4, 3/4]²`. -/
theorem BandModel.abs_le_of_mem (M : BandModel) {q : E3} (hq : q ∈ M.X) :
    |q 0| ≤ 3 / 4 ∧ |q 1| ≤ 3 / 4 := by
  obtain ⟨h1, h0, -, -⟩ := M.subset q hq
  exact ⟨h0.trans (M.ρ_le _ h1), h1⟩

/-- Over `|y| ≥ 1/2` the strands of the model are the points of the walls over the two arcs at
the height of the over strand. -/
theorem BandModel.mem_strands_iff (M : BandModel) {q : E3} (hq : 1 / 2 ≤ |q 1|) :
    q ∈ strands M.ζo M.ζu ↔ |q 1| ≤ 3 / 4 ∧ |q 0| = M.ρ (q 1) ∧ q 2 = M.ζo (q 1) := by
  constructor
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact ⟨hy, (M.ρ_eq y hq).symm, rfl⟩
    · refine ⟨hy, ?_, (M.ζo_eq_ζu y hq).symm⟩
      show |-y| = M.ρ y
      rw [abs_neg, M.ρ_eq y hq]
  · rintro ⟨h1, h0, h2⟩
    rw [M.ρ_eq _ hq] at h0
    rcases abs_eq_abs.1 h0 with h | h
    · refine ⟨q 1, h1, Or.inl ?_⟩
      ext i
      fin_cases i
      · exact h
      · rfl
      · exact h2
    · refine ⟨q 1, h1, Or.inr ?_⟩
      ext i
      fin_cases i
      · exact h
      · rfl
      · exact h2.trans (M.ζo_eq_ζu _ hq)

/-- A point of the strands of the model at height `0` is an end point of a strand: it lies over
a corner of the square `[-3/4, 3/4]²`, on the two arcs of the smoothing. -/
theorem BandModel.abs_eq_of_mem_strands (M : BandModel) {q : E3}
    (hq : q ∈ strands M.ζo M.ζu) (hz : q 2 = 0) : |q 1| = 3 / 4 ∧ |q 0| = M.ρ (q 1) := by
  have key : ∀ y : ℝ, |y| ≤ 3 / 4 → (M.ζo y = 0 ∨ M.ζu y = 0) → |y| = 3 / 4 := by
    intro y hy h0
    refine le_antisymm hy (not_lt.1 fun hlt => ?_)
    rcases h0 with h0 | h0
    · exact (M.ζo_pos y hlt).ne' h0
    · exact (M.ζu_pos y hlt).ne' h0
  obtain ⟨y, hy, rfl | rfl⟩ := hq
  · have hy' : |y| = 3 / 4 := key y hy (Or.inl hz)
    exact ⟨hy', (M.ρ_eq y (by rw [hy']; norm_num)).symm⟩
  · have hy' : |y| = 3 / 4 := key y hy (Or.inr hz)
    refine ⟨hy', ?_⟩
    show |-y| = M.ρ y
    rw [abs_neg, M.ρ_eq y (by rw [hy']; norm_num)]

/-- The part `|y| < 3/4` of the window square lies in the square. -/
theorem zone_subset_square : zone ⊆ square := fun _ hp =>
  ⟨hp.1, hp.2.le.trans (by norm_num)⟩

/-- The curves of a system of cups are closed subsets of the plane. -/
theorem IsCupSystem.isClosed {ι : Type*} {C : ι → Set E2} {cup : ι → Set E3}
    (hcup : IsCupSystem C cup) (j : ι) : IsClosed (C j) := by
  have h : C j = (fun p : E2 => lift p 0) ⁻¹' cup j := by
    ext p
    rw [mem_preimage, hcup.rim j (lift p 0) rfl, vertProj_lift]
  rw [h]
  exact (hcup.isCompact j).isClosed.preimage (contDiff_lift contDiff_id contDiff_const).continuous

/-! ### Surfaces given by an equation and a bound on the height -/

/-- Moving a point of `ℝ³` vertically does not change its projection. -/
theorem vertProj_add_smul_single (q : E3) (t : ℝ) :
    Diagram.vertProj (q + t • EuclideanSpace.single 2 1) = Diagram.vertProj q := by
  ext i
  fin_cases i <;> simp [Diagram.vertProj]

/-- **A vertical level set under a graph is a surface with edge.**  Let `f` be a smooth function
near the point `q` of `ℝ³`, regular at `q` with vertical derivative zero there, and `G` a smooth
function on the plane.  If near `q` the set `F` consists of the zeros of `f` at heights at most
`G` of their projection, and the set `C` of those at that height, then `F` is near `q` a smooth
surface with boundary curve `C`. -/
theorem isSurfaceWithEdgeAt_of_le_height {F C U : Set E3} (hU : IsOpen U) {q : E3} (hq : q ∈ U)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hdf : fderiv ℝ f q ≠ 0)
    (hdfz : fderiv ℝ f q (EuclideanSpace.single 2 1) = 0) {G : E2 → ℝ} (hG : ContDiff ℝ ∞ G)
    (hF : ∀ x ∈ U, (x ∈ F ↔ f x = 0 ∧ x 2 ≤ G (Diagram.vertProj x)))
    (hC : ∀ x ∈ U, (x ∈ C ↔ f x = 0 ∧ x 2 = G (Diagram.vertProj x))) :
    Knot.IsSurfaceWithEdgeAt F C q := by
  have hh : ContDiff ℝ ∞ fun x : E3 => G (Diagram.vertProj x) - x 2 :=
    (hG.comp Diagram.contDiff_vertProj).sub (contDiff_euclidean.1 contDiff_id 2)
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f q v ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hdf (ContinuousLinearMap.ext hne)
  have hline : HasDerivAt
      (fun t : ℝ => G (Diagram.vertProj (q + t • (EuclideanSpace.single 2 1 : E3))) -
        (q + t • (EuclideanSpace.single 2 1 : E3)) 2)
      (fderiv ℝ (fun x : E3 => G (Diagram.vertProj x) - x 2) q (EuclideanSpace.single 2 1)) 0 :=
    ((hh.differentiable (by simp)) q).hasFDerivAt.hasLineDerivAt _
  have hline' : HasDerivAt
      (fun t : ℝ => G (Diagram.vertProj (q + t • (EuclideanSpace.single 2 1 : E3))) -
        (q + t • (EuclideanSpace.single 2 1 : E3)) 2) (-1) 0 := by
    have h1 : (fun t : ℝ => G (Diagram.vertProj (q + t • (EuclideanSpace.single 2 1 : E3))) -
        (q + t • (EuclideanSpace.single 2 1 : E3)) 2) =
        fun t : ℝ => G (Diagram.vertProj q) - q 2 - t := by
      funext t
      rw [vertProj_add_smul_single]
      simp
      ring
    rw [h1]
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (G (Diagram.vertProj q) - q 2)
  have hdh : fderiv ℝ (fun x : E3 => G (Diagram.vertProj x) - x 2) q
      (EuclideanSpace.single 2 1) = -1 := hline.unique hline'
  refine isSurfaceWithEdgeAt_of_levelSet hU hq hf.contMDiffOn hh.contMDiff.contMDiffOn
    (v := v) (w := EuclideanSpace.single 2 1) ?_ ?_ ?_ ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact hv
  · rw [mfderiv_eq_fderiv]
    exact hdfz
  · rw [mfderiv_eq_fderiv]
    exact hdh.trans_ne (neg_ne_zero.2 one_ne_zero : (-1 : ℝ) ≠ 0)
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨((hF x h2).1 h1).1, sub_nonneg.2 ((hF x h2).1 h1).2⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨(hF x h2).2 ⟨h1, sub_nonneg.1 h3⟩, h2⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨((hC x h2).1 h1).1, sub_eq_zero.2 ((hC x h2).1 h1).2.symm⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨(hC x h2).2 ⟨h1, (sub_eq_zero.1 h3).symm⟩, h2⟩

namespace SeifertPicture

variable {ι κ : Type*} (S : SeifertPicture ι κ)

/-- **The surface of a picture**: the cups under the Seifert circles and the bands of the model
in the windows. -/
def surface (M : BandModel) (cup : ι → Set E3) : Set E3 :=
  (⋃ j, cup j) ∪ ⋃ c, S.win3 c '' M.X

variable {S} {M : BandModel} {cup : ι → Set E3}

/-! ### The pieces of the surface near a point -/

/-- A point over the window square of the crossing `c` lies in the band of no other crossing. -/
theorem IsValid.notMem_image_win3 (hS : S.IsValid M) {c c' : κ} (hc : c' ≠ c) {x : E3}
    (hx : S.winSymm c (Diagram.vertProj x) ∈ square) : x ∉ S.win3 c' '' M.X := by
  rintro ⟨x₀, hx₀, rfl⟩
  have h1 : Diagram.vertProj (S.win3 c' x₀) ∈ S.win c' '' square := by
    rw [vertProj_win3]
    exact mem_image_of_mem _ ⟨(M.abs_le_of_mem hx₀).1.trans (by norm_num),
      (M.abs_le_of_mem hx₀).2.trans (by norm_num)⟩
  exact disjoint_left.1 (hS.win_disjoint hc) h1 ((S.mem_image_win_iff c _ _).2 hx)

/-- Below the height `ε₀` the band in the window of a crossing consists of the walls over the
two arcs, up to the height of the over strand. -/
theorem mem_image_win3_X_iff (c : κ) {x : E3} (hx : x 2 ≤ M.ε₀) :
    x ∈ S.win3 c '' M.X ↔ |S.winSymm c (Diagram.vertProj x) 1| ≤ 3 / 4 ∧
      S.winSymm c (Diagram.vertProj x) ∈ arcs M.ρ ∧ 0 ≤ x 2 ∧
      x 2 ≤ M.ζo (S.winSymm c (Diagram.vertProj x) 1) := by
  rw [mem_image_win3_iff]
  exact M.low _ hx

/-- In the window square of a crossing the Seifert circles are the two arcs of the smoothing. -/
theorem IsValid.winSymm_mem_arcs_iff (hS : S.IsValid M) (c : κ) {p : E2}
    (hp : S.winSymm c p ∈ square) : S.winSymm c p ∈ arcs M.ρ ↔ p ∈ ⋃ j, S.circle j := by
  have h := hS.inter_win c
  constructor
  · intro ha
    have h1 : p ∈ S.win c '' (arcs M.ρ ∩ square) := (S.mem_image_win_iff c _ p).2 ⟨ha, hp⟩
    rw [← h] at h1
    exact h1.1
  · intro hc
    have h1 : p ∈ (⋃ j, S.circle j) ∩ S.win c '' square :=
      ⟨hc, (S.mem_image_win_iff c _ p).2 hp⟩
    rw [h] at h1
    exact ((S.mem_image_win_iff c _ p).1 h1).1

/-- **The cups near a point of a Seifert circle.**  Near a point `q` at height `0` over a
Seifert circle there is a smooth function `f`, regular at `q` with vertical derivative zero,
such that the cups are the zeros of `f` at heights at most `0`, and the points at heights at
least `0` over the Seifert circles are the zeros of `f` at these heights. -/
theorem IsValid.exists_cup_chart [Finite ι] (hS : S.IsValid M) (hcup : IsCupSystem S.circle cup)
    {q : E3} (hq0 : q 2 = 0) (hq : Diagram.vertProj q ∈ ⋃ j, S.circle j) :
    ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f q ≠ 0 ∧
      fderiv ℝ f q (EuclideanSpace.single 2 1) = 0 ∧
      (∀ x ∈ U, (x ∈ ⋃ j, cup j ↔ f x = 0 ∧ x 2 ≤ 0)) ∧
      ∀ x ∈ U, 0 ≤ x 2 → (Diagram.vertProj x ∈ ⋃ j, S.circle j ↔ f x = 0) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨U₀, f, hU₀, hqU₀, hf, hdf, hdfz, hcupU, hcyl⟩ := hcup.exists_chart j _ hj
  have hq' : lift (Diagram.vertProj q) 0 = q := by
    rw [← hq0]
    exact lift_vertProj q
  rw [hq'] at hqU₀ hdf hdfz
  have hqj : q ∈ cup j := (hcup.rim j q hq0).2 hj
  have hA : IsClosed (⋃ j' ∈ {j' | j' ≠ j}, cup j') :=
    (toFinite _).isClosed_biUnion fun j' _ => (hcup.isCompact j').isClosed
  have hB : IsClosed (Diagram.vertProj ⁻¹' ⋃ j' ∈ {j' | j' ≠ j}, S.circle j') :=
    ((toFinite _).isClosed_biUnion fun j' _ => hcup.isClosed j').preimage
      Diagram.contDiff_vertProj.continuous
  refine ⟨U₀ ∩ (⋃ j' ∈ {j' | j' ≠ j}, cup j')ᶜ ∩
      (Diagram.vertProj ⁻¹' ⋃ j' ∈ {j' | j' ≠ j}, S.circle j')ᶜ, f,
    (hU₀.inter hA.isOpen_compl).inter hB.isOpen_compl, ⟨⟨hqU₀, ?_⟩, ?_⟩,
    hf.mono (inter_subset_left.trans inter_subset_left), hdf, hdfz, ?_, ?_⟩
  · intro hqA
    obtain ⟨j', hj', hqj'⟩ := mem_iUnion₂.1 hqA
    exact disjoint_left.1 (hcup.disjoint hj') hqj' hqj
  · intro hqB
    obtain ⟨j', hj', hqj'⟩ := mem_iUnion₂.1 hqB
    exact disjoint_left.1 (hS.disjoint hj') hqj' hj
  · rintro x ⟨⟨hx0, hxA⟩, -⟩
    have h1 : x ∈ ⋃ j, cup j ↔ x ∈ cup j := by
      refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, h⟩⟩
      obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      by_cases hjj : j' = j
      · rwa [hjj] at hj'
      · exact absurd (mem_iUnion₂.2 ⟨j', hjj, hj'⟩) hxA
    have h2 : x ∈ cup j ∩ U₀ ↔ x ∈ {q | f q = 0 ∧ q 2 ≤ 0} ∩ U₀ := by rw [hcupU]
    rw [h1]
    exact ⟨fun h => (h2.1 ⟨h, hx0⟩).1, fun h => (h2.2 ⟨h, hx0⟩).1⟩
  · rintro x ⟨⟨hx0, -⟩, hxB⟩ hz
    have h1 : Diagram.vertProj x ∈ ⋃ j, S.circle j ↔ Diagram.vertProj x ∈ S.circle j := by
      refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, h⟩⟩
      obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      by_cases hjj : j' = j
      · rwa [hjj] at hj'
      · exact absurd (mem_iUnion₂.2 ⟨j', hjj, hj'⟩) hxB
    have h2 : x ∈ {q | f q = 0 ∧ 0 ≤ q 2} ∩ U₀ ↔
        x ∈ {q | Diagram.vertProj q ∈ S.circle j ∧ 0 ≤ q 2} ∩ U₀ := by rw [hcyl]
    rw [h1]
    exact ⟨fun h => (h2.2 ⟨⟨h, hz⟩, hx0⟩).1.1, fun h => (h2.1 ⟨⟨h, hz⟩, hx0⟩).1.1⟩

/-- **The surface near a point of a wall at height `0`.**  Let `q` be a point at height `0`
whose coordinates in the window of the crossing `c` lie on the two arcs of the smoothing, with
`|y| ≤ 3/4`.  Near `q` there is a smooth function `f`, regular at `q` with vertical derivative
zero, such that the surface consists of the zeros of `f` at heights at most that of the over
strand, and such that where `|y| ≥ 1/2` the knot consists of the zeros of `f` at that height. -/
theorem IsValid.exists_wall_chart [Finite ι] (hS : S.IsValid M)
    (hcup : IsCupSystem S.circle cup) {q : E3} {c : κ} (hq0 : q 2 = 0)
    (ha : S.winSymm c (Diagram.vertProj q) ∈ arcs M.ρ)
    (ha1 : |S.winSymm c (Diagram.vertProj q) 1| ≤ 3 / 4) :
    ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f q ≠ 0 ∧
      fderiv ℝ f q (EuclideanSpace.single 2 1) = 0 ∧
      (∀ x ∈ U, (x ∈ S.surface M cup ↔
        f x = 0 ∧ x 2 ≤ M.ζo (S.winSymm c (Diagram.vertProj x) 1))) ∧
      ∀ x ∈ U, 1 / 2 ≤ |S.winSymm c (Diagram.vertProj x) 1| → (x ∈ S.edge M ↔
        f x = 0 ∧ x 2 = M.ζo (S.winSymm c (Diagram.vertProj x) 1)) := by
  have ha0 : |S.winSymm c (Diagram.vertProj q) 0| ≤ 3 / 4 := by
    have h : |S.winSymm c (Diagram.vertProj q) 0| = M.ρ (S.winSymm c (Diagram.vertProj q) 1) := ha
    rw [h]
    exact M.ρ_le _ ha1
  have hasq : S.winSymm c (Diagram.vertProj q) ∈ square :=
    ⟨ha0.trans (by norm_num), ha1.trans (by norm_num)⟩
  obtain ⟨U₀, f, hU₀, hqU₀, hf, hdf, hdfz, hα, hβ⟩ :=
    hS.exists_cup_chart hcup hq0 ((hS.winSymm_mem_arcs_iff c hasq).1 ha)
  have hcw : Continuous fun x : E3 => S.winSymm c (Diagram.vertProj x) :=
    (S.contDiff_winSymm c).continuous.comp Diagram.contDiff_vertProj.continuous
  have hW : IsOpen {x : E3 | x 2 < M.ε₀ ∧ |S.winSymm c (Diagram.vertProj x) 0| < 1 ∧
      |S.winSymm c (Diagram.vertProj x) 1| < 1} :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const).and
      ((isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp hcw).abs continuous_const).and
        (isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp hcw).abs continuous_const))
  refine ⟨U₀ ∩ {x : E3 | x 2 < M.ε₀ ∧ |S.winSymm c (Diagram.vertProj x) 0| < 1 ∧
      |S.winSymm c (Diagram.vertProj x) 1| < 1}, f, hU₀.inter hW,
    ⟨hqU₀, hq0 ▸ M.ε₀_pos, ha0.trans_lt (by norm_num), ha1.trans_lt (by norm_num)⟩,
    hf.mono inter_subset_left, hdf, hdfz, ?_, ?_⟩
  · rintro x ⟨hx0, hxε, hxa0, hxa1⟩
    have hxsq : S.winSymm c (Diagram.vertProj x) ∈ square := ⟨hxa0.le, hxa1.le⟩
    constructor
    · rintro (h | h)
      · obtain ⟨h1, h2⟩ := (hα x hx0).1 h
        exact ⟨h1, h2.trans (M.ζo_nonneg _)⟩
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        have hcc : c' = c := by
          by_contra hne
          exact hS.notMem_image_win3 hne hxsq hc'
        rw [hcc] at hc'
        obtain ⟨-, h2, h3, h4⟩ := (mem_image_win3_X_iff c hxε.le).1 hc'
        exact ⟨(hβ x hx0 h3).1 ((hS.winSymm_mem_arcs_iff c hxsq).1 h2), h4⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt (x 2) 0 with hz | hz
      · exact Or.inl ((hα x hx0).2 ⟨h1, hz⟩)
      · refine Or.inr (mem_iUnion.2 ⟨c, (mem_image_win3_X_iff c hxε.le).2
          ⟨?_, (hS.winSymm_mem_arcs_iff c hxsq).2 ((hβ x hx0 hz.le).2 h1), hz.le, h2⟩⟩)
        by_contra hY
        rw [M.ζo_eq_zero _ (not_le.1 hY).le] at h2
        exact absurd h2 (not_le.2 hz)
  · rintro x ⟨hx0, hxε, hxa0, hxa1⟩ hY
    have hxsq : S.winSymm c (Diagram.vertProj x) ∈ square := ⟨hxa0.le, hxa1.le⟩
    constructor
    · rintro (⟨hz, hc, hnz⟩ | h)
      · have hz' : x 2 = 0 := hz
        refine ⟨(hβ x hx0 hz'.ge).1 hc, ?_⟩
        have hY' : 3 / 4 ≤ |S.winSymm c (Diagram.vertProj x) 1| := by
          by_contra hlt
          exact hnz (mem_iUnion.2 ⟨c, (S.mem_image_win_iff c _ _).2 ⟨hxa0.le, not_le.1 hlt⟩⟩)
        rw [hz', M.ζo_eq_zero _ hY']
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        have hcc : c' = c := by
          by_contra hne
          exact hS.notMem_image_win3 hne hxsq (image_mono M.strands_subset hc')
        rw [hcc] at hc'
        obtain ⟨-, h2, h3⟩ := (M.mem_strands_iff
          (q := lift (S.winSymm c (Diagram.vertProj x)) (x 2)) hY).1
          ((S.mem_image_win3_iff c _ _).1 hc')
        have h3' : x 2 = M.ζo (S.winSymm c (Diagram.vertProj x) 1) := h3
        have hz : 0 ≤ x 2 := h3' ▸ M.ζo_nonneg _
        exact ⟨(hβ x hx0 hz).1 ((hS.winSymm_mem_arcs_iff c hxsq).1 h2), h3'⟩
    · rintro ⟨h1, h2⟩
      have hz : 0 ≤ x 2 := h2 ▸ M.ζo_nonneg _
      have hcirc := (hβ x hx0 hz).2 h1
      rcases lt_or_ge |S.winSymm c (Diagram.vertProj x) 1| (3 / 4) with hlt | hge
      · exact Or.inr (mem_iUnion.2 ⟨c, (S.mem_image_win3_iff c _ _).2
          ((M.mem_strands_iff (q := lift (S.winSymm c (Diagram.vertProj x)) (x 2)) hY).2
            ⟨hlt.le, (hS.winSymm_mem_arcs_iff c hxsq).2 hcirc, h2⟩)⟩)
      · refine Or.inl ⟨?_, hcirc, ?_⟩
        · show x 2 = 0
          rw [h2, M.ζo_eq_zero _ hge]
        · intro hzone
          obtain ⟨c', hc'⟩ := mem_iUnion.1 hzone
          by_cases hcc : c' = c
          · rw [hcc] at hc'
            exact absurd hge (not_le.2 ((S.mem_image_win_iff c _ _).1 hc').2)
          · exact disjoint_left.1 (hS.win_disjoint hcc) (image_mono zone_subset_square hc')
              ((S.mem_image_win_iff c _ _).2 hxsq)

/-- **The surface near a point of a Seifert circle off the windows.**  Let `q` be a point at
height `0` over a Seifert circle, over the part `|y| ≤ 3/4` of no window square.  Near `q`
there is a smooth function `f`, regular at `q` with vertical derivative zero, such that the
surface consists of the zeros of `f` at heights at most `0` and the knot of those at height
`0`. -/
theorem IsValid.exists_free_chart [Finite ι] [Finite κ] (hS : S.IsValid M)
    (hcup : IsCupSystem S.circle cup) {q : E3} (hq0 : q 2 = 0)
    (hq : Diagram.vertProj q ∈ ⋃ j, S.circle j)
    (hfree : ∀ c, ¬(|S.winSymm c (Diagram.vertProj q) 0| ≤ 1 ∧
      |S.winSymm c (Diagram.vertProj q) 1| ≤ 3 / 4)) :
    ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f q ≠ 0 ∧
      fderiv ℝ f q (EuclideanSpace.single 2 1) = 0 ∧
      (∀ x ∈ U, (x ∈ S.surface M cup ↔ f x = 0 ∧ x 2 ≤ 0)) ∧
      ∀ x ∈ U, (x ∈ S.edge M ↔ f x = 0 ∧ x 2 = 0) := by
  obtain ⟨U₀, f, hU₀, hqU₀, hf, hdf, hdfz, hα, hβ⟩ := hS.exists_cup_chart hcup hq0 hq
  have hK : IsClosed (⋃ c, {x : E3 | |S.winSymm c (Diagram.vertProj x) 0| ≤ 1 ∧
      |S.winSymm c (Diagram.vertProj x) 1| ≤ 3 / 4}) := by
    refine isClosed_iUnion_of_finite fun c => ?_
    have hcw : Continuous fun x : E3 => S.winSymm c (Diagram.vertProj x) :=
      (S.contDiff_winSymm c).continuous.comp Diagram.contDiff_vertProj.continuous
    exact (isClosed_le ((PiLp.continuous_apply 2 _ 0).comp hcw).abs continuous_const).and
      (isClosed_le ((PiLp.continuous_apply 2 _ 1).comp hcw).abs continuous_const)
  have hband : ∀ x ∉ ⋃ c, {x : E3 | |S.winSymm c (Diagram.vertProj x) 0| ≤ 1 ∧
      |S.winSymm c (Diagram.vertProj x) 1| ≤ 3 / 4}, ∀ c, x ∉ S.win3 c '' M.X := by
    rintro _ hx c ⟨x₀, hx₀, rfl⟩
    refine hx (mem_iUnion.2 ⟨c, ?_⟩)
    show |S.winSymm c (Diagram.vertProj (S.win3 c x₀)) 0| ≤ 1 ∧
      |S.winSymm c (Diagram.vertProj (S.win3 c x₀)) 1| ≤ 3 / 4
    rw [vertProj_win3, winSymm_win]
    exact ⟨(M.abs_le_of_mem hx₀).1.trans (by norm_num), (M.abs_le_of_mem hx₀).2⟩
  refine ⟨U₀ ∩ (⋃ c, {x : E3 | |S.winSymm c (Diagram.vertProj x) 0| ≤ 1 ∧
      |S.winSymm c (Diagram.vertProj x) 1| ≤ 3 / 4})ᶜ, f, hU₀.inter hK.isOpen_compl,
    ⟨hqU₀, fun h => ?_⟩, hf.mono inter_subset_left, hdf, hdfz, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 h
    exact hfree c hc
  · rintro x ⟨hx0, hxK⟩
    constructor
    · rintro (h | h)
      · exact (hα x hx0).1 h
      · obtain ⟨c, hc⟩ := mem_iUnion.1 h
        exact absurd hc (hband x hxK c)
    · exact fun h => Or.inl ((hα x hx0).2 h)
  · rintro x ⟨hx0, hxK⟩
    constructor
    · rintro (⟨hz, hc, -⟩ | h)
      · have hz' : x 2 = 0 := hz
        exact ⟨(hβ x hx0 hz'.ge).1 hc, hz'⟩
      · obtain ⟨c, hc⟩ := mem_iUnion.1 h
        exact absurd (image_mono M.strands_subset hc) (hband x hxK c)
    · rintro ⟨h1, h2⟩
      refine Or.inl ⟨h2, (hβ x hx0 h2.ge).2 h1, fun hzone => hxK ?_⟩
      obtain ⟨c, hc⟩ := mem_iUnion.1 hzone
      have hc' := (S.mem_image_win_iff c _ _).1 hc
      exact mem_iUnion.2 ⟨c, hc'.1, hc'.2.le⟩

/-- **The surface above the plane.**  Near a point of positive height of the band in the window
of a crossing, the surface is that band and the knot consists of its two strands. -/
theorem IsValid.exists_band_nhd (hS : S.IsValid M) (hcup : IsCupSystem S.circle cup) (c : κ)
    {q₀ : E3} (hq₀ : q₀ ∈ M.X) (hz : 0 < q₀ 2) :
    ∃ U : Set E3, IsOpen U ∧ S.win3 c q₀ ∈ U ∧
      S.win3 c '' M.X ∩ U = S.surface M cup ∩ U ∧
      S.win3 c '' strands M.ζo M.ζu ∩ U = S.edge M ∩ U := by
  have hcw : Continuous fun x : E3 => S.winSymm c (Diagram.vertProj x) :=
    (S.contDiff_winSymm c).continuous.comp Diagram.contDiff_vertProj.continuous
  have hU : IsOpen {x : E3 | 0 < x 2 ∧ |S.winSymm c (Diagram.vertProj x) 0| < 1 ∧
      |S.winSymm c (Diagram.vertProj x) 1| < 1} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).and
      ((isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp hcw).abs continuous_const).and
        (isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp hcw).abs continuous_const))
  have hne : ∀ x ∈ {x : E3 | 0 < x 2 ∧ |S.winSymm c (Diagram.vertProj x) 0| < 1 ∧
      |S.winSymm c (Diagram.vertProj x) 1| < 1}, ∀ c', x ∈ S.win3 c' '' M.X → c' = c := by
    intro x hx c' hc'
    by_contra hne
    exact hS.notMem_image_win3 hne ⟨hx.2.1.le, hx.2.2.le⟩ hc'
  refine ⟨_, hU, ⟨hz, ?_⟩, ?_, ?_⟩
  · show |S.winSymm c (Diagram.vertProj (S.win3 c q₀)) 0| < 1 ∧
      |S.winSymm c (Diagram.vertProj (S.win3 c q₀)) 1| < 1
    rw [vertProj_win3, winSymm_win]
    exact ⟨(M.abs_le_of_mem hq₀).1.trans_lt (by norm_num),
      (M.abs_le_of_mem hq₀).2.trans_lt (by norm_num)⟩
  · ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨c, h⟩), hx⟩
    · rintro ⟨h | h, hx⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact absurd (hcup.le j x hj) (not_le.2 hx.1)
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        rw [hne x hx c' hc'] at hc'
        exact ⟨hc', hx⟩
  · ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨c, h⟩), hx⟩
    · rintro ⟨⟨hz0, -⟩ | h, hx⟩
      · have hz0' : x 2 = 0 := hz0
        exact absurd hx.1 (by rw [hz0']; exact lt_irrefl 0)
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        rw [hne x hx c' (image_mono M.strands_subset hc')] at hc'
        exact ⟨hc', hx⟩

/-! ### The surface is smooth, with edge the knot -/

/-- The knot of a picture lies on its surface. -/
theorem edge_subset_surface (hcup : IsCupSystem S.circle cup) :
    S.edge M ⊆ S.surface M cup := by
  rintro q (⟨hz, hc, -⟩ | h)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hc
    exact Or.inl (mem_iUnion.2 ⟨j, (hcup.rim j q hz).2 hj⟩)
  · obtain ⟨c, hc⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨c, image_mono M.strands_subset hc⟩)

/-- A point of the surface at height `0` lies over a Seifert circle. -/
theorem IsValid.vertProj_mem_of_mem_surface (hS : S.IsValid M)
    (hcup : IsCupSystem S.circle cup) {q : E3} (hq : q ∈ S.surface M cup) (hq0 : q 2 = 0) :
    Diagram.vertProj q ∈ ⋃ j, S.circle j := by
  rcases hq with h | h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨j, (hcup.rim j q hq0).1 hj⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 h
    obtain ⟨h1, h2, -, -⟩ := (mem_image_win3_X_iff c (hq0 ▸ M.ε₀_pos.le)).1 hc
    have h2' : |S.winSymm c (Diagram.vertProj q) 0| = M.ρ (S.winSymm c (Diagram.vertProj q) 1) :=
      h2
    exact (hS.winSymm_mem_arcs_iff c
      ⟨(h2'.trans_le (M.ρ_le _ h1)).trans (by norm_num), h1.trans (by norm_num)⟩).1 h2

/-- Off the knot the surface of a picture is a smooth surface. -/
theorem IsValid.isSurfaceAt_surface [Finite ι] (hS : S.IsValid M)
    (hcup : IsCupSystem S.circle cup) {q : E3} (hq : q ∈ S.surface M cup)
    (hqe : q ∉ S.edge M) : Knot.IsSurfaceAt (S.surface M cup) q := by
  rcases lt_trichotomy (q 2) 0 with hz | hz | hz
  · -- below the plane: a cup
    rcases hq with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have hA : IsClosed (⋃ j' ∈ {j' | j' ≠ j}, cup j') :=
        (toFinite _).isClosed_biUnion fun j' _ => (hcup.isCompact j').isClosed
      refine (hcup.isSurfaceAt j q hj hz).of_inter_eq
        (hA.isOpen_compl.inter (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const))
        ⟨fun hqA => ?_, hz⟩ ?_
      · obtain ⟨j', hj', hqj'⟩ := mem_iUnion₂.1 hqA
        exact disjoint_left.1 (hcup.disjoint hj') hqj' hj
      · ext x
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl (mem_iUnion.2 ⟨j, h1⟩), h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · obtain ⟨j', hj'⟩ := mem_iUnion.1 h1
            by_cases hjj : j' = j
            · rw [hjj] at hj'
              exact ⟨hj', h2⟩
            · exact absurd (mem_iUnion₂.2 ⟨j', hjj, hj'⟩) h2.1
          · obtain ⟨c, hc⟩ := mem_iUnion.1 h1
            obtain ⟨x₀, hx₀, rfl⟩ := hc
            exact absurd (M.subset x₀ hx₀).2.2.1 (not_le.2 h2.2)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      obtain ⟨q₀, hq₀, rfl⟩ := hc
      exact absurd (M.subset q₀ hq₀).2.2.1 (not_le.2 hz)
  · -- at height `0`: a wall over an arc of the smoothing, inside a window
    have hcirc := hS.vertProj_mem_of_mem_surface hcup hq hz
    have hzone : Diagram.vertProj q ∈ ⋃ c, S.win c '' zone := by
      by_contra hne
      exact hqe (Or.inl ⟨hz, hcirc, hne⟩)
    obtain ⟨c, hc⟩ := mem_iUnion.1 hzone
    have ha := (S.mem_image_win_iff c _ _).1 hc
    have harc := (hS.winSymm_mem_arcs_iff c (zone_subset_square ha)).2 hcirc
    obtain ⟨U, f, hU, hqU, hf, hdf, -, hFU, -⟩ := hS.exists_wall_chart hcup hz harc ha.2.le
    have hV : IsOpen {x : E3 | x 2 < M.ζo (S.winSymm c (Diagram.vertProj x) 1)} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 2) (M.contDiff_ζo.continuous.comp
        ((PiLp.continuous_apply 2 _ 1).comp ((S.contDiff_winSymm c).continuous.comp
          Diagram.contDiff_vertProj.continuous)))
    refine isSurfaceAt_of_levelSet (hU.inter hV) ⟨hqU, ?_⟩
      (hf.mono inter_subset_left).contMDiffOn ?_ ?_
    · show q 2 < M.ζo (S.winSymm c (Diagram.vertProj q) 1)
      rw [hz]
      exact M.ζo_pos _ ha.2
    · rw [mfderiv_eq_fderiv]
      exact hdf
    · ext x
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨((hFU x h2).1 h1).1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(hFU x h2).2 ⟨h1, le_of_lt h3⟩, h2, h3⟩
  · -- above the plane: a band
    rcases hq with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact absurd (hcup.le j q hj) (not_le.2 hz)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      obtain ⟨q₀, hq₀, rfl⟩ := hc
      have hns : q₀ ∉ strands M.ζo M.ζu := fun hs =>
        hqe (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hs⟩))
      obtain ⟨ψ, hψ⟩ := S.exists_diffeomorph_win3 c
      obtain ⟨U, hU, hqU, hFU, -⟩ := hS.exists_band_nhd hcup c hq₀ hz
      have h1 := (M.isSurfaceAt q₀ hq₀ hz hns).image ψ le_rfl
      rw [hψ, show ψ '' M.X = S.win3 c '' M.X from image_congr fun x _ => hψ x] at h1
      exact h1.of_inter_eq hU hqU hFU

/-- **The surface at the ends of the strands.**  At a point of height `0` whose coordinates in
the window of a crossing are a point of the two arcs with `|y| = 3/4`, the surface of a picture
is a smooth surface with edge the knot: there the knot leaves the Seifert circle along a
strand of the crossing. -/
theorem IsValid.isSurfaceWithEdgeAt_of_corner [Finite ι] (hS : S.IsValid M)
    (hcup : IsCupSystem S.circle cup) {q : E3} {c : κ} (hq0 : q 2 = 0)
    (ha : S.winSymm c (Diagram.vertProj q) ∈ arcs M.ρ)
    (ha1 : |S.winSymm c (Diagram.vertProj q) 1| = 3 / 4) :
    Knot.IsSurfaceWithEdgeAt (S.surface M cup) (S.edge M) q := by
  obtain ⟨U, f, hU, hqU, hf, hdf, hdfz, hFU, hCU⟩ := hS.exists_wall_chart hcup hq0 ha ha1.le
  have hV : IsOpen {x : E3 | 1 / 2 < |S.winSymm c (Diagram.vertProj x) 1|} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp
      ((S.contDiff_winSymm c).continuous.comp Diagram.contDiff_vertProj.continuous)).abs
  have hG : ContDiff ℝ ∞ fun p : E2 => M.ζo (S.winSymm c p 1) :=
    M.contDiff_ζo.comp (contDiff_euclidean.1 (S.contDiff_winSymm c) 1)
  refine isSurfaceWithEdgeAt_of_le_height (hU.inter hV) ⟨hqU, ?_⟩ (hf.mono inter_subset_left)
    hdf hdfz hG (fun x hx => hFU x hx.1) (fun x hx => hCU x hx.1 (le_of_lt hx.2))
  show 1 / 2 < |S.winSymm c (Diagram.vertProj q) 1|
  rw [ha1]
  norm_num

/-- Along the knot the surface of a picture is a smooth surface with edge the knot. -/
theorem IsValid.isSurfaceWithEdgeAt_surface [Finite ι] [Finite κ] (hS : S.IsValid M)
    (hcup : IsCupSystem S.circle cup) {q : E3} (hq : q ∈ S.edge M) :
    Knot.IsSurfaceWithEdgeAt (S.surface M cup) (S.edge M) q := by
  rcases hq with ⟨hz, hc, hnz⟩ | h
  · -- a point of a Seifert circle at height `0`
    have hz' : q 2 = 0 := hz
    by_cases hK : ∃ c, |S.winSymm c (Diagram.vertProj q) 0| ≤ 1 ∧
        |S.winSymm c (Diagram.vertProj q) 1| ≤ 3 / 4
    · obtain ⟨c, hc0, hc1⟩ := hK
      have hY : |S.winSymm c (Diagram.vertProj q) 1| = 3 / 4 := by
        refine le_antisymm hc1 (not_lt.1 fun hlt => ?_)
        exact hnz (mem_iUnion.2 ⟨c, (S.mem_image_win_iff c _ _).2 ⟨hc0, hlt⟩⟩)
      exact hS.isSurfaceWithEdgeAt_of_corner hcup hz'
        ((hS.winSymm_mem_arcs_iff c ⟨hc0, hc1.trans (by norm_num)⟩).2 hc) hY
    · obtain ⟨U, f, hU, hqU, hf, hdf, hdfz, hFU, hCU⟩ :=
        hS.exists_free_chart hcup hz' hc (not_exists.1 hK)
      exact isSurfaceWithEdgeAt_of_le_height hU hqU hf hdf hdfz
        (contDiff_const : ContDiff ℝ ∞ fun _ : E2 => (0 : ℝ)) hFU hCU
  · obtain ⟨c, hc⟩ := mem_iUnion.1 h
    obtain ⟨q₀, hq₀, rfl⟩ := hc
    rcases (M.subset q₀ (M.strands_subset hq₀)).2.2.1.lt_or_eq with hz | hz
    · -- a point of a strand above the plane
      obtain ⟨ψ, hψ⟩ := S.exists_diffeomorph_win3 c
      obtain ⟨U, hU, hqU, hFU, hCU⟩ := hS.exists_band_nhd hcup c (M.strands_subset hq₀) hz
      have h1 := (M.isSurfaceWithEdgeAt q₀ hq₀ hz).image ψ le_rfl
      rw [hψ, show ψ '' M.X = S.win3 c '' M.X from image_congr fun x _ => hψ x,
        show ψ '' strands M.ζo M.ζu = S.win3 c '' strands M.ζo M.ζu from
          image_congr fun x _ => hψ x] at h1
      exact h1.of_inter_eq hU hqU hFU hCU
    · -- an end point of a strand
      obtain ⟨h1, h0⟩ := M.abs_eq_of_mem_strands hq₀ hz.symm
      have hv : S.winSymm c (Diagram.vertProj (S.win3 c q₀)) = Diagram.vertProj q₀ := by
        rw [vertProj_win3, winSymm_win]
      refine hS.isSurfaceWithEdgeAt_of_corner hcup (c := c) hz.symm ?_ ?_
      · rw [hv]
        exact h0
      · rw [hv]
        exact h1

end SeifertPicture

end Knot.SeifertAlgorithm
