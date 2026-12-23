/-
The lanes over an edge as caps in the bent box of the edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CurvesDiagram
import Canon.Lemmas.LatticeConjectures.Skein.Loop.NestedCaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandBend
import Canon.Lemmas.Manifold.GermExtension

/-!
# Lanes as caps in a bent box

The straight lanes over an edge, at given places across it, come in the bent box of the edge from
curves in the plane of the centres. Each joins a place of the left half of the bottom row with
the mirrored place of the right half and has one critical point of the height, a nondegenerate
maximum, so that together they are nested caps.

## Main definitions

* `LatticeConjectures.Skein.bandRow`: the bottom row of a bent box.
* `LatticeConjectures.Skein.BendProfile.LaneArc`: an arc over a line along the edge.
* `LatticeConjectures.Skein.bandSquare`: the rectangle of a coupon at an end of an edge.

## Main results

* `LatticeConjectures.Skein.BendProfile.exists_laneCaps`: the lanes as caps.
* `LatticeConjectures.Skein.BendProfile.exists_capsDiagram`: their diagram, whose value is the
  nested caps.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

/-- A function smooth near a compact interval agrees there with a smooth function on the line. -/
theorem exists_contDiff_eqOn_Icc {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hU : IsOpen U)
    (hab : Icc a b ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t ∈ Icc a b, g t = f t := by
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKU, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near isCompact_Icc hU hab
  refine ⟨fun t => χ t * f t, contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => by
    simp only [hχ1.self_of_nhdsSet t ht, one_mul]⟩
  by_cases ht : t ∈ U
  · exact (hχ.contDiffAt).mul (hf.contDiffAt (hU.mem_nhds ht))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => ht (hKU h)] with z hz
    simp [hχ0 z hz]

/-- The arch rises strictly up to one half. -/
theorem strictMonoOn_bendArch : StrictMonoOn bendArch (Iic (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_bendArch.continuous.continuousOn
    fun _ hx => deriv_bendArch_pos (by simpa using hx)

/-- The arch falls strictly from one half on. -/
theorem strictAntiOn_bendArch : StrictAntiOn bendArch (Ici (1 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) contDiff_bendArch.continuous.continuousOn
    fun _ hx => deriv_bendArch_neg (by simpa using hx)

/-! ### The row -/

section Row

variable {C : Type w} {n : ℕ}

/-- The bottom row of a bent box with lanes of the signed colours `a`: the lanes on the left and,
in the reverse order and with the opposite signs, on the right. -/
def bandRow (a : Fin n → C × Bool) : FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.tensor (listRow (List.ofFn a))
    (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2)))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the bottom row of a bent box. -/
theorem mem_boundary_bandRow (a : Fin n → C × Bool) {x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    x ∈ (boundary (bandRow a)).pts ↔
      (∃ i : Fin n, x = ((1 / 2, laneY n i / 2), (1, 0), (a i).1, (a i).2)) ∨
        ∃ i : Fin n, x = ((1 / 2, 1 / 2 + laneY n i.rev / 2), (1, 0), (a i).1, !(a i).2) := by
  simp only [bandRow, boundary, RibbonGraphB.Boundary.tensor, mem_union, mem_image,
    mem_boundary_listRow_ofFn]
  constructor
  · rintro (⟨y, ⟨i, rfl⟩, rfl⟩ | ⟨y, ⟨i, rfl⟩, rfl⟩)
    · exact Or.inl ⟨i, by
        simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]; ring⟩
    · exact Or.inr ⟨i.rev, by
        simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, Fin.rev_rev]; ring⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨_, ⟨i, rfl⟩, by
        simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]; ring⟩
    · exact Or.inr ⟨_, ⟨i.rev, rfl⟩, by
        simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, Fin.rev_rev]; ring⟩

/-- An end of a lane in the bottom row of a bent box: on the left and, mirrored, on the right. -/
def laneEnd (a : Fin n → C × Bool) (x : Fin n × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  bif x.2 then ((1 / 2, 1 / 2 + laneY n x.1.rev / 2), (1, 0), (a x.1).1, !(a x.1).2)
  else ((1 / 2, laneY n x.1 / 2), (1, 0), (a x.1).1, (a x.1).2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Different ends of lanes have different places. -/
theorem laneEnd_injective (a : Fin n → C × Bool) :
    Function.Injective fun x => (laneEnd a x).1.2 := by
  have hl : ∀ i j : Fin n, laneY n i = laneY n j → i = j := fun i j h => by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (laneY_lt h' j.2).ne
    · exact h'
    · exact absurd h.symm (laneY_lt h' i.2).ne
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp only [laneEnd, cond_false, cond_true] at h
  · rw [hl i j (by linarith)]
  · linarith [(laneY_mem n i).2, (laneY_mem n j.rev).1]
  · linarith [(laneY_mem n j).2, (laneY_mem n i.rev).1]
  · rw [Fin.rev_injective (hl i.rev j.rev (by linarith))]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of the lanes in their order in the row. -/
theorem pairwise_laneEnds (a : Fin n → C × Bool) :
    (List.ofFn (fun i : Fin n => (i, false)) ++
      ((List.ofFn fun i : Fin n => (i, false)).map fun x => (x.1, !x.2)).reverse).Pairwise
        fun x y => (laneEnd a x).1.2 < (laneEnd a y).1.2 := by
  rw [List.pairwise_append, List.pairwise_reverse, List.pairwise_map, List.pairwise_ofFn,
    List.pairwise_ofFn]
  refine ⟨fun i j h => ?_, fun i j h => ?_, fun x hx y hy => ?_⟩
  · simp only [laneEnd, cond_false]
    linarith [laneY_lt h j.2]
  · simp only [laneEnd, Bool.not_false, cond_true]
    linarith [laneY_lt (Fin.rev_lt_rev.2 h) i.rev.2]
  · simp only [List.mem_reverse, List.mem_map, List.mem_ofFn] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hy
    simp only [laneEnd, cond_false, Bool.not_false, cond_true]
    linarith [(laneY_mem n i).2, (laneY_mem n j.rev).1]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the bottom row of a bent box, read from left to right. -/
theorem pointList_bandRow (a : Fin n → C × Bool) :
    (boundary (bandRow a)).pointList = (List.ofFn (fun i : Fin n => (i, false)) ++
      ((List.ofFn fun i : Fin n => (i, false)).map fun x => (x.1, !x.2)).reverse).map
        (laneEnd a) := by
  refine (RibbonGraphB.Boundary.eq_pointList _ ?_ fun x => ?_).symm
  · exact List.pairwise_map.2 ((pairwise_laneEnds a).imp fun h => Or.inl h)
  · simp only [mem_boundary_bandRow, List.mem_map, List.mem_append, List.mem_reverse,
      List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨(i, false), Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨(i, true), Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩

/-- The rectangle of a coupon at an end of an edge, in the chart of the edge: its height runs into
the edge between the levels `10` and `11` of `256`, and its bottom base over the places from `lo`
to `hi` across the edge, from the left as seen from that end. -/
def bandSquare (head : Bool) (lo hi : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bif head then (1 - (10 + q.2) / 256, lo + (hi - lo) * q.1, 0)
  else ((10 + q.2) / 256, hi - (hi - lo) * q.1, 0)

end Row

/-! ### The curves -/

namespace BendProfile

variable (B : BendProfile)

/-- The line along the edge at the place `c` across, over the time `t` of the arch. -/
def laneLine (c t : ℝ) : ℝ × ℝ × ℝ :=
  (B.along (B.shearTime t c), B.across c, 0)

/-- The height over a line along the edge is positive between the ends of the line. -/
theorem laneHeight_pos {c t : ℝ} (hc : |c| < B.width)
    (ht : t ∈ Ioo (1 / 6 - c) (5 / 6 + c)) : 0 < c + bendArch t := by
  have := B.width_le
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  rcases le_total t (1 / 2) with h | h
  · have := strictMonoOn_bendArch (show (1 / 6 - c) ∈ Iic (1 / 2 : ℝ) by simp; linarith) h ht.1
    rw [bendArch_of_le (by linarith)] at this
    linarith
  · have := strictAntiOn_bendArch h (show (5 / 6 + c) ∈ Ici (1 / 2 : ℝ) by simp; linarith) ht.2
    rw [bendArch_of_ge (by linarith)] at this
    linarith

/-- The place in the row over a line along the edge, as a smooth function of the time. -/
theorem exists_lanePlace {c : ℝ} (hc : |c| < B.width) :
    ∃ Y : ℝ → ℝ, ContDiff ℝ ∞ Y ∧ ∀ t ∈ Icc (1 / 6 - c) (5 / 6 + c), Y t ∈ Ioo (0 : ℝ) 1 ∧
      c + bendArch t < 1 ∧ B.coords (1 / 2, Y t, c + bendArch t) = B.laneLine c t := by
  have hline : ContDiff ℝ ∞ (B.laneLine c) := by
    unfold laneLine
    exact (B.contDiff_along.comp
      (B.contDiff_shearTime.comp (contDiff_id.prodMk contDiff_const))).prodMk
      (contDiff_const.prodMk contDiff_const)
  obtain ⟨hopen, hback⟩ := B.contDiffOn_back
  obtain ⟨Y, hY, hYe⟩ := exists_contDiff_eqOn_Icc
    (f := fun t => (B.back (B.laneLine c t)).2.1) (a := 1 / 6 - c) (b := 5 / 6 + c)
    (hopen.preimage hline.continuous)
    (fun t ht => by
      obtain ⟨y, -, -, e⟩ := B.exists_lanePoint hc ht
      exact ⟨_, e⟩)
    (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn
      (hback.comp hline.contDiffOn fun t ht => ht)))
  refine ⟨Y, hY, fun t ht => ?_⟩
  obtain ⟨y, hy, hh, e⟩ := B.exists_lanePoint hc ht
  have hYt : Y t = y := by
    rw [hYe t ht]
    show (B.back (B.laneLine c t)).2.1 = y
    rw [laneLine, ← e, B.back_coords]
  exact ⟨hYt.symm ▸ hy, hh.2, hYt.symm ▸ e⟩

/-- A low point of a lane before the middle stands in the row over its place. -/
theorem eq_row_of_low_left {c t y y₀ : ℝ} (hc : |c| < B.width) (ht : t ∈ Icc (1 / 6 - c) (1 / 2))
    (hv : c + bendArch t ≤ B.width) (hy₀ : B.row y₀ = 1 / 6 - c)
    (he : B.coords (1 / 2, y, c + bendArch t) = (B.along (B.shearTime t c), B.across c, 0)) :
    y = y₀ := by
  have hw := B.width_le
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hT2 : t ≤ 1 / 6 + B.width - c := by
    by_contra hcon
    have := strictMonoOn_bendArch (show 1 / 6 + B.width - c ∈ Iic (1 / 2 : ℝ) by simp; linarith)
      (show t ∈ Iic (1 / 2 : ℝ) from ht.2) (not_le.1 hcon)
    rw [bendArch_of_le (by linarith)] at this
    linarith
  refine congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (B.isPositiveMap_coords.injOn (mem_univ _)
    (mem_univ _) (show B.coords (1 / 2, y, c + bendArch t) = B.coords (1 / 2, y₀, c + bendArch t)
      from he.trans ?_))
  rw [B.coords_left ⟨by linarith, by linarith⟩ ⟨by
      rw [bendArch_of_le (by linarith)]; linarith [ht.1], hv⟩, bandDepth_half,
    bendArch_of_le (by linarith)]
  simp only [shearTime, bendSide_of_le (show t ≤ 1 / 3 by linarith),
    saturate_of_abs_le B.width_pos hc.le, hy₀]
  ring_nf

/-- A low point of a lane after the middle stands in the row over its place. -/
theorem eq_row_of_low_right {c t y y₁ : ℝ} (hc : |c| < B.width) (ht : t ∈ Icc (1 / 2) (5 / 6 + c))
    (hv : c + bendArch t ≤ B.width) (hy₁ : B.row y₁ = 5 / 6 + c)
    (he : B.coords (1 / 2, y, c + bendArch t) = (B.along (B.shearTime t c), B.across c, 0)) :
    y = y₁ := by
  have hw := B.width_le
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hT2 : 5 / 6 - B.width + c ≤ t := by
    by_contra hcon
    have := strictAntiOn_bendArch (show t ∈ Ici (1 / 2 : ℝ) from ht.1)
      (show 5 / 6 - B.width + c ∈ Ici (1 / 2 : ℝ) by simp; linarith) (not_le.1 hcon)
    rw [bendArch_of_ge (by linarith)] at this
    linarith
  refine congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (B.isPositiveMap_coords.injOn (mem_univ _)
    (mem_univ _) (show B.coords (1 / 2, y, c + bendArch t) = B.coords (1 / 2, y₁, c + bendArch t)
      from he.trans ?_))
  rw [B.coords_right ⟨by linarith, by linarith⟩ ⟨by
      rw [bendArch_of_ge (by linarith)]; linarith [ht.2], hv⟩, bandDepth_half,
    bendArch_of_ge (by linarith)]
  simp only [shearTime, bendSide_of_ge (show 2 / 3 ≤ t by linarith),
    saturate_of_abs_le B.width_pos hc.le, hy₁]
  ring_nf

/-- An arc in the middle plane over the line along the edge at the place `c` across: it joins the
places `y₀` and `y₁` of the row at the height `h₀`, with one maximum of the height. -/
structure LaneArc (c h₀ y₀ y₁ : ℝ) where
  /-- The arc. -/
  curve : ℝ → ℝ × ℝ × ℝ
  /-- The place along the edge. -/
  place : ℝ → ℝ
  contDiff : ContDiff ℝ ∞ curve
  differentiable_place : Differentiable ℝ place
  deriv_place_pos : ∀ s, 0 < deriv place s
  image_place : place '' Icc 0 1 = Icc (B.along (1 / 6 + h₀)) (B.along (5 / 6 - h₀))
  fst_eq : ∀ s, (curve s).1 = 1 / 2
  coords_eq : ∀ s ∈ Icc (0 : ℝ) 1, B.coords (curve s) = (place s, B.across c, 0)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, (curve s).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (curve s).2.2 < 1
  height_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (curve s).2.2
  rises : ∀ s < (1 / 2 : ℝ), 0 < (deriv curve s).2.2
  falls : ∀ s > (1 / 2 : ℝ), (deriv curve s).2.2 < 0
  top : iteratedDeriv 2 (fun s => (curve s).2.2) (1 / 2) < 0
  curve_zero : curve 0 = (1 / 2, y₀, h₀)
  curve_one : curve 1 = (1 / 2, y₁, h₀)
  left : ∀ s ∈ Icc (0 : ℝ) (1 / 2), (curve s).2.2 ≤ B.width → (curve s).2.1 = y₀
  right : ∀ s ∈ Icc (1 / 2 : ℝ) 1, (curve s).2.2 ≤ B.width → (curve s).2.1 = y₁

/-- There is an arc over every line near the middle line, from every low height. -/
theorem nonempty_laneArc {c h₀ y₀ y₁ : ℝ} (hc : |c| < B.width) (hh₀ : 0 ≤ h₀)
    (hh₀w : h₀ < B.width) (hy₀ : B.row y₀ = 1 / 6 - c) (hy₁ : B.row y₁ = 5 / 6 + c) :
    Nonempty (B.LaneArc c h₀ y₀ y₁) := by
  have hw := B.width_le
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  obtain ⟨Y, hY, hYp⟩ := B.exists_lanePlace hc
  obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = 2 / 3 + 2 * c - 2 * h₀ := ⟨_, rfl⟩
  have hk : 0 < k := by linarith
  obtain ⟨T, hTe⟩ : ∃ T : ℝ → ℝ, ∀ s, T s = 1 / 6 - c + h₀ + k * s := ⟨_, fun _ => rfl⟩
  have hTd : ∀ s, HasDerivAt T k s := fun s => by
    rw [funext hTe]
    simpa using ((hasDerivAt_id s).const_mul k).const_add (1 / 6 - c + h₀)
  have hTs : ContDiff ℝ ∞ T := by
    rw [funext hTe]
    exact contDiff_const.add (contDiff_const.mul contDiff_id)
  have hTm : StrictMono T := fun s t h => by
    rw [hTe, hTe]
    linarith [mul_lt_mul_of_pos_left h hk]
  have hT0 : T 0 = 1 / 6 - c + h₀ := by rw [hTe, mul_zero, add_zero]
  have hT1 : T 1 = 5 / 6 + c - h₀ := by rw [hTe, hkd]; ring
  have hT12 : T (1 / 2) = 1 / 2 := by rw [hTe, hkd]; ring
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, T s ∈ Icc (1 / 6 - c) (5 / 6 + c) := fun s hs =>
    ⟨by linarith [hTm.monotone hs.1], by linarith [hTm.monotone hs.2]⟩
  set γ : ℝ → ℝ × ℝ × ℝ := fun s => (1 / 2, Y (T s), c + bendArch (T s)) with hγ
  set h : ℝ → ℝ := fun s => B.along (B.shearTime (T s) c) with hh
  have harch : ∀ s, HasDerivAt (fun s => c + bendArch (T s)) (deriv bendArch (T s) * k) s :=
    fun s => ((contDiff_bendArch.differentiable (by simp) _).hasDerivAt.comp s
      (hTd s)).const_add c
  have hd : ∀ s, HasDerivAt γ (0, deriv Y (T s) * k, deriv bendArch (T s) * k) s := fun s =>
    (hasDerivAt_const s _).prodMk (((hY.differentiable (by simp) _).hasDerivAt.comp s
      (hTd s)).prodMk (harch s))
  have hhd : ∀ s, HasDerivAt h (deriv B.along (B.shearTime (T s) c) *
      (deriv (fun t => B.shearTime t c) (T s) * k)) s := fun s =>
    (B.contDiff_along.differentiable (by simp) _).hasDerivAt.comp s
      ((((B.contDiff_shearTime.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
        (T s)).hasDerivAt (f := fun t => B.shearTime t c)).comp s (hTd s))
  have hhpos : ∀ s, 0 < deriv h s := fun s => by
    rw [(hhd s).deriv]
    exact mul_pos (B.deriv_along_pos _) (mul_pos (B.deriv_shearTime_pos _ _) hk)
  have himg : ∀ s ∈ Icc (0 : ℝ) 1, B.coords (γ s) = (h s, B.across c, 0) := fun s hs =>
    (hYp _ (hT s hs)).2.2
  have hsat := saturate_of_abs_le B.width_pos hc.le
  have hleft : ∀ s ∈ Icc (0 : ℝ) (1 / 2), (γ s).2.2 ≤ B.width → Y (T s) = y₀ := fun s hs hv =>
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
    B.eq_row_of_low_left hc ⟨(hT s hs').1, (hTm.monotone hs.2).trans hT12.le⟩ hv hy₀ (himg s hs')
  have hright : ∀ s ∈ Icc (1 / 2 : ℝ) 1, (γ s).2.2 ≤ B.width → Y (T s) = y₁ := fun s hs hv =>
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hs.1, hs.2⟩
    B.eq_row_of_low_right hc ⟨hT12.ge.trans (hTm.monotone hs.1), (hT s hs').2⟩ hv hy₁ (himg s hs')
  have hv0 : c + bendArch (T 0) = h₀ := by
    rw [hT0, bendArch_of_le (by linarith)]
    ring
  have hv1 : c + bendArch (T 1) = h₀ := by
    rw [hT1, bendArch_of_ge (by linarith)]
    ring
  refine ⟨
    { curve := γ
      place := h
      contDiff := contDiff_const.prodMk
        ((hY.comp hTs).prodMk (contDiff_const.add (contDiff_bendArch.comp hTs)))
      differentiable_place := fun s => (hhd s).differentiableAt
      deriv_place_pos := hhpos
      image_place := ?_
      fst_eq := fun _ => rfl
      coords_eq := himg
      mem := fun s hs => ⟨(hYp _ (hT s hs)).1, (hYp _ (hT s hs)).2.1⟩
      height_pos := fun s hs => B.laneHeight_pos hc
        ⟨by linarith [hTm hs.1], by linarith [hTm hs.2]⟩
      rises := fun s hs => ?_
      falls := fun s hs => ?_
      top := ?_
      curve_zero := ?_
      curve_one := ?_
      left := hleft
      right := hright }⟩
  · rw [(show ContinuousOn h (Icc 0 1) from fun s _ =>
        (hhd s).continuousAt.continuousWithinAt).image_Icc_of_monotoneOn zero_le_one
      ((strictMono_of_deriv_pos hhpos).monotone.monotoneOn _)]
    simp only [hh, shearTime, hT0, hT1, bendSide_of_le (show 1 / 6 - c + h₀ ≤ 1 / 3 by linarith),
      bendSide_of_ge (show 2 / 3 ≤ 5 / 6 + c - h₀ by linarith), hsat]
    ring_nf
  · rw [(hd s).deriv]
    exact mul_pos (deriv_bendArch_pos ((hTm hs).trans_eq hT12)) hk
  · rw [(hd s).deriv]
    exact mul_neg_of_neg_of_pos (deriv_bendArch_neg (hT12.symm.trans_lt (hTm hs))) hk
  · have h2 : HasDerivAt (deriv bendArch) (iteratedDeriv 2 bendArch (T (1 / 2))) (T (1 / 2)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiff_infty_iff_deriv.1 contDiff_bendArch).2.differentiable (by simp)
        _).hasDerivAt
    have h3 : HasDerivAt (fun s => deriv bendArch (T s) * k)
        (iteratedDeriv 2 bendArch (T (1 / 2)) * k * k) (1 / 2) :=
      (h2.comp (1 / 2 : ℝ) (hTd _)).mul_const k
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s => (γ s).2.2) = fun s => deriv bendArch (T s) * k from
        funext fun s => (harch s).deriv, h3.deriv, hT12]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos iteratedDeriv_two_bendArch hk) hk
  · have := hleft 0 ⟨le_rfl, by norm_num⟩ (hv0.trans_le hh₀w.le)
    simp only [hγ, hv0, this]
  · have := hright 1 ⟨by norm_num, le_rfl⟩ (hv1.trans_le hh₀w.le)
    simp only [hγ, hv1, this]

namespace LaneArc

variable {B} {c h₀ y₀ y₁ : ℝ} (A : B.LaneArc c h₀ y₀ y₁)

/-- An arc is injective on its times. -/
theorem injOn : InjOn A.curve (Icc 0 1) := fun s hs t ht e =>
  (strictMono_of_deriv_pos A.deriv_place_pos).injective
    (congrArg Prod.fst ((A.coords_eq s hs).symm.trans
      ((congrArg B.coords e).trans (A.coords_eq t ht))))

/-- An arc has a velocity at each of its times. -/
theorem deriv_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : deriv A.curve s ≠ 0 := fun h => by
  have hd := (A.contDiff.differentiable (by simp) s).hasDerivAt
  have hp := (A.differentiable_place s).hasDerivAt.prodMk
    ((hasDerivAt_const s (B.across c)).prodMk (hasDerivAt_const s (0 : ℝ)))
  have e1 := deriv_eq_of_eqOn_Icc zero_lt_one
    ((B.contDiff_coords.differentiable (by simp) _).comp s hd.differentiableAt)
    hp.differentiableAt (fun t ht => A.coords_eq t ht) hs
  rw [((B.contDiff_coords.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd).deriv,
    h, map_zero, hp.deriv] at e1
  exact (A.deriv_place_pos s).ne (congrArg Prod.fst e1)

/-- The velocity of an arc has no depth. -/
theorem deriv_fst (s : ℝ) : (deriv A.curve s).1 = 0 := by
  have h := ((A.contDiff.differentiable (by simp) s).hasDerivAt.hasFDerivAt.fst).hasDerivAt
  rw [show (fun t => (A.curve t).1) = fun _ => (1 / 2 : ℝ) from funext A.fst_eq] at h
  simpa using h.unique (hasDerivAt_const s _)

/-- The only critical time of the height of an arc is one half. -/
theorem eq_half_of_deriv_eq_zero {s : ℝ} (h : (deriv A.curve s).2.2 = 0) : s = 1 / 2 := by
  rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
  · exact absurd h (A.rises s hlt).ne'
  · exact heq
  · exact absurd h (A.falls s hgt).ne

end LaneArc

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

variable {C : Type w} [Category.{v} C]

/-- **A curve over a line along the edge is a piece of the straight lane**: in the bent box a curve
in the middle plane whose coordinates move along the edge at the place `u` across, the way given
by the sign `σ'`, draws that piece of the lane. -/
theorem map_curveFigureOn_bendBox (e : E) {γ : ℝ → ℝ × ℝ × ℝ} {p q : ℝ} (hpq : p < q)
    (hγ : Differentiable ℝ γ) {h : ℝ → ℝ} (hh : Differentiable ℝ h) {u : ℝ}
    (hmid : ∀ s ∈ Icc p q, (γ s).1 = 1 / 2)
    (he : ∀ s ∈ Icc p q, B.coords (γ s) = (h s, u, 0)) {σ σ' : ℝ}
    (hσ : ∀ s ∈ Icc p q, 0 < σ * deriv h s * σ') {J : Set ℝ} (hJ : h '' Icc p q = J) (X : C) :
    (curveFigureOn (Icc p q) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ X).map (B.bendBox G e) =
      curveFigureOn J (G.lanePoint e u) (G.laneFraming e u) σ' X := by
  rw [curveFigureOn_map (B.differentiable_bendBox G e) hγ]
  have hmem : ∀ s ∈ Icc p q, h s ∈ Ioo (0 : ℝ) 1 ∧ u ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) :=
    fun s hs => by
    have hm := B.coords_mem (γ s)
    rw [he s hs] at hm
    exact ⟨hm.1, hm.2.1⟩
  have hlane : ∀ s ∈ Icc p q, G.bandMap e (h s, u, 0) = G.lanePoint e u (h s) ∧
      fderiv ℝ (G.bandMap e) (h s, u, 0) (0, 0, 1) = G.laneFraming e u (h s) := fun s hs => by
    obtain ⟨⟨ha, hb⟩, -⟩ := hmem s hs
    simp only [ThickGraph.lanePoint, ThickGraph.laneFraming, if_neg (not_le.2 ha), if_pos hb,
      and_self]
  have hpt : EqOn (B.bendBox G e ∘ γ) (fun x => G.lanePoint e u (h x)) (Icc p q) := fun x hx => by
    change G.bandMap e (B.coords (γ x)) = _
    rw [he x hx, (hlane x hx).1]
  refine curveFigureOn_eq_of_change hJ _ fun s hs => ?_
  refine ⟨hpt hs, ⟨deriv h s, hσ s hs, ?_⟩, deriv bandDepth (1 / 2), deriv_bandDepth_pos _, ?_⟩
  · obtain ⟨⟨ha, hb⟩, hu, hu'⟩ := hmem s hs
    have hl : DifferentiableAt ℝ (G.lanePoint e u) (h s) :=
      (G.contDiffAt_lane e ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩).1.differentiableAt (by simp)
    rw [deriv_eq_of_eqOn_Icc hpq
      ((B.differentiable_bendBox G e).differentiableAt.comp s (hγ s))
      (hl.comp s (hh s)) hpt hs]
    exact (hl.hasDerivAt.scomp s (hh s).hasDerivAt).deriv
  · show fderiv ℝ (B.bendBox G e) (γ s) (1, 0, 0) = _
    rw [B.fderiv_bendBox_depth, he s hs, (hlane s hs).2, hmid s hs]

variable {B} in
/-- An arc is a piece of the straight lane at its place across. -/
theorem LaneArc.map_curveFigure {c h₀ y₀ y₁ : ℝ} (A : B.LaneArc c h₀ y₀ y₁) (e : E) (d : Bool)
    (X : C) :
    (curveFigure A.curve (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X).map
      (B.bendBox G e) = curveFigureOn (Icc (B.along (1 / 6 + h₀)) (B.along (5 / 6 - h₀)))
        (G.lanePoint e (B.across c)) (G.laneFraming e (B.across c)) (outward d) X := by
  refine B.map_curveFigureOn_bendBox G e zero_lt_one (A.contDiff.differentiable (by simp))
    A.differentiable_place (fun s _ => A.fst_eq s) A.coords_eq (fun s _ => ?_) A.image_place _
  cases d <;> simpa [outward] using A.deriv_place_pos s

variable [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- The places of given lanes in a bent box, near the tail and, reversed, near the head. -/
def HasLanes (u : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, B.row (laneY n i / 2) ∈ Ioo (1 / 6 - B.width) (1 / 6 + B.width) ∧
    B.across (1 / 6 - B.row (laneY n i / 2)) = u i ∧
    B.row (1 / 2 + laneY n i / 2) ∈ Ioo (5 / 6 - B.width) (5 / 6 + B.width) ∧
    B.across (B.row (1 / 2 + laneY n i / 2) - 5 / 6) = u i.rev

/-- **The lanes of an edge are caps in its bent box**: curves in the plane of the centres from
the left places of the bottom row to the mirrored right places, with one critical point of the
height, a maximum, whose images are the straight lanes. -/
theorem exists_laneCaps {u : Fin n → ℝ} (hu : StrictAnti u) (hB : B.HasLanes u)
    (a : Fin n → C × Bool) (e : E) :
    ∃ K : CurvesData (boundary (bandRow a)) Boundary.empty n,
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (K.curve i s).1 = 1 / 2) ∧
      (∀ i, K.curve i 0 = (1 / 2, laneY n i / 2, 0) ∧
        K.curve i 1 = (1 / 2, 1 / 2 + laneY n i.rev / 2, 0)) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (K.curve i) s).2.2 = 0 →
        iteratedDeriv 2 (fun s => (K.curve i s).2.2) s < 0) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (deriv (K.curve i) s).2.2 = 0 →
        (deriv (K.curve i) s').2.2 = 0 → s = s') ∧
      K.colour = (fun i => (a i).1) ∧ K.dir = (fun i => (a i).2) ∧
      K.diagram.figure.map (B.bendBox G e) =
        ⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (a i).2) (a i).1 := by
  obtain ⟨c, hcd⟩ : ∃ c : Fin n → ℝ, ∀ i, c i = 1 / 6 - B.row (laneY n i / 2) :=
    ⟨_, fun _ => rfl⟩
  have hac : ∀ i, B.across (c i) = u i := fun i => hcd i ▸ (hB i).2.1
  have hcr : ∀ i, B.row (1 / 2 + laneY n i.rev / 2) = 5 / 6 + c i := fun i => by
    have h := (hB i.rev).2.2.2
    rw [Fin.rev_rev, ← hac i] at h
    linarith [(strictMono_of_deriv_pos B.deriv_across_pos).injective h]
  have hc : ∀ i, |c i| < B.width := fun i =>
    abs_lt.2 ⟨by linarith [(hB i).1.2, hcd i], by linarith [(hB i).1.1, hcd i]⟩
  have hA := fun i => B.nonempty_laneArc (hc i) le_rfl B.width_pos
    (show B.row (laneY n i / 2) = 1 / 6 - c i by linarith [hcd i]) (hcr i)
  let A := fun i => (hA i).some
  let K : CurvesData (boundary (bandRow a)) Boundary.empty n :=
    { curve := fun i => (A i).curve
      colour := fun i => (a i).1
      dir := fun i => (a i).2
      contDiff := fun i => (A i).contDiff
      independent := fun i s hs => by
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        have hy : y = 0 := by simpa [(A i).deriv_fst s] using congrArg Prod.fst hxy
        refine ⟨?_, hy⟩
        rw [hy, zero_smul, add_zero, smul_eq_zero] at hxy
        exact hxy.resolve_right ((A i).deriv_ne_zero hs)
      injective := fun i j s hs t ht e => by
        have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (((A i).coords_eq s hs).symm.trans
          ((congrArg B.coords e).trans ((A j).coords_eq t ht)))
        simp only [hac] at h
        obtain rfl := hu.injective h
        exact ⟨rfl, (A i).injOn hs ht e⟩
      mem_openCube := fun i s hs => by
        obtain ⟨hy, hh⟩ := (A i).mem s (Ioo_subset_Icc_self hs)
        exact ⟨⟨by norm_num [(A i).fst_eq], hy⟩, (A i).height_pos s hs, hh⟩
      free_end := fun i b => by
        have hev : ∀ᶠ s in 𝓝[Icc 0 1] (level b), ((A i).curve s).2.2 ≤ B.width := by
          refine nhdsWithin_le_nhds (Filter.Tendsto.eventually_le_const (v := 0) B.width_pos ?_)
          have h := ((A i).contDiff.continuous.snd.snd).tendsto (level b)
          cases b <;> simpa [level, (A i).curve_zero, (A i).curve_one] using h
        cases b
        · refine ⟨false, (1 / 2, laneY n i / 2), by simpa [level] using (A i).curve_zero, ?_, ?_⟩
          · filter_upwards [hev, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
              (show level false < (1 / 2 : ℝ) by norm_num [level]))] with s hs hs' hlt
            exact ⟨(A i).fst_eq s, (A i).left s ⟨hs'.1, hlt.le⟩ hs⟩
          · exact (mem_boundary_bandRow a).2 (Or.inl ⟨i, by cases (a i).2 <;> simp⟩)
        · refine ⟨false, (1 / 2, 1 / 2 + laneY n i.rev / 2),
            by simpa [level] using (A i).curve_one, ?_, ?_⟩
          · filter_upwards [hev, self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
              (show (1 / 2 : ℝ) < level true by norm_num [level]))] with s hs hs' hlt
            exact ⟨(A i).fst_eq s, (A i).right s ⟨hlt.le, hs'.2⟩ hs⟩
          · exact (mem_boundary_bandRow a).2 (Or.inr ⟨i, by cases (a i).2 <;> simp⟩)
      covered := fun top x hx => by
        cases top
        · rcases (mem_boundary_bandRow a).1 hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact ⟨i, false, by simpa [level] using (A i).curve_zero⟩
          · exact ⟨i, true, by simpa [level] using (A i).curve_one⟩
        · exact absurd hx (by simp [Boundary.empty]) }
  refine ⟨K, fun i s _ => (A i).fst_eq s, fun i => ⟨(A i).curve_zero, (A i).curve_one⟩,
    fun i s _ hz => by rw [(A i).eq_half_of_deriv_eq_zero hz]; exact (A i).top,
    fun i s _ t _ hz hz' => ((A i).eq_half_of_deriv_eq_zero hz).trans
      ((A i).eq_half_of_deriv_eq_zero hz').symm, rfl, rfl, ?_⟩
  -- the figure in space
  rw [K.figure_diagram, Figure.map_iSup]
  refine iSup_congr fun i => ((A i).map_curveFigure G e (a i).2 (a i).1).trans ?_
  simp only [add_zero, sub_zero, B.along_start, B.along_stop, hac i]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The diagram of the lanes of an edge**: its figure in space is the straight lanes, and its
value is the nested caps of their left ends. -/
theorem exists_capsDiagram (hθ : TensorCat.IsRibbon θ) {u : Fin n → ℝ} (hu : StrictAnti u)
    (hB : B.HasLanes u) (a : Fin n → C × Bool) (e : E) :
    ∃ Λ : Diagram (boundary (bandRow a)) (boundary FreeMonoidalCategory.unit),
      Λ.figure.map (B.bendBox G e) =
        (⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (a i).2) (a i).1) ∧
      ∀ (hA : (boundary (bandRow a)).IsCentred)
        (hA' : (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).IsCentred)
        (cap : ∀ x : Fin n × Bool,
          TangleB.RibbonCat.signedObj ((laneEnd a x).2.2.1, (laneEnd a x).2.2.2) ⊗
            TangleB.RibbonCat.signedObj ((laneEnd a (x.1, !x.2)).2.2.1,
              (laneEnd a (x.1, !x.2)).2.2.2) ⟶ 𝟙_ C),
        (∀ x ∈ List.ofFn (fun i : Fin n => (i, false)),
          ∃ ha : ((laneEnd a x).2.2.1, (laneEnd a x).2.2.2) =
              ((laneEnd a (x.1, !x.2)).2.2.1, !(laneEnd a (x.1, !x.2)).2.2.2),
            eqToHom (congrArg TangleB.RibbonCat.signedObj ha) ▷ _ ≫
              (letterPairing θ ((laneEnd a (x.1, !x.2)).2.2.1,
                (laneEnd a (x.1, !x.2)).2.2.2)).evaluation' = cap x) →
        Λ.presentedVal hθ hA hA' =
          (boundary (bandRow a)).evalObjIso.hom ≫
            eqToHom ((congrArg (Autonomous.listObj TangleB.RibbonCat.signedObj)
              (show (boundary (bandRow a)).colWord = (List.ofFn (fun i : Fin n => (i, false)) ++
                  ((List.ofFn fun i : Fin n => (i, false)).map fun x => (x.1, !x.2)).reverse).map
                  (fun x => ((laneEnd a x).2.2.1, (laneEnd a x).2.2.2)) by
                rw [RibbonGraphB.Boundary.colWord, pointList_bandRow, List.map_map]; rfl)).trans
              (wordObj_eq_listObj TangleB.RibbonCat.signedObj
                (fun x => ((laneEnd a x).2.2.1, (laneEnd a x).2.2.2)) _).symm) ≫
            nestedCaps
              (obj := fun x => TangleB.RibbonCat.signedObj
                ((laneEnd a x).2.2.1, (laneEnd a x).2.2.2))
              (fun x => (x.1, !x.2)) cap (List.ofFn fun i : Fin n => (i, false)) [] ≫
            eqToHom (congrArg (Autonomous.listObj TangleB.RibbonCat.signedObj)
              (show [] = (boundary (FreeMonoidalCategory.unit :
                  FreeMonoidalCategory (C × Bool))).colWord by
                rw [RibbonGraphB.Boundary.colWord, boundary,
                  RibbonGraphB.Boundary.pointList_empty, List.map_nil])) ≫
            (boundary (FreeMonoidalCategory.unit :
              FreeMonoidalCategory (C × Bool))).evalObjIso.inv := by
  obtain ⟨K, hplane, hends, hcrit, hone, -, -, hfig⟩ := B.exists_laneCaps G hu hB a e
  refine ⟨K.diagram, hfig, fun hA hA' cap hcap => ?_⟩
  have hplace : ∀ (r : Fin n) (d : Bool) (x : Fin n × Bool),
      K.curve r (level d) = ((laneEnd a x).1.1, (laneEnd a x).1.2, level false) →
      x = (r, d) := fun r d x h => by
    refine laneEnd_injective a ?_
    have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    cases d
    · rw [show K.curve r (level false) = K.curve r 0 by simp [level], (hends r).1] at hy
      simpa [laneEnd] using hy.symm
    · rw [show K.curve r (level true) = K.curve r 1 by simp [level], (hends r).2] at hy
      simpa [laneEnd] using hy.symm
  refine presentedVal_eq_nestedCaps hθ K.diagram rfl (fun _ => rfl) hA hA'
    (K.inCentrePlane_diagram hplane) hcrit hone (laneEnd a) (fun x => (x.1, !x.2))
    (List.ofFn fun i : Fin n => (i, false)) (pointList_bandRow a)
    RibbonGraphB.Boundary.pointList_empty (fun x y hxy r d d' hx hy => ?_) cap hcap
  have hlt := List.pairwise_pair.1 ((pairwise_laneEnds a).sublist hxy)
  obtain rfl := hplace r d x hx
  obtain rfl := hplace r d' y hy
  cases d <;> cases d'
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨List.mem_ofFn.2 ⟨r, rfl⟩, rfl⟩
  · exfalso
    simp only [laneEnd, cond_false, cond_true] at hlt
    have h1 := (laneY_mem n (r : Fin n)).2
    have h2 := (laneY_mem n (Fin.rev (n := n) r)).1
    linarith
  · exact absurd hlt (lt_irrefl _)

end BendProfile

end LatticeConjectures.Skein
