/-
The curve of a cell.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.BorderedFloer.TrivialStrip
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.CellEdges
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.ChordAngle
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.DiscFamily
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.EdgeCover
import Canon.Lemmas.FurtherProofs.BorderedCells.Witnesses.HolomorphicCell
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Every cell carries a curve

For the complex structure of the surface a cell with a biholomorphic parametrisation is a curve:
the disc, with the edge cover for its map to the strip, and one trivial strip over each common
point of the two generators.  For a cell that has the corners of a domain from `x` to `y` the
biholomorphic parametrisation keeps the order of the corners, as otherwise the curve would give
the domain the corners of a domain from `y` to `x`.

## Main results

* `FurtherProofs.BorderedCells.exists_isCurve_of_isHolomorphic`: the curve of a holomorphic cell.
* `FurtherProofs.BorderedCells.exists_isCurve`: every cell carries a curve.
-/

open Set Filter Metric HeegaardFloer BorderedFloer Canon.Models
open scoped Real Topology Manifold ContDiff

noncomputable section

open FloerTheory.BorderedNice FloerTheory.BorderedNice.Cell

namespace FurtherProofs.BorderedCells

/-- The real derivative of a holomorphic map to a surface commutes with `i`, and at `1` is the
complex one. -/
theorem mfderiv_real_of_mdifferentiableAt {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {f : ℂ → S} {z : ℂ} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
    let D' : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f z
    D Complex.I = Complex.I * D 1 ∧ D 1 = D' 1 := by
  intro D D'
  obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℂ] ℂ, M = mfderiv 𝓘(ℂ) 𝓘(ℂ) f z := ⟨_, rfl⟩
  have hd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f z M := hM ▸ hf.hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (M.restrictScalars ℝ) :=
    ⟨hd.1, hd.2.restrictScalars ℝ⟩
  rw [show D = M.restrictScalars ℝ from hR.mfderiv, show D' = M from hM.symm]
  refine ⟨?_, rfl⟩
  show M Complex.I = Complex.I * M 1
  simpa using M.map_smul Complex.I (1 : ℂ)


open TrivialStrip (bottom top strip)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- The source: the disc of the cell and one disc for each common point. -/
abbrev CurveSource (x y : H.Generator) : Type :=
  DiscFamily (Option ↥(x.1 ∩ y.1))

variable (C : Cell H x y ρs n)

/-- The projection to the surface. -/
def curveMap (p : CurveSource x y) : H.Surface :=
  p.1.elim (C.param (CayleyDisc.val p.2)) Subtype.val

/-- The projection to the strip, from a map of the disc. -/
def curveStrip (_ : Cell H x y ρs n) (g : ℂ → ℂ) (p : CurveSource x y) : ℂ :=
  p.1.elim (g (CayleyDisc.val p.2)) fun _ => strip 1 p.2

/-- The punctures at minus infinity. -/
def curveBottom : Set (CurveSource x y) :=
  {p | p.1.elim (CayleyDisc.val p.2 ∈ (fun i => circlePoint (C.corner (2 * i))) '' Iio C.sides)
    fun _ => p.2 ∈ bottom}

/-- The punctures at plus infinity. -/
def curveTop : Set (CurveSource x y) :=
  {p | p.1.elim (CayleyDisc.val p.2 ∈ (fun i => circlePoint (C.corner (2 * i + 1))) '' Iio C.sides)
    fun _ => p.2 ∈ top}

/-- The corners are those of the two kinds. -/
theorem corners_eq : (fun i => circlePoint (C.corner i)) '' Iio (2 * C.sides) =
    (fun i => circlePoint (C.corner (2 * i))) '' Iio C.sides ∪
      (fun i => circlePoint (C.corner (2 * i + 1))) '' Iio C.sides := by
  ext z
  simp only [mem_image, mem_Iio, mem_union]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    exacts [.inl ⟨i, by omega, rfl⟩, .inr ⟨i, by omega, rfl⟩]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> exact ⟨_, by omega, rfl⟩

/-- A point of the disc is a puncture at an end exactly at a corner. -/
theorem mk_none_mem_ends (q : CayleyDisc.Surface) :
    DiscFamily.mk none q ∈ curveBottom C ∪ curveTop C ↔
      CayleyDisc.val q ∈ (fun i => circlePoint (C.corner i)) '' Iio (2 * C.sides) := by
  rw [corners_eq]
  rfl

/-- A boundary point of the disc off the corners is on one of the two kinds of edges. -/
theorem edge_cases {q : CayleyDisc.Surface} (hq : ‖CayleyDisc.val q‖ = 1)
    (hP : DiscFamily.mk none q ∉ curveBottom C ∪ curveTop C) :
    (∃ i < C.sides, ∃ s ∈ Ioo (C.corner (2 * i)) (C.corner (2 * i + 1)),
        circlePoint s = CayleyDisc.val q) ∨
      ∃ i < C.sides, ∃ s ∈ Ioo (C.corner (2 * i + 1)) (C.corner (2 * i + 2)),
        circlePoint s = CayleyDisc.val q := by
  obtain ⟨l, hl, s, hs, e⟩ :=
    C.exists_edge_of_norm_eq_one hq fun h => hP ((mk_none_mem_ends C q).2 h)
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' l
  exacts [.inl ⟨i, by omega, s, hs, e⟩, .inr ⟨i, by omega, s, hs, e⟩]

variable {g : ℂ → ℂ} (hg : EdgeCover.IsEdgeCover C.sides C.corner g)
include hg

/-- Off the ends the disc lies over the open strip inside and over one of the two lines, with the
curves of that side, on the circle. -/
theorem strip_cases {q : CayleyDisc.Surface}
    (hP : DiscFamily.mk none q ∉ curveBottom C ∪ curveTop C) :
    (CayleyDisc.val q ∈ ball (0 : ℂ) 1 ∧ (g (CayleyDisc.val q)).re ∈ Ioo (0 : ℝ) 1) ∨
      (‖CayleyDisc.val q‖ = 1 ∧ (g (CayleyDisc.val q)).re = 1 ∧
        ∃ i < C.sides, ∃ s ∈ Ioo (C.corner (2 * i)) (C.corner (2 * i + 1)),
          circlePoint s = CayleyDisc.val q) ∨
      (‖CayleyDisc.val q‖ = 1 ∧ (g (CayleyDisc.val q)).re = 0 ∧
        ∃ i < C.sides, ∃ s ∈ Ioo (C.corner (2 * i + 1)) (C.corner (2 * i + 2)),
          circlePoint s = CayleyDisc.val q) := by
  rcases (CayleyDisc.norm_val_le q).lt_or_eq with h | h
  · exact .inl ⟨mem_ball_zero_iff.2 h, hg.re_mem _ (mem_ball_zero_iff.2 h)⟩
  rcases edge_cases C h hP with ⟨i, hi, s, hs, e⟩ | ⟨i, hi, s, hs, e⟩
  · exact .inr (.inl ⟨h, e ▸ hg.re_one i hi s hs, i, hi, s, hs, e⟩)
  · exact .inr (.inr ⟨h, e ▸ hg.re_zero i hi s hs, i, hi, s, hs, e⟩)

/-- Over a point of the line at `0` the disc is on an edge of the upper kind. -/
theorem exists_beta_angle {q : CayleyDisc.Surface}
    (hP : DiscFamily.mk none q ∉ curveBottom C ∪ curveTop C)
    (h : (g (CayleyDisc.val q)).re = 0) :
    ∃ i < C.sides, ∃ s ∈ Ioo (C.corner (2 * i + 1)) (C.corner (2 * i + 2)),
      circlePoint s = CayleyDisc.val q := by
  rcases strip_cases C hg hP with ⟨-, h'⟩ | ⟨-, h', -⟩ | ⟨-, -, h'⟩
  exacts [absurd h h'.1.ne', absurd (h.symm.trans h') zero_ne_one, h']

/-- Over a point of the line at `1` the disc is on an edge of the lower kind. -/
theorem exists_alpha_angle {q : CayleyDisc.Surface}
    (hP : DiscFamily.mk none q ∉ curveBottom C ∪ curveTop C)
    (h : (g (CayleyDisc.val q)).re = 1) :
    ∃ i < C.sides, ∃ s ∈ Ioo (C.corner (2 * i)) (C.corner (2 * i + 1)),
      circlePoint s = CayleyDisc.val q := by
  rcases strip_cases C hg hP with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨-, h', -⟩
  exacts [absurd h h'.2.ne, h', absurd (h'.symm.trans h) zero_ne_one]

/-- The monotonicity at the line over `0`. -/
theorem existsUnique_beta (t : ℝ) (j : Fin H.genus) :
    ∃! p, p ∉ curveBottom C ∪ curveTop C ∧ curveStrip C g p = t * Complex.I ∧
      curveMap C p ∈ range (H.beta j) := by
  obtain ⟨a, ⟨hax, haj⟩, hau⟩ := x.2.2.1 j
  by_cases hay : a ∈ y.1
  · obtain ⟨q, ⟨hq, hqv⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero
      (show ((t : ℂ) * Complex.I).re ∈ Icc (0 : ℝ) 1 by simp)
    refine ⟨DiscFamily.mk (some ⟨a, hax, hay⟩) q, ⟨hq, hqv, haj⟩, fun p ⟨hP, hv, hu⟩ => ?_⟩
    obtain ⟨o, r, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | ⟨b, hb⟩
    · obtain ⟨i, hi, s, hs, e⟩ := exists_beta_angle C hg hP (by
        rw [show g (CayleyDisc.val r) = t * Complex.I from hv]; simp)
      have hend := C.beta_edge_mem hi (Ioo_subset_Icc_self hs)
        (right_mem_Icc.2 (C.corner_lt (2 * i + 1) (by omega)).le)
        (show C.param (circlePoint s) ∈ range (H.beta j) by rw [e]; exact hu)
      have hbot := C.bot_mem (show i + 1 ≤ C.sides from hi)
      rw [show 2 * (i + 1) = 2 * i + 2 by ring] at hbot
      rw [hau _ ⟨hbot.1, hend⟩] at hbot
      exact absurd hay hbot.2
    · obtain rfl : b = a := hau b ⟨hb.1, hu⟩
      rw [hqu r ⟨hP, hv⟩]
  · obtain ⟨i₀, hi₀, hia⟩ := C.bot_eq.ge (show a ∈ x.1 \ y.1 from ⟨hax, hay⟩)
    rw [mem_Iio] at hi₀
    obtain ⟨l, hl, hla⟩ : ∃ l < C.sides, C.param (circlePoint (C.corner (2 * l + 2))) = a := by
      rcases Nat.eq_zero_or_pos i₀ with rfl | hpos
      · refine ⟨C.sides - 1, by omega, ?_⟩
        rw [show 2 * (C.sides - 1) + 2 = 2 * C.sides by omega, C.corner_last,
          circlePoint_add_two_pi]
        exact hia
      · exact ⟨i₀ - 1, by omega, by rwa [show 2 * (i₀ - 1) + 2 = 2 * i₀ by omega]⟩
    obtain ⟨s, ⟨hs, hsv⟩, hsu⟩ := hg.zero_line l hl t
    refine ⟨DiscFamily.mk none ⟨circlePoint s, circlePoint_mem s⟩, ⟨fun h => ?_, hsv, ?_⟩,
      fun p ⟨hP, hv, hu⟩ => ?_⟩
    · obtain ⟨c, hc, e⟩ := (mk_none_mem_ends C _).1 h
      exact C.circlePoint_ne_corner (l := 2 * l + 1) (by omega) hc hs e.symm
    · exact C.beta_edge_mem hl (right_mem_Icc.2 (C.corner_lt (2 * l + 1) (by omega)).le)
        (Ioo_subset_Icc_self hs) (by rw [hla]; exact haj)
    obtain ⟨o, r, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | ⟨b, hb⟩
    · obtain ⟨i, hi, s', hs', e⟩ := exists_beta_angle C hg hP (by
        rw [show g (CayleyDisc.val r) = t * Complex.I from hv]; simp)
      have hend := C.beta_edge_mem hi (Ioo_subset_Icc_self hs')
        (right_mem_Icc.2 (C.corner_lt (2 * i + 1) (by omega)).le)
        (show C.param (circlePoint s') ∈ range (H.beta j) by rw [e]; exact hu)
      have hbot := C.bot_mem (show i + 1 ≤ C.sides from hi)
      rw [show 2 * (i + 1) = 2 * i + 2 by ring] at hbot
      have heq : circlePoint (C.corner (2 * i + 2)) = circlePoint (C.corner (2 * l + 2)) :=
        C.injOn (circlePoint_mem _) (circlePoint_mem _) ((hau _ ⟨hbot.1, hend⟩).trans hla.symm)
      have hil : i = l := by
        by_contra hne
        rcases (show 2 * i + 2 = 2 * C.sides ∨ 2 * i + 2 < 2 * C.sides by omega) with h1 | h1 <;>
          rcases (show 2 * l + 2 = 2 * C.sides ∨ 2 * l + 2 < 2 * C.sides by omega) with h2 | h2
        · omega
        · rw [h1, C.corner_last, circlePoint_add_two_pi] at heq
          have := C.circlePoint_corner_inj (by omega) h2 heq
          omega
        · rw [h2, C.corner_last, circlePoint_add_two_pi] at heq
          have := C.circlePoint_corner_inj h1 (by omega) heq
          omega
        · have := C.circlePoint_corner_inj h1 h2 heq
          omega
      subst hil
      obtain rfl : s' = s := hsu s' ⟨hs', by rw [e]; exact hv⟩
      exact congrArg _ (CayleyDisc.val_injective e.symm)
    · exact absurd hb.2 (show b ∉ y.1 by rw [hau b ⟨hb.1, hu⟩]; exact hay)

/-- The monotonicity at the line over `1`, for the lower circles. -/
theorem existsUnique_alpha (t : ℝ) (i : Fin H.alphaCount) :
    ∃! p, p ∉ curveBottom C ∪ curveTop C ∧ curveStrip C g p = 1 + t * Complex.I ∧
      curveMap C p ∈ range (H.alpha i) := by
  obtain ⟨a, ⟨hay, hai⟩, hau⟩ := y.2.2.2.1 i
  by_cases hax : a ∈ x.1
  · obtain ⟨q, ⟨hq, hqv⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero
      (show (1 + (t : ℂ) * Complex.I).re ∈ Icc (0 : ℝ) 1 by simp)
    refine ⟨DiscFamily.mk (some ⟨a, hax, hay⟩) q, ⟨hq, hqv, hai⟩, fun p ⟨hP, hv, hu⟩ => ?_⟩
    obtain ⟨o, r, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | ⟨b, hb⟩
    · obtain ⟨l, hl, s, hs, e⟩ := exists_alpha_angle C hg hP (by
        rw [show g (CayleyDisc.val r) = 1 + t * Complex.I from hv]; simp)
      have hend := C.alpha_circle_mem hl (Ioo_subset_Icc_self hs)
        (right_mem_Icc.2 (C.corner_lt (2 * l) (by omega)).le)
        (show C.param (circlePoint s) ∈ range (H.alpha i) by rw [e]; exact hu)
      have htop := C.top_mem hl
      rw [hau _ ⟨htop.1, hend⟩] at htop
      exact absurd hax htop.2
    · obtain rfl : b = a := hau b ⟨hb.2, hu⟩
      rw [hqu r ⟨hP, hv⟩]
  · obtain ⟨l, hl, hla⟩ := C.top_eq.ge (show a ∈ y.1 \ x.1 from ⟨hay, hax⟩)
    rw [mem_Iio] at hl
    obtain ⟨s, ⟨hs, hsv⟩, hsu⟩ := hg.one_line l hl t
    refine ⟨DiscFamily.mk none ⟨circlePoint s, circlePoint_mem s⟩, ⟨fun h => ?_, hsv, ?_⟩,
      fun p ⟨hP, hv, hu⟩ => ?_⟩
    · obtain ⟨c, hc, e⟩ := (mk_none_mem_ends C _).1 h
      exact C.circlePoint_ne_corner (l := 2 * l) (by omega) hc hs e.symm
    · exact C.alpha_circle_mem hl (right_mem_Icc.2 (C.corner_lt (2 * l) (by omega)).le)
        (Ioo_subset_Icc_self hs) (by
          rw [show C.param (circlePoint (C.corner (2 * l + 1))) = a from hla]; exact hai)
    obtain ⟨o, r, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | ⟨b, hb⟩
    · obtain ⟨l', hl', s', hs', e⟩ := exists_alpha_angle C hg hP (by
        rw [show g (CayleyDisc.val r) = 1 + t * Complex.I from hv]; simp)
      have hend := C.alpha_circle_mem hl' (Ioo_subset_Icc_self hs')
        (right_mem_Icc.2 (C.corner_lt (2 * l') (by omega)).le)
        (show C.param (circlePoint s') ∈ range (H.alpha i) by rw [e]; exact hu)
      have heq := C.circlePoint_corner_inj (i := 2 * l' + 1) (j := 2 * l + 1) (by omega) (by omega)
        (C.injOn (circlePoint_mem _) (circlePoint_mem _)
          ((hau _ ⟨(C.top_mem hl').1, hend⟩).trans hla.symm))
      obtain rfl : l' = l := by omega
      obtain rfl : s' = s := hsu s' ⟨hs', by rw [e]; exact hv⟩
      exact congrArg _ (CayleyDisc.val_injective e.symm)
    · exact absurd hb.1 (show b ∉ x.1 by rw [hau b ⟨hb.2, hu⟩]; exact hax)

/-- The monotonicity at the line over `1`, for the arcs. -/
theorem subsingleton_arc (t : ℝ) (i : Fin (2 * k)) :
    {p | p ∉ curveBottom C ∪ curveTop C ∪ curveMap C ⁻¹' {H.puncture} ∧
      curveStrip C g p = 1 + t * Complex.I ∧ curveMap C p ∈ range (H.arc i)}.Subsingleton := by
  have mixed : ∀ (r : CayleyDisc.Surface) (b : ↥(x.1 ∩ y.1)),
      DiscFamily.mk none r ∉ curveBottom C ∪ curveTop C → C.param (CayleyDisc.val r) ≠ H.puncture →
      g (CayleyDisc.val r) = 1 + t * Complex.I → C.param (CayleyDisc.val r) ∈ range (H.arc i) →
      (b : H.Surface) ∈ range (H.arc i) → False := fun r b hP hne hv hu hb => by
    obtain ⟨l, hl, s, hs, e⟩ := exists_alpha_angle C hg hP (by rw [hv]; simp)
    rw [← e] at hne hu
    rcases C.exists_end_mem_arc hl (Ioo_subset_Icc_self hs) hne hu with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · have h1 := C.top_mem hm
      rw [y.2.2.2.2 i ⟨h1.1, h⟩ ⟨b.2.2, hb⟩] at h1
      exact h1.2 b.2.1
    · have h1 := C.bot_mem hm
      rw [x.2.2.2.2 i ⟨h1.1, h⟩ ⟨b.2.1, hb⟩] at h1
      exact h1.2 b.2.2
  rintro p ⟨hP, hv, hu⟩ p' ⟨hP', hv', hu'⟩
  obtain ⟨o, r, rfl⟩ := DiscFamily.exists_mk_eq p
  obtain ⟨o', r', rfl⟩ := DiscFamily.exists_mk_eq p'
  rw [mem_union, not_or] at hP hP'
  rcases o with - | b <;> rcases o' with - | b'
  · obtain ⟨l, hl, s, hs, e⟩ := exists_alpha_angle C hg hP.1 (by
      rw [show g (CayleyDisc.val r) = 1 + t * Complex.I from hv]; simp)
    obtain ⟨l', hl', s', hs', e'⟩ := exists_alpha_angle C hg hP'.1 (by
      rw [show g (CayleyDisc.val r') = 1 + t * Complex.I from hv']; simp)
    have hll : l = l' := by
      rcases C.east with ⟨hρ, -⟩ | ⟨-, -, -, h1, -, -⟩
      · have h1 := C.top_mem_arc hρ hl (Ioo_subset_Icc_self hs) (by rw [e]; exact hu)
        have h2 := C.top_mem_arc hρ hl' (Ioo_subset_Icc_self hs') (by rw [e']; exact hu')
        have := C.circlePoint_corner_inj (i := 2 * l + 1) (j := 2 * l' + 1) (by omega) (by omega)
          (C.injOn (circlePoint_mem _) (circlePoint_mem _)
            (y.2.2.2.2 i ⟨(C.top_mem hl).1, h1⟩ ⟨(C.top_mem hl').1, h2⟩))
        omega
      · omega
    subst hll
    obtain rfl : s = s' :=
      (hg.one_line l hl t).unique ⟨hs, by rw [e]; exact hv⟩ ⟨hs', by rw [e']; exact hv'⟩
    exact congrArg _ (CayleyDisc.val_injective (e.symm.trans e'))
  · exact (mixed r b' hP.1 hP.2 hv hu hu').elim
  · exact (mixed r' b hP'.1 hP'.2 hv' hu' hu).elim
  · obtain rfl : b = b' := Subtype.ext (x.2.2.2.2 i ⟨b.2.1, hu⟩ ⟨b'.2.1, hu'⟩)
    exact congrArg (DiscFamily.mk _) (TrivialStrip.injOn_strip one_ne_zero hP.1 hP'.1
      (hv.trans hv'.symm))

/-- The projection to the strip has degree `g`. -/
theorem exists_ncard_fibre : ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
    {p | p ∉ curveBottom C ∪ curveTop C ∧ curveStrip C g p = w}.ncard = H.genus := by
  obtain ⟨B, hB, hdeg⟩ := hg.degree
  refine ⟨B, hB, fun w hw hwB => ?_⟩
  have := (CurvePunctures.finite_generator x).inter_of_left y.1 |>.to_subtype
  choose z hz hzu using fun _ : ↥(x.1 ∩ y.1) =>
    TrivialStrip.existsUnique_strip (c := 1) one_ne_zero (Ioo_subset_Icc_self hw)
  set S₀ := CayleyDisc.val ⁻¹' {z | z ∈ ball (0 : ℂ) 1 ∧ g z = w}
  set h : ↥(x.1 ∩ y.1) → CurveSource x y := fun b => DiscFamily.mk (some b) (z b)
  have heq : {p | p ∉ curveBottom C ∪ curveTop C ∧ curveStrip C g p = w} =
      DiscFamily.mk none '' S₀ ∪ range h := by
    ext p
    obtain ⟨o, r, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | b
    · constructor
      · rintro ⟨hP, hv⟩
        rcases strip_cases C hg hP with ⟨hb, -⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩
        · exact .inl ⟨r, ⟨hb, hv⟩, rfl⟩
        · rw [show g (CayleyDisc.val r) = w from hv] at h'
          exact absurd h' hw.2.ne
        · rw [show g (CayleyDisc.val r) = w from hv] at h'
          exact absurd h' hw.1.ne'
      · rintro (⟨q, ⟨hq, hv⟩, e⟩ | ⟨b, e⟩)
        · obtain rfl : q = r := DiscFamily.mk_injective _ e
          refine ⟨fun hP => ?_, hv⟩
          obtain ⟨i, -, e⟩ := (mk_none_mem_ends C q).1 hP
          rw [← e, mem_ball_zero_iff, norm_circlePoint] at hq
          exact lt_irrefl _ hq
        · exact absurd (DiscFamily.mk_eq_mk.1 e).1 (Option.some_ne_none b)
    · constructor
      · rintro ⟨hP, hv⟩
        exact .inr ⟨b, congrArg _ (hzu b r ⟨hP, hv⟩).symm⟩
      · rintro (⟨q, -, e⟩ | ⟨b', e⟩)
        · exact absurd (DiscFamily.mk_eq_mk.1 e).1.symm (Option.some_ne_none b)
        · obtain ⟨e1, rfl⟩ := DiscFamily.mk_eq_mk.1 e
          exact ⟨(hz b').1, (hz b').2⟩
  have h0 : (DiscFamily.mk (none : Option ↥(x.1 ∩ y.1)) '' S₀).ncard = C.sides := by
    rw [ncard_image_of_injective _ (DiscFamily.mk_injective _), ← hdeg w hw hwB]
    exact ncard_preimage_of_injective_subset_range CayleyDisc.val_injective
      fun z hz => ⟨⟨z, ball_subset_closedBall hz.1⟩, rfl⟩
  have h1 : (range h).ncard = (x.1 ∩ y.1).ncard := by
    rw [ncard_range_of_injective fun a b e => Option.some_injective _ (DiscFamily.mk_eq_mk.1 e).1,
      Nat.card_coe_set_eq]
  have hfin0 : (DiscFamily.mk (none : Option ↥(x.1 ∩ y.1)) '' S₀).Finite :=
    finite_of_ncard_pos (by rw [h0]; exact C.sides_pos)
  have hm : (x.1 \ y.1).ncard = C.sides := by
    rw [← C.bot_eq, InjOn.ncard_image]
    · simp [← Finset.coe_range]
    · intro i hi j hj e
      rw [mem_Iio] at hi hj
      have := C.circlePoint_corner_inj (i := 2 * i) (j := 2 * j) (by omega) (by omega)
        (C.injOn (circlePoint_mem _) (circlePoint_mem _) e)
      omega
  rw [heq, ncard_union_eq ?_ hfin0 (finite_range h), h0, h1, ← hm, add_comm,
    ncard_inter_add_ncard_sdiff_eq_ncard _ _ (CurvePunctures.finite_generator x),
    CurveProjection.ncard_generator]
  rw [Set.disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨b, e⟩
  exact Option.some_ne_none b (DiscFamily.mk_eq_mk.1 e).1

/-- Inside, the disc is holomorphic and immersed for the structure of the surface. -/
theorem holomorphic_disc (hC : IsHolomorphic C) {J : H.StructureFamily}
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (J s a v : ℂ) = Complex.I * v)
    (b : Bool) :
    let s := {z : ℂ | 0 < z.im}
    let U := fun z : ℂ => C.param (CayleyDisc.val ((CayleyDisc.chart b).symm
      (EuclideanHalfSpace.ofComplex z)))
    let W := fun z : ℂ => g (CayleyDisc.val ((CayleyDisc.chart b).symm
      (EuclideanHalfSpace.ofComplex z)))
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) ∧
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ) : ℂ) ≠ 0 ∨ deriv W z ≠ 0) := by
  intro s U W
  obtain ⟨hGd, F, hFd, hFG⟩ := hC
  have hs : IsOpen s := isOpen_lt continuous_const Complex.continuous_im
  set T := CayleyDisc.invCayley b
  have hT : ∀ z ∈ s, CayleyDisc.val ((CayleyDisc.chart b).symm
      (EuclideanHalfSpace.ofComplex z)) = T z := fun z hz => by
    rw [CayleyDisc.val_chart_symm, EuclideanHalfSpace.toComplex_ofComplex (le_of_lt hz)]
  have hTb : MapsTo T s (ball 0 1) := fun z (hz : 0 < z.im) => by
    rw [mem_ball_zero_iff, CayleyDisc.norm_invCayley,
      div_lt_one (norm_pos_iff.2 (CayleyDisc.add_I_ne_zero hz.le)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  have hTd : ∀ z ∈ s, DifferentiableAt ℂ T z := fun z hz =>
    ((differentiableAt_id.sub_const Complex.I).const_mul (CayleyDisc.centre b)).div
      (differentiableAt_id.add_const Complex.I) (CayleyDisc.add_I_ne_zero (le_of_lt hz))
  have hTleft : ∀ z ∈ s, CayleyDisc.cayley b (T z) = z := fun z hz =>
    (CayleyDisc.cayley_invCayley (CayleyDisc.add_I_ne_zero (le_of_lt hz))).2
  have hU : ∀ z ∈ s, U =ᶠ[𝓝 z] C.param ∘ T := fun z hz => by
    filter_upwards [hs.mem_nhds hz] with w hw
    exact congrArg C.param (hT w hw)
  have hUd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (C.param ∘ T) s :=
    hGd.comp (fun z hz => (hTd z hz).mdifferentiableAt.mdifferentiableWithinAt) hTb
  have hU' : ∀ z ∈ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) U z := fun z hz =>
    (hUd.mdifferentiableAt (hs.mem_nhds hz)).congr_of_eventuallyEq (hU z hz)
  refine ⟨StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn hs
    fun z hz => (hU' z hz).mdifferentiableWithinAt, fun z hz => ?_, fun z hz => ?_⟩
  · have h : DifferentiableAt ℂ (g ∘ T) z :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hTb hz))).comp z (hTd z hz)
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hs.mem_nhds hz] with w hw
    exact congrArg g (hT w hw)
  · obtain ⟨hI, h1⟩ := mfderiv_real_of_mdifferentiableAt (hU' z hz)
    have hre : (W z).re ∈ Icc (0 : ℝ) 1 := by
      show (g _).re ∈ _
      rw [hT z hz]
      exact Ioo_subset_Icc_self (hg.re_mem _ (hTb hz))
    refine ⟨?_, .inl fun h0 => ?_⟩
    · exact hI.trans (hj _ hre _ _).symm
    · -- the inverse of the parametrisation undoes it
      have hFU : (fun w => CayleyDisc.cayley b (F (U w))) =ᶠ[𝓝 z] id := by
        filter_upwards [hs.mem_nhds hz] with w hw
        show CayleyDisc.cayley b (F (C.param _)) = w
        rw [hT w hw, hFG _ (hTb hw), hTleft w hw]
      have hFat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (U z) :=
        hFd.mdifferentiableAt (C.isOpen_image.mem_nhds
      ⟨_, hTb hz, (congrArg C.param (hT z hz)).symm⟩)
      have hcay : DifferentiableAt ℂ (CayleyDisc.cayley b) (F (U z)) := by
        have e : F (U z) = T z := by
          show F (C.param _) = _
          rw [hT z hz, hFG _ (hTb hz)]
        rw [e]
        refine ((differentiableAt_id.const_add (CayleyDisc.centre b)).const_mul Complex.I).div
          (differentiableAt_id.const_sub (CayleyDisc.centre b)) (sub_ne_zero.2 ?_)
        exact (CayleyDisc.cayley_invCayley (CayleyDisc.add_I_ne_zero (le_of_lt hz))).1.symm
      obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℂ] ℂ, M = mfderiv 𝓘(ℂ) 𝓘(ℂ) U z := ⟨_, rfl⟩
      obtain ⟨N, hN⟩ : ∃ N : ℂ →L[ℂ] ℂ,
          N = mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun a => CayleyDisc.cayley b (F a)) (U z) := ⟨_, rfl⟩
      have hNd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun a => CayleyDisc.cayley b (F a)) (U z) N :=
        hN ▸ (hcay.mdifferentiableAt.comp (U z) hFat).hasMFDerivAt
      have hcomp := (hNd.comp z (hM ▸ (hU' z hz).hasMFDerivAt :
        HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) U z M)).congr_of_eventuallyEq hFU.symm
      have hone : N (M 1) = (1 : ℂ) :=
        DFunLike.congr_fun (hcomp.mfderiv.symm.trans mfderiv_id : _ = ContinuousLinearMap.id ℂ ℂ)
          (1 : ℂ)
      have h0' : M 1 = 0 := by rw [hM]; exact h1.symm.trans h0
      rw [h0', map_zero] at hone
      exact zero_ne_one hone

/-- **A holomorphic cell is a curve** for the complex structure of the surface. -/
theorem exists_isCurve_of_isHolomorphic (hC : IsHolomorphic C)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {J : H.StructureFamily}
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (J s a v : ℂ) = Complex.I * v) :
    H.IsEmbeddedCurve J x y ρs (curveBottom C) (curveTop C) (curveMap C ⁻¹' {H.puncture})
      (curveMap C) (curveStrip C g) ∧ H.IsDomain (curveMap C) n := by
  classical
  have := (CurvePunctures.finite_generator x).inter_of_left y.1 |>.to_subtype
  have hgen : ∀ {a : H.Surface}, a ∈ x.1 ∪ y.1 → a ∈ H.alphaSet ∧ a ∈ H.betaSet ∧ a ≠ H.puncture :=
    fun {a} ha => ha.elim (fun h => ⟨(x.2.1 h).1.1, (x.2.1 h).2, (x.2.1 h).1.2⟩)
      fun h => ⟨(y.2.1 h).1.1, (y.2.1 h).2, (y.2.1 h).1.2⟩
  have hmem : ∀ q : CayleyDisc.Surface, CayleyDisc.val q ∈ closedBall (0 : ℂ) 1 := fun q =>
    mem_closedBall_zero_iff.2 (CayleyDisc.norm_val_le q)
  -- off the curves only the open disc is covered
  have hoff : ∀ p : CurveSource x y, curveMap C p ∉ H.alphaSet ∪ H.betaSet →
      ∃ q, p = DiscFamily.mk none q ∧ curveMap C p ∈ C.param '' ball 0 1 := fun p hp => by
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | b
    · refine ⟨q, rfl, ?_⟩
      rcases C.mem_edges_or_mem_disc (mem_image_of_mem _ (hmem q)) with h | h | h
      exacts [h, absurd (.inl (C.alphaEdges_spec.2 h)) hp, absurd (.inr (C.betaEdges_spec.2 h)) hp]
    · exact absurd (.inl (hgen (.inl b.2.1)).1) hp
  refine ⟨{
    source := ⟨inferInstance, inferInstance⟩
    punctures := ?_
    continuous := ⟨?_, ?_⟩
    holomorphic := ?_
    strip := ?_
    boundary := ?_
    eq_puncture_iff := fun q => Iff.rfl
    tendsto := ⟨?_, ?_⟩
    asymptotic := ⟨⟨?_, ?_⟩, ?_, ?_⟩
    branchedCover := ⟨?_, exists_ncard_fibre C hg⟩
    monotone := fun t =>
      ⟨existsUnique_beta C hg t, existsUnique_alpha C hg t, subsingleton_arc C hg t⟩
    avoids := ?_
    embedded := ?_
    nonempty_chords := ?_
    chords := ?_ }, hn, ∅, countable_empty, fun a ha => ?_⟩
  · -- punctures
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Set.Finite.subset ((((((finite_Iio (2 * C.sides)).image
        fun i => circlePoint (C.corner i)).union (finite_singleton
          (Function.invFunOn C.param (closedBall 0 1) H.puncture))).preimage
            CayleyDisc.val_injective.injOn).image (DiscFamily.mk none)).union (finite_iUnion
              fun b : ↥(x.1 ∩ y.1) => ((finite_singleton (CayleyDisc.pole true)).union
                (finite_singleton (CayleyDisc.pole false))).image (DiscFamily.mk (some b)))) ?_
      intro p hp
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · refine .inl ⟨q, ?_, rfl⟩
        rcases hp with hp | hp
        · exact .inl ((mk_none_mem_ends C q).1 hp)
        · refine .inr ?_
          rw [mem_singleton_iff, ← show C.param (CayleyDisc.val q) = H.puncture from hp,
            C.injOn.leftInvOn_invFunOn (hmem q)]
      · refine .inr (mem_iUnion.2 ⟨b, q, ?_, rfl⟩)
        rcases hp with hp | hp
        · exact hp
        · exact absurd hp (hgen (.inl b.2.1)).2.2
    · intro p hp
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rw [DiscFamily.mem_boundary_iff]
      rcases o with - | b <;> rcases hp with hp | hp
      · obtain ⟨i, -, e⟩ := (mk_none_mem_ends C q).1 hp
        rw [← e, norm_circlePoint]
      · obtain ⟨-, t, -, e, -⟩ := C.exists_of_param_eq_puncture (hmem q) hp
        rw [e, norm_circlePoint]
      · rcases hp with hp | hp <;> (rw [show q = _ from hp]; exact CayleyDisc.norm_centre _)
      · exact absurd hp (hgen (.inl b.2.1)).2.2
    · rw [Set.disjoint_left]
      intro p hp hp'
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := hp
        obtain ⟨j, hj, e'⟩ := hp'
        rw [mem_Iio] at hi hj
        have := C.circlePoint_corner_inj (i := 2 * i) (j := 2 * j + 1) (by omega) (by omega)
          (e.trans e'.symm)
        omega
      · have := congrArg CayleyDisc.val ((show q = _ from hp).symm.trans (show q = _ from hp'))
        norm_num [CayleyDisc.val_pole, CayleyDisc.centre] at this
    · rw [Set.disjoint_left]
      intro p hp hp'
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := (mk_none_mem_ends C q).1 hp
        rw [mem_Iio] at hi
        have h : C.param (circlePoint (C.corner i)) = H.puncture := by
          rw [show circlePoint (C.corner i) = CayleyDisc.val q from e]; exact hp'
        rcases C.corner_mem (j := i) hi.le with hh | hh
        exacts [(hgen (.inl hh.1)).2.2 h, (hgen (.inr hh.1)).2.2 h]
      · exact (hgen (.inl b.2.1)).2.2 hp'
  · -- continuity of the map to the surface
    refine DiscFamily.continuous_iff.2 fun o => ?_
    rcases o with - | b
    · exact C.continuousOn.comp_continuous CayleyDisc.continuous_val hmem
    · exact continuous_const
  · refine DiscFamily.continuousOn_of_forall fun o => ?_
    rcases o with - | b
    · exact hg.continuousOn.comp CayleyDisc.continuous_val.continuousOn
        fun q hq => ⟨hmem q, fun h => hq ((mk_none_mem_ends C q).2 h)⟩
    · exact TrivialStrip.continuousOn_strip 1
  · -- holomorphy
    intro e he
    obtain ⟨o, b, rfl⟩ := DiscFamily.exists_chart he
    rcases o with - | a
    · obtain ⟨h1, h2, h3⟩ := holomorphic_disc C hg hC hj b
      exact ⟨h1.mono fun z hz => hz.1, h2.mono fun z hz => hz.1, fun z hz => h3 z hz.1⟩
    · intro s U W
      refine ⟨contMDiffOn_const (c := (a : H.Surface)),
        fun z hz => (TrivialStrip.holomorphic_strip_one b hz.1).1.differentiableWithinAt,
        fun z hz => ⟨?_, .inr (TrivialStrip.holomorphic_strip_one b hz.1).2⟩⟩
      have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = 0 := mfderiv_const
      rw [h0]
      show (0 : ℂ) = _
      exact (map_zero _).symm
  · -- over the strip
    intro p hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rcases o with - | b
    · show (g (CayleyDisc.val q)).re ∈ _
      rcases strip_cases C hg hp with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      exacts [Ioo_subset_Icc_self h, by rw [h]; exact right_mem_Icc.2 zero_le_one,
        by rw [h]; exact left_mem_Icc.2 zero_le_one]
    · exact TrivialStrip.strip_re_mem 1 q
  · -- boundary
    rintro p ⟨hb, hp⟩
    rw [mem_union, not_or] at hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [DiscFamily.mem_boundary_iff] at hb
    rcases o with - | b
    · rcases strip_cases C hg hp.1 with ⟨h, -⟩ | ⟨-, h, i, hi, s, hs, e⟩ |
        ⟨-, h, i, hi, s, hs, e⟩
      · exact absurd hb (mem_ball_zero_iff.1 h).ne
      · exact .inl ⟨h, show C.param _ ∈ _ from e ▸ C.alpha_arc i hi s (Ioo_subset_Icc_self hs)⟩
      · exact .inr ⟨h, show C.param _ ∈ _ from e ▸ C.beta_arc i hi s (Ioo_subset_Icc_self hs)⟩
    · exact (TrivialStrip.strip_boundary 1 ((CayleyDisc.mem_boundary_iff q).2 hb)).imp
        (fun h => ⟨h, (hgen (.inl b.2.1)).1⟩) fun h => ⟨h, (hgen (.inl b.2.1)).2.1⟩
  · -- the ends
    intro p hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    rcases o with - | b
    · obtain ⟨i, hi, e⟩ := hp
      refine (hg.tendsto_bot i hi).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (CayleyDisc.continuous_val.tendsto' q _ e.symm).mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with r hr
        exact ⟨hmem r, fun h => hr (CayleyDisc.val_injective (h.trans e))⟩
    · exact (TrivialStrip.tendsto_strip one_pos).1 q hp
  · intro p hp
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    rcases o with - | b
    · obtain ⟨i, hi, e⟩ := hp
      refine (hg.tendsto_top i hi).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (CayleyDisc.continuous_val.tendsto' q _ e.symm).mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with r hr
        exact ⟨hmem r, fun h => hr (CayleyDisc.val_injective (h.trans e))⟩
    · exact (TrivialStrip.tendsto_strip one_pos).2 q hp
  · -- the generator at minus infinity
    intro p hp p' hp' e
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨o', q', rfl⟩ := DiscFamily.exists_mk_eq p'
    rcases o with - | b <;> rcases o' with - | b'
    · rw [CayleyDisc.val_injective (C.injOn (hmem q) (hmem q') e)]
    · exact absurd (show (b' : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q, e⟩)
        (C.common b' b'.2)
    · exact absurd (show (b : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q', e.symm⟩)
        (C.common b b.2)
    · obtain rfl : b = b' := Subtype.ext e
      rw [show q = q' from (show q = _ from hp).trans (show q' = _ from hp').symm]
  · ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := hp
        exact ((show C.param (CayleyDisc.val q) ∈ x.1 \ y.1 from
          (show circlePoint (C.corner (2 * i)) = CayleyDisc.val q from e) ▸
            C.bot_mem (le_of_lt hi))).1
      · exact b.2.1
    · intro ha
      by_cases hay : a ∈ y.1
      · exact ⟨DiscFamily.mk (some ⟨a, ha, hay⟩) (CayleyDisc.pole true), rfl, rfl⟩
      · obtain ⟨i, hi, e⟩ := C.bot_eq.ge (show a ∈ x.1 \ y.1 from ⟨ha, hay⟩)
        exact ⟨DiscFamily.mk none ⟨_, circlePoint_mem _⟩, ⟨i, hi, rfl⟩, e⟩
  · -- the generator at plus infinity
    intro p hp p' hp' e
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨o', q', rfl⟩ := DiscFamily.exists_mk_eq p'
    rcases o with - | b <;> rcases o' with - | b'
    · rw [CayleyDisc.val_injective (C.injOn (hmem q) (hmem q') e)]
    · exact absurd (show (b' : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q, e⟩)
        (C.common b' b'.2)
    · exact absurd (show (b : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q', e.symm⟩)
        (C.common b b.2)
    · obtain rfl : b = b' := Subtype.ext e
      rw [show q = q' from (show q = _ from hp).trans (show q' = _ from hp').symm]
  · ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · obtain ⟨i, hi, e⟩ := hp
        exact ((show C.param (CayleyDisc.val q) ∈ y.1 \ x.1 from
          (show circlePoint (C.corner (2 * i + 1)) = CayleyDisc.val q from e) ▸ C.top_mem hi)).1
      · exact b.2.2
    · intro ha
      by_cases hax : a ∈ x.1
      · exact ⟨DiscFamily.mk (some ⟨a, hax, ha⟩) (CayleyDisc.pole false), rfl, rfl⟩
      · obtain ⟨i, hi, e⟩ := C.top_eq.ge (show a ∈ y.1 \ x.1 from ⟨ha, hax⟩)
        exact ⟨DiscFamily.mk none ⟨_, circlePoint_mem _⟩, ⟨i, hi, rfl⟩, e⟩
  · -- every component has an end
    intro p
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [DiscFamily.connectedComponent_mk]
    rcases o with - | b
    · exact ⟨DiscFamily.mk none ⟨_, circlePoint_mem _⟩, mem_range_self _, 0,
        mem_Iio.2 C.sides_pos, rfl⟩
    · exact ⟨DiscFamily.mk (some b) (CayleyDisc.pole true), mem_range_self _, rfl⟩
  · -- the region of the basepoint
    intro p hp
    obtain ⟨a, ha, hc⟩ := mem_iUnion₂.1 hp
    have hoa : a ∈ (H.alphaSet ∪ H.betaSet)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hc⟩
    have hou : curveMap C p ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hc
    obtain ⟨q, -, hd⟩ := hoff p hou
    have h1 := (C.eq_one_iff hou).2 hd
    rw [hn a hoa _ hc, C.baseRay a ha] at h1
    exact zero_ne_one h1
  · -- embedded
    intro p hp p' hp' e
    rw [mem_compl_iff, mem_union, not_or] at hp hp'
    obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨o', q', rfl⟩ := DiscFamily.exists_mk_eq p'
    have e1 := congrArg Prod.fst e
    rcases o with - | b <;> rcases o' with - | b'
    · rw [CayleyDisc.val_injective (C.injOn (hmem q) (hmem q') e1)]
    · exact absurd (show (b' : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q, e1⟩)
        (C.common b' b'.2)
    · exact absurd (show (b : H.Surface) ∈ C.param '' closedBall 0 1 from ⟨_, hmem q', e1.symm⟩)
        (C.common b b.2)
    · obtain rfl : b = b' := Subtype.ext e1
      exact congrArg (DiscFamily.mk _) (TrivialStrip.injOn_strip one_ne_zero hp.1 hp'.1
        (congrArg Prod.snd e))
  · -- no set of chords is empty
    intro ρ hρ
    rcases C.chords_eq with h | ⟨c, -, h⟩
    · simp [h] at hρ
    · rw [h, List.mem_singleton] at hρ
      simp [hρ]
  · -- the chord
    rcases C.east with ⟨rfl, hno⟩ | ⟨c, hc, rfl, h1, ⟨t, ht, he⟩, r, hr, hsec⟩
    · have hE : ∀ p, p ∉ curveMap C ⁻¹' {H.puncture} := fun p hp => by
        obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
        rcases o with - | b
        · exact hno ⟨_, hmem q, hp⟩
        · exact (hgen (.inl b.2.1)).2.2 hp
      exact ⟨fun i => i.elim0, fun p => absurd p.2 (hE p), fun i => i.elim0,
        ⟨fun p => absurd p.2 (hE p), fun p => absurd p.2 (hE p), fun l => l.1.elim0⟩,
        fun p => absurd p.2 (hE p)⟩
    set q₀ : CayleyDisc.Surface := ⟨circlePoint t, circlePoint_mem t⟩
    have hE : ∀ p, p ∈ curveMap C ⁻¹' {H.puncture} → p = DiscFamily.mk none q₀ := fun p hp => by
      obtain ⟨o, q, rfl⟩ := DiscFamily.exists_mk_eq p
      rcases o with - | b
      · exact congrArg _ (CayleyDisc.val_injective
          (C.injOn (hmem q) (circlePoint_mem t)
        ((show C.param _ = H.puncture from hp).trans he.symm)))
      · exact absurd hp (hgen (.inl b.2.1)).2.2
    have hg1 : (g (circlePoint t)).re = 1 := hg.re_one 0 C.sides_pos t ht
    obtain ⟨U, hU, θ, hθc, hθ, hθat⟩ := C.exists_chord_angle hc hr hsec (q₀ := q₀) he
    have hsub : Subsingleton (Fin [({c} : Finset (Fin (4 * k) × Fin (4 * k)))].length) :=
      Fin.subsingleton_iff_le_one.2 le_rfl
    refine ⟨fun _ => (g (circlePoint t)).im, fun _ => (⟨0, Nat.one_pos⟩, c),
      Subsingleton.strictMono _, ⟨fun p _ => by simp, fun a _ b _ _ =>
        Subtype.ext ((hE _ a.2).trans (hE _ b.2).symm),
        fun l hl => ⟨⟨DiscFamily.mk none q₀, he⟩, trivial, ?_⟩⟩, fun p => ⟨?_, hc, ?_⟩⟩
    · obtain ⟨i, c'⟩ := l
      obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      exact Prod.ext rfl (Finset.mem_singleton.1 hl).symm
    · rw [hE _ p.2]
      show g (circlePoint t) = _
      apply Complex.ext <;> simp [hg1]
    rw [hE _ p.2]
    refine ⟨DiscFamily.mk none '' U, (DiscFamily.isOpenEmbedding_mk _).isOpenMap.image_mem_nhds hU,
      fun p => θ p.2, ?_, ?_, fun U' hU' a ha => ?_⟩
    · refine DiscFamily.continuousOn_of_forall fun o => ?_
      rcases o with - | b
      · refine hθc.mono ?_
        rintro q ⟨⟨q', hq', e⟩, hne⟩
        obtain rfl : q' = q := DiscFamily.mk_injective _ e
        exact ⟨hq', fun e' => hne (by rw [show q' = q₀ from e']; rfl)⟩
      · intro q hq
        obtain ⟨⟨q', -, e⟩, -⟩ := hq
        exact absurd (DiscFamily.mk_eq_mk.1 e).1.symm (Option.some_ne_none b)
    · rintro _ ⟨⟨q, hq, rfl⟩, hne⟩
      exact hθ q ⟨hq, fun e => hne (by rw [show q = q₀ from e]; rfl)⟩
    · obtain ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, hn1, hqa⟩ := hθat _
        ((DiscFamily.isOpenEmbedding_mk none).continuous.continuousAt.preimage_mem_nhds hU') a ha
      exact ⟨DiscFamily.mk none q, ⟨⟨⟨hq1, mem_image_of_mem _ hq2⟩,
        (DiscFamily.mem_boundary_iff _ q).2 hn1⟩,
        fun e => hq3 (DiscFamily.mk_injective _ e)⟩, hqa⟩
  · -- the domain
    have ha' : a ∉ H.alphaSet ∪ H.betaSet := fun h => ha (.inl h)
    rw [C.domain_eq a ha', indicator_apply]
    split_ifs with hd
    · obtain ⟨z, hz, rfl⟩ := hd
      rw [show curveMap C ⁻¹' {C.param z} =
        {DiscFamily.mk none ⟨z, ball_subset_closedBall hz⟩} from ?_, ncard_singleton]
      · rfl
      ext p
      refine ⟨fun hp => ?_, fun hp => by rw [hp]; rfl⟩
      obtain ⟨q, rfl, -⟩ := hoff p (by rw [show curveMap C p = C.param z from hp]; exact ha')
      exact congrArg _ (CayleyDisc.val_injective (C.injOn (hmem q) (ball_subset_closedBall hz)
        (show C.param (CayleyDisc.val q) = C.param z from hp)))
    · rw [show curveMap C ⁻¹' {a} = ∅ from eq_empty_of_forall_notMem fun p hp => hd ?_]
      · simp
      obtain ⟨q, -, hq⟩ := hoff p (by rw [show curveMap C p = a from hp]; exact ha')
      rwa [show curveMap C p = a from hp] at hq

omit hg in
include C in
/-- **Every cell carries a curve.**  For the constant path of the complex structure of the surface
a cell with the corners of a positive domain is the domain of a curve. -/
theorem exists_isCurve (hn : Boundedness.IsPositiveDomain H x y n) {V : Set H.Surface}
    {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (J s a v : ℂ) = Complex.I * v) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v ∧ H.IsDomain u n := by
  rcases exists_isHolomorphic C with ⟨C', hC'⟩ | ⟨C', hC'⟩
  · obtain ⟨g, hg⟩ := EdgeCover.exists_isEdgeCover C'.sides_eq C'.corner_lt C'.corner_last
    exact ⟨_, _, _, _, _, _, _, _, exists_isCurve_of_isHolomorphic C' hg hC' hn.eq_on_regions hj⟩
  · -- the curve in the other direction would give the domain the opposite corners
    exfalso
    obtain ⟨g, hg⟩ := EdgeCover.exists_isEdgeCover C'.sides_eq C'.corner_lt C'.corner_last
    obtain ⟨hcurve, hdom⟩ := exists_isCurve_of_isHolomorphic C' hg hC' hn.eq_on_regions hj
    obtain ⟨hax, hay⟩ := C.bot_mem (Nat.zero_le _)
    set a := C.param (circlePoint (C.corner (2 * 0)))
    have hab : a ∈ H.alphaSet ∩ H.betaSet := ⟨(x.2.1 hax).1.1, (x.2.1 hax).2⟩
    obtain ⟨Ψ, hΨ, haxΨ, he⟩ := hn.corners a hab
    obtain ⟨Ψ', hΨ', haxΨ', he'⟩ :=
      (Boundedness.isPositiveDomain_of_isCurve hcurve hJ hdom).corners a hab
    rw [← FloerAnalysis.CornerChart.alternatingSum_eq_of_isStraightening hn.eq_on_regions
      one_ne_zero one_ne_zero hΨ hΨ' haxΨ haxΨ', he] at he'
    simp [hax, hay] at he'


end FurtherProofs.BorderedCells
