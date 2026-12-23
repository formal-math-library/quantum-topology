/-
The points of a Kirby tangle after a handle slide.
-/
import Canon.Lemmas.Kirby.DiskValue.BlackboardPoints
import Canon.Lemmas.Kirby.DiskValue.SlideBoxes
import Canon.Lemmas.Kirby.DiskValue.Uniqueness
import Canon.Lemmas.Kirby.EmbeddedTangle.StripSlide
import Canon.Lemmas.FurtherNotions.KirbyCable.Cabling

/-!
# The points of a Kirby tangle after a handle slide

A component of a Kirby tangle slides over a closed one.  The diagram of the new Kirby tangle arises
from that of the old one: in long boxes along the closed component and in the windows of the disks
there is a parallel of it, and in the window in the box of the slide two strands turn back.

## Main results

* `Kirby.DiskValue.framedPoints_eq_of_slide`: this diagram draws the new Kirby tangle.
-/

open CategoryTheory Set Filter TangleB
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.KirbyCable FurtherNotions.KirbyPlug FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

section Window

variable {c d r s h : ℝ}

/-- The points of the window in the box of a slide. -/
theorem toCube_mem_slideWindow_iff (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) {p : ℝ × ℝ × ℝ} :
    toCube p ∈ slideWindow c d r s h '' Icc 0 1 ↔
      p.1 ∈ Icc (c - 15 / 4 * r) (c + 7 / 4 * r) ∧ |p.2.1| ≤ s / 2 ∧ |p.2.2 - d| ≤ 3 / 2 * h := by
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := coord_mem_Icc hq
    simp only [slideWindow, toCube, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    rw [abs_le, abs_le, ← e2, ← e3]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [abs_le] at h3 h4
    have h5 : 0 ≤ (1 - p.2.1 / (s / 2)) / 2 := by
      have := (div_le_one (half_pos hs)).2 h3.2
      linarith
    have h6 : (1 - p.2.1 / (s / 2)) / 2 ≤ 1 := by
      have := (le_div_iff₀ (half_pos hs)).2 (by linarith [h3.1] : -1 * (s / 2) ≤ p.2.1)
      linarith
    refine ⟨((1 - p.2.1 / (s / 2)) / 2, (p.1 - (c - 15 / 4 * r)) / (11 / 2 * r),
      (p.2.2 - (d - 3 / 2 * h)) / (3 * h)), ⟨⟨h5, ?_, ?_⟩, h6, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_nonneg (by linarith) (by positivity)
    · exact (div_le_one (by positivity)).2 (by linarith)
    · exact (div_le_one (by positivity)).2 (by linarith)
    · simp only [slideWindow, toCube, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end Window

section Points

variable {c d r s h ε : ℝ} {U K K' K₀ : Set (ℝ × ℝ × ℝ)} {a : ℝ → ℝ × ℝ × ℝ}

/-- Outside the window the new Kirby tangle consists of the old one and of the parallel `a`. -/
theorem mem_iff_of_slide_of_notMem (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hU : U = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h}) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (haT : Function.Periodic a 4)
    (haU : ∀ t ∈ Icc (-1 : ℝ) 1, a t = (c + (2 * ε - 3) * r, 0, d + 2 * h * t))
    (haU' : ∀ t ∈ Icc (1 : ℝ) 3, a t ∉ U)
    (hKU : K ∩ U = {q ∈ U | (q.1 = c - 3 * r ∨ q.1 = c + r) ∧ q.2.1 = 0})
    (hK' : K' = (K ∪ range a) \ U ∪ {q ∈ U | q.2.1 = 0 ∧ (q.1 = c - 3 * r ∨
      h ≤ |q.2.2 - d| ∧ (q.1 = c - 3 * r + 2 * r * ε ∨ q.1 = c + r) ∨
        ((q.1 - (c - r + r * ε)) / (r * (2 - ε)), 2 * (q.2.2 - d) / h) ∈ CubeTangle.turns)})
    {p : ℝ × ℝ × ℝ} (hp : toCube p ∉ slideWindow c d r s h '' Icc 0 1) :
    p ∈ K' ↔ p ∈ K ∨ p ∈ range a := by
  by_cases hpU : p ∈ U
  · have h0 : p ∈ K' ↔ p.2.1 = 0 ∧ (p.1 = c - 3 * r ∨
      h ≤ |p.2.2 - d| ∧ (p.1 = c - 3 * r + 2 * r * ε ∨ p.1 = c + r) ∨
        ((p.1 - (c - r + r * ε)) / (r * (2 - ε)), 2 * (p.2.2 - d) / h) ∈ CubeTangle.turns) := by
      rw [hK']
      simp [hpU]
    have h1 : p ∈ K ↔ (p.1 = c - 3 * r ∨ p.1 = c + r) ∧ p.2.1 = 0 := by
      have := Set.ext_iff.1 hKU p
      simpa [hpU] using this
    have hpz : |p.2.2 - d| < 2 * h := (hU.le hpU).2.2
    have h2 : p ∈ range a ↔ p.1 = c - 3 * r + 2 * r * ε ∧ p.2.1 = 0 := by
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨t', ht, e⟩ := haT.exists_mem_Ico (by norm_num) t (-1)
        rw [e] at hpU ⊢
        rcases le_total t' 1 with h3 | h3
        · rw [haU t' ⟨ht.1, h3⟩]
          exact ⟨by ring, rfl⟩
        · exact absurd hpU (haU' t' ⟨h3, by linarith [ht.2]⟩)
      · rintro ⟨h3, h4⟩
        rw [abs_lt] at hpz
        refine ⟨(p.2.2 - d) / (2 * h), ?_⟩
        rw [haU _ ⟨(le_div_iff₀ (by positivity)).2 (by linarith),
          (div_le_one (by positivity)).2 (by linarith)⟩]
        refine Prod.ext ?_ (Prod.ext h4.symm ?_)
        · rw [h3]
          ring
        · field_simp
          ring
    have hrε : 0 < r * ε ∧ r * ε < r := ⟨mul_pos hr hε.1, mul_lt_of_lt_one_right hr hε.2⟩
    have h3 : p.1 ∈ Icc (c - 15 / 4 * r) (c + 7 / 4 * r) → p.2.1 = 0 → h ≤ |p.2.2 - d| :=
      fun h3 h4 => by
        by_contra! h5
        refine hp ((toCube_mem_slideWindow_iff hr hs hh).2 ⟨h3, ?_, by linarith⟩)
        rw [h4, abs_zero]
        positivity
    rw [h0, h1, h2]
    constructor
    · rintro ⟨h4, h5 | ⟨-, h5 | h5⟩ | h5⟩
      · exact Or.inl ⟨Or.inl h5, h4⟩
      · exact Or.inr ⟨h5, h4⟩
      · exact Or.inl ⟨Or.inr h5, h4⟩
      · obtain ⟨⟨h6, h7⟩, h8, -⟩ := CubeTangle.mem_Icc_of_mem_turns h5
        have hw : 0 < r * (2 - ε) := mul_pos hr (by linarith [hε.2])
        rw [le_div_iff₀ hw] at h6
        rw [div_le_one hw] at h7
        rw [abs_div, abs_mul, abs_of_pos hh, abs_two, div_le_iff₀ hh] at h8
        refine absurd ((toCube_mem_slideWindow_iff hr hs hh).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩) hp
        · linarith
        · linarith
        · rw [h4, abs_zero]
          positivity
        · linarith
    · rintro (⟨h5 | h5, h4⟩ | ⟨h5, h4⟩)
      · exact ⟨h4, Or.inl h5⟩
      · exact ⟨h4, Or.inr (Or.inl ⟨h3 ⟨by linarith, by linarith⟩ h4, Or.inr h5⟩)⟩
      · exact ⟨h4, Or.inr (Or.inl ⟨h3 ⟨by linarith, by linarith⟩ h4, Or.inl h5⟩)⟩
  · rw [hK']
    simp [hpU]

/-- In the window the new Kirby tangle is `K₀`. -/
theorem mem_iff_of_slide_of_mem (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hU : U = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h}) {S : Set (ℝ × ℝ × ℝ)}
    (hK' : K' = S \ U ∪ {q ∈ U | q.2.1 = 0 ∧ (q.1 = c - 3 * r ∨
      h ≤ |q.2.2 - d| ∧ (q.1 = c - 3 * r + 2 * r * ε ∨ q.1 = c + r) ∨
        ((q.1 - (c - r + r * ε)) / (r * (2 - ε)), 2 * (q.2.2 - d) / h) ∈ CubeTangle.turns)})
    (hK₀ : K₀ = {p | p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1 ∧ (p.1 = 3 / 22 ∨
        1 / 3 ≤ |p.2.2 - 1 / 2| ∧ (p.1 = 3 / 22 + 4 / 11 * ε ∨ p.1 = 19 / 22) ∨
          ((p.1 - (3 / 22 + 4 / 11 * ε + 19 / 22) / 2) / ((19 / 22 - (3 / 22 + 4 / 11 * ε)) / 2),
            6 * (p.2.2 - 1 / 2)) ∈ CubeTangle.turns)})
    {q : ℝ × ℝ × ℝ} (hq : toCube q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    (c - 15 / 4 * r + 11 / 2 * r * q.1, s / 2 * q.2.1, d + 3 * h * (q.2.2 - 1 / 2)) ∈ K' ↔
      q ∈ K₀ := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := coord_mem_Icc hq
  simp only [toCube] at h1 h2 h3 h4 h5 h6
  have h0 : (c - 15 / 4 * r + 11 / 2 * r * q.1, s / 2 * q.2.1,
      d + 3 * h * (q.2.2 - 1 / 2)) ∈ U := by
    rw [hU]
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> dsimp only <;> nlinarith
  have e1 : ∀ x y : ℝ, x = c - 15 / 4 * r + 11 / 2 * r * y →
      (c - 15 / 4 * r + 11 / 2 * r * q.1 = x ↔ q.1 = y) := fun x y e => by
    rw [e, add_right_inj, mul_right_inj' (by positivity)]
  have e2 : |d + 3 * h * (q.2.2 - 1 / 2) - d| = 3 * h * |q.2.2 - 1 / 2| := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
  rw [hK', hK₀]
  simp only [mem_union, Set.mem_sdiff, h0, not_true_eq_false, and_false, false_or, mem_ofPred_eq,
    true_and, mem_Icc, h5, h6, and_self, e2]
  refine and_congr ?_ (or_congr (e1 _ _ (by ring)) (or_congr (and_congr ?_
    (or_congr (e1 _ _ (by ring)) (e1 _ _ (by ring)))) (iff_of_eq (congrArg (· ∈ _) ?_))))
  · rw [mul_eq_zero, or_iff_right (by positivity)]
  · constructor <;> intro <;> nlinarith
  · refine Prod.ext ?_ ?_
    · rw [show c - 15 / 4 * r + 11 / 2 * r * q.1 - (c - r + r * ε) =
        11 / 2 * r * (q.1 - (3 / 22 + 4 / 11 * ε + 19 / 22) / 2) by ring, show r * (2 - ε) =
          11 / 2 * r * ((19 / 22 - (3 / 22 + 4 / 11 * ε)) / 2) by ring,
        mul_div_mul_left _ _ (by positivity)]
    · field_simp
      ring

end Points

section Boxes

variable {ι : Type*} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {n : ℕ} {i : Fin (n + 1) → ι} {dir : Fin (n + 1) → Bool}
  {y μ : Fin (n + 1) → ℝ} {β : ι → ℝ} {ψ : Fin (n + 1) → ℝ → ℝ} {L : Set (ℝ × ℝ × ℝ)} {ε : ℝ}
  {θ : Fin (n + 1) → ℝ → ℝ}

/-- A point of the closed curve or of its parallel lies in the middle of a box or at a crossing. -/
theorem IsBoxed.exists_eq (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ) (hGi : Function.Injective G)
    (s : ℝ) {u : ℝ} (hu : u ∈ Icc 0 ε) :
    (∃ k, ∃ z ∈ Ioo (1 / 3 : ℝ) (2 / 3), A (s, u, 0) = A (θ k z, u, 0)) ∨
      ∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), A (s, u, 0) = A (ψ j v, u, 0) := by
  obtain ⟨k, z, hz, h⟩ | ⟨j, v, hv, h⟩ := hb.exists_time s
  · by_cases hz' : z ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · exact Or.inl ⟨k, z, hz', h _⟩
    obtain ⟨e, he⟩ : ∃ e, outward (!e) * (z - level e) ∈ Icc (0 : ℝ) (1 / 3) := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz'
      obtain h1 | h1 := hz'
      · refine ⟨false, ?_⟩
        simp only [outward, level, Bool.not_false, if_true, Bool.false_eq_true, if_false]
        constructor <;> linarith [hz.1]
      · refine ⟨true, ?_⟩
        simp only [outward, level, Bool.not_true, if_true, Bool.false_eq_true, if_false]
        constructor <;> linarith [hz.2]
    have hε := hb.pos
    have hu' : u / (2 * ε) ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨div_nonneg hu.1 (by positivity), (div_le_iff₀ (by positivity)).2 (by linarith [hu.2])⟩
    have hq : ((1 / 2 : ℝ), 3 / 4 - u / (2 * ε), z) ∈ endPart e := by
      refine ⟨⟨⟨?_, ?_, hz.1⟩, ?_, ?_, hz.2⟩, he.2⟩
      · norm_num
      · exact (by linarith [hu'.2] : (0 : ℝ) ≤ 3 / 4 - u / (2 * ε))
      · norm_num
      · exact (by linarith [hu'.1] : 3 / 4 - u / (2 * ε) ≤ (1 : ℝ))
    have h2 := (hb.eventuallyEq (k, e) _ hq).eq_of_nhds
    have h3 : 2 * ε * (3 / 4 - (3 / 4 - u / (2 * ε))) = u := by
      field_simp
      ring
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, sideChart_endMap, tubeCoord,
      h3, sub_self, mul_zero] at h2
    have hv : outward e * (2 / 9 + 5 / 6 * (outward (!e) * (z - level e))) ∈
        Icc (-1 / 2 : ℝ) (1 / 2) := by
      generalize outward (!e) * (z - level e) = t at he
      cases e <;> simp only [outward, if_true, Bool.false_eq_true, if_false] <;> constructor <;>
        linarith [he.1, he.2]
    exact Or.inr ⟨crossingAt (k, e), _, hv, (h _).trans (hGi (h2.trans (hb.crossing _ _ hv _ _
      (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by simpa using hε.le)).symm))⟩
  · exact Or.inr ⟨j, v, hv, h _⟩

variable {N : ℕ}

/-- In the middle of a box the curve and its parallel are the two vertical ribbons. -/
theorem mem_framedPoints_armMiddle {θ : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    (hθ : Differentiable ℝ θ) {z u c : ℝ} (hθ' : deriv θ z ≠ 0) (hε : 0 < ε)
    (hz : z ∈ Ioo (1 / 3 : ℝ) (2 / 3)) (hu : u = 0 ∨ u = ε) :
    (f (θ z, u, 0), fderiv ℝ f (θ z, u, 0) (c, 0, 1)) ∈
      framedPoints ((armMiddle N).map (f ∘ tubeCoord θ ε)) := by
  rw [framedPoints_map]
  obtain ⟨e, he⟩ : ∃ e : Fin 2, u = 2 * ε * (3 / 4 - ![1 / 4, 3 / 4] e) := by
    obtain rfl | rfl := hu
    · exact ⟨1, by simp⟩
    · refine ⟨0, ?_⟩
      simp only [Matrix.cons_val_zero]
      ring
  have h1 : tubeCoord θ ε (1 / 2, ![1 / 4, 3 / 4] e, z) = (θ z, u, 0) :=
    Prod.ext rfl (Prod.ext he.symm (by simp [tubeCoord]))
  have h2 : deriv (fun z : ℝ => ((1 / 2 : ℝ), (![1 / 4, 3 / 4] e : ℝ), z)) z = (0, 0, 1) :=
    ((hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id z))).deriv
  have h := hasFDerivAt_id (𝕜 := ℝ) ((1 / 2 : ℝ), (![1 / 4, 3 / 4] e : ℝ), z)
  have h3 : HasFDerivAt (tubeCoord θ ε) _ (1 / 2, ![1 / 4, 3 / 4] e, z) :=
    ((hθ z).hasDerivAt.comp_hasFDerivAt _ h.snd.snd).prodMk
      (((h.snd.fst.const_sub (3 / 4)).const_mul (2 * ε)).prodMk
        ((h.fst.sub_const (1 / 2)).const_mul ε))
  refine ⟨((1 / 2, ![1 / 4, 3 / 4] e, z), (ε⁻¹, 0, c / deriv θ z)), ⟨_, (le_iSup (fun i =>
    lineFigure (![1 / 4, 3 / 4] i) (strands 1 : KirbyFeet N) (![false, true] i)
      (Ioo (1 / 3) (2 / 3))) e).1 ⟨z, hz, 1, one_pos, ε⁻¹, inv_pos.2 hε, c / deriv θ z, rfl⟩, ?_⟩,
    Prod.ext (congrArg f h1) ?_⟩
  · rw [h2]
    simp
  · dsimp only
    rw [fderiv_comp _ (hf _) h3.differentiableAt, ContinuousLinearMap.comp_apply, h3.fderiv, h1]
    congr 1
    simp [hε.ne', mul_div_cancel₀ _ hθ']

/-- The points of the two ribbons. -/
theorem exists_eq_of_mem_armMiddle {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ}
    (hq : q ∈ framedPoints ((armMiddle N).map f)) :
    ∃ x : ℝ × ℝ × ℝ, x.1 = 1 / 2 ∧ (x.2.1 = 3 / 4 ∨ x.2.1 = 1 / 4) ∧ x.2.2 ∈ Ioo (1 / 3) (2 / 3) ∧
      q.1 = f x := by
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hq
  rw [armMiddle, Prod.fst_iSup] at hz
  obtain ⟨e, t, ht, -, -, -, -, -, rfl⟩ := mem_iUnion.1 hz
  refine ⟨_, rfl, ?_, ht, rfl⟩
  fin_cases e
  exacts [Or.inr rfl, Or.inl rfl]

/-- The framing at a crossing. -/
theorem exists_fderiv_eq {F Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ) {f : ℝ → ℝ}
    {v u x o b : ℝ} (hF : DifferentiableAt ℝ F (f v, u, 0)) (hε : 0 < ε)
    (h : ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ w, |w| ≤ ε →
      F (f v, u, w) = Φ (1 / 2 + b * w, x, 1 / 2 - o * v))
    (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hf : deriv f v ≠ 0) (c : ℝ) :
    ∃ k : ℝ, fderiv ℝ F (f v, u, 0) (c, 0, 1) = fderiv ℝ Φ (1 / 2, x, 1 / 2 - o * v) (b, 0, k) := by
  have h0 := hasFDerivAt_id (𝕜 := ℝ) (v, (0 : ℝ))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (f q.1, u, q.2)) _ (v, 0) :=
    ((differentiableAt_of_deriv_ne_zero hf).hasDerivAt.comp_hasFDerivAt _ h0.fst).prodMk
      ((hasFDerivAt_const u (v, (0 : ℝ))).prodMk h0.snd)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (1 / 2 + b * q.2, x, 1 / 2 - o * q.1)) _ (v, 0) :=
    ((h0.snd.const_mul b).const_add (1 / 2)).prodMk
      ((hasFDerivAt_const x (v, (0 : ℝ))).prodMk ((h0.fst.const_mul o).const_sub (1 / 2)))
  have h3 : (v, (0 : ℝ)) ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-ε) ε := ⟨hv, by linarith, hε.le⟩
  have h4 : EqOn (fun q : ℝ × ℝ => F (f q.1, u, q.2))
      (fun q => Φ (1 / 2 + b * q.2, x, 1 / 2 - o * q.1))
        (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-ε) ε) := fun q hq => h q.1 hq.1 q.2 (abs_le.2 hq.2)
  have h5 := (((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by linarith))) _ h3).eq
    (hF.hasFDerivAt.comp (v, (0 : ℝ)) h1).hasFDerivWithinAt
    (((hΦ _).hasFDerivAt.comp (v, (0 : ℝ)) h2).hasFDerivWithinAt.congr h4 (h4 h3))
  exact ⟨_, by simpa [mul_div_cancel₀ _ hf] using congrArg (· (c / deriv f v, 1)) h5⟩

end Boxes

/-- The framed points of vertical ribbons depend on their places only. -/
theorem mem_framedPoints_cylinder_map_iff {V : Type u} [Category.{v} V] {P : Boundary V}
    (hP : P.IsCentred) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ} :
    q ∈ framedPoints (P.cylinder.map Φ) ↔ ∃ p ∈ Prod.fst '' P.pts, ∃ t ∈ Icc (0 : ℝ) 1,
      ∃ b > (0 : ℝ), ∃ k : ℝ, q = (Φ (p.1, p.2, t), fderiv ℝ Φ (p.1, p.2, t) (b, 0, k)) := by
  rw [framedPoints_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, t, ht, x, hx, b, hb, k, rfl⟩, rfl⟩, rfl⟩
    refine ⟨a.1, mem_image_of_mem _ ha, t, ht, b, hb, k, ?_⟩
    simp [(hP a ha).2]
  · rintro ⟨_, ⟨a, ha, rfl⟩, t, ht, b, hb, k, rfl⟩
    refine ⟨_, ⟨_, ⟨a, ha, t, ht, 1, one_pos, b, hb, k, rfl⟩, rfl⟩, ?_⟩
    simp [(hP a ha).2]

attribute [local instance] KirbyValue.rightRigidCategory

section Slide

variable {N m n : ℕ} {X Y X₀ : Finset ℝ} {K K' : CubeTangle X Y} {K₀ : CubeTangle X₀ X₀}
  {A G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c d r s h ε : ℝ} {U : Set (ℝ × ℝ × ℝ)}
  {Ω : Option (Fin m) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {i : Fin (n + 1) → Option (Fin m)}
  {dir : Fin (n + 1) → Bool} {y μ : Fin (n + 1) → ℝ} {β : Option (Fin m) → ℝ}
  {ψ : Fin (n + 1) → ℝ → ℝ} {θ : Fin (n + 1) → ℝ → ℝ} {P Q : Boundary (KirbyFeet N)}
  {D D' : Diagram P Q} {Δ : Option (Fin m) → Set (ℝ × ℝ × ℝ)}
  {Z : Option (Fin m) → Boundary (KirbyFeet N)} {W : Fin m → Boundary (KirbyFeet N)}
  {F : Figure (KirbyFeet N)}

/-- **The points after a slide.**  The Kirby tangle `K'` arises from `K` by a slide over the
component `A (·, 0, 0)`, with the parallel `A (·, ε, 0)`, and `D` draws `K`.  The diagram `D'` is
`D` outside the windows and the boxes.  Inside it has the parallel too, and in the window in the box
of the slide it is `K₀`.  Then `D'` draws `K'`. -/
theorem framedPoints_eq_of_slide (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hU : U = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h}) (hε : ε ∈ Ioo (0 : ℝ) 1)
    -- the tube
    (hA : IsInPosition G Ω A 4 i dir y μ β ψ)
    (hAK : (range fun t => A (t, 0, 0)) ⊆ K.undotted) (hAU : ∀ t ∈ Icc (-1 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, A (t, u, 0) = (c + (2 * u - 3) * r, 0, d + 2 * h * t))
    (hAU' : ∀ t ∈ Icc (1 : ℝ) 3, ∀ u ∈ Icc (0 : ℝ) 1, A (t, u, 0) ∉ U)
    (hAf : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, fderiv ℝ A (t, u, 0) (0, 0, 1) =
      (0, -1, 0) + c • fderiv ℝ A (t, u, 0) (1, 0, 0))
    -- the two Kirby tangles
    (hKU : K.undotted ∩ U = {q ∈ U | (q.1 = c - 3 * r ∨ q.1 = c + r) ∧ q.2.1 = 0})
    (hK' : K'.undotted = (K.undotted ∪ range fun t => A (t, ε, 0)) \ U ∪
        {q ∈ U | q.2.1 = 0 ∧ (q.1 = c - 3 * r ∨
          h ≤ |q.2.2 - d| ∧ (q.1 = c - 3 * r + 2 * r * ε ∨ q.1 = c + r) ∨
          ((q.1 - (c - r + r * ε)) / (r * (2 - ε)), 2 * (q.2.2 - d) / h) ∈ CubeTangle.turns)})
    -- the drawing
    (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    (hGd : ∀ q, 0 < det3 (fderiv ℝ G q (1, 0, 0)) (fderiv ℝ G q (0, 1, 0)) (fderiv ℝ G q (0, 0, 1)))
    (hGU : ∀ q : ℝ × ℝ × ℝ, |q.1 - c| < 31 / 8 * r → |q.2.1| < 3 / 4 * s →
      |q.2.2 - d| < 7 / 4 * h → G q = toCube q)
    (hf : framedPoints D.figure = pushPair G '' halfPlanes K.toKirbyTangle.toFramedTangleB)
    (hw : ∀ l, IsWindow D.figure (Δ l) (Ω l) (Z l)) (hΩ : Ω none = slideWindow c d r s h)
    (hdisj : Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1))
    (hb : IsBoxed G Ω A i dir y μ β ψ (K.undotted \ range fun t => A (t, 0, 0)) ε θ)
    -- the new diagram
    (hW : ∀ k, (W k).IsCentred)
    (hWZ : ∀ k, Prod.fst '' (W k).pts = Prod.fst '' (Z (some k)).pts ∪
      {p | ∃ j, i j = some k ∧ p = (1 / 2, y j - outward (dir j) * (ε * μ j))})
    (hK₀ : K₀.undotted = {p | p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1 ∧ (p.1 = 3 / 22 ∨
        1 / 3 ≤ |p.2.2 - 1 / 2| ∧ (p.1 = 3 / 22 + 4 / 11 * ε ∨ p.1 = 19 / 22) ∨
          ((p.1 - (3 / 22 + 4 / 11 * ε + 19 / 22) / 2) / ((19 / 22 - (3 / 22 + 4 / 11 * ε)) / 2),
            6 * (p.2.2 - 1 / 2)) ∈ CubeTangle.turns)})
    (hF : framedPoints F = pushPair toCube '' halfPlanes K₀.toKirbyTangle.toFramedTangleB)
    (hD' : framedPoints D'.figure = {z ∈ framedPoints D.figure |
        z.1 ∉ (⋃ l, Ω l '' Icc 0 1) ∪ ⋃ k, G ∘ A ∘ tubeCoord (θ k) ε '' Icc 0 1} ∪
      (⋃ k, framedPoints ((armMiddle N).map (G ∘ A ∘ tubeCoord (θ k) ε))) ∪
      (⋃ k, framedPoints ((W k).cylinder.map (Ω (some k)))) ∪ framedPoints (F.map (Ω none))) :
    framedPoints D'.figure = pushPair G '' halfPlanes K'.toKirbyTangle.toFramedTangleB := by
  have hGd' := hG.differentiable (by simp)
  have hAd := hA.contDiff.differentiable (by simp)
  have h1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ε ∈ Icc (0 : ℝ) 1 := ⟨by simp, Ioo_subset_Icc_self hε⟩
  -- the window in the box
  have hGW : ∀ p, toCube p ∈ slideWindow c d r s h '' Icc 0 1 → G =ᶠ[𝓝 p] toCube := fun p hp => by
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := (toCube_mem_slideWindow_iff hr hs hh).1 hp
    have h6 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, |q.1 - c| < 31 / 8 * r ∧ |q.2.1| < 3 / 4 * s ∧
        |q.2.2 - d| < 7 / 4 * h := by
      refine .and ?_ (.and ?_ ?_) <;>
        refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      · exact abs_lt.2 ⟨by linarith, by linarith⟩
      · linarith
      · linarith
    exact h6.mono fun q hq => hGU q hq.1 hq.2.1 hq.2.2
  have hWG : ∀ p, G p ∈ Ω none '' Icc 0 1 ↔ toCube p ∈ slideWindow c d r s h '' Icc 0 1 :=
    fun p => by
      rw [hΩ]
      refine ⟨fun hp => ?_, fun hp => (hGW p hp).eq_of_nhds ▸ hp⟩
      have h2 : toCube (ofCube (G p)) = G p := toCube_ofCube _
      have h3 := (hGW _ (h2.symm ▸ hp)).eq_of_nhds.trans h2
      rwa [← hGi h3, h2]
  have hout : ∀ p, G p ∉ Ω none '' Icc 0 1 →
      (p ∈ K'.undotted ↔ p ∈ K.undotted ∨ p ∈ range fun t => A (t, ε, 0)) := fun p hp =>
    mem_iff_of_slide_of_notMem hr hs hh hU hε (fun t => hA.periodic t _)
      (fun t ht => hAU t ht ε h1.2) (fun t ht => hAU' t ht ε h1.2) hKU hK' (mt (hWG p).2 hp)
  have hin : ∀ q, slideWindow c d r s h (toCube q) = toCube
      (c - 15 / 4 * r + 11 / 2 * r * q.1, s / 2 * q.2.1, d + 3 * h * (q.2.2 - 1 / 2)) := by
    intro q
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [slideWindow, toCube]
    ring
  -- the framing
  have hfr : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, fderiv ℝ G (A (t, u, 0)) (0, -1, 0) =
      fderiv ℝ (G ∘ A) (t, u, 0) (k, 0, 1) := fun t u hu => by
    obtain ⟨k, hk⟩ := hAf t u hu
    refine ⟨-k, ?_⟩
    rw [fderiv_comp _ (hGd' _) (hAd _), ContinuousLinearMap.comp_apply,
      show (-k, (0 : ℝ), (1 : ℝ)) = (0, 0, 1) - k • (1, 0, 0) by simp, map_sub, map_smul, hk,
      add_sub_cancel_right]
  have hD : ∀ p ∈ K.undotted, (G p, fderiv ℝ G p (0, -1, 0)) ∈ framedPoints D.figure := fun p hp =>
    hf ▸ ⟨_, mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hp, rfl⟩
  have hDp : ∀ q ∈ framedPoints D.figure, ∃ p ∈ K.undotted, G p = q.1 := by
    rw [hf]
    rintro _ ⟨⟨p, w⟩, ⟨ν, -, hν, -⟩, rfl⟩
    exact ⟨p, FramedTangleB.fst_mem_carrier_of_mem_framing _ hν, rfl⟩
  -- the middle of the boxes
  have hmid : ∀ k, ∀ z ∈ Ioo (1 / 3 : ℝ) (2 / 3), ∀ u, u = 0 ∨ u = ε →
      (G (A (θ k z, u, 0)), fderiv ℝ G (A (θ k z, u, 0)) (0, -1, 0)) ∈
        framedPoints ((armMiddle N).map (G ∘ A ∘ tubeCoord (θ k) ε)) := fun k z hz u hu => by
    obtain ⟨c, hc⟩ := hfr (θ k z) u (by obtain rfl | rfl := hu; exacts [h1.1, h1.2])
    rw [hc]
    exact mem_framedPoints_armMiddle (hGd'.comp hAd) ((hb.contDiff k).differentiable (by simp))
      (hb.deriv_neg k z ⟨by linarith [hz.1], by linarith [hz.2]⟩).ne hb.pos hz hu
  -- the crossings
  have hcross : ∀ j, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ u ∈ Icc 0 ε,
      G (A (ψ j v, u, 0)) =
        Ω (i j) (1 / 2, y j - outward (dir j) * (μ j * u), 1 / 2 - outward (dir j) * v) := by
    intro j v hv u hu
    rw [hb.crossing j v hv u 0 (abs_le.2 ⟨by linarith [hu.1, hb.pos], by linarith [hu.2, hb.pos]⟩)
      (by simpa using hb.pos.le), mul_zero, add_zero]
  have hcz : ∀ j, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), 1 / 2 - outward (dir j) * v ∈ Icc (0 : ℝ) 1 := by
    intro j v hv
    cases dir j <;> simp only [outward, if_true, Bool.false_eq_true, if_false] <;> constructor <;>
      linarith [hv.1, hv.2]
  have hcw : ∀ j, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), G (A (ψ j v, 0, 0)) ∈ Ω (i j) '' Icc 0 1 := by
    intro j v hv
    rw [hcross j v hv 0 ⟨le_rfl, hb.pos.le⟩, mul_zero, mul_zero, sub_zero]
    have h2 := (hA.isPassage j).mem
    exact ⟨_, ⟨⟨by norm_num, h2.1.le, (hcz j v hv).1⟩, by norm_num, h2.2.le, (hcz j v hv).2⟩, rfl⟩
  have hnone : ∀ j, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), i j = none →
      G (A (ψ j v, ε, 0)) ∈ Ω none '' Icc 0 1 := by
    intro j v hv hj
    have h2 := (hWG _).1 (hj ▸ hcw j v hv)
    have h3 : Function.Periodic (fun t p => A (t, p)) 4 := fun t => funext (hA.periodic t)
    obtain ⟨t, ht, e⟩ := h3.exists_mem_Ico (by norm_num) (ψ j v) (-1)
    have e : ∀ p, A (ψ j v, p) = A (t, p) := congrFun e
    rw [e, toCube_mem_slideWindow_iff hr hs hh] at h2
    rw [hWG, e, toCube_mem_slideWindow_iff hr hs hh]
    have h4 : t ≤ 1 := by
      by_contra! h4
      refine hAU' t ⟨h4.le, by linarith [ht.2]⟩ 0 h1.1 (hU.ge ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩)
      · linarith [h2.1.1]
      · linarith [h2.1.2]
      · linarith [h2.2.1]
      · linarith [h2.2.2]
    rw [hAU t ⟨ht.1, h4⟩ 0 h1.1] at h2
    rw [hAU t ⟨ht.1, h4⟩ ε h1.2]
    have h5 : 0 < r * ε ∧ r * ε < r := ⟨mul_pos hr hε.1, mul_lt_of_lt_one_right hr hε.2⟩
    exact ⟨⟨by linarith, by linarith⟩, h2.2⟩
  have hwin : ∀ k, ∀ p ∈ K.undotted, G p ∈ Ω (some k) '' Icc 0 1 → (G p, fderiv ℝ G p (0, -1, 0)) ∈
      framedPoints ((W k).cylinder.map (Ω (some k))) := by
    intro k p hp hpk
    obtain ⟨z, hz, e⟩ := hD p hp
    have h2 : (G p, fderiv ℝ G p (0, -1, 0)) ∈
        framedPoints ((Z (some k)).cylinder.map (Ω (some k))) :=
      ⟨z, (hw (some k)).meetsIn.1.le ⟨hz, (congrArg Prod.fst e).symm ▸ hpk⟩, e⟩
    rw [mem_framedPoints_cylinder_map_iff (hw _).isCentred] at h2
    obtain ⟨p', hp', h2⟩ := h2
    exact (mem_framedPoints_cylinder_map_iff (hW k)).2 ⟨p', (hWZ k).ge (Or.inl hp'), h2⟩
  have key : ∀ p ∈ K'.undotted, (G p, fderiv ℝ G p (0, -1, 0)) ∈ framedPoints D'.figure := by
    intro p hp
    rw [hD']
    by_cases hp0 : G p ∈ Ω none '' Icc 0 1
    · right
      obtain ⟨x, hx, e⟩ := (hWG p).1 hp0
      rw [← toCube_ofCube x] at hx e
      have e' := congrArg ofCube ((hin (ofCube x)).symm.trans e)
      rw [ofCube_toCube, ofCube_toCube] at e'
      rw [← e', mem_iff_of_slide_of_mem hr hs hh hU hK' hK₀ hx] at hp
      rw [framedPoints_map, hF]
      obtain ⟨ν, v, hν, hv, a, b, ha, e₀⟩ :=
        mem_halfPlanes_of_isBlackboard K₀.toKirbyTangle.isBlackboard hp
      have h2 := hasFDerivAt_id (𝕜 := ℝ) x
      have h3 : HasFDerivAt (slideWindow c d r s h) _ x :=
        (((h2.fst.sub_const (1 / 2)).const_mul (s / 2)).const_add (1 / 2)).prodMk
          (((h2.snd.fst.const_mul (11 / 2 * r)).const_add (c - 15 / 4 * r)).prodMk
            (((h2.snd.snd.sub_const (1 / 2)).const_mul (3 * h)).const_add d))
      refine ⟨_, ⟨(ofCube x, (2 / s) • (0, -1, 0)), ⟨ν, v, hν, hv, 2 / s * a, 2 / s * b,
        mul_pos (div_pos two_pos hs) ha, ?_⟩, rfl⟩, Prod.ext ?_ ?_⟩
      · dsimp only at e₀ ⊢
        rw [e₀, smul_add, mul_smul, mul_smul]
      · dsimp only [pushPair]
        rw [toCube_ofCube, hΩ]
        rw [toCube_ofCube] at e
        rw [e, (hGW p ⟨x, toCube_ofCube x ▸ hx, e⟩).eq_of_nhds]
      · dsimp only [pushPair]
        rw [toCube_ofCube, hΩ, h3.fderiv, fderiv_toCube,
          (hGW p ⟨x, toCube_ofCube x ▸ hx, toCube_ofCube x ▸ e⟩).fderiv_eq, fderiv_toCube]
        norm_num [div_mul_div_comm, mul_div_cancel₀ (2 : ℝ) hs.ne']
    left
    obtain hpK | ⟨t, rfl⟩ := (hout p hp0).1 hp
    · by_cases hpk : ∃ k, G p ∈ Ω (some k) '' Icc 0 1
      · right
        obtain ⟨k, hk⟩ := hpk
        exact mem_iUnion.2 ⟨k, hwin k p hpK hk⟩
      have hpl : ∀ l, G p ∉ Ω l '' Icc 0 1 := by
        rintro (_ | k)
        exacts [hp0, fun h => hpk ⟨k, h⟩]
      left
      by_cases hC : p ∈ range fun t => A (t, 0, 0)
      · right
        obtain ⟨t, rfl⟩ := hC
        obtain ⟨k, z, hz, e⟩ | ⟨j, v, hv, e⟩ := hb.exists_eq hGi t ⟨le_rfl, hb.pos.le⟩
        · dsimp only
          rw [e]
          exact mem_iUnion.2 ⟨k, hmid k z hz 0 (Or.inl rfl)⟩
        · exact absurd (e.symm ▸ hcw j v hv : G (A (t, 0, 0)) ∈ _) (hpl (i j))
      · left
        refine ⟨hD p hpK, ?_⟩
        rintro (h | h)
        · obtain ⟨l, h⟩ := mem_iUnion.1 h
          exact hpl l h
        · obtain ⟨k, q, hq, e⟩ := mem_iUnion.1 h
          have e' : A (tubeCoord (θ k) ε q) = p := hGi e
          exact hb.notMem k q hq (e' ▸ ⟨hpK, hC⟩)
    · obtain ⟨k, z, hz, e⟩ | ⟨j, v, hv, e⟩ := hb.exists_eq hGi t ⟨hb.pos.le, le_rfl⟩
      · left
        right
        dsimp only
        rw [e]
        exact mem_iUnion.2 ⟨k, hmid k z hz ε (Or.inr rfl)⟩
      · right
        dsimp only at hp0 ⊢
        rw [e] at hp0 ⊢
        cases hj : i j with
        | none => exact absurd (hnone j v hv hj) hp0
        | some k =>
          obtain ⟨c', hc'⟩ := hfr (ψ j v) ε h1.2
          obtain ⟨k', hk'⟩ := exists_fderiv_eq ((hw (i j)).contDiff.differentiable (by simp))
            (hGd'.comp hAd _) hb.pos (fun v hv w hw => hb.crossing j v hv ε w
              (by rw [abs_of_pos hb.pos]; linarith [hb.pos]) hw) hv
            ((hA.isPassage j).deriv_pos v ⟨by linarith [hv.1], by linarith [hv.2]⟩).ne' c'
          refine mem_iUnion.2 ⟨k, (mem_framedPoints_cylinder_map_iff (hW k)).2
            ⟨_, (hWZ k).ge (Or.inr ⟨j, hj, rfl⟩), _, hcz j v hv, _, (hA.isPassage j).pos.2, k', ?_⟩⟩
          rw [hc', hk', hcross j v hv ε ⟨hb.pos.le, le_rfl⟩, hj, mul_comm (μ j)]
  have key' : ∀ q ∈ framedPoints D'.figure, ∃ p ∈ K'.undotted, G p = q.1 := by
    rw [hD']
    rintro q (((hq | hq) | hq) | hq)
    · obtain ⟨p, hp, e⟩ := hDp q hq.1
      refine ⟨p, (hout p fun h => hq.2 (Or.inl (mem_iUnion.2 ⟨none, e ▸ h⟩))).2 (Or.inl hp), e⟩
    · obtain ⟨k, hq⟩ := mem_iUnion.1 hq
      obtain ⟨x, hx, hx', hx'', e⟩ := exists_eq_of_mem_armMiddle hq
      refine ⟨A (tubeCoord (θ k) ε x), (hout _ fun h2 => ?_).2 ?_, e.symm⟩
      · have h3 : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
          have h3 : x.2.1 ∈ Icc (0 : ℝ) 1 := by obtain h3 | h3 := hx' <;> rw [h3] <;> norm_num
          exact ⟨⟨by rw [hx]; norm_num, h3.1, (by linarith [hx''.1] : (0 : ℝ) ≤ x.2.2)⟩,
            by rw [hx]; norm_num, h3.2, (by linarith [hx''.2] : x.2.2 ≤ (1 : ℝ))⟩
        obtain ⟨e, he, -⟩ := hb.exists_end k none x h3 h2
        have h4 := he.2
        cases e <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true,
          Bool.false_eq_true, if_false] at h4 <;> linarith [hx''.1, hx''.2]
      · have h3 : ε * (x.1 - 1 / 2) = 0 := by rw [hx, sub_self, mul_zero]
        obtain h2 | h2 := hx'
        · left
          rw [tubeCoord, h3, h2, sub_self, mul_zero]
          exact hAK ⟨_, rfl⟩
        · right
          rw [tubeCoord, h3, h2, show 2 * ε * (3 / 4 - 1 / 4) = ε by ring]
          exact ⟨_, rfl⟩
    · obtain ⟨k, hq⟩ := mem_iUnion.1 hq
      obtain ⟨p, hp, t, ht, b, hb', k', rfl⟩ := (mem_framedPoints_cylinder_map_iff (hW k)).1 hq
      have h2 : ∀ p, G p ∈ Ω (some k) '' Icc 0 1 → G p ∉ Ω none '' Icc 0 1 := fun p hp =>
        disjoint_left.1 (hdisj (Option.some_ne_none k)) hp
      obtain ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩ := (hWZ k).le hp
      · obtain ⟨z, hz, e⟩ := (mem_framedPoints_cylinder_map_iff (hw (some k)).isCentred).2
          ⟨_, ⟨a, ha, rfl⟩, t, ht, b, hb', k', rfl⟩
        obtain ⟨hz, hz'⟩ := (hw (some k)).meetsIn.1.ge hz
        obtain ⟨p, hp, e'⟩ := hDp _ ⟨z, hz, rfl⟩
        exact ⟨p, (hout p (h2 p (e' ▸ hz'))).2 (Or.inl hp), e'.trans (congrArg Prod.fst e)⟩
      · have hv : outward (dir j) * (1 / 2 - t) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
          cases dir j <;> simp only [outward, if_true, Bool.false_eq_true, if_false] <;>
            constructor <;> linarith [ht.1, ht.2]
        have e := hcross j _ hv ε ⟨hb.pos.le, le_rfl⟩
        rw [← mul_assoc (outward (dir j)) (outward (dir j)), outward_mul_self, one_mul,
          sub_sub_cancel, hj, mul_comm (μ j)] at e
        refine ⟨_, (hout _ (h2 _ ?_)).2 (Or.inr ⟨_, rfl⟩), e⟩
        obtain ⟨a, ha, e'⟩ := hp
        have h3 := (W k).mem_openSquare a ha
        rw [e'] at h3
        exact ⟨_, ⟨⟨h3.1.1.le, h3.2.1.le, ht.1⟩, h3.1.2.le, h3.2.2.le, ht.2⟩, e.symm⟩
    · rw [framedPoints_map, hF] at hq
      obtain ⟨_, ⟨⟨p, w⟩, ⟨ν, -, hν, -⟩, rfl⟩, rfl⟩ := hq
      have hp : p ∈ K₀.undotted := FramedTangleB.fst_mem_carrier_of_mem_framing _ hν
      have hp' : toCube p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
        have h2 : p ∈ closedBox K₀.toKirbyTangle.width K₀.toKirbyTangle.height := by
          obtain h2 | h2 := id hp
          · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h2
            exact arc_mem_closedBox _ i ht
          · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h2
            exact circle_mem_closedBox _ j t
        rw [K₀.width_eq, K₀.height_eq, mem_closedBox] at h2
        obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h2
        exact ⟨⟨(by linarith : 0 ≤ (1 - p.2.1) / 2), h2, h6⟩, (by linarith : (1 - p.2.1) / 2 ≤ 1),
          h3, h7⟩
      refine ⟨_, (mem_iff_of_slide_of_mem hr hs hh hU hK' hK₀ hp').2 hp, ?_⟩
      rw [(hGW _ ⟨_, hp', hin p⟩).eq_of_nhds, ← hin, ← hΩ]
      rfl
  refine framedPoints_eq_of_image_eq hG hGi hGd (subset_antisymm ?_ ?_) key
  · rintro _ ⟨z, hz, rfl⟩
    exact key' _ ⟨z, hz, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, e⟩ := key p hp
    exact ⟨z, hz, congrArg Prod.fst e⟩

end Slide

end Kirby.DiskValue

end
