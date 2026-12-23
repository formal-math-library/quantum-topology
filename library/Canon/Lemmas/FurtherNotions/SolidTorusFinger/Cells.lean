/-
The regions of the torus with a finger as cells.
-/
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Domains

/-!
# The cells of the torus with a finger

Each of the two triangles has one short chord at the puncture and the lens has none, so all three
are cells, with the conformal maps of the disc as holomorphic parametrisations.

## Main definitions

* `BorderedFloer.FingerTorus.cell`: the cells.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open FloerTheory.BorderedNice (Cell circlePoint)
open scoped Real Manifold

namespace BorderedFloer.FingerTorus

/-- The chords of the regions. -/
def chords : Fin 3 → List (Fin 4 × Fin 4) := ![[(0, 1)], [(1, 2)], []]

/-- A point near the puncture in a triangle is below the horizontal circle, on the side of the
triangle. -/
theorem side_of_mem {r t : ℝ} (hr : r ∈ Ioo 0 (1 / 2)) {k : Fin 3}
    (h : fingerTorus.endChart.symm ((r : ℂ) * circlePoint t) ∈ proj '' piece (some k)) :
    Real.sin (t + π / 4) < 0 ∧
      (k = 0 ∧ 0 < Real.cos (t + π / 4) ∨ k = 1 ∧ Real.cos (t + π / 4) < 0) := by
  obtain ⟨k1, k2, k3⟩ := endChart_symm_mem (r := r) (t := t) ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨h1, h2, -⟩ := polar_spec hr.1.le (t + π / 4)
  have hα : fingerTorus.endChart.symm ((r : ℂ) * circlePoint t) ∉ fingerTorus.alphaSet := fun h' =>
    compl_curves.ge (mem_iUnion.2 ⟨some k, h⟩) (Or.inl h')
  rw [endChart_symm_polar] at hα
  have hc : Real.cos (t + π / 4) ≠ 0 := fun e => hα ((mem_curves _).1.2 (Or.inl (by
    show Circle.exp _ = 1
    rw [h1, e, mul_zero, Circle.exp_zero])))
  have hs : Real.sin (t + π / 4) ≠ 0 := fun e => hα ((mem_curves _).1.2 (Or.inr (by
    show Circle.exp _ = 1
    rw [h2, e, mul_zero, Circle.exp_zero])))
  have hs' : Real.sin (t + π / 4) < 0 := hs.lt_of_le (not_lt.1 fun h' =>
    Option.some_ne_none k (eq_of_mem_image h (k1 h' hc)))
  refine ⟨hs', (lt_or_gt_of_ne hc).symm.imp (fun h' => ⟨?_, h'⟩) fun h' => ⟨?_, h'⟩⟩
  · exact Option.some_injective _ (eq_of_mem_image h (k2 hr.2.le hs' h'))
  · exact Option.some_injective _ (eq_of_mem_image h (k3 hr.2.le hs' h'))

/-- Near the puncture each triangle is the sector of its chord. -/
theorem sector_eq {k : Fin 3} {c : Fin 4 × Fin 4} (hc : k = 0 ∧ c = (0, 1) ∨ k = 1 ∧ c = (1, 2)) :
    proj '' piece (some k) ∩ fingerTorus.endChart.symm '' ball 0 (1 / 2) =
      (fun q : ℝ × ℝ => fingerTorus.endChart.symm ((q.1 : ℂ) * circlePoint q.2)) ''
        Ioo 0 (1 / 2) ×ˢ Ioo (fingerTorus.angle c.2) (fingerTorus.angle c.1) := by
  have hπ := Real.pi_pos
  ext a
  constructor
  · rintro ⟨ha, w, hw, rfl⟩
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := exists_angle (-(9 * π / 4)) (Circle.exp w.arg)
    have e : w = (‖w‖ : ℂ) * circlePoint t := by
      rw [circlePoint, ← Circle.coe_exp, ht, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    have h0 : w ≠ 0 := by
      rintro rfl
      refine compl_curves.ge (mem_iUnion.2 ⟨some k, ha⟩) (Or.inl ?_)
      rw [e, endChart_symm_polar]
      exact (mem_curves _).1.2 (Or.inl (by
        show Circle.exp _ = 1
        simp))
    have hr : ‖w‖ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨norm_pos_iff.2 h0, mem_ball_zero_iff.1 hw⟩
    rw [e] at ha ⊢
    obtain ⟨hs, hk⟩ := side_of_mem hr ha
    have h3 : -π < t + π / 4 := not_le.1 fun h => hs.not_ge (by
      rw [← Real.sin_add_two_pi]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    refine ⟨(‖w‖, t), ⟨hr, ?_⟩, rfl⟩
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, hk⟩ := hk.resolve_right fun h => absurd h.1 (by decide)
      refine ⟨show -(3 * π / 4) < t from not_le.1 fun h => hk.not_ge ?_,
        show t < -(π / 4) by linarith⟩
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    · obtain ⟨-, hk⟩ := hk.resolve_left fun h => absurd h.1 (by decide)
      refine ⟨show -(5 * π / 4) < t by linarith,
        show t < -(3 * π / 4) from not_le.1 fun h => hk.not_ge ?_⟩
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    have hr' : (0 : ℝ) < r ∧ r < 1 / 2 := hr
    obtain ⟨-, k2, k3⟩ := endChart_symm_mem (r := r) (t := t) ⟨hr'.1, by linarith⟩
    refine ⟨?_, _, mem_ball_zero_iff.2 ((polar_spec hr'.1.le t).2.2.trans_lt hr'.2), rfl⟩
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ht' : -(3 * π / 4) < t ∧ t < -(π / 4) := ht
      exact k2 hr'.2.le (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    · have ht' : -(5 * π / 4) < t ∧ t < -(3 * π / 4) := ht
      refine k3 hr'.2.le (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)) ?_
      rw [← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

/-- The map of the closed disc onto a closed region. -/
def faceMap (k : Fin 3) (z : ℂ) : fingerTorus.Surface := proj ((exists_face k).choose z)

/-- It maps the open disc onto the region. -/
theorem image_faceMap (k : Fin 3) : faceMap k '' ball 0 1 = proj '' piece (some k) := by
  rw [← (exists_face k).choose_spec.2.2.2.1]
  exact (image_image proj (exists_face k).choose (ball 0 1)).symm

/-- The index of a domain. -/
theorem embeddedIndex_domain (v : Fin 3 → ℤ) (c d : Fin 3) (ρs : List (Finset (Fin 4 × Fin 4))) :
    fingerTorus.embeddedIndex (generator c) (generator d) (domain v) ρs = (v 2 : ℚ) / 2 +
      (![(v 2 + v 0 : ℚ) / 4, (v 0 + v 1 : ℚ) / 4, (v 1 + v 2 : ℚ) / 4] : Fin 3 → ℚ) c +
      (![(v 2 + v 0 : ℚ) / 4, (v 0 + v 1 : ℚ) / 4, (v 1 + v 2 : ℚ) / 4] : Fin 3 → ℚ) d +
      ρs.length + (twiceIotaSequence ρs : ℚ) / 2 := by
  rw [AnalyticBorderedDiagram.embeddedIndex, measures_domain.1]
  congr 3
  · exact congrArg _ (finsum_mem_singleton.trans (measures_domain.2 c))
  · exact finsum_mem_singleton.trans (measures_domain.2 d)

/-- The two crossings of a region differ. -/
theorem bottom_ne_top (k : Fin 3) : bottom k ≠ top k := by
  revert k
  decide

/-- Different generators have no common point. -/
theorem diff_generator {c d : Fin 3} (h : c ≠ d) :
    (generator c).1 \ (generator d).1 = {crossingPoint c} :=
  sdiff_eq_left.2 (disjoint_singleton.2 fun h' => h (crossingPoint_injective h'))

/-- The corners of the closed regions, and their edges. -/
theorem faceMap_spec (k : Fin 3) : faceMap k (circlePoint 0) = crossingPoint (bottom k) ∧
    faceMap k (circlePoint π) = crossingPoint (top k) ∧
    (k ≠ 2 → faceMap k (circlePoint (π / 2)) = fingerTorus.puncture) ∧
    (k = 2 → fingerTorus.puncture ∉ faceMap k '' closedBall 0 1) ∧
    (∀ t ∈ Icc 0 π, faceMap k (circlePoint t) ∈ fingerTorus.alphaSet) ∧
    ∀ t ∈ Icc π (2 * π), faceMap k (circlePoint t) ∈ fingerTorus.betaSet := by
  obtain ⟨-, -, -, -, hup, hlow, h1, h3, h2, h4⟩ := (exists_face k).choose_spec
  have him : ∀ t, (circlePoint t).im = Real.sin t := Complex.exp_ofReal_mul_I_im
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [show circlePoint 0 = 1 by simp [circlePoint]]
    exact h1
  · rw [show circlePoint π = -1 from Complex.exp_pi_mul_I]
    exact h3
  · rw [show circlePoint (π / 2) = Complex.I by
      rw [circlePoint, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]]
    exact h2 h
  · rintro ⟨z, hz, e⟩
    obtain ⟨h5, h6⟩ := h4 h z hz
    have hπ := Real.pi_pos
    exact exp_ne_one (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩) (congrArg Prod.fst e)
  · exact hup _ (FloerTheory.BorderedNice.norm_circlePoint t)
      ((Real.sin_nonneg_of_mem_Icc ht).trans_eq (him t).symm)
  · refine hlow _ (FloerTheory.BorderedNice.norm_circlePoint t) ((him t).trans_le ?_)
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])

/-- **The regions as cells.** -/
def cell (k : Fin 3) : Cell fingerTorus (generator (bottom k)) (generator (top k))
    ((chords k).map fun p => {p}) (domain (Pi.single k 1)) where
  sides := 1
  sides_eq := Or.inl rfl
  param := faceMap k
  continuousOn := continuous_proj.comp_continuousOn (exists_face k).choose_spec.1
  injOn := (exists_face k).choose_spec.2.1
  isOpen_image := by
    rw [image_faceMap]
    exact isOpenMap_proj _ (piece_spec _).1
  domain_eq a ha := by
    classical
    rw [image_faceMap]
    obtain ⟨o, ho⟩ := mem_iUnion.1 (compl_curves.subset ha)
    have hk : a ∈ proj '' piece (some k) ↔ o = some k :=
      ⟨eq_of_mem_image ho, fun h => h ▸ ho⟩
    refine (domain_apply ho).trans (Eq.trans ?_ (indicator_apply _ _ _).symm)
    refine Eq.trans ?_ (if_congr hk.symm rfl rfl)
    cases o with
    | none => rfl
    | some m =>
      refine (Pi.single_apply k 1 m).trans (if_congr ?_ rfl rfl)
      exact ⟨congrArg some, Option.some.inj⟩
  corner i := i * π
  corner_lt i _ := by
    push_cast
    linarith [Real.pi_pos]
  corner_last := by
    push_cast
    ring
  bot_eq := by
    rw [(show Iio 1 = {0} by ext i; simp), image_singleton, diff_generator (bottom_ne_top k)]
    simp only [mul_zero, Nat.cast_zero, zero_mul]
    exact congrArg _ (faceMap_spec k).1
  top_eq := by
    rw [(show Iio 1 = {0} by ext i; simp), image_singleton, diff_generator (bottom_ne_top k).symm]
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
    exact congrArg _ (faceMap_spec k).2.1
  alpha_arc i hi t ht := by
    obtain rfl : i = 0 := by omega
    exact (faceMap_spec k).2.2.2.2.1 t (by simpa using ht)
  beta_arc i hi t ht := by
    obtain rfl : i = 0 := by omega
    exact (faceMap_spec k).2.2.2.2.2 t (by simpa using ht)
  convex a ha := by
    rw [diff_generator (bottom_ne_top k), diff_generator (bottom_ne_top k).symm] at ha
    have h := (measures_domain (v := Pi.single k 1)).2
    rcases ha with rfl | rfl
    · refine (h (bottom k)).trans ?_
      fin_cases k <;> simp [bottom]
    · refine (h (top k)).trans ?_
      fin_cases k <;> simp [top]
  common a ha := by
    have h := (diff_generator (bottom_ne_top k)).ge ((ha.1 : a = crossingPoint (bottom k)))
    exact absurd ha.2 h.2
  baseRay a ha := domain_apply (baseRay_subset ha)
  east := by
    have hπ := Real.pi_pos
    have hp : π / 2 ∈ Ioo (((0 : ℕ) : ℝ) * π) (((1 : ℕ) : ℝ) * π) := by
      constructor <;> push_cast <;> linarith
    fin_cases k
    · exact Or.inr ⟨(0, 1), by decide, rfl, rfl, ⟨π / 2, hp, (faceMap_spec 0).2.2.1 (by decide)⟩,
        1 / 2, by norm_num,
        (congrArg (· ∩ _) (image_faceMap 0)).trans (sector_eq (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨(1, 2), by decide, rfl, rfl, ⟨π / 2, hp, (faceMap_spec 1).2.2.1 (by decide)⟩,
        1 / 2, by norm_num,
        (congrArg (· ∩ _) (image_faceMap 1)).trans (sector_eq (Or.inr ⟨rfl, rfl⟩))⟩
    · exact Or.inl ⟨rfl, (faceMap_spec 2).2.2.2.1 rfl⟩
  index_eq := by
    rw [embeddedIndex_domain]
    have h : ∀ k, twiceIotaSequence ((chords k).map fun p => {p}) =
      (![-1, -1, 0] : Fin 3 → ℤ) k := by decide
    rw [h]
    fin_cases k <;> simp [bottom, top, chords] <;> norm_num

end BorderedFloer.FingerTorus
