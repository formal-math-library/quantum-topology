import Canon.Lemmas.KhovanovRozansky.CliffordTorus
import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Canon.Lemmas.KhovanovRozansky.MovieModels

/-!
# Closed surfaces as tangle cobordisms

The empty surface and a torus, as cobordisms from the tangle without components to itself, for the
tests of movies.
-/

open Set

noncomputable section

namespace KhovanovRozansky.MovieModels

/-- The empty surface. -/
def noSurface : TangleCobordism noTangle noTangle where
  carrier := ∅
  isCompact := isCompact_empty
  subset := empty_subset _
  collar := ⟨1, one_pos, fun _ => ⟨fun _ => ⟨fun hq => hq.elim, fun ⟨y, _⟩ =>
    isEmptyElim (α := noObj.space) y⟩, fun _ => ⟨fun hq => hq.elim, fun ⟨y, _⟩ =>
      isEmptyElim (α := noObj.space) y⟩⟩⟩
  side _ hq := hq.elim
  locallyEuclidean _ hq := hq.elim
  sideChart _ hq := hq.elim
  orientation :=
    { toFun := fun p => p.2.elim
      continuous_toFun := continuous_of_discreteTopology
      exists_frame := fun p => p.2.elim
      locally_graph := fun p => p.2.elim }
  orientation_boundary q := q.2.elim

theorem mem_interior_of_mem_torus {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ CliffordTorus.torus) :
    q.1 ∈ interior unitBall := by
  have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    FlatStrip.interior_ball
  rw [h]
  show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 < 1
  nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]

/-- The torus. -/
def torus : TangleCobordism noTangle noTangle where
  carrier := CliffordTorus.torus
  isCompact := CliffordTorus.isCompact_torus
  subset q hq := by
    have h4 := abs_le.1 (CliffordTorus.abs_le_of_mem_torus hq).2.2.2
    exact ⟨interior_subset (mem_interior_of_mem_torus hq), by linarith [h4.1], by linarith [h4.2]⟩
  collar := by
    refine ⟨1 / 8, by norm_num, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    · refine ⟨fun hq => ?_, fun ⟨y, _⟩ => isEmptyElim (α := noObj.space) y⟩
      have h4 := abs_le.1 (CliffordTorus.abs_le_of_mem_torus hq).2.2.2
      linarith [h.1, h.2, h4.1, h4.2]
  side _ hq := ⟨fun h => absurd (mem_interior_of_mem_torus hq) h, fun ⟨i, _⟩ => i.elim⟩
  locallyEuclidean _ hq _ _ := CliffordTorus.exists_chart_torus hq
  sideChart _ hq hi _ := absurd (mem_interior_of_mem_torus hq) hi
  orientation := CliffordTorus.orientation
  orientation_boundary q L x hL := by
    have h4 := abs_le.1 (CliffordTorus.abs_le_of_mem_torus q.2).2.2.2
    rcases hL with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h4.1, h4.2]

/-- The torus has a point. -/
theorem torus_nonempty : torus.carrier.Nonempty :=
  ⟨(((1 / 2, 0), 1 / 4), 1 / 2), by norm_num, by norm_num⟩

/-- The unit ball is convex. -/
theorem convex_unitBall : Convex ℝ unitBall := by
  intro v hv v' hv' a b ha hb hab
  have key : ∀ x x' : ℝ, (a * x + b * x') ^ 2 ≤ a * x ^ 2 + b * x' ^ 2 := by
    intro x x'
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - x'))]
  have hv1 : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 ≤ 1 := hv
  have hv2 : v'.1.1 ^ 2 + v'.1.2 ^ 2 + v'.2 ^ 2 ≤ 1 := hv'
  show (a * v.1.1 + b * v'.1.1) ^ 2 + (a * v.1.2 + b * v'.1.2) ^ 2 + (a * v.2 + b * v'.2) ^ 2 ≤ 1
  nlinarith [key v.1.1 v'.1.1, key v.1.2 v'.1.2, key v.2 v'.2, mul_le_mul_of_nonneg_left hv1 ha,
    mul_le_mul_of_nonneg_left hv2 hb]

/-- Every surface is isotopic to itself, by the isotopy that does not move. -/
theorem isIsotopic_refl (S : TangleCobordism noTangle noTangle) : S.IsIsotopic S := by
  have hd : ∀ q ∈ (univ : Set unitInterval) ×ˢ (unitBall ×ˢ Icc (0 : ℝ) 1),
      fderivWithin ℝ (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x) (unitBall ×ˢ Icc (0 : ℝ) 1) q.2
        = ContinuousLinearMap.id ℝ _ := by
    refine fun q hq => fderivWithin_fun_id (UniqueDiffOn.prod ?_ (uniqueDiffOn_Icc_zero_one) _ hq.2)
    exact uniqueDiffOn_convex convex_unitBall ⟨_, mem_interior_of_mem_torus
      torus_nonempty.choose_spec⟩
  refine ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => ⟨contDiffOn_id, contDiffOn_id⟩,
    ⟨continuousOn_const.congr hd, continuousOn_const.congr hd⟩, fun _ => rfl, fun _ _ _ => rfl,
    image_id _, ?_⟩
  intro q q' hqq' e c
  obtain rfl : q' = q := Subtype.ext hqq'
  refine ⟨1, one_pos, ?_⟩
  have h := hd (0, q'.1) ⟨mem_univ _, S.subset q'.2⟩
  funext a b
  show S.orientation.toFun q' a b = 1 * ∑ i, ∑ j,
    c (fderivWithin ℝ (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x) (unitBall ×ˢ Icc (0 : ℝ) 1) q'.1 (e i)) a *
      S.orientation.toFun q' i j *
      c (fderivWithin ℝ (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x) (unitBall ×ˢ Icc (0 : ℝ) 1) q'.1 (e j)) b
  rw [h]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, e, c]

end KhovanovRozansky.MovieModels
