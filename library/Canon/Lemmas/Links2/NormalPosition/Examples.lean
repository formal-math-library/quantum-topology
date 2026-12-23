/-
Discs in the tetrahedron, for tests of surfaces in normal position.
-/
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Manifold3.EssentialDisc

/-!
# Discs in the tetrahedron

A disc through two vertices, which is properly embedded but meets two faces in medians; a round disc
inside the tetrahedron, which is not properly embedded; and a disc that meets an edge twice.
-/

open Set Topology NormalSurface

namespace Published2.NormalPosition

/-- The points of the tetrahedron with equal coordinates at two vertices form a disc, which passes
through the two other vertices. -/
theorem isProperDisc_diagonal (σ : Fin 4 ≃ Fin 4) :
    Manifold3.IsProperDisc {x : stdSimplex ℝ (Fin 4) | x (σ 0) = x (σ 1)} := by
  let h : stdSimplex ℝ (Fin 3) → Fin 4 → ℝ := fun y => ![y 0 / 2, y 0 / 2, y 1, y 2]
  have hsum : ∀ y : stdSimplex ℝ (Fin 3), y 0 + y 1 + y 2 = 1 := fun y => by
    rw [← stdSimplex.sum_eq_one y, Fin.sum_univ_three]
  have hmem : ∀ y, (fun i => h y (σ.symm i)) ∈ stdSimplex ℝ (Fin 4) := fun y => by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only
      generalize σ.symm i = k
      have := fun j => stdSimplex.zero_le y j
      fin_cases k
      exacts [div_nonneg (this 0) zero_le_two, div_nonneg (this 0) zero_le_two, this 1, this 2]
    · rw [Equiv.sum_comp σ.symm (h y), Fin.sum_univ_four]
      exact (congrArg (· + y 1 + y 2) (add_halves (y 0))).trans (hsum y)
  let g : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 4) := fun y => ⟨_, hmem y⟩
  have hg : ∀ y k, g y (σ k) = h y k := fun y k => congrArg (h y) (σ.symm_apply_apply k)
  have hj : ∀ j : Fin 3, Continuous fun y : stdSimplex ℝ (Fin 3) => y j :=
    fun j => (continuous_apply j).comp continuous_subtype_val
  have hcont : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    generalize σ.symm i = k
    fin_cases k
    exacts [(hj 0).div_const 2, (hj 0).div_const 2, hj 1, hj 2]
  have hinj : Function.Injective g := fun y z hyz => by
    have hk : ∀ k, h y k = h z k := fun k => by rw [← hg, hyz, hg]
    refine stdSimplex.ext (funext fun j => ?_)
    fin_cases j
    exacts [(div_left_inj' two_ne_zero).1 (hk 0), hk 2, hk 3]
  have hrange : range g = {x | x (σ 0) = x (σ 1)} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (hg y 0).trans (hg y 1).symm
    · intro hx
      have hs : x (σ 0) + x (σ 1) + x (σ 2) + x (σ 3) = 1 := by
        rw [← stdSimplex.sum_eq_one x, ← Equiv.sum_comp σ, Fin.sum_univ_four]
      refine ⟨⟨![2 * x (σ 0), x (σ 2), x (σ 3)], fun j => ?_, ?_⟩, ?_⟩
      · fin_cases j
        exacts [mul_nonneg zero_le_two (stdSimplex.zero_le x _), stdSimplex.zero_le x _,
          stdSimplex.zero_le x _]
      · rw [Fin.sum_univ_three]
        refine Eq.trans ?_ hs
        exact congrArg (· + x (σ 2) + x (σ 3)) ((two_mul _).trans (congrArg (x (σ 0) + ·) hx))
      · refine stdSimplex.ext (funext fun i => ?_)
        obtain ⟨k, rfl⟩ := σ.surjective i
        rw [hg]
        fin_cases k
        exacts [mul_div_cancel_left₀ _ two_ne_zero, (mul_div_cancel_left₀ _ two_ne_zero).trans hx,
          rfl, rfl]
  have key := isProperDiscRel_range_of_stdSimplex hcont hinj
    (B := TopManifold.boundary 3 (stdSimplex ℝ (Fin 4))) fun y => by
      rw [TopManifold.boundary_stdSimplex 3]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨k, rfl⟩ := σ.surjective i
        have hi' := (hg y k).symm.trans hi
        fin_cases k
        exacts [⟨0, (div_eq_zero_iff.1 hi').resolve_right two_ne_zero⟩,
          ⟨0, (div_eq_zero_iff.1 hi').resolve_right two_ne_zero⟩, ⟨1, hi'⟩, ⟨2, hi'⟩]
      · rintro ⟨j, hj⟩
        fin_cases j
        exacts [⟨σ 0, (hg y 0).trans (div_eq_zero_iff.2 (Or.inl hj))⟩, ⟨σ 2, (hg y 2).trans hj⟩,
          ⟨σ 3, (hg y 3).trans hj⟩]
  rwa [hrange] at key

/-- A round disc with its centre at the centre of the tetrahedron. -/
def innerDisc : Set (stdSimplex ℝ (Fin 4)) :=
  {x | x 0 + x 1 = x 2 + x 3 ∧ (x 0 - x 1) ^ 2 + (x 2 - x 3) ^ 2 ≤ 1 / 16}

/-- The round disc is a disc. -/
theorem exists_isEmbedding_innerDisc :
    ∃ f : Metric.closedBall (0 : ℂ) 1 → stdSimplex ℝ (Fin 4),
      IsEmbedding f ∧ range f = innerDisc := by
  have hK : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hz : ∀ z : Metric.closedBall (0 : ℂ) 1, |(z : ℂ).re| ≤ 1 ∧ |(z : ℂ).im| ≤ 1 := fun z =>
    have h := mem_closedBall_zero_iff.1 z.2
    ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩
  let g : Metric.closedBall (0 : ℂ) 1 → Fin 4 → ℝ := fun z =>
    ![(2 + (z : ℂ).re) / 8, (2 - (z : ℂ).re) / 8, (2 + (z : ℂ).im) / 8, (2 - (z : ℂ).im) / 8]
  have hg : ∀ z, g z ∈ stdSimplex ℝ (Fin 4) := fun z => by
    obtain ⟨h1, h2⟩ := hz z
    rw [abs_le] at h1 h2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> refine div_nonneg ?_ (by norm_num) <;> linarith
    · rw [Fin.sum_univ_four]
      change (2 + (z : ℂ).re) / 8 + (2 - (z : ℂ).re) / 8 + (2 + (z : ℂ).im) / 8 +
        (2 - (z : ℂ).im) / 8 = 1
      ring
  have hcont : Continuous fun z => (⟨g z, hg z⟩ : stdSimplex ℝ (Fin 4)) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i
    exacts [(continuous_const.add h1).div_const 8, (continuous_const.sub h1).div_const 8,
      (continuous_const.add h2).div_const 8, (continuous_const.sub h2).div_const 8]
  refine ⟨fun z => ⟨g z, hg z⟩, (hcont.isClosedEmbedding fun z w h => ?_).isEmbedding, ?_⟩
  · have h' := congrArg Subtype.val h
    have h0 : (2 + (z : ℂ).re) / 8 = (2 + (w : ℂ).re) / 8 := congrFun h' 0
    have h2 : (2 + (z : ℂ).im) / 8 = (2 + (w : ℂ).im) / 8 := congrFun h' 2
    exact Subtype.ext (Complex.ext (by linarith) (by linarith))
  · ext x
    have hs := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_four] at hs
    constructor
    · rintro ⟨z, rfl⟩
      have h := mem_closedBall_zero_iff.1 z.2
      rw [← sq_le_one_iff₀ (norm_nonneg _), Manifold3.UnitBall.norm_sq_complex] at h
      constructor
      · change (2 + (z : ℂ).re) / 8 + (2 - (z : ℂ).re) / 8 =
          (2 + (z : ℂ).im) / 8 + (2 - (z : ℂ).im) / 8
        ring
      · change ((2 + (z : ℂ).re) / 8 - (2 - (z : ℂ).re) / 8) ^ 2 +
          ((2 + (z : ℂ).im) / 8 - (2 - (z : ℂ).im) / 8) ^ 2 ≤ 1 / 16
        nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨⟨4 * (x 0 - x 1), 4 * (x 2 - x 3)⟩, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _),
          Manifold3.UnitBall.norm_sq_complex]
        dsimp only
        nlinarith
      · refine stdSimplex.ext (funext fun i => ?_)
        fin_cases i
        · change (2 + 4 * (x 0 - x 1)) / 8 = x 0
          linarith
        · change (2 - 4 * (x 0 - x 1)) / 8 = x 1
          linarith
        · change (2 + 4 * (x 2 - x 3)) / 8 = x 2
          linarith
        · change (2 - 4 * (x 2 - x 3)) / 8 = x 3
          linarith

/-- The round disc meets no face. -/
theorem innerDisc_ne_zero {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ innerDisc) (i : Fin 4) :
    x i ≠ 0 := by
  obtain ⟨h1, h2⟩ := hx
  have hs := stdSimplex.sum_eq_one x
  rw [Fin.sum_univ_four] at hs
  intro h
  fin_cases i
  · have h' : x 1 = 1 / 2 := by linarith [show x 0 = 0 from h]
    rw [show x 0 = 0 from h, h'] at h2
    nlinarith [sq_nonneg (x 2 - x 3)]
  · have h' : x 0 = 1 / 2 := by linarith [show x 1 = 0 from h]
    rw [show x 1 = 0 from h, h'] at h2
    nlinarith [sq_nonneg (x 2 - x 3)]
  · have h' : x 3 = 1 / 2 := by linarith [show x 2 = 0 from h]
    rw [show x 2 = 0 from h, h'] at h2
    nlinarith [sq_nonneg (x 0 - x 1)]
  · have h' : x 2 = 1 / 2 := by linarith [show x 3 = 0 from h]
    rw [show x 3 = 0 from h, h'] at h2
    nlinarith [sq_nonneg (x 0 - x 1)]

/-- A disc that leaves an edge and returns to it. -/
def bump : Set (stdSimplex ℝ (Fin 4)) :=
  {x | x 2 + x 3 + (x 0 - x 1) ^ 2 = 1 / 4}

/-- The points where the disc leaves the edge and where it returns. -/
noncomputable def bumpEnd (b : Bool) : stdSimplex ℝ (Fin 4) :=
  ⟨if b then ![3 / 4, 1 / 4, 0, 0] else ![1 / 4, 3 / 4, 0, 0], by
    cases b <;> refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]
      change (1 / 4 : ℝ) + 3 / 4 + 0 + 0 = 1
      norm_num
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]
      change (3 / 4 : ℝ) + 1 / 4 + 0 + 0 = 1
      norm_num⟩

/-- The disc leaves the edge at one point and returns to it at another. -/
theorem encard_range_bumpEnd : (range bumpEnd).encard = 2 := by
  have h : bumpEnd true ≠ bumpEnd false := fun h => by
    have h0 : (3 / 4 : ℝ) = 1 / 4 := congrFun (congrArg Subtype.val h) 0
    norm_num at h0
  have hinj : Function.Injective bumpEnd := by
    rintro (_ | _) (_ | _) hbc
    exacts [rfl, (h hbc.symm).elim, (h hbc).elim, rfl]
  rw [← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card]
  rfl

/-- The disc has two points on the edges. -/
theorem bump_inter_edges :
    {x ∈ bump | (Finset.univ.filter fun i => x i ≠ 0).card ≤ 2} = range bumpEnd := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    have hs := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_four] at hs
    have hx' : x 2 + x 3 + (x 0 - x 1) ^ 2 = 1 / 4 := hx
    have h0 : x 0 ≠ 0 := fun h => by
      rw [h] at hs hx'
      nlinarith [sq_nonneg (x 1 - 1 / 2)]
    have h1 : x 1 ≠ 0 := fun h => by
      rw [h] at hs hx'
      nlinarith [sq_nonneg (x 0 - 1 / 2)]
    have h01 : ({0, 1} : Finset (Fin 4)) = Finset.univ.filter fun i => x i ≠ 0 :=
      Finset.eq_of_subset_of_card_le (fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa
        · rw [Finset.mem_singleton.1 hi]
          simpa) hc
    have h2 : x 2 = 0 := by
      by_contra h
      have : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := h01 ▸ by simpa
      simp at this
    have h3 : x 3 = 0 := by
      by_contra h
      have : (3 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := h01 ▸ by simpa
      simp at this
    rw [h2, h3] at hs hx'
    have hd : x 0 - x 1 = 1 / 2 ∨ x 0 - x 1 = - (1 / 2) := sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
    rcases hd with hd | hd
    · refine ⟨true, stdSimplex.ext (funext fun i => ?_)⟩
      fin_cases i
      · exact (show (3 / 4 : ℝ) = x 0 by linarith)
      · exact (show (1 / 4 : ℝ) = x 1 by linarith)
      exacts [h2.symm, h3.symm]
    · refine ⟨false, stdSimplex.ext (funext fun i => ?_)⟩
      fin_cases i
      · exact (show (1 / 4 : ℝ) = x 0 by linarith)
      · exact (show (3 / 4 : ℝ) = x 1 by linarith)
      exacts [h2.symm, h3.symm]
  · rintro ⟨b, rfl⟩
    refine ⟨?_, (Finset.card_le_card (t := {0, 1}) fun i hi => ?_).trans Finset.card_le_two⟩
    · cases b
      · change (0 : ℝ) + 0 + (1 / 4 - 3 / 4) ^ 2 = 1 / 4
        norm_num
      · change (0 : ℝ) + 0 + (3 / 4 - 1 / 4) ^ 2 = 1 / 4
        norm_num
    · have hi' := (Finset.mem_filter.1 hi).2
      cases b <;> fin_cases i <;> first | exact (hi' rfl).elim | simp

end Published2.NormalPosition
