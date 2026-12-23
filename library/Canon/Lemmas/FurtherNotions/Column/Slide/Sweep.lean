/-
Sweeping a flat strip of three-space to one side of the third coordinate axis.
-/
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.SlideShear

/-!
# Sweeping a strip past an axis

A compactly supported isotopy of `ℝ³` sweeps the straight flat strip `Skein.slideStrip 0` to the
strip `Skein.slideStrip 1` which passes the third coordinate axis on one side.

## Main results

* `FurtherNotions.Column.exists_isCompactIsotopy_slideStrip_zero`: the sweep.
* `FurtherNotions.Column.disjoint_slideStrip_standardCylinder`: the strips on the two sides of the axis
  miss the standard cylinder about the axis.
-/

open Set Function Skein Skein.BallStandard

open scoped ContDiff

noncomputable section

namespace FurtherNotions.Column

/-- The coefficient of the small shear is nonnegative. -/
theorem slideCoeff_nonneg (s : ℝ) (p : E3) : 0 ≤ slideCoeff s p :=
  mul_nonneg (div_nonneg (Real.smoothTransition.nonneg s) (by norm_num))
    (mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _))

/-- **Sweeping a strip to one side of the axis.**  There is a compactly supported isotopy of
`ℝ³`, supported in the cube of half-width `5 / 2`, whose map at the time `1` carries the part in
the standard ball of the straight strip onto that of the slide strip on the side `y > 0` of the
third coordinate axis and the first coordinate axis onto the middle line of this strip, and which
never decreases the second coordinate. -/
theorem exists_isCompactIsotopy_slideStrip_zero :
    ∃ D : ℝ → E3 → E3, Fibred.IsCompactIsotopy D (centredCube (5 / 2)) ∧
      D 1 '' (slideStrip 0 ∩ standardBall) = slideStrip 1 ∩ standardBall ∧
      D 1 '' ({p | p 2 = 0 ∧ p 1 = 0} ∩ standardBall) =
        {p | p 2 = 0 ∧ p 1 = plateau (p 0)} ∩ standardBall ∧
      ∀ s p, p 1 ≤ D s p 1 := by
  refine ⟨_, isCompactIsotopy_slideCoeff.iterate 60, ?_, ?_, fun s p => ?_⟩
  · have hn : ∀ n : ℕ, n ≤ 60 →
        (fun x : E3 => x + slideCoeff 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[n] ''
          (slideStrip 0 ∩ standardBall) = slideStrip (n / 60) ∩ standardBall := by
      intro n
      induction n with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro hn
        have hn' : (n : ℝ) ≤ 59 := by exact_mod_cast Nat.le_of_succ_le_succ hn
        rw [Function.iterate_succ', image_comp, ih (Nat.le_of_succ_le hn),
          image_slideStrip_inter_standardBall
            (by linarith [div_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 60)])
            (by linarith)]
        congr 2
        push_cast
        ring
    have h := hn 60 le_rfl
    have e : ((60 : ℕ) : ℝ) / 60 = 1 := by norm_num
    rw [e] at h
    exact h
  · have hg : ∀ p : E3, p 2 = 0 → p 1 = 0 →
        (fun x : E3 => x + slideCoeff 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[60] p =
          p + plateau (p 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      intro p h2 h1
      rw [iterate_slideCoeff_graph 1 (ε := 0) (by norm_num) (by norm_num) h2 (by rw [h1, zero_mul]),
        Real.smoothTransition.one]
      norm_num
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_image, mem_standardBall_iff]
    constructor
    · rintro ⟨p, ⟨⟨h2, h1⟩, hB⟩, rfl⟩
      rw [hg p h2 h1]
      have hpl : |plateau (p 0)| ≤ 1 := by
        rw [plateau, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      simp [h2, h1, hB.1, hpl.trans (by norm_num : (1 : ℝ) ≤ 3)]
    · rintro ⟨⟨h2, h1⟩, hB⟩
      refine ⟨q - plateau (q 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
        by simp [h2, h1, hB.1], ?_⟩
      rw [hg _ (by simp [h2]) (by simp [h1])]
      simp
  · have hn : ∀ (n : ℕ) (q : E3), q 1 ≤
        (fun x : E3 => x + slideCoeff s x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[n] q 1 := by
      intro n
      induction n with
      | zero => intro q; simp
      | succ n ih =>
        intro q
        rw [Function.iterate_succ_apply]
        refine le_trans ?_ (ih _)
        have : (q + slideCoeff s q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 =
            q 1 + slideCoeff s q := by simp
        rw [this]
        linarith [slideCoeff_nonneg s q]
    exact hn 60 p

/-! ### The strips and the cylinder -/

/-- The slide strips on the two sides of the third coordinate axis miss the standard
cylinder. -/
theorem disjoint_slideStrip_standardCylinder {ε : ℝ} (hε : |ε| = 1) :
    Disjoint (slideStrip ε) standardCylinder := by
  rw [disjoint_left]
  rintro p ⟨-, hp1⟩ hpc
  have hpc' : p 0 * p 0 + p 1 * p 1 ≤ 1 / 4 := hpc
  have hpl : plateau (p 0) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [mul_self_nonneg (p 1)])
  rw [hpl, mul_one] at hp1
  have h1 := abs_le.1 hp1
  have hp0 := mul_self_nonneg (p 0)
  rcases (abs_eq (zero_le_one' ℝ)).1 hε with h | h <;> rw [h] at h1
  · nlinarith [mul_nonneg (by linarith [h1.1] : (0 : ℝ) ≤ p 1 - 3 / 4)
      (by linarith [h1.1] : (0 : ℝ) ≤ p 1 + 3 / 4)]
  · nlinarith [mul_nonneg (by linarith [h1.2] : (0 : ℝ) ≤ -p 1 - 3 / 4)
      (by linarith [h1.2] : (0 : ℝ) ≤ -p 1 + 3 / 4)]

end FurtherNotions.Column
