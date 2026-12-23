/-
Lemmas only: alternating weights make the composite of the two maps of a triangle null homotopic.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.AlgebraCancel
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations

/-!
# Cancellation of the lower pairs

Put a weight on the triangles of the first map that alternates in their labels, twisted by the
relative sign `σ` of the two basic triangles at the tops.  Where the labelled counts at the tops
are symmetric after that twist, the weighted count at the tops then vanishes in every
multiplicity.  If moreover no disc leaves either top in any multiplicity, the equation of
associativity says that the composite of the two weighted maps is null homotopic by minus the
weighted count of rectangles, coefficient by coefficient.

## Main results

* `FloerTheory.SignedRectangles.levelCount_alternating_eq_zero`: the count at the tops vanishes.
* `FloerTheory.SignedRectangles.convolve_eq_add_of_rows`: the composite is null homotopic.
-/

open FloerAnalysis.FlavourLevels (convolve)

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R]

/-- **The count at the tops vanishes.**  If the counts of the labels of one multiplicity are
symmetric after the twist by the powers of `σ`, weights that are a multiple of `(-σ⁻¹) ^ k` on
the label `k` cancel them. -/
theorem levelCount_alternating_eq_zero {T : Type*} {M : T → ℤ → Prop} {n : ℤ}
    [Finite {t // M t n}] (lab : T → ℤ) (w ω : T → R) (σ : Rˣ) (e : R)
    (hω : ∀ t, M t n → ω t = e * (((-σ⁻¹) ^ lab t : Rˣ) : R))
    (hsymm : ∀ k, ((σ ^ (-(1 - k)) : Rˣ) : R) *
        levelCount w (fun t m => M t m ∧ lab t = 1 - k) n =
      ((σ ^ (-k) : Rˣ) : R) * levelCount w (fun t m => M t m ∧ lab t = k) n) :
    levelCount (fun t => ω t * w t) M n = 0 := by
  have hlab : ∀ j, ∑ᶠ t : {t : {t // M t n} // lab t.1 = j}, w t.1.1 =
      levelCount w (fun t m => M t m ∧ lab t = j) n := fun j =>
    finsum_comp_equiv (Equiv.subtypeSubtypeEquivSubtypeInter (fun t => M t n) fun t => lab t = j)
      (f := fun t => w t.1)
  rw [levelCount, finsum_congr fun t : {t // M t n} =>
      show ω t.1 * w t.1 = e * ((((-σ⁻¹) ^ lab t.1 : Rˣ) : R) • w t.1) by
        rw [hω t.1 t.2, smul_eq_mul, mul_assoc],
    ← mul_finsum' _ _ (Set.toFinite _),
    finsum_label_neg_zpow_smul_eq_zero (fun t : {t // M t n} => lab t.1) (fun t => w t.1) σ
      fun k => by simpa only [smul_eq_mul, hlab] using hsymm k,
    mul_zero]

variable {A B C P Q V : Type*}

/-- A convolution with minus the count is minus the convolution. -/
theorem convolve_neg_left (c : A → B → ℤ → R) (d : B → C → ℤ → R) :
    convolve (-c) d = -convolve c d := by
  ext x z n
  simp [convolve, finsum_neg_distrib]

/-- A convolution with minus the count on the right is minus the convolution. -/
theorem convolve_neg_right (c : A → B → ℤ → R) (d : B → C → ℤ → R) :
    convolve c (-d) = -convolve c d := by
  ext x z n
  simp [convolve, finsum_neg_distrib]

/-- **The composite is null homotopic.**  When no disc leaves the generators `y` and `z` at the
middle vertices and the lower count at the two vanishes, the equation of associativity makes
the composite of the two maps equal to `dK + Kd`, with `K` minus the count of rectangles. -/
theorem convolve_eq_add_of_rows {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R}
    {cV : V → V → ℤ → R} {N₁ : A → B → P → ℤ → R} {N₂ : P → C → V → ℤ → R}
    {N₃ : B → C → Q → ℤ → R} {N₄ : A → Q → V → ℤ → R} {H : A → B → C → V → ℤ → R}
    {κ : A → R} {κ' : A → B → R} {μ : A → R} {y : B} {z : C}
    (hy : ∀ y' k, cB y y' k = 0) (hz : ∀ z' k, cC z z' k = 0) (hlower : ∀ q k, N₃ y z q k = 0)
    {x : A} {v : V} {n : ℤ}
    (hident : convolve (fun x p => N₁ x y p) (fun p v => N₂ p z v) x v n +
        μ x * convolve (fun y q => N₃ y z q) (fun q v => N₄ x q v) y v n +
        convolve cA (fun x' v => H x' y z v) x v n +
        κ x * convolve cB (fun y' v => H x y' z v) y v n +
        κ' x y * convolve cC (fun z' v => H x y z' v) z v n +
        convolve (fun x v' => H x y z v') cV x v n = 0) :
    convolve (fun x p => N₁ x y p) (fun p v => N₂ p z v) x v n =
      convolve (-fun x v => H x y z v) cV x v n +
        convolve cA (-fun x v => H x y z v) x v n := by
  have h₂ : convolve (fun y q => N₃ y z q) (fun q v => N₄ x q v) y v n = 0 := by
    simp [convolve, hlower]
  have h₄ : convolve cB (fun y' v => H x y' z v) y v n = 0 := by simp [convolve, hy]
  have h₅ : convolve cC (fun z' v => H x y z' v) z v n = 0 := by simp [convolve, hz]
  rw [h₂, h₄, h₅] at hident
  simp only [convolve_neg_left, convolve_neg_right, Pi.neg_apply]
  linear_combination hident

end FloerTheory.SignedRectangles
