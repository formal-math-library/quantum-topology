/-
The Borromean rings as three ellipses in Euclidean 3-space: deleting one ring leaves a trivial
link with two components.
-/
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.UnitUnlink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# The Borromean rings as three ellipses

The three ellipses `(2 cos t, sin t, 0)`, `(0, 2 cos t, sin t)` and `(sin t, 0, 2 cos t)` lie in
the three coordinate planes and are pairwise disjoint: they form the Borromean rings.  Two of them
are moved apart inside their family of planes, so any two of them form a trivial link.

## Main definitions and results

* `Knot.borromeanEllipses`: the link of the three ellipses.
* `Knot.equivalent_sublink_borromeanEllipses_unlink`: the sublink obtained by deleting one of the
  ellipses is equivalent to the trivial link with two components.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The ellipse with semi-axes `2` on the coordinate axis `i` and `1` on the next one, in the
plane of these two axes. -/
def borromeanEllipse : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)
  | 0, t => !₂[2 * Real.cos t, Real.sin t, 0]
  | 1, t => !₂[0, 2 * Real.cos t, Real.sin t]
  | 2, t => !₂[Real.sin t, 0, 2 * Real.cos t]

/-- The curve with coordinates `a j + b j * cos t + c j * sin t`. -/
def affineEllipse (a b c : Fin 3 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 0 + b 0 * Real.cos t + c 0 * Real.sin t, a 1 + b 1 * Real.cos t + c 1 * Real.sin t,
    a 2 + b 2 * Real.cos t + c 2 * Real.sin t]

/-- The coordinates of an affine ellipse. -/
theorem affineEllipse_apply (a b c : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    affineEllipse a b c t j = a j + b j * Real.cos t + c j * Real.sin t := by
  fin_cases j <;> rfl

/-- An affine ellipse has period `2π`. -/
theorem periodic_affineEllipse (a b c : Fin 3 → ℝ) :
    Function.Periodic (affineEllipse a b c) (2 * Real.pi) := by
  intro t
  ext j
  simp only [affineEllipse_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- An affine ellipse is a smooth curve. -/
theorem contDiff_affineEllipse (a b c : Fin 3 → ℝ) : ContDiff ℝ ∞ (affineEllipse a b c) := by
  rw [contDiff_euclidean]
  intro j
  simp only [affineEllipse_apply]
  fun_prop

/-- The velocity of an affine ellipse, coordinate by coordinate. -/
theorem deriv_affineEllipse_apply (a b c : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    deriv (affineEllipse a b c) t j = -(b j * Real.sin t) + c j * Real.cos t := by
  have h : HasDerivAt (fun s => affineEllipse a b c s j)
      (0 + b j * -Real.sin t + c j * Real.cos t) t := by
    simp only [affineEllipse_apply]
    exact (((hasDerivAt_const t (a j)).add ((Real.hasDerivAt_cos t).const_mul (b j))).add
      ((Real.hasDerivAt_sin t).const_mul (c j)))
  rw [deriv_euclidean_apply ((contDiff_affineEllipse a b c).differentiable (by simp) t) j,
    h.deriv]
  ring

/-- An ellipse whose two axis vectors are independent has nowhere vanishing velocity. -/
theorem deriv_affineEllipse_ne_zero {a b c : Fin 3 → ℝ}
    (h : ∀ x y : ℝ, (∀ j, x * b j + y * c j = 0) → x = 0 ∧ y = 0) (t : ℝ) :
    deriv (affineEllipse a b c) t ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := h (-Real.sin t) (Real.cos t) fun j => by
    have hj : deriv (affineEllipse a b c) t j = 0 := by rw [h0]; rfl
    rw [deriv_affineEllipse_apply] at hj
    linarith
  have := Real.sin_sq_add_cos_sq t
  have h3 : Real.sin t = 0 := neg_eq_zero.1 h1
  rw [h3, h2] at this
  norm_num at this

/-- An ellipse whose two axis vectors are independent is injective modulo its period. -/
theorem affineEllipse_injective {a b c : Fin 3 → ℝ}
    (h : ∀ x y : ℝ, (∀ j, x * b j + y * c j = 0) → x = 0 ∧ y = 0) {s t : ℝ}
    (e : affineEllipse a b c s = affineEllipse a b c t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := h (Real.cos s - Real.cos t) (Real.sin s - Real.sin t) fun j => by
    have hj : affineEllipse a b c s j = affineEllipse a b c t j := by rw [e]
    simp only [affineEllipse_apply] at hj
    linarith
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)

/-- Each of the three ellipses as an affine ellipse. -/
theorem borromeanEllipse_eq :
    borromeanEllipse 0 = affineEllipse 0 ![2, 0, 0] ![0, 1, 0] ∧
      borromeanEllipse 1 = affineEllipse 0 ![0, 2, 0] ![0, 0, 1] ∧
      borromeanEllipse 2 = affineEllipse 0 ![0, 0, 2] ![1, 0, 0] := by
  refine ⟨funext fun t => ?_, funext fun t => ?_, funext fun t => ?_⟩ <;>
    ext j <;> fin_cases j <;> simp [borromeanEllipse, affineEllipse]

/-- Two different ellipses among the three are disjoint. -/
theorem borromeanEllipse_ne {i j : Fin 3} (hij : i ≠ j) (s t : ℝ) :
    borromeanEllipse i s ≠ borromeanEllipse j t := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2 ^ 2) h
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (simp [borromeanEllipse] at h0 h1 h2; simp only [h0, h1, h2, mul_pow] at hs ht; nlinarith)

/-- The velocity of each of the three ellipses vanishes nowhere, and each is injective modulo
its period. -/
theorem borromeanEllipse_regular (i : Fin 3) :
    ContDiff ℝ ∞ (borromeanEllipse i) ∧ Function.Periodic (borromeanEllipse i) (2 * Real.pi) ∧
      (∀ t, deriv (borromeanEllipse i) t ≠ 0) ∧
      ∀ s t, borromeanEllipse i s = borromeanEllipse i t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨e0, e1, e2⟩ := borromeanEllipse_eq
  have key : ∀ b c : Fin 3 → ℝ, (∀ x y : ℝ, (∀ j, x * b j + y * c j = 0) → x = 0 ∧ y = 0) →
      ∀ γ, γ = affineEllipse 0 b c → ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
        (∀ t, deriv γ t ≠ 0) ∧ ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    rintro b c h γ rfl
    exact ⟨contDiff_affineEllipse _ _ _, periodic_affineEllipse _ _ _,
      deriv_affineEllipse_ne_zero h, fun s t => affineEllipse_injective h⟩
  fin_cases i
  · exact key _ _ (fun x y h => ⟨by simpa using h 0, by simpa using h 1⟩) _ e0
  · exact key _ _ (fun x y h => ⟨by simpa using h 1, by simpa using h 2⟩) _ e1
  · exact key _ _ (fun x y h => ⟨by simpa using h 2, by simpa using h 0⟩) _ e2

/-- The Borromean rings: the link of the three ellipses. -/
def borromeanEllipses : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff borromeanEllipse (fun i => (borromeanEllipse_regular i).1)
    (fun i => (borromeanEllipse_regular i).2.1) (fun i => (borromeanEllipse_regular i).2.2.1)
    fun i j s t h => by
      by_cases hij : i = j
      · subst hij
        exact ⟨rfl, (borromeanEllipse_regular i).2.2.2 s t h⟩
      · exact absurd h (borromeanEllipse_ne hij s t)

@[simp] theorem borromeanEllipses_apply (i : Fin 3) (t : ℝ) :
    borromeanEllipses i t = borromeanEllipse i t :=
  rfl

/-- The first two ellipses form a trivial link: the second is turned into a round circle of the
plane of the first while it is carried away from it. -/
theorem isotopic_sublink_borromeanEllipses_unlink :
    (borromeanEllipses.sublink Fin.castSuccEmb).IsotopicB (unlink 2) := by
  let A : ℝ → Fin 2 → Fin 3 → ℝ := fun u => ![0, ![u * (3 + 8 * (1 - u)), 0, 0]]
  let B : ℝ → Fin 2 → Fin 3 → ℝ := fun u => ![![2 - u, 0, 0], ![u, 2 - 2 * u, 0]]
  let C : ℝ → Fin 2 → Fin 3 → ℝ := fun u => ![![0, 1, 0], ![0, u, 1 - u]]
  have hind : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 2, ∀ x y : ℝ,
      (∀ j, x * B u i j + y * C u i j = 0) → x = 0 ∧ y = 0 := by
    intro u hu i x y h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases i
    · simp [B, C] at h0 h1
      exact ⟨h0.resolve_right (by linarith [hu.2]), h1⟩
    · simp [B, C] at h0 h1 h2
      rcases h0 with hx | hu0
      · subst hx
        rcases h2 with hy | hu1
        · exact ⟨rfl, hy⟩
        · have hu' : u = 1 := by linarith
          subst hu'
          exact ⟨rfl, by simpa using h1⟩
      · subst hu0
        simp at h1 h2
        exact ⟨h1, h2⟩
  have hsep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t,
      affineEllipse (A u 0) (B u 0) (C u 0) s ≠ affineEllipse (A u 1) (B u 1) (C u 1) t := by
    intro u hu s t e
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp only [affineEllipse_apply] at h0 h1 h2
    simp [A, B, C] at h0 h1 h2
    by_cases hu2 : u < 1 / 2
    · have hst : Real.sin t = 0 := h2.resolve_left (by linarith)
      have ht := Real.sin_sq_add_cos_sq t
      rw [hst] at ht h1
      have hc : Real.cos t ^ 2 = 1 := by linarith
      have hsq : Real.sin s ^ 2 = (2 - 2 * u) ^ 2 := by
        rw [h1, mul_zero, add_zero, mul_pow, hc, mul_one]
      have h3 := Real.sin_sq_le_one s
      nlinarith
    · push Not at hu2
      have h3 := mul_le_mul_of_nonneg_left (Real.cos_le_one s) (by linarith [hu.2] : 0 ≤ 2 - u)
      have h4 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hu.1
      nlinarith [hu.2, mul_nonneg hu.1 (sub_nonneg.2 hu.2)]
  refine Link.isotopic_of_curveFamily _ _
    (fun u i t => affineEllipse (A u i) (B u i) (C u i) t) ?_
    (fun u _ i => periodic_affineEllipse _ _ _)
    (fun u hu i t => deriv_affineEllipse_ne_zero (hind u hu i) t) ?_ ?_ ?_
  · intro i
    rw [contDiff_euclidean]
    intro j
    simp only [affineEllipse_apply]
    fin_cases i <;> fin_cases j <;> simp [A, B, C] <;> fun_prop
  · intro u hu i j s t h
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, affineEllipse_injective (hind u hu 0) h⟩
    · exact absurd h (hsep u hu s t)
    · exact absurd h.symm (hsep u hu t s)
    · exact ⟨rfl, affineEllipse_injective (hind u hu 1) h⟩
  · intro i t
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, C, affineEllipse, borromeanEllipses, borromeanEllipse, Link.sublink]
  · intro i t
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, C, affineEllipse, unlink, unlinkCurve, Matrix.cons_val_two]

/-- The cyclic exchange of the coordinates, a linear map of determinant `1`, carries each ellipse
to the next, so it fixes the isotopy class of the rings while it moves their numbers. -/
theorem isotopic_sublink_borromeanEllipses_succ {m : ℕ} (f : Fin m ↪ Fin 3) :
    (borromeanEllipses.sublink (f.trans (finRotate 3).toEmbedding)).IsotopicB
      (borromeanEllipses.sublink f) := by
  have hdet : 0 < (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det := by
    simp [Matrix.det_fin_three]
  refine Link.fixesIsotopyClasses_toLin_of_det_pos (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    hdet _ _ fun i t => ?_
  show borromeanEllipse (finRotate 3 (f i)) t = _
  show _ = Matrix.toLin _ _ _ (borromeanEllipse (f i) t)
  generalize f i = k
  ext j
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, borromeanEllipse]

/-- The rings with one of them deleted form a trivial link with two components, its numbering
apart. -/
theorem equivalent_sublink_borromeanEllipses_unlink (k : Fin 3) :
    (borromeanEllipses.sublink (Fin.succAboveEmb k)).Equivalent (unlink 2) := by
  have h01 : (borromeanEllipses.sublink Fin.castSuccEmb).Equivalent (unlink 2) :=
    isotopic_sublink_borromeanEllipses_unlink.equivalent
  have h12 := (isotopic_sublink_borromeanEllipses_succ Fin.castSuccEmb).equivalent.trans h01
  have h20 :=
    (isotopic_sublink_borromeanEllipses_succ
      (Fin.castSuccEmb.trans (finRotate 3).toEmbedding)).equivalent.trans h12
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have e : borromeanEllipses.sublink (Fin.succAboveEmb (0 : Fin 3)) =
        borromeanEllipses.sublink (Fin.castSuccEmb.trans (finRotate 3).toEmbedding) := by
      ext i t
      fin_cases i <;> rfl
    rw [e]
    exact h12
  · have e : borromeanEllipses.sublink (Fin.succAboveEmb (1 : Fin 3)) =
        (borromeanEllipses.sublink
          ((Fin.castSuccEmb.trans (finRotate 3).toEmbedding).trans
            (finRotate 3).toEmbedding)).reindex (Equiv.swap 0 1) := by
      ext i t
      fin_cases i <;> rfl
    rw [e]
    exact (Link.equivalent_reindex _ _).symm.trans h20
  · have e : borromeanEllipses.sublink (Fin.succAboveEmb (2 : Fin 3)) =
        borromeanEllipses.sublink Fin.castSuccEmb := by
      ext i t
      fin_cases i <;> rfl
    rw [e]
    exact h01

end Knot
