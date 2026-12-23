/-
Links whose components carry the height function `3 i + cos s`.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Analysis.OddLoopAngle
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Links with cosine heights

A *cosine-height link* is a link in `ℝ³` whose `i`-th component is
`s ↦ (x i s, y i s, 3 i + cos s)`: the components lie in disjoint horizontal slabs, and on each
component the height has one maximum (at `s = 0`) and one minimum (at `s = π`), the parameters `s`
and `-s` being the two points at the same height.

## Main results

* `Knot.exists_isotopic_of_cosHeight_family`: a smooth family of systems of plane curves
  `(X u i, Y u i)` such that the two points at the same height never lie above each other and the
  velocity at the top and at the bottom is not zero gives an isotopy of cosine-height links.
* `Knot.isotopic_unlink_of_height_eq`: a link on whose `i`-th component the height is
  `3 i + cos (s - b i)` is isotopic to the standard trivial link `Knot.unlink n`.
* `Knot.isotopic_unlink_of_cosHeight`: the same for base parameters `b i = 0`, in coordinates.
  The isotopy has four stages: the midpoints of the pairs of points at the same height are moved
  onto the vertical axis (`Knot.exists_isotopic_oddPart`); the resulting double helix is
  untwisted by a rotation about the axis depending on the height
  (`Knot.exists_isotopic_rotate`, with the angle of `Complex.exists_contDiff_rotation_of_odd`); the
  untwisted curve is moved along straight segments onto a round circle
  (`Knot.exists_isotopic_straighten`); the stack of round circles is laid flat
  (`Knot.isotopic_unlink_of_stack`).
-/

open scoped Manifold ContDiff Real

namespace Knot

/-- If two heights `3 i + cos s` and `3 j + cos t` agree then `i = j` and `cos s = cos t`. -/
theorem eq_of_cosHeight_eq {i j : ℕ} {s t : ℝ}
    (h : 3 * (i : ℝ) + Real.cos s = 3 * (j : ℝ) + Real.cos t) :
    i = j ∧ Real.cos s = Real.cos t := by
  have hij : i = j := by
    have h3 : |(i : ℝ) - (j : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;>
        linarith [Real.neg_one_le_cos s, Real.cos_le_one s, Real.neg_one_le_cos t,
          Real.cos_le_one t]
    have h4 : |((i : ℤ) : ℝ) - ((j : ℤ) : ℝ)| < 1 := by simpa using h3
    have h5 : (i : ℤ) = (j : ℤ) := by
      rw [← Int.cast_sub, ← Int.cast_abs] at h4
      have h6 : |(i : ℤ) - (j : ℤ)| < 1 := by exact_mod_cast h4
      have h7 := abs_lt.mp h6
      omega
    exact_mod_cast h5
  subst hij
  exact ⟨rfl, by linarith⟩

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro x
  have h : (fun y => f (y + c)) = f := funext hf
  rw [← deriv_comp_add_const, h]

/-- A zero of the sine is congruent to `0` or to `π` modulo `2π`. -/
theorem exists_int_of_sin_eq_zero {t : ℝ} (h : Real.sin t = 0) :
    ∃ k : ℤ, t = 0 + k * (2 * π) ∨ t = π + k * (2 * π) := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine ⟨k, Or.inl ?_⟩
    rw [← hm]
    push_cast
    ring
  · refine ⟨k, Or.inr ?_⟩
    rw [← hm]
    push_cast
    ring

variable {n : ℕ}

/-- **Isotopy of cosine-height links.**  Let `(X u i, Y u i)` be a jointly smooth family of systems
of `2π`-periodic plane curves such that, for `0 ≤ u ≤ 1`, the points with parameters `s` and `-s`
differ whenever `sin s ≠ 0`, and the velocity at `0` and at `π` is not zero.  If the link `L` has
the components `s ↦ (X 0 i s, Y 0 i s, 3 i + cos s)`, then the curves
`s ↦ (X 1 i s, Y 1 i s, 3 i + cos s)` are the components of a link isotopic to `L`. -/
theorem exists_isotopic_of_cosHeight_family
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (X Y : ℝ → Fin n → ℝ → ℝ)
    (hX : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 i p.2)
    (hY : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 i p.2)
    (hXper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (X u i) (2 * π))
    (hYper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Y u i) (2 * π))
    (hsym : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i s, Real.sin s ≠ 0 →
      X u i s = X u i (-s) → Y u i s = Y u i (-s) → False)
    (hd0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, deriv (X u i) 0 = 0 → deriv (Y u i) 0 = 0 → False)
    (hdπ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, deriv (X u i) π = 0 → deriv (Y u i) π = 0 → False)
    (h0 : ∀ i s, L i s = !₂[X 0 i s, Y 0 i s, 3 * ((i : ℕ) : ℝ) + Real.cos s]) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i s, L' i s = !₂[X 1 i s, Y 1 i s, 3 * ((i : ℕ) : ℝ) + Real.cos s]) ∧ L.IsotopicB L' := by
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i s =>
    !₂[X u i s, Y u i s, 3 * ((i : ℕ) : ℝ) + Real.cos s] with hΓdef
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := by
    intro i
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [hΓdef] using hX i
    · simpa [hΓdef] using hY i
    · have : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 * ((i : ℕ) : ℝ) + Real.cos p.2 :=
        contDiff_const.add (Real.contDiff_cos.comp contDiff_snd)
      simpa [hΓdef] using this
  have hXs : ∀ u i, ContDiff ℝ ∞ (X u i) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact (hX i).comp h
  have hYs : ∀ u i, ContDiff ℝ ∞ (Y u i) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact (hY i).comp h
  have hΓs : ∀ u i, ContDiff ℝ ∞ (Γ u i) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact (hΓ i).comp h
  have hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * π) := by
    intro u hu i s
    simp only [hΓdef]
    rw [hXper u hu i s, hYper u hu i s, Real.cos_add_two_pi]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i t h
    have hdiff : DifferentiableAt ℝ (Γ u i) t := (hΓs u i).differentiable (by simp) t
    have e0 : deriv (X u i) t = 0 := by
      have := deriv_euclidean_apply hdiff 0
      rw [h] at this
      simpa [hΓdef] using this.symm
    have e1 : deriv (Y u i) t = 0 := by
      have := deriv_euclidean_apply hdiff 1
      rw [h] at this
      simpa [hΓdef] using this.symm
    have e2 : Real.sin t = 0 := by
      have h2 := deriv_euclidean_apply hdiff 2
      rw [h] at h2
      have h3 : HasDerivAt (fun x => 3 * ((i : ℕ) : ℝ) + Real.cos x) (-Real.sin t) t :=
        (Real.hasDerivAt_cos t).const_add _
      have h4 : deriv (fun x => Γ u i x 2) t = -Real.sin t := by
        simp [hΓdef]
      rw [h4] at h2
      simpa using h2.symm
    obtain ⟨k, hk | hk⟩ := exists_int_of_sin_eq_zero e2
    · have pX := (periodic_deriv (hXper u hu i)).int_mul k 0
      have pY := (periodic_deriv (hYper u hu i)).int_mul k 0
      rw [← hk, e0] at pX
      rw [← hk, e1] at pY
      exact hd0 u hu i pX.symm pY.symm
    · have pX := (periodic_deriv (hXper u hu i)).int_mul k π
      have pY := (periodic_deriv (hYper u hu i)).int_mul k π
      rw [← hk, e0] at pX
      rw [← hk, e1] at pY
      exact hdπ u hu i pX.symm pY.symm
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u hu i j s t h
    have hx : X u i s = X u j t := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simpa [hΓdef] using this
    have hy : Y u i s = Y u j t := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      simpa [hΓdef] using this
    have hz : 3 * ((i : ℕ) : ℝ) + Real.cos s = 3 * ((j : ℕ) : ℝ) + Real.cos t := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simpa [hΓdef] using this
    obtain ⟨hij, hcos⟩ := eq_of_cosHeight_eq hz
    have hij' : i = j := Fin.ext hij
    subst hij'
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hcos
    · exact ⟨-k, by rw [hk]; push_cast; ring⟩
    · -- `t` is congruent to `-s`
      have ht : t = -s + k * (2 * π) := by rw [hk]; ring
      have hx' : X u i s = X u i (-s) := by
        rw [hx, ht]
        exact (hXper u hu i).int_mul k (-s)
      have hy' : Y u i s = Y u i (-s) := by
        rw [hy, ht]
        exact (hYper u hu i).int_mul k (-s)
      have hsin : Real.sin s = 0 := by
        by_contra hne
        exact hsym u hu i s hne hx' hy'
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
      exact ⟨m - k, by rw [ht, ← hm]; push_cast; ring⟩
  refine ⟨Link.ofContDiff (Γ 1) (hΓs 1) (hper 1 ⟨zero_le_one, le_rfl⟩)
    (hderiv 1 ⟨zero_le_one, le_rfl⟩) (hinj 1 ⟨zero_le_one, le_rfl⟩), fun i s => rfl, ?_⟩
  exact Link.isotopic_of_curveFamily _ _ Γ hΓ hper hderiv hinj (fun i t => (h0 i t).symm)
    (fun i t => rfl)

/-- The derivative of `s ↦ f (-s)`. -/
theorem hasDerivAt_comp_neg {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' (-s)) :
    HasDerivAt (fun t => f (-t)) (-f') s := by
  have h := hf.comp s (hasDerivAt_neg s)
  rw [mul_neg_one] at h
  exact h

/-- The odd part `s ↦ (f s - f (-s)) / 2` of a real function. -/
noncomputable def oddPart (f : ℝ → ℝ) (s : ℝ) : ℝ := (f s - f (-s)) / 2

/-- The odd part of a smooth function is smooth. -/
theorem contDiff_oddPart {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (oddPart f) :=
  (hf.sub (hf.comp contDiff_neg)).div_const 2

/-- The odd part of a periodic function is periodic. -/
theorem periodic_oddPart {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (oddPart f) c := by
  intro s
  have h1 : f (-(s + c)) = f (-s) := by
    rw [neg_add, ← sub_eq_add_neg]
    exact hf.sub_eq (-s)
  simp only [oddPart, hf s, h1]

/-- The odd part of a function is an odd function. -/
theorem oddPart_neg (f : ℝ → ℝ) (s : ℝ) : oddPart f (-s) = -oddPart f s := by
  simp only [oddPart, neg_neg]
  ring

/-- The odd part of `f` vanishes at `s` exactly when `f s = f (-s)`. -/
theorem oddPart_eq_zero_iff {f : ℝ → ℝ} {s : ℝ} : oddPart f s = 0 ↔ f s = f (-s) := by
  simp only [oddPart]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    simp

/-- Where the derivative of `f` takes the same value at `s` and at `-s`, this value is also the
derivative of the odd part of `f` at `s`. -/
theorem deriv_oddPart {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s : ℝ}
    (hs : deriv f (-s) = deriv f s) : deriv (oddPart f) s = deriv f s := by
  have h1 : HasDerivAt f (deriv f s) s := (hf.differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt f (deriv f (-s)) (-s) := (hf.differentiable (by simp) (-s)).hasDerivAt
  have h3 : HasDerivAt (oddPart f) ((deriv f s - -deriv f (-s)) / 2) s :=
    (h1.sub (hasDerivAt_comp_neg h2)).div_const 2
  rw [h3.deriv, hs]
  ring

/-- The derivative of a `2π`-periodic function takes the same value at `-π` and at `π`. -/
theorem deriv_neg_pi_eq {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) :
    deriv f (-π) = deriv f π := by
  have h := periodic_deriv hf (-π)
  rw [show -π + 2 * π = π by ring] at h
  exact h.symm

/-- **Passing to the odd part.**  A cosine-height link with the plane curves `(x i, y i)` is
isotopic to the cosine-height link with their odd parts: the midpoints of the pairs of points at
the same height are moved onto the vertical axis. -/
theorem exists_isotopic_oddPart
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (x y : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    (hxper : ∀ i, Function.Periodic (x i) (2 * π)) (hyper : ∀ i, Function.Periodic (y i) (2 * π))
    (hsym : ∀ i s, Real.sin s ≠ 0 → x i s = x i (-s) → y i s = y i (-s) → False)
    (hd0 : ∀ i, deriv (x i) 0 = 0 → deriv (y i) 0 = 0 → False)
    (hdπ : ∀ i, deriv (x i) π = 0 → deriv (y i) π = 0 → False)
    (hL : ∀ i s, L i s = !₂[x i s, y i s, 3 * ((i : ℕ) : ℝ) + Real.cos s]) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i s, L' i s = !₂[oddPart (x i) s, oddPart (y i) s,
        3 * ((i : ℕ) : ℝ) + Real.cos s]) ∧ L.IsotopicB L' := by
  -- the family `(1 - u / 2) f s - (u / 2) f (-s)` for `f = x i` and `f = y i`
  have smooth : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1 / 2) * f p.2 - p.1 / 2 * f (-p.2) := by
    intro f hf
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.2 := hf.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => f (-p.2) := hf.comp contDiff_snd.neg
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 / 2 := contDiff_fst.div_const 2
    exact ((contDiff_const.sub h3).mul h1).sub (h3.mul h2)
  have periodic : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) → ∀ u : ℝ,
      Function.Periodic (fun s => (1 - u / 2) * f s - u / 2 * f (-s)) (2 * π) := by
    intro f hf u s
    have h1 : f (-(s + 2 * π)) = f (-s) := by
      rw [neg_add, ← sub_eq_add_neg]
      exact hf.sub_eq (-s)
    simp only [hf s, h1]
  have derivAt : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ u s : ℝ, deriv f (-s) = deriv f s →
      deriv (fun s => (1 - u / 2) * f s - u / 2 * f (-s)) s = deriv f s := by
    intro f hf u s hs
    have h1 : HasDerivAt f (deriv f s) s := (hf.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt f (deriv f (-s)) (-s) := (hf.differentiable (by simp) (-s)).hasDerivAt
    have h3 : HasDerivAt (fun s => (1 - u / 2) * f s - u / 2 * f (-s))
        ((1 - u / 2) * deriv f s - u / 2 * -deriv f (-s)) s :=
      (h1.const_mul (1 - u / 2)).sub ((hasDerivAt_comp_neg h2).const_mul (u / 2))
    rw [h3.deriv, hs]
    ring
  obtain ⟨L', hL', hiso⟩ := exists_isotopic_of_cosHeight_family L
    (fun u i s => (1 - u / 2) * x i s - u / 2 * x i (-s))
    (fun u i s => (1 - u / 2) * y i s - u / 2 * y i (-s))
    (fun i => smooth _ (hx i)) (fun i => smooth _ (hy i))
    (fun u _ i => periodic _ (hxper i) u) (fun u _ i => periodic _ (hyper i) u)
    (fun u _ i s hs h1 h2 => by
      simp only [neg_neg] at h1 h2
      exact hsym i s hs (by linarith) (by linarith))
    (fun u _ i h1 h2 => by
      rw [derivAt _ (hx i) u 0 (by rw [neg_zero])] at h1
      rw [derivAt _ (hy i) u 0 (by rw [neg_zero])] at h2
      exact hd0 i h1 h2)
    (fun u _ i h1 h2 => by
      rw [derivAt _ (hx i) u π (deriv_neg_pi_eq (hxper i))] at h1
      rw [derivAt _ (hy i) u π (deriv_neg_pi_eq (hyper i))] at h2
      exact hdπ i h1 h2)
    (fun i s => by rw [hL]; simp)
  refine ⟨L', fun i s => ?_, hiso⟩
  rw [hL']
  congr 1
  ext k
  fin_cases k
  · simp [oddPart]; ring
  · simp [oddPart]; ring
  · simp

/-- A rotation of the plane has no kernel. -/
theorem eq_zero_of_rotate_eq_zero {a b φ : ℝ} (h1 : a * Real.cos φ - b * Real.sin φ = 0)
    (h2 : a * Real.sin φ + b * Real.cos φ = 0) : a = 0 ∧ b = 0 := by
  have hcs := Real.cos_sq_add_sin_sq φ
  constructor
  · have h : a * (Real.cos φ ^ 2 + Real.sin φ ^ 2) =
        (a * Real.cos φ - b * Real.sin φ) * Real.cos φ +
          (a * Real.sin φ + b * Real.cos φ) * Real.sin φ := by ring
    rw [hcs, h1, h2] at h
    linarith
  · have h : b * (Real.cos φ ^ 2 + Real.sin φ ^ 2) =
        (a * Real.sin φ + b * Real.cos φ) * Real.cos φ -
          (a * Real.cos φ - b * Real.sin φ) * Real.sin φ := by ring
    rw [hcs, h1, h2] at h
    linarith

/-- The derivative of a product at a zero of the first factor. -/
theorem hasDerivAt_mul_of_eq_zero {f g : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s)
    (hf0 : f s = 0) (hg : DifferentiableAt ℝ g s) :
    HasDerivAt (fun t => f t * g t) (f' * g s) s := by
  have h := hf.mul hg.hasDerivAt
  rw [hf0, zero_mul, add_zero] at h
  exact h

/-- The derivative of `p * c - q * d` at a common zero of `p` and `q`. -/
theorem deriv_mul_sub_mul_of_eq_zero {p q c d : ℝ → ℝ} {s : ℝ} (hp : DifferentiableAt ℝ p s)
    (hq : DifferentiableAt ℝ q s) (hc : DifferentiableAt ℝ c s) (hd : DifferentiableAt ℝ d s)
    (hp0 : p s = 0) (hq0 : q s = 0) :
    deriv (fun t => p t * c t - q t * d t) s = deriv p s * c s - deriv q s * d s :=
  ((hasDerivAt_mul_of_eq_zero hp.hasDerivAt hp0 hc).sub
    (hasDerivAt_mul_of_eq_zero hq.hasDerivAt hq0 hd)).deriv

/-- The derivative of `p * c + q * d` at a common zero of `p` and `q`. -/
theorem deriv_mul_add_mul_of_eq_zero {p q c d : ℝ → ℝ} {s : ℝ} (hp : DifferentiableAt ℝ p s)
    (hq : DifferentiableAt ℝ q s) (hc : DifferentiableAt ℝ c s) (hd : DifferentiableAt ℝ d s)
    (hp0 : p s = 0) (hq0 : q s = 0) :
    deriv (fun t => p t * c t + q t * d t) s = deriv p s * c s + deriv q s * d s :=
  ((hasDerivAt_mul_of_eq_zero hp.hasDerivAt hp0 hc).add
    (hasDerivAt_mul_of_eq_zero hq.hasDerivAt hq0 hd)).deriv

/-- An odd `2π`-periodic function vanishes at `0` and at `π`. -/
theorem eq_zero_of_odd_of_periodic {f : ℝ → ℝ} (hodd : ∀ s, f (-s) = -f s)
    (hper : Function.Periodic f (2 * π)) : f 0 = 0 ∧ f π = 0 := by
  constructor
  · have h := hodd 0
    rw [neg_zero] at h
    linarith
  · have h := hper (-π)
    rw [show -π + 2 * π = π by ring, hodd] at h
    linarith

/-- **Rotation depending on the height.**  A cosine-height link whose plane curves `(p i, q i)` are
odd is isotopic to the cosine-height link obtained by rotating the point at the parameter `s` of
the `i`-th component about the vertical axis by the angle `Θ i (cos s)`, for any smooth functions
`Θ i` of the height. -/
theorem exists_isotopic_rotate
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p q : Fin n → ℝ → ℝ) (hp : ∀ i, ContDiff ℝ ∞ (p i)) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hpper : ∀ i, Function.Periodic (p i) (2 * π)) (hqper : ∀ i, Function.Periodic (q i) (2 * π))
    (hpodd : ∀ i s, p i (-s) = -p i s) (hqodd : ∀ i s, q i (-s) = -q i s)
    (hne : ∀ i s, Real.sin s ≠ 0 → p i s = 0 → q i s = 0 → False)
    (hd0 : ∀ i, deriv (p i) 0 = 0 → deriv (q i) 0 = 0 → False)
    (hdπ : ∀ i, deriv (p i) π = 0 → deriv (q i) π = 0 → False)
    (Θ : Fin n → ℝ → ℝ) (hΘ : ∀ i, ContDiff ℝ ∞ (Θ i))
    (hL : ∀ i s, L i s = !₂[p i s, q i s, 3 * ((i : ℕ) : ℝ) + Real.cos s]) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i s, L' i s =
        !₂[p i s * Real.cos (Θ i (Real.cos s)) - q i s * Real.sin (Θ i (Real.cos s)),
          p i s * Real.sin (Θ i (Real.cos s)) + q i s * Real.cos (Θ i (Real.cos s)),
          3 * ((i : ℕ) : ℝ) + Real.cos s]) ∧ L.IsotopicB L' := by
  have hφ : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * Θ i (Real.cos z.2) := fun i =>
    contDiff_fst.mul ((hΘ i).comp (Real.contDiff_cos.comp contDiff_snd))
  have hc : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.cos (z.1 * Θ i (Real.cos z.2)) := fun i =>
    Real.contDiff_cos.comp (hφ i)
  have hs : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.sin (z.1 * Θ i (Real.cos z.2)) := fun i =>
    Real.contDiff_sin.comp (hφ i)
  have hp2 : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => p i z.2 := fun i => (hp i).comp contDiff_snd
  have hq2 : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => q i z.2 := fun i => (hq i).comp contDiff_snd
  have hcu : ∀ (u : ℝ) i, Differentiable ℝ fun s : ℝ => Real.cos (u * Θ i (Real.cos s)) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact ((hc i).comp h).differentiable (by simp)
  have hsu : ∀ (u : ℝ) i, Differentiable ℝ fun s : ℝ => Real.sin (u * Θ i (Real.cos s)) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact ((hs i).comp h).differentiable (by simp)
  -- the derivatives of the rotated curves at a common zero of `p i` and `q i`
  have derivX : ∀ (u : ℝ) i (s : ℝ), p i s = 0 → q i s = 0 →
      deriv (fun s => p i s * Real.cos (u * Θ i (Real.cos s)) -
        q i s * Real.sin (u * Θ i (Real.cos s))) s =
      deriv (p i) s * Real.cos (u * Θ i (Real.cos s)) -
        deriv (q i) s * Real.sin (u * Θ i (Real.cos s)) := by
    intro u i s hps hqs
    exact deriv_mul_sub_mul_of_eq_zero ((hp i).differentiable (by simp) s)
      ((hq i).differentiable (by simp) s) (hcu u i s) (hsu u i s) hps hqs
  have derivY : ∀ (u : ℝ) i (s : ℝ), p i s = 0 → q i s = 0 →
      deriv (fun s => p i s * Real.sin (u * Θ i (Real.cos s)) +
        q i s * Real.cos (u * Θ i (Real.cos s))) s =
      deriv (p i) s * Real.sin (u * Θ i (Real.cos s)) +
        deriv (q i) s * Real.cos (u * Θ i (Real.cos s)) := by
    intro u i s hps hqs
    exact deriv_mul_add_mul_of_eq_zero ((hp i).differentiable (by simp) s)
      ((hq i).differentiable (by simp) s) (hsu u i s) (hcu u i s) hps hqs
  obtain ⟨L', hL', hiso⟩ := exists_isotopic_of_cosHeight_family L
    (fun u i s => p i s * Real.cos (u * Θ i (Real.cos s)) -
      q i s * Real.sin (u * Θ i (Real.cos s)))
    (fun u i s => p i s * Real.sin (u * Θ i (Real.cos s)) +
      q i s * Real.cos (u * Θ i (Real.cos s)))
    (fun i => ((hp2 i).mul (hc i)).sub ((hq2 i).mul (hs i)))
    (fun i => ((hp2 i).mul (hs i)).add ((hq2 i).mul (hc i)))
    (fun u _ i s => by simp only [hpper i s, hqper i s, Real.cos_add_two_pi])
    (fun u _ i s => by simp only [hpper i s, hqper i s, Real.cos_add_two_pi])
    (fun u _ i s hsin h1 h2 => by
      simp only [hpodd, hqodd, Real.cos_neg] at h1 h2
      obtain ⟨hp0, hq0⟩ := eq_zero_of_rotate_eq_zero (φ := u * Θ i (Real.cos s))
        (a := p i s) (b := q i s) (by linarith) (by linarith)
      exact hne i s hsin hp0 hq0)
    (fun u _ i h1 h2 => by
      rw [derivX u i 0 (eq_zero_of_odd_of_periodic (hpodd i) (hpper i)).1
        (eq_zero_of_odd_of_periodic (hqodd i) (hqper i)).1] at h1
      rw [derivY u i 0 (eq_zero_of_odd_of_periodic (hpodd i) (hpper i)).1
        (eq_zero_of_odd_of_periodic (hqodd i) (hqper i)).1] at h2
      obtain ⟨e1, e2⟩ := eq_zero_of_rotate_eq_zero h1 h2
      exact hd0 i e1 e2)
    (fun u _ i h1 h2 => by
      rw [derivX u i π (eq_zero_of_odd_of_periodic (hpodd i) (hpper i)).2
        (eq_zero_of_odd_of_periodic (hqodd i) (hqper i)).2] at h1
      rw [derivY u i π (eq_zero_of_odd_of_periodic (hpodd i) (hpper i)).2
        (eq_zero_of_odd_of_periodic (hqodd i) (hqper i)).2] at h2
      obtain ⟨e1, e2⟩ := eq_zero_of_rotate_eq_zero h1 h2
      exact hdπ i e1 e2)
    (fun i s => by rw [hL]; simp)
  refine ⟨L', fun i s => ?_, hiso⟩
  rw [hL']
  simp

/-- **Straightening.**  A cosine-height link whose plane curves `(p i, q i)` are odd and such that
`p i s` has the sign of `sin s`, with `0 < deriv (p i) 0` and `deriv (p i) π < 0`, is isotopic to
the stack of the round circles `s ↦ (sin s, 0, 3 i + cos s)`. -/
theorem exists_isotopic_straighten
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p q : Fin n → ℝ → ℝ) (hp : ∀ i, ContDiff ℝ ∞ (p i)) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hpper : ∀ i, Function.Periodic (p i) (2 * π)) (hqper : ∀ i, Function.Periodic (q i) (2 * π))
    (hpodd : ∀ i s, p i (-s) = -p i s)
    (hpos : ∀ i s, Real.sin s ≠ 0 → 0 < Real.sin s * p i s)
    (hd0 : ∀ i, 0 < deriv (p i) 0) (hdπ : ∀ i, deriv (p i) π < 0)
    (hL : ∀ i s, L i s = !₂[p i s, q i s, 3 * ((i : ℕ) : ℝ) + Real.cos s]) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i s, L' i s = !₂[Real.sin s, 0, 3 * ((i : ℕ) : ℝ) + Real.cos s]) ∧ L.IsotopicB L' := by
  have hp2 : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => p i z.2 := fun i => (hp i).comp contDiff_snd
  have hq2 : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => q i z.2 := fun i => (hq i).comp contDiff_snd
  have h1u : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - z.1 := contDiff_const.sub contDiff_fst
  have hsin2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.sin z.2 := Real.contDiff_sin.comp contDiff_snd
  -- a convex combination of two positive numbers is positive
  have convex : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ A B : ℝ, 0 < A → 0 < B → 0 < (1 - u) * A + u * B := by
    intro u hu A B hA hB
    rcases lt_or_eq_of_le hu.2 with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hA) (mul_nonneg hu.1 hB.le)
    · rw [h]
      simpa using hB
  have derivX : ∀ (u : ℝ) i (s : ℝ), deriv (fun s => (1 - u) * p i s + u * Real.sin s) s =
      (1 - u) * deriv (p i) s + u * Real.cos s := by
    intro u i s
    have h1 : HasDerivAt (p i) (deriv (p i) s) s :=
      ((hp i).differentiable (by simp) s).hasDerivAt
    exact ((h1.const_mul (1 - u)).add ((Real.hasDerivAt_sin s).const_mul u)).deriv
  obtain ⟨L', hL', hiso⟩ := exists_isotopic_of_cosHeight_family L
    (fun u i s => (1 - u) * p i s + u * Real.sin s) (fun u i s => (1 - u) * q i s)
    (fun i => (h1u.mul (hp2 i)).add (contDiff_fst.mul hsin2)) (fun i => h1u.mul (hq2 i))
    (fun u _ i s => by simp only [hpper i s, Real.sin_add_two_pi])
    (fun u _ i s => by simp only [hqper i s])
    (fun u hu i s hsin h1 _ => by
      simp only [hpodd, Real.sin_neg] at h1
      have h0 : (1 - u) * p i s + u * Real.sin s = 0 := by linarith
      have hpos' := convex u hu _ _ (hpos i s hsin) (mul_self_pos.2 hsin)
      have : (1 - u) * (Real.sin s * p i s) + u * (Real.sin s * Real.sin s) =
          Real.sin s * ((1 - u) * p i s + u * Real.sin s) := by ring
      rw [this, h0, mul_zero] at hpos'
      exact lt_irrefl _ hpos')
    (fun u hu i h1 _ => by
      rw [derivX, Real.cos_zero] at h1
      have := convex u hu _ _ (hd0 i) one_pos
      linarith)
    (fun u hu i h1 _ => by
      rw [derivX, Real.cos_pi] at h1
      have := convex u hu _ _ (neg_pos.2 (hdπ i)) one_pos
      linarith)
    (fun i s => by rw [hL]; simp)
  refine ⟨L', fun i s => ?_, hiso⟩
  rw [hL']
  simp

/-- The stack of the round circles `s ↦ (sin s, 0, 3 i + cos s)` in the plane `y = 0` is isotopic to
the standard trivial link, the circles `t ↦ (3 i + cos t, sin t, 0)` of the plane `z = 0`. -/
theorem isotopic_unlink_of_stack
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i s, L i s = !₂[Real.sin s, 0, 3 * ((i : ℕ) : ℝ) + Real.cos s]) :
    L.IsotopicB (unlink n) := by
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i s =>
    !₂[(1 - u) * Real.sin s + u * (3 * ((i : ℕ) : ℝ) + Real.cos s), u * Real.sin s,
      (1 - u) * (3 * ((i : ℕ) : ℝ) + Real.cos s)] with hΓdef
  have h1u : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - z.1 := contDiff_const.sub contDiff_fst
  have hsin2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.sin z.2 := Real.contDiff_sin.comp contDiff_snd
  have hcos2 : ∀ i : Fin n, ContDiff ℝ ∞ fun z : ℝ × ℝ => 3 * ((i : ℕ) : ℝ) + Real.cos z.2 :=
    fun i => contDiff_const.add (Real.contDiff_cos.comp contDiff_snd)
  have hΓ : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => Γ z.1 i z.2 := by
    intro i
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [hΓdef] using (h1u.mul hsin2).add (contDiff_fst.mul (hcos2 i))
    · simpa [hΓdef] using contDiff_fst.mul hsin2
    · simpa [hΓdef] using h1u.mul (hcos2 i)
  have hder : ∀ (u : ℝ) (i : Fin n) (t : ℝ), HasDerivAt (Γ u i)
      !₂[(1 - u) * Real.cos t + u * (-Real.sin t), u * Real.cos t, (1 - u) * (-Real.sin t)] t := by
    intro u i t
    rw [hasDerivAt_euclidean_iff]
    intro k
    have d0 : HasDerivAt (fun s => (1 - u) * Real.sin s + u * (3 * ((i : ℕ) : ℝ) + Real.cos s))
        ((1 - u) * Real.cos t + u * (-Real.sin t)) t :=
      ((Real.hasDerivAt_sin t).const_mul (1 - u)).add
        (((Real.hasDerivAt_cos t).const_add (3 * ((i : ℕ) : ℝ))).const_mul u)
    have d1 : HasDerivAt (fun s => u * Real.sin s) (u * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul u
    have d2 : HasDerivAt (fun s => (1 - u) * (3 * ((i : ℕ) : ℝ) + Real.cos s))
        ((1 - u) * (-Real.sin t)) t :=
      ((Real.hasDerivAt_cos t).const_add (3 * ((i : ℕ) : ℝ))).const_mul (1 - u)
    fin_cases k
    · simpa [hΓdef] using d0
    · simpa [hΓdef] using d1
    · simpa [hΓdef] using d2
  refine Link.isotopic_of_curveFamily _ _ Γ hΓ ?_ ?_ ?_ ?_ ?_
  · intro u _ i s
    simp only [hΓdef, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro u _ i t h
    rw [(hder u i t).deriv] at h
    have e0 : (1 - u) * Real.cos t + u * (-Real.sin t) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have e1 : u * Real.cos t = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have e2 : (1 - u) * (-Real.sin t) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hcs := Real.cos_sq_add_sin_sq t
    have hc' : Real.cos t = u * Real.sin t := by linarith
    have hs' : Real.sin t = u * Real.sin t := by linarith
    have hcs' : Real.cos t = Real.sin t := by linarith
    have hc : Real.cos t = 0 := by
      have : u * Real.sin t = 0 := by rw [← hcs']; exact e1
      linarith
    have hs : Real.sin t = 0 := by linarith
    rw [hc, hs] at hcs
    norm_num at hcs
  · intro u hu i j s t h
    have eA : (1 - u) * Real.sin s + u * (3 * ((i : ℕ) : ℝ) + Real.cos s) =
        (1 - u) * Real.sin t + u * (3 * ((j : ℕ) : ℝ) + Real.cos t) := by
      simpa [hΓdef] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have eB : u * Real.sin s = u * Real.sin t := by
      simpa [hΓdef] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have eC : (1 - u) * (3 * ((i : ℕ) : ℝ) + Real.cos s) =
        (1 - u) * (3 * ((j : ℕ) : ℝ) + Real.cos t) := by
      simpa [hΓdef] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have key : (i : ℕ) = j ∧ Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t := by
      rcases lt_or_eq_of_le hu.2 with hu1 | hu1
      · have h1 : (1 - u) ≠ 0 := by linarith
        obtain ⟨hij, hcos⟩ := eq_of_cosHeight_eq (mul_left_cancel₀ h1 eC)
        refine ⟨hij, hcos, ?_⟩
        rw [hij, hcos] at eA
        have : (1 - u) * Real.sin s = (1 - u) * Real.sin t := by linarith
        exact mul_left_cancel₀ h1 this
      · rw [hu1] at eA eB
        obtain ⟨hij, hcos⟩ := eq_of_cosHeight_eq (i := i) (j := j) (s := s) (t := t) (by linarith)
        exact ⟨hij, hcos, by linarith⟩
    exact ⟨Fin.ext key.1, exists_int_sub_eq_of_cos_eq_of_sin_eq key.2.1 key.2.2⟩
  · intro i t
    rw [hL]
    simp [hΓdef]
  · intro i t
    simp [hΓdef, unlink, unlinkCurve]

/-- The real part of a rotated complex number. -/
theorem re_exp_mul_I_mul (θ a b : ℝ) :
    (Complex.exp (θ * Complex.I) * (a + b * Complex.I)).re =
      a * Real.cos θ - b * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ring

/-- **Unknotting a cosine-height link.**  Let `(x i, y i)` be smooth `2π`-periodic plane curves such
that the points with parameters `s` and `-s` differ whenever `sin s ≠ 0`, with non-zero velocity at
`0` and at `π`.  Then the link with the components `s ↦ (x i s, y i s, 3 i + cos s)` is isotopic to
the standard trivial link. -/
theorem isotopic_unlink_of_cosHeight
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (x y : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    (hxper : ∀ i, Function.Periodic (x i) (2 * π)) (hyper : ∀ i, Function.Periodic (y i) (2 * π))
    (hsym : ∀ i s, Real.sin s ≠ 0 → x i s = x i (-s) → y i s = y i (-s) → False)
    (hd0 : ∀ i, deriv (x i) 0 = 0 → deriv (y i) 0 = 0 → False)
    (hdπ : ∀ i, deriv (x i) π = 0 → deriv (y i) π = 0 → False)
    (hL : ∀ i s, L i s = !₂[x i s, y i s, 3 * ((i : ℕ) : ℝ) + Real.cos s]) :
    L.IsotopicB (unlink n) := by
  obtain ⟨L₁, hL₁, iso₁⟩ := exists_isotopic_oddPart L x y hx hy hxper hyper hsym hd0 hdπ hL
  -- the odd parts
  set p : Fin n → ℝ → ℝ := fun i => oddPart (x i) with hpdef
  set q : Fin n → ℝ → ℝ := fun i => oddPart (y i) with hqdef
  have hp : ∀ i, ContDiff ℝ ∞ (p i) := fun i => contDiff_oddPart (hx i)
  have hq : ∀ i, ContDiff ℝ ∞ (q i) := fun i => contDiff_oddPart (hy i)
  have hpper : ∀ i, Function.Periodic (p i) (2 * π) := fun i => periodic_oddPart (hxper i)
  have hqper : ∀ i, Function.Periodic (q i) (2 * π) := fun i => periodic_oddPart (hyper i)
  have hpodd : ∀ i s, p i (-s) = -p i s := fun i s => oddPart_neg _ s
  have hqodd : ∀ i s, q i (-s) = -q i s := fun i s => oddPart_neg _ s
  have hne : ∀ i s, Real.sin s ≠ 0 → p i s = 0 → q i s = 0 → False := fun i s hs h1 h2 =>
    hsym i s hs (oddPart_eq_zero_iff.1 h1) (oddPart_eq_zero_iff.1 h2)
  have dp0 : ∀ i, deriv (p i) 0 = deriv (x i) 0 := fun i =>
    deriv_oddPart (hx i) (by rw [neg_zero])
  have dq0 : ∀ i, deriv (q i) 0 = deriv (y i) 0 := fun i =>
    deriv_oddPart (hy i) (by rw [neg_zero])
  have dpπ : ∀ i, deriv (p i) π = deriv (x i) π := fun i =>
    deriv_oddPart (hx i) (deriv_neg_pi_eq (hxper i))
  have dqπ : ∀ i, deriv (q i) π = deriv (y i) π := fun i =>
    deriv_oddPart (hy i) (deriv_neg_pi_eq (hyper i))
  have hpd0 : ∀ i, deriv (p i) 0 = 0 → deriv (q i) 0 = 0 → False := fun i h1 h2 =>
    hd0 i (by rw [← dp0]; exact h1) (by rw [← dq0]; exact h2)
  have hpdπ : ∀ i, deriv (p i) π = 0 → deriv (q i) π = 0 → False := fun i h1 h2 =>
    hdπ i (by rw [← dpπ]; exact h1) (by rw [← dqπ]; exact h2)
  -- the rotation angles
  have hΘ : ∀ i, ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧
      (∀ s, Real.sin s ≠ 0 → 0 < Real.sin s *
        (p i s * Real.cos (Θ (Real.cos s)) - q i s * Real.sin (Θ (Real.cos s)))) ∧
      0 < deriv (p i) 0 * Real.cos (Θ 1) - deriv (q i) 0 * Real.sin (Θ 1) ∧
      deriv (p i) π * Real.cos (Θ (-1)) - deriv (q i) π * Real.sin (Θ (-1)) < 0 := by
    intro i
    have hder : ∀ s, HasDerivAt (fun s : ℝ => ((p i s : ℝ) : ℂ) + ((q i s : ℝ) : ℂ) * Complex.I)
        (((deriv (p i) s : ℝ) : ℂ) + ((deriv (q i) s : ℝ) : ℂ) * Complex.I) s := by
      intro s
      have h1 : HasDerivAt (p i) (deriv (p i) s) s :=
        ((hp i).differentiable (by simp) s).hasDerivAt
      have h2 : HasDerivAt (q i) (deriv (q i) s) s :=
        ((hq i).differentiable (by simp) s).hasDerivAt
      exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
    have hzero : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I = 0) → a = 0 ∧ b = 0 := by
      intro a b h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨Θ, h1, h2, h3, h4⟩ := Complex.exists_contDiff_rotation_of_odd
      (d := fun s : ℝ => ((p i s : ℝ) : ℂ) + ((q i s : ℝ) : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp (hp i).continuous).add
        ((Complex.continuous_ofReal.comp (hq i).continuous).mul continuous_const))
      (fun s => by
        simp only [hpodd, hqodd]
        push_cast
        ring)
      (fun s => by simp only [hpper i s, hqper i s])
      (fun s hs h => by
        obtain ⟨e1, e2⟩ := hzero _ _ h
        exact hne i s hs e1 e2)
      (hder 0) (hder π)
      (fun h => by
        obtain ⟨e1, e2⟩ := hzero _ _ h
        exact hpd0 i e1 e2)
      (fun h => by
        obtain ⟨e1, e2⟩ := hzero _ _ h
        exact hpdπ i e1 e2)
    refine ⟨Θ, h1, ?_, ?_, ?_⟩
    · intro s hs
      have := h2 s hs
      rwa [Complex.re_ofReal_mul, re_exp_mul_I_mul] at this
    · rwa [re_exp_mul_I_mul] at h3
    · rwa [re_exp_mul_I_mul] at h4
  choose Θ hΘs hΘ1 hΘ2 hΘ3 using hΘ
  obtain ⟨L₂, hL₂, iso₂⟩ := exists_isotopic_rotate L₁ p q hp hq hpper hqper hpodd hqodd hne
    hpd0 hpdπ Θ hΘs hL₁
  -- the rotated curves
  have hc : ∀ i, ContDiff ℝ ∞ fun s : ℝ => Real.cos (Θ i (Real.cos s)) := fun i =>
    Real.contDiff_cos.comp ((hΘs i).comp Real.contDiff_cos)
  have hs : ∀ i, ContDiff ℝ ∞ fun s : ℝ => Real.sin (Θ i (Real.cos s)) := fun i =>
    Real.contDiff_sin.comp ((hΘs i).comp Real.contDiff_cos)
  have dp₂ : ∀ i s, p i s = 0 → q i s = 0 →
      deriv (fun s => p i s * Real.cos (Θ i (Real.cos s)) -
        q i s * Real.sin (Θ i (Real.cos s))) s =
      deriv (p i) s * Real.cos (Θ i (Real.cos s)) -
        deriv (q i) s * Real.sin (Θ i (Real.cos s)) := fun i s h1 h2 =>
    deriv_mul_sub_mul_of_eq_zero ((hp i).differentiable (by simp) s)
      ((hq i).differentiable (by simp) s) ((hc i).differentiable (by simp) s)
      ((hs i).differentiable (by simp) s) h1 h2
  obtain ⟨L₃, hL₃, iso₃⟩ := exists_isotopic_straighten L₂
    (fun i s => p i s * Real.cos (Θ i (Real.cos s)) - q i s * Real.sin (Θ i (Real.cos s)))
    (fun i s => p i s * Real.sin (Θ i (Real.cos s)) + q i s * Real.cos (Θ i (Real.cos s)))
    (fun i => ((hp i).mul (hc i)).sub ((hq i).mul (hs i)))
    (fun i => ((hp i).mul (hs i)).add ((hq i).mul (hc i)))
    (fun i s => by simp only [hpper i s, hqper i s, Real.cos_add_two_pi])
    (fun i s => by simp only [hpper i s, hqper i s, Real.cos_add_two_pi])
    (fun i s => by
      simp only [hpodd, hqodd, Real.cos_neg]
      ring)
    (fun i s hsin => hΘ1 i s hsin)
    (fun i => by
      rw [dp₂ i 0 (eq_zero_of_odd_of_periodic (hpodd i) (hpper i)).1
        (eq_zero_of_odd_of_periodic (hqodd i) (hqper i)).1, Real.cos_zero]
      exact hΘ2 i)
    (fun i => by
      rw [dp₂ i π (eq_zero_of_odd_of_periodic (hpodd i) (hpper i)).2
        (eq_zero_of_odd_of_periodic (hqodd i) (hqper i)).2, Real.cos_pi]
      exact hΘ3 i)
    hL₂
  exact iso₁.trans (iso₂.trans (iso₃.trans (isotopic_unlink_of_stack L₃ hL₃)))

/-- **A link with cosine heights is trivial.**  If the height of the point of parameter `s` on the
`i`-th component of a link `L` in `ℝ³` is `3 i + cos (s - b i)`, for some base parameters `b i`,
then `L` is isotopic to the standard trivial link.  Nothing is asked of the vertical projection of
`L`. -/
theorem isotopic_unlink_of_height_eq
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (b : Fin n → ℝ)
    (hL : ∀ i s, L i s 2 = 3 * ((i : ℕ) : ℝ) + Real.cos (s - b i)) : L.IsotopicB (unlink n) := by
  have hshift : ∀ (i : Fin n) (t : ℝ), 0 < deriv (fun t : ℝ => t + b i) t := by
    intro i t
    have hd : HasDerivAt (fun t : ℝ => t + b i) 1 t := (hasDerivAt_id t).add_const (b i)
    rw [hd.deriv]
    exact one_pos
  have iso₁ := Link.isotopic_reparam L (fun i t => t + b i)
    (fun i => contDiff_id.add contDiff_const) hshift (fun i t => by ring)
  have hheight : ∀ (i : Fin n) (x₀ : ℝ), deriv (fun x => L i x 2) x₀ = -Real.sin (x₀ - b i) := by
    intro i x₀
    have e : (fun x => L i x 2) = fun x => 3 * ((i : ℕ) : ℝ) + Real.cos (x - b i) :=
      funext (hL i)
    have hd : HasDerivAt (fun x => 3 * ((i : ℕ) : ℝ) + Real.cos (x - b i))
        (-Real.sin (x₀ - b i) * 1) x₀ :=
      ((Real.hasDerivAt_cos _).comp x₀ ((hasDerivAt_id x₀).sub_const (b i))).const_add _
    rw [e, hd.deriv, mul_one]
  have hvel : ∀ (i : Fin n) (s₀ : ℝ), Real.sin s₀ = 0 →
      deriv (fun s => L i (s + b i) 0) s₀ = 0 → deriv (fun s => L i (s + b i) 1) s₀ = 0 →
        False := by
    intro i s₀ hsin h0 h1
    apply L.deriv_ne_zero i (s₀ + b i)
    have hdiff : DifferentiableAt ℝ (L i) (s₀ + b i) :=
      (L.contDiff i).differentiable (by simp) _
    ext k
    fin_cases k
    · have e := deriv_euclidean_apply hdiff 0
      have e' : deriv (fun x => L i x 0) (s₀ + b i) = deriv (fun s => L i (s + b i) 0) s₀ :=
        (deriv_comp_add_const (f := fun x => L i x 0) (a := b i) (x := s₀)).symm
      rw [e', h0] at e
      simpa using e
    · have e := deriv_euclidean_apply hdiff 1
      have e' : deriv (fun x => L i x 1) (s₀ + b i) = deriv (fun s => L i (s + b i) 1) s₀ :=
        (deriv_comp_add_const (f := fun x => L i x 1) (a := b i) (x := s₀)).symm
      rw [e', h1] at e
      simpa using e
    · have := deriv_euclidean_apply hdiff 2
      rw [hheight, add_sub_cancel_right, hsin, neg_zero] at this
      simpa using this
  refine iso₁.trans (isotopic_unlink_of_cosHeight _ (fun i s => L i (s + b i) 0)
    (fun i s => L i (s + b i) 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro i
    exact (contDiff_euclidean.1 (L.contDiff i) 0).comp (contDiff_id.add contDiff_const)
  · intro i
    exact (contDiff_euclidean.1 (L.contDiff i) 1).comp (contDiff_id.add contDiff_const)
  · intro i s
    show L i (s + 2 * π + b i) 0 = L i (s + b i) 0
    rw [show s + 2 * π + b i = s + b i + 2 * π by ring, L.periodic i]
  · intro i s
    show L i (s + 2 * π + b i) 1 = L i (s + b i) 1
    rw [show s + 2 * π + b i = s + b i + 2 * π by ring, L.periodic i]
  · intro i s hs h0 h1
    have heq : L i (s + b i) = L i (-s + b i) := by
      ext k
      fin_cases k
      · exact h0
      · exact h1
      · show L i (s + b i) 2 = L i (-s + b i) 2
        rw [hL, hL, add_sub_cancel_right, add_sub_cancel_right, Real.cos_neg]
    obtain ⟨-, k, hk⟩ := L.injective heq
    apply hs
    rw [Real.sin_eq_zero_iff]
    exact ⟨k, by linarith⟩
  · intro i h0 h1
    exact hvel i 0 Real.sin_zero h0 h1
  · intro i h0 h1
    exact hvel i π Real.sin_pi h0 h1
  · intro i s
    ext k
    fin_cases k
    · simp
    · simp
    · simp [hL]

end Knot
