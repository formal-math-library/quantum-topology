/-
Isotopies of knots of space given in coordinates.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.OneBridge.Arcs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Isotopies of knots in coordinates

A knot of `ℝ³` is given by its three coordinate functions.  This file reads off their properties
and produces isotopies from families of coordinate functions:

* `Knot.OneBridge.exists_isotopic_of_coordFamily`: a jointly smooth family of triples of periodic
  functions which, for parameters in `[0, 1]`, have no common zero of the derivatives and
  separate the points of a period, moves a knot to a knot;
* `Knot.OneBridge.exists_isotopic_of_arcFamily`: the same when the third coordinate is a fixed
  function that rises on an arc `(a, b)` and falls on `(b, a + 2π)`.  Then regularity has to be
  checked at `a` and `b` only, and injectivity for pairs of parameters of equal height, one on
  each arc.
-/

open Set

open scoped Manifold ContDiff

namespace Knot

namespace OneBridge

/-- The coordinates of a knot of `ℝ³` are smooth functions. -/
theorem contDiff_coord (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (j : Fin 3) : ContDiff ℝ ∞ fun t => K 0 t j :=
  contDiff_euclidean.1 (K.contDiff 0) j

/-- The coordinates of a knot of `ℝ³` have period `2π`. -/
theorem periodic_coord (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (j : Fin 3) : Function.Periodic (fun t => K 0 t j) (2 * Real.pi) := by
  intro t
  show K 0 (t + 2 * Real.pi) j = K 0 t j
  rw [K.periodic 0 t]

/-- The three coordinates of the velocity of a knot of `ℝ³` do not vanish together. -/
theorem deriv_coord_ne_zero
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ)
    (h0 : deriv (fun s => K 0 s 0) t = 0) (h1 : deriv (fun s => K 0 s 1) t = 0) :
    deriv (fun s => K 0 s 2) t ≠ 0 := by
  intro h2
  have hd : HasDerivAt (K 0) (deriv (K 0) t) t :=
    ((K.contDiff 0).differentiable (by simp) t).hasDerivAt
  have hc := hasDerivAt_euclidean_iff.1 hd
  apply K.deriv_ne_zero 0 t
  ext j
  fin_cases j
  · simpa [h0] using ((hc 0).deriv).symm
  · simpa [h1] using ((hc 1).deriv).symm
  · simpa [h2] using ((hc 2).deriv).symm

/-- Two parameters of a knot of `ℝ³` with the same three coordinates differ by a multiple of the
period. -/
theorem injective_coord (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {s t : ℝ} (h0 : K 0 s 0 = K 0 t 0) (h1 : K 0 s 1 = K 0 t 1) (h2 : K 0 s 2 = K 0 t 2) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine (K.injective (i := 0) (j := 0) ?_).2
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- A jointly smooth family of triples of coordinate functions `(X u, Y u, Z u)` which for `u` in
`[0, 1]` are periodic, have no common zero of their derivatives and take the same three values
only at parameters congruent modulo `2π`, moves a knot with coordinates `(X 0, Y 0, Z 0)` by an
isotopy to a knot with coordinates `(X 1, Y 1, Z 1)`. -/
theorem exists_isotopic_of_coordFamily
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (X Y Z : ℝ → ℝ → ℝ)
    (hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 p.2) (hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 p.2)
    (hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 p.2)
    (hXp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (X u) (2 * Real.pi))
    (hYp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (Y u) (2 * Real.pi))
    (hZp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (Z u) (2 * Real.pi))
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (X u) t = 0 → deriv (Y u) t = 0 → deriv (Z u) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, X u s = X u t → Y u s = Y u t → Z u s = Z u t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h0 : ∀ t, K 0 t = !₂[X 0 t, Y 0 t, Z 0 t]) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ ∀ t, K' 0 t = !₂[X 1 t, Y 1 t, Z 1 t] := by
  set Γ : ℝ → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u _ t => !₂[X u t, Y u t, Z u t] with hΓdef
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := by
    intro i
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · simpa [hΓdef] using hX
    · simpa [hΓdef] using hY
    · simpa [hΓdef] using hZ
  have hcurve : ∀ u i, ContDiff ℝ ∞ (Γ u i) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact (hΓ i).comp h
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi) := by
    intro u hu i t
    simp only [hΓdef]
    rw [hXp u hu t, hYp u hu t, hZp u hu t]
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i t hd0
    have hd : HasDerivAt (Γ u i) (deriv (Γ u i) t) t :=
      ((hcurve u i).differentiable (by simp) t).hasDerivAt
    rw [hd0] at hd
    have hc := hasDerivAt_euclidean_iff.1 hd
    have e0 : deriv (X u) t = 0 := by simpa [hΓdef] using (hc 0).deriv
    have e1 : deriv (Y u) t = 0 := by simpa [hΓdef] using (hc 1).deriv
    have e2 : deriv (Z u) t = 0 := by simpa [hΓdef] using (hc 2).deriv
    exact hreg u hu t e0 e1 e2
  have hinj' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t h
    refine ⟨Subsingleton.elim i j, hinj u hu s t ?_ ?_ ?_⟩
    · simpa [hΓdef] using congrArg (fun v => v 0) h
    · simpa [hΓdef] using congrArg (fun v => v 1) h
    · simpa [hΓdef] using congrArg (fun v => v 2) h
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Link.ofContDiff (Γ 1) (hcurve 1) (hper 1 h1mem) (hderiv 1 h1mem) (hinj' 1 h1mem), ?_,
    fun t => rfl⟩
  refine Link.isotopic_of_curveFamily K _ Γ hΓ hper hderiv hinj' (fun i t => ?_) (fun i t => rfl)
  rw [Subsingleton.elim i 0, h0 t]

/-- A family of knots over a fixed height function with two monotone arcs.  Let `z` be periodic,
rising on `(a, b)` and falling on `(b, a + 2π)`, and let `(X u, Y u)` be a jointly smooth family
of pairs of periodic functions such that for `u` in `[0, 1]` the pair separates any two
parameters of equal height taken one on each arc, and the derivatives of `X u` and `Y u` do not
both vanish at `a`, nor at `b`.  Then a knot with coordinates `(X 0, Y 0, z)` is isotopic to a
knot with coordinates `(X 1, Y 1, z)`. -/
theorem exists_isotopic_of_arcFamily
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (X Y : ℝ → ℝ → ℝ)
    (z : ℝ → ℝ) (hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 p.2)
    (hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 p.2) (hz : ContDiff ℝ ∞ z)
    (hXp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (X u) (2 * Real.pi))
    (hYp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (Y u) (2 * Real.pi))
    (hzp : Function.Periodic z (2 * Real.pi)) {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * Real.pi) (hup : ∀ t ∈ Ioo a b, 0 < deriv z t)
    (hdown : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv z t < 0)
    (hpartner : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi), z s = z t →
      X u s = X u t → Y u s ≠ Y u t)
    (hbottom : ∀ u ∈ Icc (0 : ℝ) 1, deriv (X u) a = 0 → deriv (Y u) a ≠ 0)
    (htop : ∀ u ∈ Icc (0 : ℝ) 1, deriv (X u) b = 0 → deriv (Y u) b ≠ 0)
    (h0 : ∀ t, K 0 t = !₂[X 0 t, Y 0 t, z t]) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ ∀ t, K' 0 t = !₂[X 1 t, Y 1 t, z t] := by
  refine exists_isotopic_of_coordFamily K X Y (fun _ => z) hX hY (hz.comp contDiff_snd) hXp hYp
    (fun _ _ => hzp) ?_ ?_ h0
  · intro u hu t hXt hYt hzt
    obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Ico_add_int_mul a t
    have hXd : deriv (X u) t₀ = 0 := by
      rw [← hXt]
      exact (((periodic_deriv (hXp u hu)).int_mul k) t₀).symm
    have hYd : deriv (Y u) t₀ = 0 := by
      rw [← hYt]
      exact (((periodic_deriv (hYp u hu)).int_mul k) t₀).symm
    have hzd : deriv z t₀ = 0 := by
      rw [← hzt]
      exact (((periodic_deriv hzp).int_mul k) t₀).symm
    rcases eq_or_eq_of_deriv_eq_zero hup hdown ht₀ hzd with h | h
    · rw [h] at hXd hYd
      exact hbottom u hu hXd hYd
    · rw [h] at hXd hYd
      exact htop u hu hXd hYd
  · intro u hu s t hXst hYst hzst
    obtain ⟨s₀, hs₀, k, rfl⟩ := exists_mem_Ico_add_int_mul a s
    obtain ⟨t₀, ht₀, l, rfl⟩ := exists_mem_Ico_add_int_mul a t
    rw [((hXp u hu).int_mul k) s₀, ((hXp u hu).int_mul l) t₀] at hXst
    rw [((hYp u hu).int_mul k) s₀, ((hYp u hu).int_mul l) t₀] at hYst
    rw [(hzp.int_mul k) s₀, (hzp.int_mul l) t₀] at hzst
    by_cases hne : s₀ = t₀
    · refine ⟨k - l, ?_⟩
      rw [hne]
      push_cast
      ring
    · exfalso
      rcases partners_of_arcs hz.continuous hzp hab hba hup hdown hs₀ ht₀ hzst hne with h | h
      · exact hpartner u hu t₀ h.1 s₀ h.2 hzst hXst hYst
      · exact hpartner u hu s₀ h.1 t₀ h.2 hzst.symm hXst.symm hYst.symm

end OneBridge

end Knot
