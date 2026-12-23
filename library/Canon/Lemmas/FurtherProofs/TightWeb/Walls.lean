/-
Closed curves through two of several walls between two connected sets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Closed curves through walls

Between two connected parts of a space there are several walls, each with a path through it.  For
any two of the walls a closed curve passes the first in one direction and the second in the other.
The maps to the circle that belong to the walls have the degrees `1`, `-1` and `0` on it.

## Main results

* `FurtherProofs.TightWeb.hasDegree_of_path`: the degree along a loop, from a lift.
* `FurtherProofs.TightWeb.exists_isClosedCurve_of_walls`
-/

noncomputable section

open Set
open scoped Real unitInterval

namespace FurtherProofs.TightWeb

open PropertyP

/-- The degree of a map along a loop is read from a lift of the map. -/
theorem hasDegree_of_path {X : Type*} [TopologicalSpace X] {x y : X} {p : Path x y} {E : X → ℂ}
    {a b : ℝ} {φ : Path a b} (h : ∀ s, E (p s) = Complex.exp (2 * π * φ s * Complex.I)) {d : ℤ}
    (hd : b = a + d) : HasDegree E (fun t => p.extend (Int.fract t)) d := by
  have hg : Continuous fun t : ℝ => φ.extend (Int.fract t) - d * Int.fract t :=
    ContinuousOn.comp_fract'' (f := fun s => φ.extend s - d * s) (by fun_prop) (by simp [hd])
  refine ⟨fun t => φ.extend (Int.fract t) + d * ⌊t⌋, ?_, fun t => ?_, fun t => ?_⟩
  · refine (hg.add (continuous_const_mul (d : ℝ))).congr fun t => ?_
    simp only [Pi.add_apply, Int.fract]
    ring
  · simp only [Int.fract_add_one, Int.floor_add_one]
    push_cast
    ring
  · have ht : Int.fract t ∈ I := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simp only [Path.extend_apply _ ht, h]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(d * ⌊t⌋), ?_⟩
    push_cast
    ring

/-- Lifts along two paths give one along the path that runs through both. -/
private theorem lift_trans {X : Type*} [TopologicalSpace X] {x y z : X} {p : Path x y}
    {q : Path y z} {E : X → ℂ} {e : ℝ → ℂ} {a b c : ℝ} {φ : Path a b} {ψ : Path b c}
    (h : ∀ s, E (p s) = e (φ s)) (h' : ∀ s, E (q s) = e (ψ s)) (s : I) :
    E (p.trans q s) = e (φ.trans ψ s) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- **A closed curve through two walls.**  The map `E k` to the circle is `-1` on both parts `A` and
`B`, runs once round the circle on the path `r k` from `A` to `B` and is constant on the others. -/
theorem exists_isClosedCurve_of_walls {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    {A B : Set X} (hA : IsPathConnected A) (hB : IsPathConnected B) {E : ι → X → ℂ}
    (hEA : ∀ k, ∀ x ∈ A, E k x = -1) (hEB : ∀ k, ∀ x ∈ B, E k x = -1) {r : ι → ℝ → X}
    (hr : ∀ k, Continuous (r k)) (h0 : ∀ k, r k 0 ∈ A) (h1 : ∀ k, r k 1 ∈ B)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hrE : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, E k (r k t) = -Complex.exp (2 * π * φ t * Complex.I))
    (hrE' : ∀ i k, i ≠ k → ∀ t ∈ Icc (0 : ℝ) 1, E k (r i t) = -1) (i j : ι) :
    ∃ c : ℝ → X, IsClosedCurve univ c ∧
      ∀ k, HasDegree (E k) c ((if k = i then 1 else 0) - if k = j then 1 else 0) := by
  let R (k : ι) : Path (r k 0) (r k 1) :=
    ⟨⟨fun t => r k t, (hr k).comp continuous_subtype_val⟩, rfl, rfl⟩
  have hp := hB.joinedIn _ (h1 i) _ (h1 j)
  have hq := hA.joinedIn _ (h0 j) _ (h0 i)
  let p : Path (r i 0) (r i 0) :=
    ((R i).trans hp.somePath).trans ((R j).symm.trans hq.somePath)
  refine ⟨fun t => p.extend (Int.fract t), ⟨?_, fun t => ?_, fun t => mem_univ _⟩, fun k => ?_⟩
  · exact ContinuousOn.comp_fract'' (f := p.extend) p.continuous_extend.continuousOn (by simp)
  · simp only [Int.fract_add_one]
  -- the lift of `E k` along the four parts of the loop
  let u (l : ι) : ℤ := if k = l then 1 else 0
  let e (s : ℝ) : ℂ := Complex.exp (2 * π * s * Complex.I)
  have he (m : ℤ) (s : ℝ) : e (1 / 2 + m + s) = -e s := by
    simp only [e]
    push_cast
    rw [show 2 * (π : ℂ) * (1 / 2 + m + s) * Complex.I =
      2 * π * s * Complex.I + π * Complex.I + m * (2 * π * Complex.I) by ring,
      Complex.exp_periodic.int_mul m, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have he0 (m : ℤ) : e (1 / 2 + m) = -1 := by simpa [e] using he m 0
  have hR (l : ι) (t : I) : E k (R l t) = -e (u l * φ t) := by
    change E k (r l t) = _
    by_cases h : k = l
    · subst h
      simpa [e, u] using hrE k t t.2
    · simpa [e, u, h] using hrE' l k (Ne.symm h) t t.2
  let φ₁ : Path (1 / 2 : ℝ) (1 / 2 + u i) :=
    ⟨⟨fun t => 1 / 2 + u i * φ t, by fun_prop⟩, by simp [hφ0], by simp [hφ1]⟩
  let φ₃ : Path (1 / 2 + u i : ℝ) (1 / 2 + (u i - u j : ℤ)) :=
    ⟨⟨fun t => 1 / 2 + (u i - u j : ℤ) + u j * φ (unitInterval.symm t), by fun_prop⟩,
      by simp [hφ1]; ring, by simp [hφ0]⟩
  refine hasDegree_of_path (φ := (φ₁.trans (Path.refl _)).trans (φ₃.trans (Path.refl _)))
    (lift_trans (e := e) (lift_trans (fun s => ?_) fun s => ?_)
      (lift_trans (fun s => ?_) fun s => ?_)) rfl
  · rw [hR, ← he 0]
    simp [φ₁]
  · rw [hEB k _ (hp.somePath_mem s), Path.refl_apply, he0]
  · exact (hR j _).trans (he _ _).symm
  · rw [hEA k _ (hq.somePath_mem s), Path.refl_apply, he0]

end FurtherProofs.TightWeb
