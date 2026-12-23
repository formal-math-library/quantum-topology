/-
Links of space whose heights are changed by an increasing function.
-/
import Canon.Lemmas.Knot.SegmentIsotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Changes of the heights of a link

## Main results

* `Knot.Link.exists_isotopicB_heights`: an increasing change of the heights carries a link to an
  isotopic one.
-/

open Set
open scoped Manifold ContDiff

namespace Knot.Link

/-- **An increasing change of the heights** carries a link of space to an isotopic one. -/
theorem exists_isotopicB_heights {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧
      ∀ i t, L' i t = !₂[L i t 0, L i t 1, g (L i t 2)] := by
  let γ (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[L i t 0, L i t 1, g (L i t 2)]
  have hc (i : Fin n) (j : Fin 3) : ContDiff ℝ ∞ fun t => L i t j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)
  have hγ (i : Fin n) : ContDiff ℝ ∞ (γ i) := by
    refine (contDiff_piLp 2).2 fun j => ?_
    fin_cases j
    · exact hc i 0
    · exact hc i 1
    · exact hg.comp (hc i 2)
  have hproj {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) (t : ℝ) (j : Fin 3) :
      deriv c t j = deriv (fun t => c t j) t :=
    (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt).deriv).symm
  have hd0 (i : Fin n) (t : ℝ) : deriv (γ i) t 0 = deriv (L i) t 0 :=
    (hproj (hγ i) t 0).trans (hproj (L.contDiff i) t 0).symm
  have hd1 (i : Fin n) (t : ℝ) : deriv (γ i) t 1 = deriv (L i) t 1 :=
    (hproj (hγ i) t 1).trans (hproj (L.contDiff i) t 1).symm
  have hd2 (i : Fin n) (t : ℝ) : deriv (γ i) t 2 = deriv g (L i t 2) * deriv (L i) t 2 := by
    rw [hproj (hγ i), hproj (L.contDiff i)]
    exact ((hg.differentiable (by simp) _).hasDerivAt.comp t
      ((hc i 2).differentiable (by simp) t).hasDerivAt).deriv
  have hd : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, (1 - a) • deriv (L i) t + a • deriv (γ i) t ≠ 0 := by
    intro a ha i t h
    refine L.deriv_ne_zero i t ?_
    have h1 (j : Fin 3) : (1 - a) * deriv (L i) t j + a * deriv (γ i) t j = 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p j) h
    have h2 : 0 < 1 - a + a * deriv g (L i t 2) := by
      rcases ha.1.eq_or_lt with rfl | h3
      · norm_num
      · nlinarith [mul_pos h3 (hg' (L i t 2)), ha.2]
    ext j
    fin_cases j
    · have h3 := h1 0
      rw [hd0] at h3
      show deriv (L i) t 0 = 0
      linarith
    · have h3 := h1 1
      rw [hd1] at h3
      show deriv (L i) t 1 = 0
      linarith
    · have h3 := h1 2
      rw [hd2, ← mul_assoc, ← add_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left h2.ne'
  have hi : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • L i s + a • γ i s = (1 - a) • L j t + a • γ j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro a ha i j s t h
    refine L.injective ?_
    have h1 (k : Fin 3) : (1 - a) * L i s k + a * γ i s k = (1 - a) * L j t k + a * γ j t k :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p k) h
    have h2 : StrictMono fun z => (1 - a) * z + a * g z := fun x y hxy => by
      have h3 := strictMono_of_deriv_pos hg' hxy
      rcases ha.1.eq_or_lt with rfl | h4
      · simpa using hxy
      · nlinarith [mul_lt_mul_of_pos_left h3 h4, ha.2]
    ext k
    fin_cases k
    · have h3 : (1 - a) * L i s 0 + a * L i s 0 = (1 - a) * L j t 0 + a * L j t 0 := h1 0
      show L i s 0 = L j t 0
      linarith
    · have h3 : (1 - a) * L i s 1 + a * L i s 1 = (1 - a) * L j t 1 + a * L j t 1 := h1 1
      show L i s 1 = L j t 1
      linarith
    · exact h2.injective (h1 2)
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨ofContDiff γ hγ (fun i t => by simp only [γ, L.periodic i t])
    (fun i t h => hd 1 h1 i t (by simp [h])) fun i j s t h => hi 1 h1 i j s t (by simp [h]),
    isotopic_of_segment _ _ hd hi, fun _ _ => rfl⟩

end Knot.Link
