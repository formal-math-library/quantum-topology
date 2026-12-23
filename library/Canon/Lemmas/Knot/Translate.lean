/-
Translated links in a normed space.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SegmentIsotopy

/-!
# Translations of links

A link in a real normed space can be moved by a translation; the translated link is isotopic to
the original one, by the straight-line isotopy.

## Main results

* `Knot.Link.translate`: the link `L` translated by a vector `v`.
* `Knot.Link.translate_isotopic`: the translated link is isotopic to `L`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The link `L` of a normed space translated by the vector `v`: each component `t ↦ L i t` is
replaced by `t ↦ L i t + v`. -/
def translate (L : Link 𝓘(ℝ, F) F n) (v : F) : Link 𝓘(ℝ, F) F n :=
  ofContDiff (fun i t => L i t + v) (fun i => (L.contDiff i).add contDiff_const)
    (fun i t => by
      show L i (t + 2 * Real.pi) + v = L i t + v
      rw [L.periodic i t])
    (fun i t => by
      have h : deriv (fun t => L i t + v) t = deriv (L i) t := deriv_add_const v
      rw [h]
      exact L.deriv_ne_zero i t)
    (fun _ _ _ _ h => L.injective (add_right_cancel h))

/-- The components of a translated link. -/
@[simp] theorem translate_apply (L : Link 𝓘(ℝ, F) F n) (v : F) (i : Fin n) (t : ℝ) :
    L.translate v i t = L i t + v := rfl

/-- A translated link is isotopic to the link it comes from. -/
theorem translate_isotopic (L : Link 𝓘(ℝ, F) F n) (v : F) : (L.translate v).IsotopicB L := by
  apply IsotopicB.symm
  apply isotopic_of_segment
  · intro a _ i t
    have h : deriv (L.translate v i) t = deriv (L i) t := by
      show deriv (fun t => L i t + v) t = deriv (L i) t
      exact deriv_add_const v
    rw [h, ← add_smul, sub_add_cancel, one_smul]
    exact L.deriv_ne_zero i t
  · intro a _ i j s t h
    simp only [translate_apply, smul_add] at h
    have e : ∀ x : F, (1 - a) • x + (a • x + a • v) = x + a • v := by
      intro x
      rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    rw [e, e] at h
    exact L.injective (add_right_cancel h)

end Link

end Knot
