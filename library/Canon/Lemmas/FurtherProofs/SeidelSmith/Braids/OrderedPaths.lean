import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.StabilisedLoop
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Paths of configurations that keep the order of the real parts

They can be composed and reversed, and two of them with the same ends are homotopic.

## Main results

* `SeidelSmith.IsOrdered`: the paths.
* `SeidelSmith.IsOrdered.homotopic`
-/

open Set Function SymplecticKhovanov Braid

namespace SeidelSmith

variable {m : ℕ} {x y z : UnorderedConfigurationSpace (Fin m) ℂ} {p q : Path x y}

/-- The real parts of the points keep their order along `p`. -/
def IsOrdered (p : Path x y) : Prop :=
  ∃ γ : ℝ → Fin m → ℂ, ContinuousOn γ (Icc 0 1) ∧ HasTrace γ p ∧
    ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun k => (γ s k).re

/-- Points with distinct real parts keep their order. -/
theorem isOrdered_of_hasTrace {γ : ℝ → Fin m → ℂ} (hp : HasTrace γ p)
    (hγ : ContinuousOn γ (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun k => (γ s k).re) : IsOrdered p := by
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let τ := Tuple.sort fun k => (γ 0 k).re
  refine ⟨fun s => γ s ∘ τ, continuousOn_pi.2 fun k => continuousOn_pi.1 hγ (τ k),
    hasTrace_comp_perm hp τ, fun s hs k l hkl => ?_⟩
  have h0 : (γ 0 (τ k)).re < (γ 0 (τ l)).re :=
    (Tuple.monotone_sort (fun k => (γ 0 k).re) hkl.le).lt_of_ne fun e =>
      hkl.ne (τ.injective (h 0 l0 e))
  by_contra hlt
  have hc : ∀ k, ContinuousOn (fun s => (γ s k).re) (Icc 0 1) := fun k =>
    Complex.continuous_re.comp_continuousOn (continuousOn_pi.1 hγ k)
  obtain ⟨r, hr, e⟩ := isPreconnected_Icc.intermediate_value₂ l0 hs (hc (τ k)) (hc (τ l)) h0.le
    (not_lt.1 hlt)
  exact hkl.ne (τ.injective (h r hr e))

/-- Points on the real line keep their order. -/
theorem isOrdered_of_im_eq_zero {γ : ℝ → Fin m → ℂ} (hp : HasTrace γ p)
    (hγ : ContinuousOn γ (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, (γ s k).im = 0) :
    IsOrdered p :=
  isOrdered_of_hasTrace hp hγ fun s hs k l e => (hp ⟨s, hs⟩).choose
    (Complex.ext e ((h s hs k).trans (h s hs l).symm))

theorem IsOrdered.symm (h : IsOrdered p) : IsOrdered p.symm := by
  obtain ⟨γ, hγ, hp, h⟩ := h
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨fun s => γ (1 - s), hγ.comp (by fun_prop) hs, fun s => hp (unitInterval.symm s),
    fun s hs' => h _ (hs s hs')⟩

/-- The tuples of an ordered motion are those of its configurations. -/
theorem eq_of_ordered {p : Path x y} {q : Path y z} {γ γ' : ℝ → Fin m → ℂ} (hp : HasTrace γ p)
    (hq : HasTrace γ' q) (h : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun k => (γ s k).re)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun k => (γ' s k).re) : γ' 0 = γ 1 :=
  eq_of_strictMono_re (h' 0 (left_mem_Icc.2 zero_le_one)) (h 1 (right_mem_Icc.2 zero_le_one))
    (range_eq_of_isConfigurationOf (q.source ▸ hq 0) (p.target ▸ hp 1))

theorem IsOrdered.trans {p : Path x y} {q : Path y z} (h : IsOrdered p) (h' : IsOrdered q) :
    IsOrdered (p.trans q) := by
  obtain ⟨γ, hγ, hp, h⟩ := h
  obtain ⟨γ', hγ', hq, h'⟩ := h'
  exact ⟨joinMotion γ γ', continuousOn_joinMotion hγ hγ' (eq_of_ordered hp hq h h'),
    hasTrace_joinMotion hp hq, joinMotion_mem (S := {w | StrictMono fun k => (w k).re}) h h'⟩

/-- **Ordered paths with the same ends are homotopic.** -/
theorem IsOrdered.homotopic (h : IsOrdered p) (h' : IsOrdered q) : p.Homotopic q := by
  obtain ⟨γ, hγ, hp, h⟩ := h
  obtain ⟨γ', hγ', hq, h'⟩ := h'
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let S : Set (Fin m → ℂ) := {w | StrictMono fun k => (w k).re}
  have hS : Convex ℝ S := fun z hz w hw r s hr hs hrs k l hkl => by
    have h1 := convex_Ioi (0 : ℝ) (sub_pos.2 (hz hkl)) (sub_pos.2 (hw hkl)) hr hs hrs
    simp only [smul_eq_mul, mem_Ioi] at h1
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    linarith
  have := hS.contractibleSpace ⟨γ 0, h 0 l0⟩
  exact homotopic_of_contractibleSpace (S := S) (fun w hw k l hkl => hw.injective (by
    simp only [hkl])) hp hq hγ hγ' h h'
    (eq_of_strictMono_re (h' 0 l0) (h 0 l0)
      (range_eq_of_isConfigurationOf (q.source ▸ hq 0) (p.source ▸ hp 0)))
    (eq_of_strictMono_re (h' 1 l1) (h 1 l1)
      (range_eq_of_isConfigurationOf (q.target ▸ hq 1) (p.target ▸ hp 1)))

end SeidelSmith
