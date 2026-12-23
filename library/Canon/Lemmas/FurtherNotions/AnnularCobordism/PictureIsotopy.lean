/-
Isotopies of pictures along regular families of functions.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MovingZeroSet
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Isotopies of pictures

Two subsets of the half-plane are isotopic if a family of diffeomorphisms with compact support
between the levels `0` and `1` carries one to the other.  The zero sets of a regular family of
functions are isotopic.

## Main definitions

* `FurtherNotions.AnnularCobordism.Isotopic`: the relation.

## Main results

* `FurtherNotions.AnnularCobordism.Isotopic.of_family`: the zero sets of a regular family.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- A function with a nonzero derivative along a line has a nonzero differential. -/
theorem fderiv_ne_zero_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p w : E} (hf : DifferentiableAt ℝ f p) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => f (p + t • w)) d 0) (hd : d ≠ 0) : fderiv ℝ f p ≠ 0 := by
  intro h0
  have h1 : lineDeriv ℝ f p w = d := h.deriv
  rw [hf.lineDeriv_eq_fderiv, h0] at h1
  exact hd h1.symm

/-- A product of two functions is regular at a zero if its factors have no common zero and are
regular at theirs. -/
theorem fderiv_mul_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (h : f p = 0 → fderiv ℝ f p ≠ 0) (h' : g p = 0 → fderiv ℝ g p ≠ 0)
    (hfg : f p = 0 → g p ≠ 0) (h0 : f p * g p = 0) : fderiv ℝ (fun q => f q * g q) p ≠ 0 := by
  intro h1
  rw [fderiv_fun_mul hf hg] at h1
  rcases mul_eq_zero.1 h0 with h2 | h2
  · rw [h2, zero_smul, zero_add, smul_eq_zero] at h1
    exact h1.elim (hfg h2) (h h2)
  · rw [h2, zero_smul, add_zero, smul_eq_zero] at h1
    exact h1.elim (fun h3 => hfg h3 h2) (h' h2)

/-- A family of diffeomorphisms with compact support in the half-plane between the levels `0` and
`1` carries `A` to `B`. -/
def Isotopic (A B : Set ℂ) : Prop := ∃ Θ, IsSupportedFamily halfSlab Θ ∧ Θ 1 '' A = B

namespace Isotopic

variable {A B C : Set ℂ}

/-- Every set is isotopic to itself. -/
theorem refl (A : Set ℂ) : Isotopic A A := ⟨_, .refl _, image_id' A⟩

/-- Isotopy is symmetric. -/
theorem symm (h : Isotopic A B) : Isotopic B A := by
  obtain ⟨Θ, hΘ, rfl⟩ := h
  obtain ⟨Θ', hΘ', h'⟩ := hΘ.exists_inverse
  refine ⟨Θ', hΘ', ?_⟩
  rw [image_image]
  simp [(h' 1 _).1]

/-- Isotopy is transitive. -/
theorem trans (h : Isotopic A B) (h' : Isotopic B C) : Isotopic A C := by
  obtain ⟨Θ, hΘ, rfl⟩ := h
  obtain ⟨Θ', hΘ', rfl⟩ := h'
  exact ⟨_, hΘ'.comp hΘ, (image_image _ _ _).symm⟩

/-- The zero sets of a regular family are isotopic. -/
theorem of_family {G : ℝ → ℂ → ℝ} (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2) {ε a b : ℝ}
    (hε : 0 < ε) (ha : 0 < a)
    (hcol : ∀ p : ℂ, p.im < ε ∨ 1 - ε < p.im → ∀ s t, G s p = 0 → G t p = 0)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ, ε ≤ p.im → p.im ≤ 1 - ε → G s p = 0 →
      a ≤ p.re ∧ p.re ≤ b)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ, ε ≤ p.im → p.im ≤ 1 - ε → G s p = 0 →
      fderiv ℝ (G s) p ≠ 0) : Isotopic {p | G 0 p = 0} {p | G 1 p = 0} := by
  have hC : IsCompact (Icc a b ×ℂ Icc ε (1 - ε)) := isCompact_Icc.reProdIm isCompact_Icc
  have hO : IsOpen halfSlab := by
    have : halfSlab = Complex.re ⁻¹' Ioi 0 ∩ Complex.im ⁻¹' Ioo 0 1 := by
      ext p
      simp [halfSlab]
    rw [this]
    exact (isOpen_Ioi.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, G t p = 0 →
      p ∈ Icc a b ×ℂ Icc ε (1 - ε) ∨ ∀ s, G s p = 0 := fun t ht p hp => by
    by_cases h1 : p.im < ε ∨ 1 - ε < p.im
    · exact Or.inr fun s => hcol p h1 t s hp
    · rw [not_or, not_lt, not_lt] at h1
      exact Or.inl ⟨hbd t ht p h1.1 h1.2 hp, h1⟩
  obtain ⟨Θ, hΘ, h⟩ := exists_isSupportedFamily_of_regular hG hO hC (fun p hp =>
      ⟨ha.trans_le hp.1.1, hε.trans_le hp.2.1, hp.2.2.trans_lt (by linarith)⟩)
    hfix fun t ht p hp => hreg t ht p hp.2.1 hp.2.2
  refine ⟨Θ, hΘ, ?_⟩
  ext p
  obtain ⟨q, rfl⟩ := (hΘ.bijective 1).2 p
  rw [(hΘ.bijective 1).1.mem_set_image]
  exact (h q).symm

end Isotopic

/-- Isotopic pictures give the same class. -/
theorem Picture.cls_eq_of_isotopic {k : Type*} [CommRing k] {n m : ℕ} {α β : Picture n m}
    (h : Isotopic α.carrier β.carrier) : cls k α.surface = cls k β.surface := by
  obtain ⟨Θ, hΘ, h⟩ := h
  exact Picture.cls_eq_of_isotopy hΘ h

end FurtherNotions.AnnularCobordism
