/-
The complement of a connected subset of the circle is connected.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Complements in the circle

## Main results

* `FurtherProofs.BorderedSlides.isPreconnected_compl_circle`: the complement of a connected
  subset.
-/

open Set Function Filter
open scoped Real

namespace FurtherProofs.BorderedSlides

/-- The complement of a connected subset of the circle is connected. -/
theorem isPreconnected_compl_circle {P : Set Circle} (hP : IsPreconnected P) :
    IsPreconnected Pᶜ := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [compl_empty]
    exact isPreconnected_univ
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
  have hopen : ∀ c d : ℝ, IsOpen (Circle.exp '' Ioo c d) := fun c d =>
    isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
  have hI : OrdConnected (Ioo φ (φ + 2 * π) ∩ Circle.exp ⁻¹' Pᶜ) := by
    refine ⟨fun s hs t ht u hu => ⟨⟨hs.1.1.trans_le hu.1, hu.2.trans_lt ht.1.2⟩, fun huP => ?_⟩⟩
    have hsu : s < u := hu.1.lt_of_ne fun h => hs.2 (h ▸ huP)
    have hut : u < t := hu.2.lt_of_ne fun h => ht.2 (h ▸ huP)
    obtain ⟨w, -, ⟨c, hc, hcw⟩, ⟨d, hd, hdw⟩⟩ := hP _ _ (hopen s t) (hopen t (s + 2 * π))
      (fun w hw => by
        obtain ⟨v, rfl⟩ := Circle.exp_surjective w
        obtain ⟨v', hv', he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos v s
        rw [he] at hw ⊢
        have hsv : s < v' := hv'.1.lt_of_ne fun h => hs.2 (h ▸ hw)
        rcases lt_trichotomy v' t with h | rfl | h
        exacts [.inl ⟨v', ⟨hsv, h⟩, rfl⟩, absurd hw ht.2, .inr ⟨v', ⟨h, hv'.2⟩, rfl⟩])
      ⟨_, huP, u, ⟨hsu, hut⟩, rfl⟩
      ⟨_, hz, φ + 2 * π, ⟨ht.1.2, add_lt_add_of_lt_of_le hs.1.1 le_rfl⟩, Circle.periodic_exp φ⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hcw.trans hdw.symm)
    have h1 : (m : ℝ) < 0 := by
      by_contra h
      nlinarith [hc.2, hd.1, Real.two_pi_pos]
    have h2 : (-1 : ℝ) < m := by
      by_contra h
      nlinarith [hc.1, hd.2, Real.two_pi_pos]
    have h1' : m < 0 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  have he : Pᶜ = Circle.exp '' (Ioo φ (φ + 2 * π) ∩ Circle.exp ⁻¹' Pᶜ) := by
    refine Subset.antisymm (fun w hw => ?_) (image_subset_iff.2 fun t ht => ht.2)
    obtain ⟨v, rfl⟩ := Circle.exp_surjective w
    obtain ⟨v', hv', he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos v φ
    rw [he] at hw ⊢
    exact ⟨v', ⟨⟨hv'.1.lt_of_ne fun h => hw (h ▸ hz), hv'.2⟩, hw⟩, rfl⟩
  rw [he]
  exact hI.isPreconnected.image _ Circle.exp.continuous.continuousOn

end FurtherProofs.BorderedSlides
