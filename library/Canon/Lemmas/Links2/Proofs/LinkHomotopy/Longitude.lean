/-
Words for the longitudes of configurations of strands and the invariants of Milnor.
-/
import Canon.Lemmas.Knot.DiscStringLink.Smooth
import Canon.Lemmas.LinkHomotopy.Markov.Classes
import Canon.Lemmas.LinkHomotopy.Milnor.Classify

/-!
# Longitudes and the non-repeating invariants of Milnor

The proofs on link homotopy compare two configurations of strands by words for their longitudes in
the meridians, `LinkHomotopy.HaveEqualWords`.  Officially, a smooth string link has the invariants
of Milnor, `DiscStringLink.IsMilnorInvariant`.  Two smooth string links have equal words exactly
when their invariants at all sequences of distinct indices agree.

The strands of a configuration may meet themselves.  Every configuration is link homotopic to a
smooth string link, and if its longitudes have words at all, then these have the coefficients of the
smooth string link.

## Main results

* `haveEqualWords_ofSmooth_iff`: smooth string links.
* `exists_isSmoothStringLink`: configurations are link homotopic to smooth string links.
* `haveEqualWords_iff`: configurations with strands inside the cylinder.
-/

open DiscStringLink LinkHomotopy
open scoped unitInterval

noncomputable section

namespace Published2.Links.StringLinkMap

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- **Every configuration is link homotopic to a smooth string link.** -/
theorem exists_isSmoothStringLink (hp : ∀ i, ‖centres p i‖ < 1) (c : Config (centres p)) :
    ∃ (L : Fin n → ℝ → ℂ × ℝ) (hL : IsSmoothStringLink (centres p) L),
      c.Homotopic (Config.ofSmooth hL hp) :=
  let ⟨γ, hγ⟩ := exists_discStringLink_homotopic c
  ⟨γ.curve, isSmoothStringLink_curve γ, hγ⟩

variable {b : puncturedDisc (centres p)} (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)}
  (ha : IsArcSystem (centres p) b a)
  {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc (centres p)) b)ᵐᵒᵖ}
  (he : IsMeridianHom a e) (hp : ∀ i, ‖centres p i‖ < 1) {L L' : Fin n → ℝ → ℂ × ℝ}
  (hL : IsSmoothStringLink (centres p) L) (hL' : IsSmoothStringLink (centres p) L')
include hb he

/-- **Configurations.**  Two configurations with strands inside the cylinder have equal words
exactly when the longitudes of each of them have words and the smooth string links to which they are
link homotopic have the same non-repeating invariants of Milnor. -/
theorem haveEqualWords_iff {c c' : Config (centres p)} (hc : ∀ i t, ‖(c.path i t).1‖ < 1)
    (hc' : ∀ i t, ‖(c'.path i t).1‖ < 1) (h : c.Homotopic (Config.ofSmooth hL hp))
    (h' : c'.Homotopic (Config.ofSmooth hL' hp)) :
    HaveEqualWords ha e c c' ↔ HaveEqualWords ha e c c ∧ HaveEqualWords ha e c' c' ∧
      ∀ (J : List (Fin n)) (j : Fin n), (J ++ [j]).Nodup → ∀ μ,
        IsMilnorInvariant (centres p) b a L J j μ ↔ IsMilnorInvariant (centres p) b a L' J j μ := by
  have hlen {v : List (Fin n)} {j : Fin n} (hv : (v ++ [j]).Nodup) : v.length ≤ n - 1 := by
    have := hv.length_le_card
    rw [List.length_append, List.length_singleton, Fintype.card_fin] at this
    omega
  constructor
  · intro H
    have hLL' := (homotopic_ofSmooth_iff hL hL' hp).1
      (h.symm.trans ((homotopic_of_longitudeWords hb ha he hc hc' H).trans h'))
    refine ⟨fun j => ?_, fun j => ?_, fun J j hJ μ => ⟨fun hμ => ?_, fun hμ => ?_⟩⟩
    · obtain ⟨w, -, δ, -, hδ, -, hw, -, hl, -⟩ := H j
      exact ⟨w, w, δ, δ, hδ, hδ, hw, hw, hl, hl, fun _ _ _ => rfl⟩
    · obtain ⟨-, w, -, δ, -, hδ, -, hw, -, hl, -⟩ := H j
      exact ⟨w, w, δ, δ, hδ, hδ, hw, hw, hl, hl, fun _ _ _ => rfl⟩
    · obtain ⟨w, -, -, -, -, hw⟩ := exists_longitudeWord hb ha he hL' hp j
      exact isMilnorInvariant_eq_of_linkHomotopic hb ha hL hL' hLL' hJ hμ (hw J hμ.1 (hlen hJ)) ▸
        hw J hμ.1 (hlen hJ)
    · obtain ⟨w, -, -, -, -, hw⟩ := exists_longitudeWord hb ha he hL hp j
      exact isMilnorInvariant_eq_of_linkHomotopic hb ha hL hL' hLL' hJ (hw J hμ.1 (hlen hJ)) hμ ▸
        hw J hμ.1 (hlen hJ)
  · rintro ⟨H, H', hμ⟩ j
    have hcc' : c.Homotopic c' := h.trans <| .trans ((homotopic_ofSmooth_iff hL hL' hp).2
      (linkHomotopic_of_milnorInvariant_eq hb ha hL hL' fun J j _ hJ μ μ' h1 h2 =>
        isMilnorInvariant_eq_of_linkHomotopic hb ha hL' hL'
          ((homotopic_ofSmooth_iff hL' hL' hp).1 (.refl _)) hJ ((hμ J j hJ μ).1 h1) h2)) h'.symm
    obtain ⟨w, -, δ, -, hδ, -, hw, -, hl, -⟩ := H j
    obtain ⟨w', -, δ', -, hδ', -, hw', -, hl', -⟩ := H' j
    refine ⟨w, w', δ, δ', hδ, hδ', hw, hw', hl, hl', fun v hv hj => ?_⟩
    have hvj : (v ++ [j]).Nodup := by
      rw [← List.concat_eq_append]
      exact List.Nodup.concat hj hv
    exact magnusSubwordCoeff_eq_of_homotopic hp hb ha he hc hc' hcc' hvj (hlen hvj) hδ hδ' hw hw'
      hl hl'

/-- **Smooth string links** have equal words exactly when they have the same non-repeating
invariants of Milnor. -/
theorem haveEqualWords_ofSmooth_iff :
    HaveEqualWords ha e (Config.ofSmooth hL hp) (Config.ofSmooth hL' hp) ↔
      ∀ (J : List (Fin n)) (j : Fin n), (J ++ [j]).Nodup → ∀ μ,
        IsMilnorInvariant (centres p) b a L J j μ ↔ IsMilnorInvariant (centres p) b a L' J j μ := by
  have hself {L : Fin n → ℝ → ℂ × ℝ} (hL : IsSmoothStringLink (centres p) L) :
      HaveEqualWords ha e (Config.ofSmooth hL hp) (Config.ofSmooth hL hp) := fun j => by
    obtain ⟨w, δ, hδ, hw, hl, -⟩ := exists_longitudeWord hb ha he hL hp j
    exact ⟨w, w, δ, δ, hδ, hδ, hw, hw, hl, hl, fun _ _ _ => rfl⟩
  rw [haveEqualWords_iff hb ha he hp hL hL' (Config.norm_ofSmooth_lt hL hp)
    (Config.norm_ofSmooth_lt hL' hp) (.refl _) (.refl _), and_iff_right (hself hL),
    and_iff_right (hself hL')]

end Published2.Links.StringLinkMap
