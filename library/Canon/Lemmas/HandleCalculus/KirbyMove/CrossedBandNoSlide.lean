/-
A band sum through a framed circle is no slide.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.CrossedBand
import Canon.Lemmas.HandleCalculus.KirbyMove.DotInvariant

/-!
# A band sum through a framed circle is no slide

* `HandleCalculus.CrossedBand.not_isSlide`: the band sum of two dotted circles along a band that
  a framed circle crosses is no slide, as the linking numbers with the dotted circles were all
  even and one has become odd.
-/

open scoped Manifold ContDiff
open Metric Real Kirby

noncomputable section

namespace HandleCalculus.CrossedBand

open SlideWitness KirbyDiagram DotInvariant

/-- The linking number of the framed circle with the band sum is odd. -/
theorem parity_band_sum {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h0 : L 0 = crossed 0) (h1 : L 1 = slid 1) :
    ((L.sphereLinkingNumber 0 1 : ℤ) : ZMod 2) = 1 := by
  refine cast_unit (DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one L (by decide)
    contMDiff_sumDisc (fun w _ => mfderiv_sumDisc_injective w)
    (fun t => (congrFun h1 t).symm ▸ rfl) (z := 0) (mem_ball_self one_pos) (s := π) ?_ ?_ ?_)
  · rw [h0]
    exact crossed_meets.1
  · rw [h0]
    exact crossed_meets.2
  · rw [h0]
    exact crossed_transverse

/-- Before, every framed circle links every dotted one evenly. -/
theorem parity_start {k d : Fin 3} (hk : k ∉ start.dotted) (hd : d ∈ start.dotted) :
    parity start k d = 0 := by
  obtain rfl : k = 0 := Set.notMem_compl_iff.1 hk
  have hd' : d ≠ 0 := hd
  obtain ⟨h1, -, -, h4⟩ := isSpanningDisc_crossed hd'
  show ((crossed.sphereLinkingNumber 0 d : ℤ) : ZMod 2) = 0
  rw [crossed.sphereLinkingNumber_eq_zero_of_disc 0 d h1 h4
    fun w hw ⟨t, ht⟩ => crossed_zero_notMem hd' t ⟨w, hw, ht.symm⟩]
  rfl

/-- Non-example: the band sum is no slide. -/
theorem not_isSlide : ¬ start.IsSlide finish := by
  rintro ⟨e, i, j, hd, h⟩
  let z : Fin start.numComponents := (0 : Fin 3)
  let e' : Fin 3 ≃ Fin 3 := e
  have hd' : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = e' '' {(0 : Fin 3)}ᶜ := hd
  have he : e' 0 = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxe⟩ := hd' ▸ (show e' 0 ∈ ({(0 : Fin 3)}ᶜ : Set (Fin 3)) from hne)
    exact hx (e'.injective hxe)
  obtain ⟨d', hde⟩ := e'.surjective 1
  let d : Fin start.numComponents := d'
  have hd0 : d ∈ start.dotted := fun h0 : d' = 0 => by
    rw [h0, he] at hde
    exact absurd hde (by decide)
  have hk0 : z ∉ start.dotted := fun h0 => h0 rfl
  have hfin : ∀ a b : Fin 3, a = 0 → b = 1 → parity finish a b = 1 := by
    rintro _ _ rfl rfl
    exact parity_band_sum (crossedSum_of_ne (by decide)) rfl
  have h01 : parity finish (e z) (e d) = 1 := hfin _ _ he hde
  have hz : ∀ {k}, k ∈ start.dotted → parity start z k = 0 := fun hk => parity_start hk0 hk
  rcases h with ⟨hi, h⟩ | h
  · obtain rfl : i = z := Set.notMem_compl_iff.1 hi
    obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩, hc₁,
      hc₂, hfr'⟩ := h
    obtain ⟨s, t, hs, ht, -, hij', hik⟩ :=
      Kirby.exists_sign_slide e hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
    have hj : j ∈ start.dotted := fun h0 => hij h0.symm
    have hdz : d ≠ z := fun h0 => hk0 (h0 ▸ hd0)
    rcases eq_or_ne d j with hdj | hdj
    · rw [hdj] at h01
      have h0j := hz hj
      unfold parity at h01 h0j
      rw [hij', start.framing_dotted j hj] at h01
      simp [h0j, cast_unit hs] at h01
    · have h0d := hz hd0
      unfold parity at h01 h0d
      rw [hik d hdz hdj, start.sphereLinkingNumber_eq_zero_of_mem_dotted hj hd0] at h01
      simp [h0d, cast_unit hs] at h01
  · rcases eq_or_ne d i with hdi | hdi
    · rw [hdi] at h01
      have h1 := (parity_dottedSlide h hk0).symm.trans h01
      rw [hz h.2.1, hz h.2.2.1, add_zero] at h1
      exact zero_ne_one h1
    · obtain ⟨-, hi, -, hkeep, -⟩ := h
      have h1 := (parity_eq e (hkeep z fun h0 => hk0 (h0 ▸ hi)).1 (hkeep d hdi).1).symm.trans h01
      exact zero_ne_one ((hz hd0).symm.trans h1)

end HandleCalculus.CrossedBand
