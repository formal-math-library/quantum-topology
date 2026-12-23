import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.Morse.HessianIndex
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.TQFT.Elementary

/-!
# Adapted Morse functions on official surface bordisms

An official adapted Morse function with values between `0` and `1` on a bordism of dimension two,
with at most one critical point, is an adapted Morse function of the proofs on the same bordism, so
the bordism is elementary.

## Main results

* `Published2.Links.TwoDim.isAdaptedMorseFunction`: the comparison of the functions.
* `Published2.Links.TwoDim.isElementary_ofOfficial`: the bordism is elementary.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.TwoDim

open Bordism BordismB

variable {M N : BordismB.ClosedOrientedManifold 1} {W : BordismB M N} {F : W.carrier → ℝ}

/-- An official adapted Morse function with at most one critical point is one of the proofs: it is
`0` exactly on the incoming end and `1` exactly on the outgoing end. -/
theorem isAdaptedMorseFunction (h : IsMorseOn W F 0 1)
    (hc : (criticalSet W F).Subsingleton) :
    Canon.IsAdaptedMorseFunction (𝓡∂ 2) F (W.inCollar '' {p | p.1.1 0 = 0})
      (W.outCollar '' {p | p.1.1 0 = 0}) := by
  have hin : ∀ p ∈ {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 = 0}, F (W.inCollar p) = 0 := by
    intro p hp
    obtain ⟨ε, hε, he⟩ := h.inCollar
    have hp' : p.1.1 0 = 0 := hp
    rw [he p (by rw [hp']; exact hε), hp', add_zero]
  have hout : ∀ p ∈ {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 = 0},
      F (W.outCollar p) = 1 := by
    intro p hp
    obtain ⟨ε, hε, he⟩ := h.outCollar
    have hp' : p.1.1 0 = 0 := hp
    rw [he p (by rw [hp']; exact hε), hp', sub_zero]
  have hcase : ∀ x, F x ∈ Ioo (0 : ℝ) 1 ∨ x ∈ W.inCollar '' {p | p.1.1 0 = 0} ∨
      x ∈ W.outCollar '' {p | p.1.1 0 = 0} := fun x => by
    by_cases hx : x ∈ (𝓡∂ 2).boundary W.carrier
    · rw [W.boundary_eq] at hx
      exact .inr hx
    · exact .inl (h.mem_Ioo x hx)
  refine ⟨⟨h.contMDiff, fun x hx => ?_⟩, fun x => ?_, ?_, ?_, W.boundary_eq, hc.finite,
    fun x hx y hy _ => hc hx hy, fun {x} hx => ?_⟩
  · obtain ⟨hi, hc', hn⟩ := h.nondegenerate x hx
    refine ⟨hi, (h.contMDiff x).of_le (by norm_cast), hc', fun u hu => by_contra fun h0 => ?_⟩
    obtain ⟨v, hv⟩ := hn u h0
    rw [Morse.chartHessianB_eq_chartHessian F hi] at hv
    exact hv (hu v)
  · rcases hcase x with hx | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Ioo_subset_Icc_self hx
    · rw [hin p hp]; simp
    · rw [hout p hp]; simp
  · ext x
    constructor
    · intro hx
      have hx : F x = 0 := hx
      rcases hcase x with hx' | hx' | ⟨p, hp, rfl⟩
      · exact absurd hx hx'.1.ne'
      · exact hx'
      · rw [hout p hp] at hx
        exact absurd hx one_ne_zero
    · rintro ⟨p, hp, rfl⟩
      exact hin p hp
  · ext x
    constructor
    · intro hx
      have hx : F x = 1 := hx
      rcases hcase x with hx' | ⟨p, hp, rfl⟩ | hx'
      · exact absurd hx hx'.2.ne
      · rw [hin p hp] at hx
        exact absurd hx zero_ne_one
      · exact hx'
    · rintro ⟨p, hp, rfl⟩
      exact hout p hp
  · refine h.mem_Ioo x fun hb => ?_
    exact (h.not_mem_boundary_of_mem_criticalSet (p := x) hx) hb

/-- An official bordism with an adapted Morse function with at most one critical point is an
elementary bordism of the proofs. -/
theorem isElementary_ofOfficial (h : IsMorseOn W F 0 1) (hc : (criticalSet W F).Subsingleton) :
    (ofOfficial W).IsElementary := by
  let φ := (Unoriented.BordismB.OverCollarModel.diffeomorph (m := 1) W.carrier).symm
  refine ⟨F ∘ φ, ?_, fun x hx y hy => φ.injective (hc
    ((Canon.isCriticalPoint_comp_diffeomorph_iff φ).1 hx)
    ((Canon.isCriticalPoint_comp_diffeomorph_iff φ).1 hy))⟩
  have key := (isAdaptedMorseFunction h hc).comp_diffeomorph φ
  have hset : ∀ {L : BordismB.ClosedOrientedManifold 1} (c : EuclideanHalfSpace 1 × L.carrier →
      W.carrier), range (fun a => φ.symm (c (0, a))) = φ ⁻¹' (c '' {p | p.1.1 0 = 0}) := by
    intro L c
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(0, a), rfl, (φ.apply_symm_apply _).symm⟩
    · rintro ⟨⟨t, a⟩, ht, h⟩
      obtain rfl : t = 0 := Subtype.ext (by
        ext i
        rw [Fin.fin_one_eq_zero i]
        exact ht)
      exact ⟨a, (congrArg φ.symm h).trans (φ.symm_apply_apply x)⟩
  rw [← hset W.inCollar, ← hset W.outCollar] at key
  exact key

end Published2.Links.TwoDim
