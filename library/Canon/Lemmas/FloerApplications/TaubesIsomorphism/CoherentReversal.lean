/-
The coherent orientation when the framing of a hyperbolic orbit is reversed.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingReversal

/-!
# Coherent orientations and the orientations of the ends

## Main result

* `FarFloer.Taubes.OrientationData.IsReversalAt.isCoherentOrientation`: reversing the framing of an
  orbit reverses the coherent orientation of the curves that have an odd number of ends there.
-/

open scoped Manifold ContDiff
open EmbeddedContact
open SingularInstanton (Border)

noncomputable section

namespace FarFloer.Taubes.OrientationData

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {d d' : OrientationData α J}
  {C : Set M} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {v : ↥𝒞.support → Parametrisation M}

/-- **The coherent orientation depends on the orientations of the ends**: when the framing of an
orbit is reversed, it stays if the curves have an even number of ends there, and is reversed if they
have an odd number. -/
theorem IsReversalAt.isCoherentOrientation (h : d.IsReversalAt d' C)
    (hv : Parametrises α J p m 𝒞 v) (hp : p C ≤ 1) (hm : m C ≤ 1)
    {b : Border (SectionAlong v) (FormAlong v)} (hb : IsCoherentOrientation d v b) :
    (Even (p C + m C) → IsCoherentOrientation d' v b) ∧
      (Odd (p C + m C) → ∀ i, IsCoherentOrientation d' v (b.negRow i)) := by
  obtain ⟨h1, h2, hbm, hbf, lab, neg, pos, c, ⟨hlab, hneg, hpos⟩, hc, T₀, hT⟩ :=
    isCoherentOrientation_iff.1 hb
  obtain ⟨P, N, hPN, hP, hN⟩ := hv.exists_ends
  have hn := countP_listing (C := C) hlab (σ := -1) ⟨N, fun k => by
    obtain ⟨τ, O, n, he, -, h2⟩ := hPN k
    exact ⟨τ, O, n, he, h2⟩, hN⟩ hneg hm
  have hq := countP_listing (C := C) hlab (σ := 1) ⟨P, fun k => by
    obtain ⟨τ, O, n, he, h1, -⟩ := hPN k
    exact ⟨τ, O, n, he, h1⟩, hP⟩ hpos hp
  have hl : lab.IsOrderedLabelling d' neg pos :=
    ⟨fun k z hz => by rw [h.start_eq, h.period_eq]; exact hlab k z hz,
      ⟨hneg.1, hneg.2.1, h.order_eq ▸ hneg.2.2⟩, hpos.1, hpos.2.1, h.order_eq ▸ hpos.2.2⟩
  have hg : lab.CarriesWithSign d' neg pos b c ((-1) ^ (p C + m C)) := ⟨T₀, fun T hTT => by
    have h1 := (h.flips_withEnds (lab := lab) neg (-T) (.refl b)).transportSign_left
      (fun _ => neg_mem_normalForms) (hT T hTT)
    have h2 := (h.flips_withEnds (lab := lab) pos T (.refl c)).transportSign_right
      (fun _ => neg_mem_normalForms) h1
    rw [hn, hq, zero_add, zero_add, mul_one, ← pow_add] at h2
    exact h2⟩
  refine ⟨fun he => ?_, fun ho i => ?_⟩
  · rw [he.neg_one_pow] at hg
    exact isCoherentOrientation_iff.2 ⟨h1, h2, hbm, hbf, lab, neg, pos, c, hl, hc, hg⟩
  · rw [ho.neg_one_pow] at hg
    exact isCoherentOrientation_iff.2 ⟨h1, h2, hbm, hbf.negRow (fun _ => neg_mem_normalForms) i,
      lab, neg, pos, c, hl, hc, neg_neg (1 : ℤ) ▸ hg.negRow i⟩

end FarFloer.Taubes.OrientationData

end
