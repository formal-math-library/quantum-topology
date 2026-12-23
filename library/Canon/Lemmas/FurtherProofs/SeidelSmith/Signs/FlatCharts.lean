/-
Charts in which two straight subsets are linear subspaces.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Flat charts of straight pairs

Two closed subsets that are straight in smooth charts have flat charts: at a common point the chart
of the pair is restricted to a ball, elsewhere the chart of one subset to the complement of the
other.

## Main results

* `SeidelSmith.IsStraightPair.hasFlatCharts`: the charts.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

namespace SeidelSmith.IsStraightPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- Closed straight pairs have flat charts. -/
theorem hasFlatCharts (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα) (hβ : IsClosed Tβ) :
    HasFlatCharts (d := d) Tα Tβ := by
  have hrestr : ∀ {c : OpenPartialHomeomorph X (Fin d → ℂ)},
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X → ∀ {x : X}, x ∈ c.source →
      ∀ {T : Set X}, IsClosed T → x ∉ T →
      ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ.source ∧
        χ.source = c.source ∩ Tᶜ ∧ ∀ z, χ z = c z := fun {c} hc {x} hx {T} hT hxT =>
    ⟨c.restr Tᶜ, restr_mem_maximalAtlas _ hc hT.isOpen_compl,
      by rw [c.restr_source' _ hT.isOpen_compl]; exact ⟨hx, hxT⟩,
      c.restr_source' _ hT.isOpen_compl, fun z => rfl⟩
  have hone : ∀ {S T : Set X}, GLUB.IsFlattened (d := d) S → IsClosed T → ∀ x ∈ S, x ∉ T →
      ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ.source ∧ IsFlatIn S χ ∧
        IsFlatIn T χ := fun hS hT x hxS hxT => by
    obtain ⟨c, hc, hx, hcS⟩ := hS x hxS
    obtain ⟨χ, hχ, hxχ, hsrc, heq⟩ := hrestr hc hx hT hxT
    exact ⟨χ, hχ, hxχ, Or.inr ⟨CR.realSubspace d, fun z hz => heq z ▸ hcS z (hsrc ▸ hz).1⟩,
      Or.inl (disjoint_right.2 fun z hz => (hsrc ▸ hz).2)⟩
  intro x
  by_cases hxα : x ∈ Tα <;> by_cases hxβ : x ∈ Tβ
  · obtain ⟨c, hc, hx, h0, hcT⟩ := h.exists_chart x ⟨hxα, hxβ⟩
    obtain ⟨χ, hχ, hxχ, hsub, heq, hχ0, hconv⟩ := exists_ballChart hc hx h0 Filter.univ_mem
    exact ⟨χ, hχ, hxχ, Or.inr ⟨CR.realSubspace d, fun z hz => heq z ▸ (hcT z (hsub hz).1).1⟩,
      Or.inr ⟨(CR.realSubspace d).comap
        (Complex.I • (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))),
        fun z hz => heq z ▸ (hcT z (hsub hz).1).2⟩, fun _ => ⟨hχ0, hconv⟩⟩
  · obtain ⟨χ, hχ, hxχ, hfα, hfβ⟩ := hone h.flattened_fst hβ x hxα hxβ
    exact ⟨χ, hχ, hxχ, hfα, hfβ, fun hx => absurd hx.2 hxβ⟩
  · obtain ⟨χ, hχ, hxχ, hfβ, hfα⟩ := hone h.flattened_snd hα x hxβ hxα
    exact ⟨χ, hχ, hxχ, hfα, hfβ, fun hx => absurd hx.1 hxα⟩
  · obtain ⟨χ, hχ, hxχ, hsrc, -⟩ := hrestr (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source _ x) (hα.union hβ) fun hx => hx.elim hxα hxβ
    exact ⟨χ, hχ, hxχ, Or.inl (disjoint_right.2 fun z hz hzT => (hsrc ▸ hz).2 (Or.inl hzT)),
      Or.inl (disjoint_right.2 fun z hz hzT => (hsrc ▸ hz).2 (Or.inr hzT)),
      fun hx => absurd hx.1 hxα⟩

end SeidelSmith.IsStraightPair
