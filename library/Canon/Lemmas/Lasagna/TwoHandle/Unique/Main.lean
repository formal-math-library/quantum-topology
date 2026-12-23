/-
Transversely isotopic standard fillings have equal values.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.CutOff
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Flatten
import Canon.Lemmas.Lasagna.TwoHandle.Unique.SheetPath
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Squeeze
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell

/-!
# Uniqueness of values

The sheets of the stages of a transverse isotopy of standard fillings are followed and made flat;
cut off near the cocores and squeezed into the 0-handle, the isotopy shows that the two diagrams
differ by a braid, so their values agree and a transverse filling has at most one value.

## Main results

* `Lasagna.HandleChart.cabledValue_eq_of_transverseIsotopic`: equal values.
* `Lasagna.HandleChart.HasValue.eq`: at most one value.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}

namespace HandleChart

variable {H : HandleChart o g η T} {F G G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {r r' : ℝ}

/-- **Transversely isotopic standard fillings have equal values.** -/
theorem cabledValue_eq_of_transverseIsotopic (hm : IsHandleMaps o T g η)
    (hT : TwistModel.TwistInvariant A T) (h : H.TransverseIsotopic G G')
    {D : Diagram Ls (cable T k)} (hG : H.IsStandard r D G)
    {D' : Diagram Ls (cable T k')} (hG' : H.IsStandard r' D' G')
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    cabledValue A D d v = cabledValue A D' d v := by
  obtain ⟨ψ, hψ, htr⟩ := h
  obtain ⟨rfl, σ, ε, z, ν, hz⟩ := exists_sheetPath hm hψ htr hG hG'
  obtain ⟨δ, Θ, β, Q, φ, G₂, hQ, hφ, hG₂⟩ := hz.exists_flatIsotopy
  obtain ⟨C, δ', hδ', hδ'δ, hC, hCi, hCδ, hcarried⟩ := hφ.exists_isCarriedWithin hm
  obtain ⟨hδ, hδ2, hΘ, -⟩ := id hQ
  -- a radius around the points and the supports of the motions
  choose S hS hS1 hSfix using fun i => (hΘ i).2.2.2
  have hK : IsCompact (range (fun a : Strand k' => a.point) ∪ ⋃ i, S i) :=
    (finite_range _).isCompact.union (isCompact_iUnion hS)
  have hK1 : ∀ x ∈ range (fun a : Strand k' => a.point) ∪ ⋃ i, S i, ‖x‖ < 1 := by
    rintro x (⟨a, rfl⟩ | hx)
    · exact a.norm_point_lt
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_ball_zero_iff.1 (hS1 i hi)
  obtain ⟨R₀, hR₀, hKR⟩ : ∃ R₀ < (1 : ℝ), ∀ x ∈ range (fun a : Strand k' => a.point) ∪ ⋃ i, S i,
      ‖x‖ ≤ R₀ := by
    rcases (range (fun a : Strand k' => a.point) ∪ ⋃ i, S i).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, fun x hx => by simp [he] at hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x₀‖, hK1 x₀ hx₀, fun x hx => hmax hx⟩
  obtain ⟨R', ρ, hs, Sq, hRR', hR'1, hSq⟩ := H.exists_isSqueeze hm hC hCi hδ'
    (hδ'δ.trans (by linarith)) hCδ (r₀ := max r r') (R₀ := R₀)
    ⟨lt_max_of_lt_left hG.1.1, max_lt hG.1.2 hG'.1.2⟩ hR₀
  have hR : ∀ a : Strand k', ‖a.point‖ < R' := fun a =>
    (hKR _ (Or.inl ⟨a, rfl⟩)).trans_lt hRR'
  obtain ⟨G₃, D₃, hG₃, hD₃, hval⟩ :=
    hG.exists_squeezed A hm hC hcarried hSq (le_max_left _ _) hR
  rw [← hval d v]
  exact cabledValue_eq_of_shellMove hm hT hQ hδ'δ hG₂ hG' hSq (le_max_right _ _) hR
    (fun i t x hx => hSfix i t x fun hmem =>
      (hKR x (Or.inr (mem_iUnion.2 ⟨i, hmem⟩))).not_gt (hRR'.trans_le hx))
    hG₃ hD₃ d v

/-- **A filling has at most one value.** -/
theorem HasValue.eq (hm : IsHandleMaps o T g η) (hT : TwistModel.TwistInvariant A T)
    {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
    {x y : ⨁ α : Fin m → ℤ, CabledHomology A T α}
    (hx : H.HasValue A F d v x) (hy : H.HasValue A F d v y) : x = y := by
  obtain ⟨k, r, D, G, hG, hD, rfl⟩ := hx
  obtain ⟨k', r', D', G', hG', hD', rfl⟩ := hy
  exact cabledValue_eq_of_transverseIsotopic hm hT (hG.symm.trans hG') hD hD' d v

end HandleChart

end Lasagna

end
