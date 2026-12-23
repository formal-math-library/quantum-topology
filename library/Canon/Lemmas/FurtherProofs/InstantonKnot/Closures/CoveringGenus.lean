/-
The genus of a finite regular covering of a closed surface.
-/
import Canon.Lemmas.Surface.CoveringHomology

/-!
# The genus of a finite regular covering of a closed surface

* `FurtherProofs.InstantonKnot.exists_isOfType_of_isQuotientCoveringMap`: a connected regular
  covering with `m` sheets of a closed oriented surface of genus `g` is a closed oriented surface
  of a genus `g'` with `g' - 1 = m (g - 1)`.
-/

open Set Topology BordismB Surface.IsOfType

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A finite regular covering of a closed surface. -/
theorem exists_isOfType_of_isQuotientCoveringMap {g : ℕ} {S E : Type} [TopologicalSpace S]
    [TopologicalSpace E] [ConnectedSpace E] (hS : Surface.IsOfType S g 0 0) {Q : Type} [Group Q]
    [Finite Q] [MulAction Q E] {q : E → S} (hq : IsQuotientCoveringMap q Q) :
    ∃ g' : ℕ, Surface.IsOfType E g' 0 0 ∧ (g' : ℤ) - 1 = Nat.card Q * ((g : ℤ) - 1) := by
  obtain ⟨N, W, ⟨h⟩⟩ := hS.exists_bordism
  have hp : IsQuotientCoveringMap (h.symm ∘ q) Q := hq.homeomorph_comp h.symm
  obtain ⟨M', N', W', ε, pM, pN, hdiff, -, hin, hout⟩ := exists_bordism_of_isQuotientCoveringMap W hp
  have hSc := hS.connectedSpace
  have hWc : ConnectedSpace W.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  have hW'c : ConnectedSpace W'.carrier := ε.symm.surjective.connectedSpace ε.symm.continuous
  obtain ⟨w₀⟩ : Nonempty W.carrier := inferInstance
  obtain ⟨w₀'⟩ : Nonempty W'.carrier := inferInstance
  have hU : Unique (ConnectedComponents W.carrier) :=
    ⟨⟨ConnectedComponents.mk w₀⟩, fun c => Subsingleton.elim _ _⟩
  have hU' : Unique (ConnectedComponents W'.carrier) :=
    ⟨⟨ConnectedComponents.mk w₀'⟩, fun c => Subsingleton.elim _ _⟩
  obtain ⟨hg, hn⟩ := genus_eq_and_endCount_eq_of_isOfType W default (hS.of_homeomorph h.symm)
  have hE' : Surface.IsOfType E (genus W' default) (endCount W' default) 0 :=
    (isOfType_carrier_endCount W' default).of_homeomorph ε
  have hm : ∀ y, Nat.card (((h.symm ∘ q) ∘ ε) ⁻¹' {y}) = Nat.card Q := by
    intro y
    obtain ⟨e₀, he₀⟩ := hp.surjective y
    exact (Nat.card_congr (ε.toEquiv.subtypeEquiv fun a => Iff.rfl :
      ↥(((h.symm ∘ q) ∘ ε) ⁻¹' {y}) ≃ ↥((h.symm ∘ q) ⁻¹' {y}))).trans
      (Nat.card_congr (hp.fiberEquivGroup ⟨e₀, he₀⟩))
  have hEuler := sum_euler_of_covering W W' ((h.symm ∘ q) ∘ ε) hdiff hm pM pN hin hout
  have h0 := (eq_zero_iff_of_isQuotientCoveringMap hq hE' hS).2 rfl
  rw [finsum_unique, finsum_unique, hg, hn, h0] at hEuler
  rw [h0] at hE'
  refine ⟨_, hE', ?_⟩
  push_cast at hEuler
  linarith

end FurtherProofs.InstantonKnot
