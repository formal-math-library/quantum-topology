/-
The genus of a finite regular covering of a closed surface.
-/
import Canon.Lemmas.Surface.CoveringHomology

/-!
# Finite regular coverings of closed surfaces

## Main result

* `FurtherProofs.PropertyP.exists_isOfType_of_isQuotientCoveringMap`: a connected regular covering
  with `m` sheets of a closed surface of genus `g` is a closed surface of genus `m (g - 1) + 1`.
-/

open BordismB Surface

namespace FurtherProofs.PropertyP

/-- **The genus of a connected finite regular covering** of a closed surface. -/
theorem exists_isOfType_of_isQuotientCoveringMap {E S : Type} [TopologicalSpace E]
    [ConnectedSpace E] [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0) {Q : Type} [Group Q] [Finite Q]
    [MulAction Q E] {q : E → S} (hq : IsQuotientCoveringMap q Q) :
    ∃ k : ℕ, k + Nat.card Q = Nat.card Q * g + 1 ∧ IsOfType E k 0 0 := by
  obtain ⟨N, W, ⟨h⟩⟩ := hS.exists_bordism
  have hp : IsQuotientCoveringMap (h.symm ∘ q) Q := hq.homeomorph_comp h.symm
  obtain ⟨M', N', W', ε, pM, pN, hdiff, -, hin, hout⟩ :=
    exists_bordism_of_isQuotientCoveringMap W hp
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
  have hE' : IsOfType E (genus W' default) (endCount W' default) 0 :=
    (isOfType_carrier_endCount W' default).of_homeomorph ε
  have hm : ∀ y, Nat.card (((h.symm ∘ q) ∘ ε) ⁻¹' {y}) = Nat.card Q := by
    intro y
    obtain ⟨e₀, he₀⟩ := hp.surjective y
    have e₁ : ↥(((h.symm ∘ q) ∘ ε) ⁻¹' {y}) ≃ ↥((h.symm ∘ q) ⁻¹' {y}) :=
      ε.toEquiv.subtypeEquiv fun a => Iff.rfl
    exact (Nat.card_congr e₁).trans (Nat.card_congr (hp.fiberEquivGroup ⟨e₀, he₀⟩))
  have hEuler := sum_euler_of_covering W W' ((h.symm ∘ q) ∘ ε) hdiff hm pM pN hin hout
  rw [finsum_unique, finsum_unique, hg, hn] at hEuler
  have h0 : endCount W' default = 0 :=
    (IsOfType.eq_zero_iff_of_isQuotientCoveringMap hq hE' hS).2 rfl
  rw [h0] at hE' hEuler
  refine ⟨genus W' default, ?_, hE'⟩
  zify
  push_cast at hEuler
  linarith [hEuler]

end FurtherProofs.PropertyP
