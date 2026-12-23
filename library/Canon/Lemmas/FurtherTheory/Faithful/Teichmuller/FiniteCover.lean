/-
Kernels of finite quotients of closed surface groups are closed surface groups.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.Surface.CoveringHomology
import Canon.Lemmas.Surface.PunctureMarking

/-!
# Finite regular coverings of closed surfaces

The kernel of a homomorphism of the group of a closed surface of genus `g` onto a finite group with
`m` elements is the group of a closed surface of genus `m (g - 1) + 1`.

## Main statements

* `FurtherTheory.Faithful.exists_surfaceGroup_mulEquiv_ker`
* `FurtherTheory.Faithful.nonempty_surfaceGroup_mulEquiv`: the two presentations.
-/

open BordismB Surface

namespace FurtherTheory.Faithful

/-- **The kernel of a finite quotient of a closed surface group is a closed surface group.** -/
theorem exists_surfaceGroup_mulEquiv_ker {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (x : S) {Q : Type} [Group Q] [Finite Q]
    (β : FundamentalGroup S x →* Q) (hβ : Function.Surjective β) :
    ∃ k : ℕ, k + Nat.card Q = Nat.card Q * g + 1 ∧ Nonempty (surfaceGroup k ≃* β.ker) := by
  obtain ⟨E, tE, aE, q, hq, e, -, φ, hE, -⟩ := hS.exists_covering_mulEquiv_ker x β hβ
  obtain ⟨N, W, ⟨h⟩⟩ := hS.exists_bordism
  have hp : IsQuotientCoveringMap (h.symm ∘ q) Q := hq.homeomorph_comp h.symm
  obtain ⟨M', N', W', ε, pM, pN, hdiff, -, hin, hout⟩ :=
    exists_bordism_of_isQuotientCoveringMap W hp
  have hSc := hS.connectedSpace
  have hWc : ConnectedSpace W.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  have hEc : ConnectedSpace E := inferInstance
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
  obtain ⟨f⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup
    hE' e.1
  refine ⟨genus W' default, ?_, ⟨f.symm.trans φ⟩⟩
  zify
  push_cast at hEuler
  linarith [hEuler]

/-- The surface group with its generators in two families and in pairs. -/
theorem nonempty_surfaceGroup_mulEquiv (g : ℕ) :
    Nonempty (surfaceGroup g ≃* PresentedGroup {FreeGroup.mk (FlatConnection.surfaceWord g)}) := by
  refine ⟨(PresentedGroup.equivPresentedGroup _ (PunctureMarking.pairIndex g)).trans ?_⟩
  rw [Set.image_singleton, PunctureMarking.congr_surfaceRelator]

end FurtherTheory.Faithful
