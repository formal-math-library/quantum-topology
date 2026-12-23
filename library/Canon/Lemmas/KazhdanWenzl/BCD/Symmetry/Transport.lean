/-
From one fusion category to all fusion parameters of its label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.BoxParity
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Galois

/-!
# One categorification gives all fusion parameters of its label set

If the braided categorification of a ring has its simple objects labelled under the one-box rule
by a fusion label set with all diagrams of three boxes, and the eigenvalues of one fusion triple,
then the same ring with the same classes of the labelled objects has a categorification with the
eigenvalues of any other fusion triple of that label set: an automorphism of `ℂ` and a parity
twist connect the two.

* `TubaWenzl.mem_labelSet_of_le`: the label sets are closed under taking smaller diagrams.
* `TubaWenzl.exists_fusion_moved`: the categorification of another triple.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-- A label set contains the diagrams below its members. -/
theorem mem_labelSet_of_le {o o' : Bool} {N M : ℕ} (μ : YoungDiagram)
    (hμ : μ ∈ labelSet o o' N M) (ν : YoungDiagram) (hν : ν ≤ μ) : ν ∈ labelSet o o' N M := by
  have hc : ∀ j, ν.colLen j ≤ μ.colLen j := fun j => by
    by_contra hlt
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.1
      (hν (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt))))
  have hr : ∀ i, ν.rowLen i ≤ μ.rowLen i := fun i => by
    by_contra hlt
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1
      (hν (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hlt))))
  obtain ⟨h1, h2⟩ := hμ
  have := hc 0
  have := hc 1
  have := hr 0
  have := hr 1
  refine ⟨?_, ?_⟩
  · cases o <;> simp at h1 ⊢ <;> omega
  · cases o' <;> simp at h2 ⊢ <;> omega

variable {A : Type w} [Ring A] {B : Set A}

/-- From a labelled categorification with the eigenvalues of one fusion triple, one with the
eigenvalues of another, of the same ring with the same classes of the labelled objects; `μ` and
`ν` are the diagrams of the first two eigenvalues. -/
theorem exists_fusion_moved {o o' : Bool} {N M : ℕ}
    (h3 : ∀ lam : YoungDiagram, lam.card = 3 → lam ∈ labelSet o o' N M) {L : Set YoungDiagram}
    (hL : IsConnectedBelow L)
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    (h : IsBoxRuleLabelling L X) (μ ν : YoungDiagram) {q r γ q' r' γ' : ℂ}
    (hγ : γ = 1 ∨ γ = Complex.I) (hγ' : γ' = 1 ∨ γ' = Complex.I)
    (hp : IsFusionParameter (labelSet o o' N M) q r ∨
      IsFusionParameter (labelSet o o' N M) (-q) (-r))
    (hp' : IsFusionParameter (labelSet o o' N M) q' r' ∨
      IsFusionParameter (labelSet o o' N M) (-q') (-r'))
    (heig : (Nontrivial (X μ ⟶ X oneBox ⊗ X oneBox) ∧
        rSymbol ℂ (X oneBox) (X oneBox) (X μ) = (γ * q) • LinearMap.id) ∧
      (Nontrivial (X ν ⟶ X oneBox ⊗ X oneBox) ∧
        rSymbol ℂ (X oneBox) (X oneBox) (X ν) = (-γ * q⁻¹) • LinearMap.id) ∧
      Nontrivial (𝟙_ 𝒞.C ⟶ X oneBox ⊗ X oneBox) ∧
        rSymbol ℂ (X oneBox) (X oneBox) (𝟙_ 𝒞.C) = (γ * r⁻¹) • LinearMap.id) :
    ∃ (𝒟 : BraidedCategorification.{0, w, v, u} ℂ B) (X' : YoungDiagram → 𝒟.C),
      IsBoxRuleLabelling L X' ∧
      (∀ x lam, 𝒞.iso.1 x = GrothendieckRing.mk (X lam) →
        𝒟.iso.1 x = GrothendieckRing.mk (X' lam)) ∧
      (Nontrivial (X' μ ⟶ X' oneBox ⊗ X' oneBox) ∧
        rSymbol ℂ (X' oneBox) (X' oneBox) (X' μ) = (γ' * q') • LinearMap.id) ∧
      (Nontrivial (X' ν ⟶ X' oneBox ⊗ X' oneBox) ∧
        rSymbol ℂ (X' oneBox) (X' oneBox) (X' ν) = (-γ' * q'⁻¹) • LinearMap.id) ∧
      Nontrivial (𝟙_ 𝒟.C ⟶ X' oneBox ⊗ X' oneBox) ∧
        rSymbol ℂ (X' oneBox) (X' oneBox) (𝟙_ 𝒟.C) = (γ' * r'⁻¹) • LinearMap.id := by
  obtain ⟨σ, ξ, hξ, ha, hb, hc⟩ := exists_ringEquiv_eigenvalues h3 hγ hγ' hp hp'
  obtain ⟨𝒟, Φ, hone, hlab, hmarks, hmove⟩ := 𝒞.exists_moved h hL σ hξ
  have h₃ : ∀ Z, Φ (𝟙_ 𝒞.C) = Z → Nontrivial (Z ⟶ Φ (X oneBox) ⊗ Φ (X oneBox)) ∧
      rSymbol ℂ (Φ (X oneBox)) (Φ (X oneBox)) Z =
        ((ξ : ℂ) * σ.symm (γ * r⁻¹)) • LinearMap.id := by
    rintro Z rfl
    exact hmove _ _ heig.2.2
  refine ⟨𝒟, fun lam => Φ (X lam), hlab, fun x lam => hmarks x _, ?_, ?_, ?_⟩
  · rw [ha]; exact hmove _ _ heig.1
  · rw [hb]; exact hmove _ _ heig.2.1
  · rw [hc]; exact h₃ _ hone

end TubaWenzl
