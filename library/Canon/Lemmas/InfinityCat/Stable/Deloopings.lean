import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# Deloopings make loops invertible

Let the objects of a pointed quasicategory with loops have deloopings, functorially, by a functor
`s` that keeps zero objects and pullback squares.  Then `s` commutes with loops, so it is inverse
to the loop functor (Lurie, *Higher algebra*, proof of Proposition 1.4.2.16).

## Main results

* `InfinityCat.isEquivalence_loopFirstCorner_of_delooping`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {E : SSet.{u}}

/-- A functor that keeps zero objects and pullback squares carries loop squares to loop squares. -/
theorem range_loopDiagrams_map_le {s : E ⟶ E}
    (h₀ : ∀ x, IsZeroVertex E x → IsZeroVertex E (s.app _ x))
    (hs : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E,
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ s))
          ((unitSquareTriangle 1 0).map (z ≫ s))) :
    Subcomplex.range ((loopDiagrams E).ι ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map s) ≤
      loopDiagrams E := by
  rw [loopDiagrams, sset_fullSubcomplex_eq]
  refine range_le_fullSubcomplex _ fun F => (vertex_mem_fullSubcomplex_iff_pred _ _).1 ?_
  obtain ⟨⟨h₀₁, hp⟩, h₁₀⟩ := (mem_loopDiagrams_iff F.1).1 F.2
  change ((ihom _).map s).app _ F.1 ∈ (loopDiagrams E).obj (op ⦋0⦌)
  rw [mem_loopDiagrams_iff, homOfVertex_map]
  exact ⟨⟨h₀ _ h₀₁, hs _ hp⟩, h₀ _ h₁₀⟩

/-- **Deloopings make loops invertible.**  Let `Φ` be a functorial choice of loop squares whose
first corner is the given object, such that the functor to the last corners, the deloopings, keeps
zero objects and pullback squares.  Then loops are invertible. -/
theorem isEquivalence_loopFirstCorner_of_delooping [Quasicategory E]
    (hlast : IsEquivalence ((loopDiagrams E).ι ≫ SSet.evalAt E (unitSquareVertex 1 1)))
    {Φ : E ⟶ (loopDiagrams E : SSet.{u})}
    (hΦ : Φ ≫ (loopDiagrams E).ι ≫ SSet.evalAt E (unitSquareVertex 0 0) = 𝟙 E) {s : E ⟶ E}
    (hΦs : Φ ≫ (loopDiagrams E).ι ≫ SSet.evalAt E (unitSquareVertex 1 1) = s)
    (h₀ : ∀ x, IsZeroVertex E x → IsZeroVertex E (s.app _ x))
    (hs : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E,
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ s))
          ((unitSquareTriangle 1 0).map (z ≫ s))) :
    IsEquivalence ((loopDiagrams E).ι ≫ SSet.evalAt E (unitSquareVertex 0 0)) := by
  let first := (loopDiagrams E).ι ≫ SSet.evalAt E (unitSquareVertex 0 0)
  let last := (loopDiagrams E).ι ≫ SSet.evalAt E (unitSquareVertex 1 1)
  let t : (loopDiagrams E : SSet.{u}) ⟶ (loopDiagrams E : SSet.{u}) :=
    Subcomplex.lift _ (range_loopDiagrams_map_le h₀ hs)
  have ht : ∀ v, t ≫ (loopDiagrams E).ι ≫ SSet.evalAt E v =
      ((loopDiagrams E).ι ≫ SSet.evalAt E v) ≫ s := fun v => by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc,
      InfinityFoundations.map_comp_evalAt]
  have ht₀ : t ≫ first = first ≫ s := ht _
  have ht₁ : t ≫ last = last ≫ s := ht _
  obtain ⟨hL, -, m, h₁, h₂⟩ := id hlast
  change AreNaturallyEquivalent (𝟙 _) (last ≫ m) at h₁
  change AreNaturallyEquivalent (m ≫ last) (𝟙 _) at h₂
  have hΦ₀ : Φ ≫ first = 𝟙 E := hΦ
  have hΦ₁ : Φ ≫ last = s := hΦs
  have a₁ : AreNaturallyEquivalent (𝟙 E) (s ≫ m ≫ first) := by
    simpa only [Category.comp_id, hΦ₀, ← Category.assoc, hΦ₁] using
      (h₁.comp_left Φ).comp_right first
  have a₂ : AreNaturallyEquivalent ((m ≫ first) ≫ s) (s ≫ m ≫ first) := by
    have e₁ : AreNaturallyEquivalent ((m ≫ first) ≫ s) (m ≫ last ≫ s ≫ m ≫ first) := by
      simpa only [Category.comp_id, Category.assoc, ht₀, reassoc_of% ht₁] using
        (h₁.comp_left (m ≫ t)).comp_right first
    have e₂ := h₂.comp_right (s ≫ m ≫ first)
    rw [Category.id_comp, Category.assoc] at e₂
    exact e₁.trans e₂
  have hsE : IsEquivalence s := ⟨inferInstance, inferInstance, m ≫ first, a₁,
    a₂.trans a₁.symm⟩
  have hΦE : IsEquivalence Φ := IsEquivalence.of_comp_right hlast (hΦs.symm ▸ hsE)
  exact hΦE.of_comp_left (hΦ.symm ▸ isEquivalence_identity E)

end InfinityCat
