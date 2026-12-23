/-
The invariance of foam complexes from the single moves.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.TurnedCrossings
import Canon.Lemmas.FurtherTheory.Foamation.Graded
import Canon.Lemmas.FoamCategories.Invariance.MoveReduction
import Canon.Lemmas.FoamCategories.Invariance.WebTerms

/-!
# Assembly of the invariance of foam complexes

* `FoamCat.foamComplex_invariance_of_moves`: if the relations of the categorified quantum groups
  of `gl_m` hold for foams and the single moves keep the complexes of their layers up to homotopy,
  then foamations exist, the complexes of diagrams are bounded complexes of sums of shifted webs,
  and framed isotopic diagrams have homotopy equivalent complexes and isomorphic homology.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory KacMoody Diagram.Layered
  FurtherTheory.TurnedCrossings

namespace FoamCat

variable {n : ℕ} {k : Type u} [Field k]

/-- **Invariance from the single moves.** -/
theorem foamComplex_invariance_of_moves (hR : ∀ m, RespectsRelations k n m)
    (hmove : ∀ (M M' : List (LinkLayer n)) (p q : List (Strand n)),
      Move Strand.reverse PEmpty.elim PEmpty.elim M M' ∨ CurlMove M M' →
      ∀ (s : ℕ) (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n))
        (hΦ : IsFoamation n Φ) (w w' : List (Strand n))
        (h : IsTanglePath w (M.map (Layer.whisker p q)) w')
        (h' : IsTanglePath w (M'.map (Layer.whisker p q)) w'),
      Even w.length → FitsStage s (M.map (Layer.whisker p q)) →
      FitsStage s (M'.map (Layer.whisker p q)) →
      FitsStage (s - 1) (M.map (Layer.whisker p q)) →
      FitsStage (s - 1) (M'.map (Layer.whisker p q)) →
      Nonempty (HomotopyEquiv
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1)) :
    (∀ m, 1 ≤ m → ∃ Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n), IsFoamation n Φ) ∧
      ∀ D D' : LinkDiagram n, FramedIsotopic D D' → ∃ s₀, ∀ s, s₀ ≤ s →
        ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ),
          IsWebComplex (foamComplex hΦ D) ∧
          Nonempty (HomotopyEquiv (foamComplex hΦ D) (foamComplex hΦ D')) ∧
          ∀ i j : ℤ, Nonempty (foamHomology (foamComplex hΦ D) i j ≅
            foamHomology (foamComplex hΦ D') i j) := by
  refine ⟨fun m _ => ⟨_, (hR m).isFoamation⟩, fun D D' hD => ?_⟩
  obtain ⟨s₀, h₀⟩ := exists_stage_directComplex_homotopyEquiv (k := k) hmove hD
  obtain ⟨s₁, h₁⟩ := exists_stage_fitsStage (D.1 ++ D'.1)
  refine ⟨max s₀ (s₁ + 3), fun s hs Φ hΦ => ?_⟩
  obtain ⟨e⟩ := nonempty_ladderComplex_directComplex hΦ D.2 (by simp)
    fun l hl => h₁ (s - 3) (by omega) l (List.mem_append_left _ hl)
  obtain ⟨e'⟩ := nonempty_ladderComplex_directComplex hΦ D'.2 (by simp)
    fun l hl => h₁ (s - 3) (by omega) l (List.mem_append_right _ hl)
  obtain ⟨f⟩ := h₀ s (by omega) Φ hΦ
  have g : HomotopyEquiv (foamComplex hΦ D) (foamComplex hΦ D') := (e.trans f).trans e'.symm
  exact ⟨⟨(ladderComplex hΦ D.1 D.2).2, hΦ.exists_iso_foamComplex_term (hR _) D⟩, ⟨g⟩,
    fun i j => nonempty_foamHomology_iso g i j⟩

end FoamCat

end
