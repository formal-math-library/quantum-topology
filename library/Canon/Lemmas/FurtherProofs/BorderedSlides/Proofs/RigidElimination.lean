/-
Elimination of pairs of generators of nice diagrams.
-/
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.NearModules
import Canon.Lemmas.FurtherProofs.BorderedSlides.Elimination
import Canon.Lemmas.FurtherProofs.BorderedSlides.SingleChords

/-!
# Elimination of pairs for nice diagrams

In nice diagrams the curves are counted by the rigid domains.  When the generators of one diagram
are those of another one and pairs that can be eliminated in terms of these numbers, one module
serves both diagrams.

## Main definitions

* `FurtherProofs.BorderedInvariance.rigidCount`: the number of rigid domains modulo two.

## Main results

* `FurtherProofs.BorderedInvariance.HaveNearModule.of_elimination`.
-/

open Set BorderedFloer BorderedFloer.AnalyticBorderedDiagram FloerTheory.BorderedPairing
open FurtherProofs.BorderedGlue
open scoped Topology

noncomputable section

namespace FurtherProofs.BorderedInvariance

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The number of rigid domains, modulo two. -/
def rigidCount (H : AnalyticBorderedDiagram Z) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  (rigidDomains H x y ρs).ncard

variable [NeZero k] {H H' : AnalyticBorderedDiagram Z}

/-- **Elimination of pairs for nice diagrams**, in terms of the numbers of rigid domains. -/
theorem HaveNearModule.of_elimination (L : AnalyticBorderedDiagram Z.reverse)
    (hn : Gluing.IsNiceBordered H) (hn' : Gluing.IsNiceBordered H')
    (hH : H.IsProvinciallyAdmissible) (hH' : H'.IsProvinciallyAdmissible)
    {P : Type*} [Fintype P] (σ : H'.Generator ≃ (H.Generator ⊕ P) ⊕ P)
    (φ : H.Generator → P → ZMod 2) (r : P → ℝ)
    (hi : ∀ x, H'.occupied (σ.symm (.inl (.inl x))) = H.occupied x)
    (hφ : ∀ x p, φ x p ≠ 0 → H'.occupied (σ.symm (.inr p)) = H.occupied x)
    (hd : ∀ p, rigidCount H' (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) [] = 1)
    (ht : ∀ p q, rigidCount H' (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) [] ≠ 0 → p ≠ q →
      r p < r q)
    (hz : ∀ x q, rigidCount H' (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inr q))) [] =
      ∑ p, φ x p * rigidCount H' (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) [])
    (h₁ : ∀ c ∈ properChords Z, ∀ x q,
      rigidCount H' (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inr q))) [{c}] = 0)
    (h₂ : ∀ c ∈ properChords Z, ∀ p q,
      rigidCount H' (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) [{c}] = 0)
    (hc : ∀ ρs, (ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) → ∀ x y, rigidCount H x y ρs =
      rigidCount H' (σ.symm (.inl (.inl x))) (σ.symm (.inl (.inl y))) ρs +
        ∑ p, φ x p * rigidCount H' (σ.symm (.inr p)) (σ.symm (.inl (.inl y))) ρs) :
    HaveNearModule H H' := by
  obtain ⟨M, hM⟩ := exists_hasGenericModule_of_isNiceBordered L hn hH
  obtain ⟨M', hM'⟩ := exists_hasGenericModule_of_isNiceBordered L hn' hH'
  have hgen : ∀ (K : AnalyticBorderedDiagram Z) (N : AInfinityModule (borderedDGA Z)),
      Gluing.IsNiceBordered K → K.IsProvinciallyAdmissible → HasGenericModule N K →
      ∃ (J : K.StructureFamily) (N' : AInfinityModule (borderedDGA Z)), K.IsTypeAModule J N' ∧
        N'.IsHomotopyEquivalent N ∧ ∀ ρs, (ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) → ∀ x y,
          K.curveCount J x y ρs = rigidCount K x y ρs := fun K N hK hK' hN => by
    obtain ⟨V, hV, hp, -, J, hJ, h, N', hN'⟩ := exists_of_holdsForGenericStructure K
      (holdsForGenericStructure_and K hN
        (FloerTheory.Bordered.holdsForGenericStructure_typeA K hK'))
    exact ⟨J, N', hN', h N' hN', fun ρs hρ x y =>
      curveCount_eq_ncard_of_isNiceBordered L hK (hV.mem_nhds hp) hJ hρ x y⟩
  obtain ⟨J, N, hN, e, hJ⟩ := hgen H M hn hH (hM H ⟨.refl H⟩)
  obtain ⟨J', N', hN', e', hJ'⟩ := hgen H' M' hn' hH' (hM' H' ⟨.refl H'⟩)
  have hnil := hJ' [] (.inl rfl)
  have hchord : ∀ c ∈ properChords Z, ∀ x y, H'.curveCount J' x y [{c}] = rigidCount H' x y [{c}] :=
    fun c hc => hJ' _ (.inr ⟨c, hc, rfl⟩)
  have eN : N.IsHomotopyEquivalent N' := isHomotopyEquivalent_of_eliminationCount
    (fun _ => d_mem_chordSubalgebra) (fun _ => exists_add_d_mem_chordSubalgebra) hn hn' σ φ r hi hφ
    (fun p => by rw [hnil, hd]) (fun p q => by rw [hnil]; exact ht p q)
    (fun x q => by simp only [hnil, hz]) (fun c hc x q => by rw [hchord c hc, h₁ c hc])
    (fun c hc p q => by rw [hchord c hc, h₂ c hc])
    (fun ρs hρ x y => by simp only [hJ ρs hρ, hJ' ρs hρ, hc ρs hρ]) hN hN'
  have eM := e.symm.trans (eN.trans e')
  exact ⟨M', ⟨univ, Filter.univ_mem, fun T f fa fb fc _ _ _ =>
      (hM T ⟨.ofSurfaceMatch f fa fb fc⟩).congr eM⟩,
    ⟨univ, Filter.univ_mem, fun T f fa fb fc _ _ _ => hM' T ⟨.ofSurfaceMatch f fa fb fc⟩⟩⟩

end FurtherProofs.BorderedInvariance
