/-
Numbering the circles of a handle and bands carried into a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Carrier
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Families of a handle

The circles of one family after a handle are numbered by those before and one more.  A carrier carries bands all of whose values avoid the points left out to bands.

## Main results

* `FloerTheory.AbsoluteGrading.exists_numbering`: the numbering.
* `FloerTheory.AbsoluteGrading.IsCarrier.isBand_comp`: carried bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- **The numbering**: the circles carried off a piece and one circle of the piece. -/
theorem exists_numbering {d d' : ℕ} (hd : d' = d + 1) {f : OpenPartialHomeomorph S S'}
    {P : Set S} {K : Set S'} (hf : IsCarrier f P K) {g : Fin d → Circle → S}
    {g' : Fin d' → Circle → S'} (hg : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hgP : ∀ i u, g i u ∉ P) {a : Fin d'} (ha : range (g' a) ⊆ K)
    (hr : range (range ∘ g') = insert (range (g' a)) (range fun i => range (f ∘ g i))) :
    ∃ κ : Option (Fin d) ≃ Fin d', κ none = a ∧
      ∀ i, range (g' (κ (some i))) = f '' range (g i) := by
  have hj : ∀ i, ∃ j, range (g' j) = f '' range (g i) := fun i => by
    obtain ⟨j, hj⟩ : f '' range (g i) ∈ range (range ∘ g') :=
      hr ▸ mem_insert_of_mem _ ⟨i, range_comp f (g i)⟩
    exact ⟨j, hj⟩
  choose j hj using hj
  have hmiss : ∀ i, ¬ f '' range (g i) ⊆ K := fun i h =>
    hf.apply_notMem (hgP i 1) (h (mem_image_of_mem f (mem_range_self 1)))
  let κ : Option (Fin d) → Fin d' := fun o => o.elim a j
  have hinj : Injective κ := by
    rintro (- | i) (- | i') h
    · rfl
    · exact (hmiss i' (hj i' ▸ (show a = j i' from h) ▸ ha)).elim
    · exact (hmiss i (hj i ▸ (show j i = a from h).symm ▸ ha)).elim
    · refine congrArg some ?_
      by_contra hne
      have e : f '' range (g i) = f '' range (g i') := by rw [← hj, ← hj, show j i = j i' from h]
      obtain ⟨x, ⟨u, hu⟩, hx⟩ := e ▸ mem_image_of_mem f (mem_range_self (f := g i) 1)
      exact disjoint_left.1 (hg hne) (mem_range_self 1)
        ⟨u, hu.trans (hf.injOn (hu ▸ hgP i' u) (hgP i 1) hx)⟩
  refine ⟨Equiv.ofBijective κ ((Fintype.bijective_iff_injective_and_card κ).2 ⟨hinj, by simp [hd]⟩),
    rfl, fun i => hj i⟩

/-- A carried band whose values all avoid the points left out is a band. -/
theorem IsCarrier.isBand_comp [RiemannSurface S] [RiemannSurface S']
    {f : OpenPartialHomeomorph S S'} {P : Set S} {K : Set S'} (hf : IsCarrier f P K)
    {G : ℝ × ℝ → S} (hG : IsBand G) (hGP : ∀ p, G p ∉ P) : IsBand (f ∘ G) where
  contMDiff := hf.contMDiffOn.comp_contMDiff hG.contMDiff fun p => hf.source_eq ▸ hGP p
  periodic s t := congrArg f (hG.periodic s t)
  isLocalDiffeomorphAt p hp := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S' (hG.isLocalDiffeomorphAt p hp)
    ⟨{ toPartialEquiv := f.toPartialEquiv
       open_source := f.open_source
       open_target := f.open_target
       contMDiffOn_toFun := hf.contMDiffOn
       contMDiffOn_invFun := hf.contMDiffOn_symm }, hf.source_eq ▸ hGP p, fun _ _ => rfl⟩
  injective p q hp hq h := hG.injective p q hp hq (hf.injOn (hGP p) (hGP q) h)

end FloerTheory.AbsoluteGrading

end
