/-
Sums of monopole Floer groups along diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Laws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Groups

/-!
# Monopole Floer groups along diffeomorphisms

A diffeomorphism which preserves the orientations carries spin-c structures to structures with the
same Floer groups and the same values of the first Chern class.  So the sums of the groups over the
structures with given values agree.

## Main results

* `FurtherProofs.MonopoleKnot.Values.nonempty_equiv_of_diffeomorph`
-/

open scoped Manifold ContDiff Polynomial DirectSum
open FloerAnalysis MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y']
  [CompactSpace Y'] {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}

/-- A diffeomorphism carries a spin-c structure to one with the same group. -/
theorem Values.nonempty_addEquiv_of_isCarriedBy (V : Values) (hU : CutLaw)
    (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hf : o.Preserves o' f) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : IsCarriedBy f s s') {η : Y' → ℂ} {k : ℤ}
    (hk : k ≠ 0) (hη : HasChernValue o' s' η k) {A A' : ModuleCat.{0} ℤ[X]}
    (hA : IsCheckHomology o s A) (hA' : IsCheckHomology o' s' A') : Nonempty (A ≃+ A') := by
  have : ConnectedSpace Y' := f.surjective.connectedSpace f.continuous
  have hη' := (hasChernValue_comp_iff f hf hs).2 hη
  obtain ⟨e, he, N, m, ho, ⟨hu, rfl⟩, -, -⟩ := exists_floerData hk hη' hA
  have h1 := N.toSliceDatum.isOver_refl ho hu
  obtain ⟨φ⟩ := V.nonempty_addEquiv hk hη' hA h1 hU
  obtain ⟨ψ⟩ := V.nonempty_addEquiv hk hη hA' (h1.trans hf hs) hU
  exact ⟨φ.trans ψ.symm⟩

/-- **The sums over the spin-c structures with given values are carried along by
diffeomorphisms.** -/
theorem Values.nonempty_equiv_of_diffeomorph (V : Values) (hU : CutLaw)
    (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hf : o.Preserves o' f) {η θ : Y' → ℂ} {k a : ℤ} (hk : k ≠ 0)
    {B B' : ModuleCat.{0} ℤ} (hB : IsHomologySum o (structuresWith o (η ∘ f) (θ ∘ f) k a) B)
    (hB' : IsHomologySum o' (structuresWith o' η θ k a) B') : Nonempty (B ≃ₗ[ℤ] B') := by
  obtain ⟨A, hA, ⟨φ⟩⟩ := hB
  obtain ⟨A', hA', ⟨φ'⟩⟩ := hB'
  choose F hF using exists_isCarriedBy f
  have hmem (s) : s ∈ structuresWith o (η ∘ f) (θ ∘ f) k a ↔ F s ∈ structuresWith o' η θ k a :=
    and_congr (hasChernValue_comp_iff f hf (hF s)) (hasChernValue_comp_iff f hf (hF s))
  have hbij : F.Bijective := by
    refine ⟨fun s t hst => ((hF s).symm f).eq f.symm (hst ▸ (hF t).symm f), fun s' => ?_⟩
    obtain ⟨s, hs⟩ := exists_isCarriedBy f.symm s'
    exact ⟨s, (hF s).eq f (hs.symm f.symm)⟩
  let e : structuresWith o (η ∘ f) (θ ∘ f) k a ≃ structuresWith o' η θ k a :=
    (Equiv.ofBijective F hbij).subtypeEquiv hmem
  have h (s) : Nonempty (A s ≃+ A' (e s)) :=
    V.nonempty_addEquiv_of_isCarriedBy hU f hf (hF s) hk (e s).2.1 (hA s) (hA' (e s))
  exact ⟨((φ.toAddEquiv.symm.trans (DFinsupp.mapRange.addEquiv fun s => (h s).some)).trans
    ((DirectSum.equivCongrLeft e.symm).symm.trans φ'.toAddEquiv)).toIntLinearEquiv⟩

end FurtherProofs.MonopoleKnot
