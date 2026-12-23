/-
Open books that support a contact structure, moved by an isotopy of the manifold.
-/
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold3.ContactPullback
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PagePreserving
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold.DeRhamHomotopy

/-!
# Open books moved by an isotopy

The pull-backs of a contact form along an isotopy are contact forms of isotopic structures.  So the
image of a supporting open book under an isotopy supports the same structure.

## Main results

* `FurtherProofs.ContactClass.isOpenBook_mapDiffeo`: images of open books.
* `FurtherProofs.ContactClass.isSupportingOpenBook_mapDiffeo`: images under isotopies support.
-/

open Set Function Manifold3 FloerTheory.ContactIsotopy
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of the image of a link. -/
theorem mem_iUnion_range_mapDiffeo [T2Space N] (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (y : N) :
    y ∈ ⋃ i, range (L.mapDiffeo Φ i) ↔ Φ.symm y ∈ ⋃ i, range (L i) := by
  simp only [mem_iUnion, mem_range, Knot.Link.mapDiffeo_apply]
  refine exists_congr fun i => exists_congr fun t => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, Φ.symm_apply_apply]
  · rw [h, Φ.apply_symm_apply]

/-- The image of an open book under a diffeomorphism that preserves orientation. -/
theorem isOpenBook_mapDiffeo [T2Space N] (h : IsSupportingOpenBook.IsOpenBook o L π)
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ) :
    IsSupportingOpenBook.IsOpenBook o' (L.mapDiffeo Φ) (π ∘ Φ.symm) := by
  obtain ⟨hsm, ⟨p, hp, hb⟩, T, hT, hang⟩ := h
  have hmem := mem_iUnion_range_mapDiffeo (L := L) Φ
  refine ⟨fun y hy => ?_, ?_, T.mapDiffeo Φ, hT.mapDiffeo hΦ, fun i t w hw => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hsm _ fun hc => hy ((hmem y).2 hc)
    refine ⟨h1.comp y Φ.symm.contMDiff.contMDiffAt, h2, fun h0 => h3 ?_⟩
    have hd := mfderiv_comp y (h1.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
    rw [h0] at hd
    ext v
    obtain ⟨w, rfl⟩ := (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective v
    exact (congrArg (fun A => A w) hd).symm
  · let e : ↥((⋃ i, range (L.mapDiffeo Φ i))ᶜ) ≃ₜ ↥((⋃ i, range (L i))ᶜ) :=
      Φ.symm.toHomeomorph.subtype fun y => not_congr (hmem y)
    refine ⟨p ∘ e, fun x => hp _, fun b => ?_⟩
    obtain ⟨t, ht⟩ := hb b
    exact ⟨(t.compHomeomorph e).transFiberHomeomorph (e.subtype fun _ => Iff.rfl).symm, ht⟩
  · rw [Knot.Tube.mapDiffeo_apply, comp_apply, Φ.symm_apply_apply]
    exact hang i t w hw

/-- **Moved books support the same structure.**  The image of a supporting open book under an
isotopy of the manifold supports the structure. -/
theorem isSupportingOpenBook_mapDiffeo [T2Space M] [CompactSpace M] {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsSupportingOpenBook o α L π) :
    IsSupportingOpenBook o α (L.mapDiffeo (ψ 1)) (π ∘ (ψ 1).symm) := by
  obtain ⟨hn, hB, α', hα', hA⟩ := h
  have hψo := o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1
  have hψs : o.Preserves o (ψ 1).symm := hψo.of_inverse (ψ 1).apply_symm_apply
    ((ψ 1).contMDiff.mdifferentiable (by simp)) ((ψ 1).symm.contMDiff.mdifferentiable (by simp))
  have hcα : IsContactForm o α' := by
    obtain ⟨-, -, A, -, hcA, -, h1⟩ := hα'
    exact h1 ▸ hcA 1
  have hB' := isOpenBook_mapDiffeo hB (ψ 1) hψo
  refine ⟨hn, hB', Manifold.pullback (𝓡 3) (𝓡 3) (ψ 1).symm α', isContactIsotopic_trans hα'
    (isContactIsotopic_symm ?_), ?_⟩
  · have h := Manifold3.isContactIsotopic_pullback hψ
      (GaugeAnalysis.ContactExistence.isContactForm_pullback hcα (ψ 1).symm.contMDiff hψs)
    rwa [← Manifold.pullback_comp' ((ψ 1).symm.contMDiff.mdifferentiable (by simp))
      ((ψ 1).contMDiff.mdifferentiable (by simp)), show (ψ 1).symm ∘ ψ 1 = id from
        funext (ψ 1).symm_apply_apply, Manifold.pullback_id'] at h
  · refine ContactClass.isAdapted_pullback hB (ψ 1).symm.contMDiff hψs
      (fun i t => (ψ 1).symm_apply_apply _) (fun y hy => ⟨?_, rfl⟩) hcα.1 hA
    exact fun hc => hy ((mem_iUnion_range_mapDiffeo (ψ 1) y).2 hc)

end FurtherProofs.ContactClass
