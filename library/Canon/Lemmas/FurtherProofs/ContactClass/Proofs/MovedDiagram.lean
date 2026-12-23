/-
Contact diagrams moved by an isotopy of the manifold.
-/
import Canon.Lemmas.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedBook

/-!
# Contact diagrams moved by an isotopy

The image of a contact diagram under an isotopy of the manifold is a contact diagram of the same
structure, with the same generator: the image of the open book supports the structure.

## Main results

* `FurtherProofs.ContactClass.isContactDiagram_pushforwardDiagram`.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- The image of a page turn turns the pages of the image of the book. -/
theorem isPageTurn_mapDiffeo {H : ℝ → M ≃ₜ M} (h : IsContactDiagram.IsPageTurn L π H)
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsContactDiagram.IsPageTurn (L.mapDiffeo Φ) (π ∘ Φ.symm) fun t =>
      Φ.toHomeomorph.symm.trans ((H t).trans Φ.toHomeomorph) := by
  obtain ⟨hc, h0, hL, hπ⟩ := h
  have hmem := mem_iUnion_range_mapDiffeo (L := L) Φ
  refine ⟨?_, fun q => ?_, fun t q hq => ?_, fun t q hq => ?_⟩
  · exact Φ.continuous.comp
      (hc.comp (continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)))
  · show Φ (H 0 (Φ.symm q)) = q
    rw [h0, Φ.apply_symm_apply]
  · show Φ (H t (Φ.symm q)) = q
    rw [hL t _ ((hmem q).1 hq), Φ.apply_symm_apply]
  · show π (Φ.symm (Φ (H t (Φ.symm q)))) = _
    rw [Φ.symm_apply_apply]
    exact hπ t _ fun hc => hq ((hmem q).2 hc)

/-- The image of an arc basis is an arc basis of the image of the page. -/
theorem isArcBasis_mapDiffeo {P : Set M} {d : ℕ} {F : Fin d → ℝ × ℝ → M}
    (h : IsContactDiagram.IsArcBasis L P F) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsContactDiagram.IsArcBasis (L.mapDiffeo Φ) (Φ '' P) fun i => Φ ∘ F i := by
  obtain ⟨h1, h2, ⟨g⟩⟩ := h
  have hΦ : Injective (Φ : M → M) := Φ.injective
  have hruns : ∀ {c : ℝ → M}, IsContactDiagram.RunsWith L c →
      IsContactDiagram.RunsWith (L.mapDiffeo Φ) (Φ ∘ c) := fun ⟨j, φ, hφ, hc⟩ =>
    ⟨j, φ, hφ, fun u hu => congrArg Φ (hc u hu)⟩
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨hc, hi, hs, ha, hb⟩ := h1 i
    refine ⟨Φ.continuous.comp_continuousOn hc, fun a ha b hb e => hi ha hb (hΦ e), ?_,
      hruns ha, hruns hb⟩
    rw [image_comp]
    exact image_mono hs
  · show Disjoint (Φ ∘ F i '' _) (Φ ∘ F j '' _)
    rw [image_comp, image_comp]
    exact (disjoint_image_iff hΦ).2 (h2 hij)
  · have he : (Φ '' P) \ ⋃ i, IsContactDiagram.arc (Φ ∘ F i) =
        Φ '' (P \ ⋃ i, IsContactDiagram.arc (F i)) := by
      rw [image_sdiff hΦ, image_iUnion]
      simp only [IsContactDiagram.arc, image_image, comp_apply]
    exact ⟨(Homeomorph.setCongr he).trans ((Φ.toHomeomorph.image _).symm.trans g)⟩

/-- **Moved contact diagrams.**  The image of a contact diagram under an isotopy of the manifold is
a contact diagram of the same structure, with the same generator. -/
theorem isContactDiagram_pushforwardDiagram [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) (hΦ : (-o).Preserves (-o) (ψ 1))
    {D : AnalyticDiagram (-o)} {x : D.Generator} (h : IsContactDiagram o α D x) :
    IsContactDiagram o α (pushforwardDiagram D (ψ 1) hΦ) x := by
  obtain ⟨n, L, π, hα, hup, hlow, H, F, p, hH, hF, hu, hl, hw, hp, hx⟩ := h
  have hi : Injective (ψ 1 : M → M) := (ψ 1).injective
  have hmem := mem_iUnion_range_mapDiffeo (L := L) (ψ 1)
  have him : ∀ S : Set M, ψ 1 '' S = (ψ 1).symm ⁻¹' S := fun S =>
    (ψ 1).toEquiv.image_eq_preimage_symm S
  have hpage : {q | (π ∘ (ψ 1).symm) q = -1} \ ⋃ i, range (L.mapDiffeo (ψ 1) i) =
      ψ 1 '' ({q | π q = -1} \ ⋃ i, range (L i)) := by
    rw [him]
    ext q
    exact and_congr Iff.rfl (not_congr (hmem q))
  let K := (ψ 1).toHomeomorph.symm.trans ((H Real.pi).trans (ψ 1).toHomeomorph)
  have hup' : ∀ i, range ((ψ 1 ∘ D.inclusion) ∘ D.upper i) =
      IsContactDiagram.arc (ψ 1 ∘ F i) ∪ K ⁻¹' IsContactDiagram.arc (ψ 1 ∘ F i) := fun i => by
    have h1 : IsContactDiagram.arc (ψ 1 ∘ F i) = ψ 1 '' IsContactDiagram.arc (F i) := by
      simp only [IsContactDiagram.arc, image_image, comp_apply]
    have h2 : K ⁻¹' (ψ 1 '' IsContactDiagram.arc (F i)) =
        (ψ 1).symm ⁻¹' (H Real.pi ⁻¹' (ψ 1 ⁻¹' (ψ 1 '' IsContactDiagram.arc (F i)))) := rfl
    rw [comp_assoc, range_comp, hu, image_union, him (H Real.pi ⁻¹' _), h1, h2,
      preimage_image_eq _ hi]
  have hlow' : ∀ i, range ((ψ 1 ∘ D.inclusion) ∘ D.lower i) =
      IsContactDiagram.push (ψ 1 ∘ F i) ∪ K '' IsContactDiagram.push (ψ 1 ∘ F i) := fun i => by
    have h1 : IsContactDiagram.push (ψ 1 ∘ F i) = ψ 1 '' IsContactDiagram.push (F i) := by
      simp only [IsContactDiagram.push, image_image, comp_apply]
    have h2 : ∀ q, K (ψ 1 q) = ψ 1 (H Real.pi q) := fun q =>
      congrArg (fun r => ψ 1 (H Real.pi r)) ((ψ 1).symm_apply_apply q)
    rw [comp_assoc, range_comp, hl, image_union, h1, image_image, image_image]
    simp only [h2]
  refine ⟨n, L.mapDiffeo (ψ 1), π ∘ (ψ 1).symm, isSupportingOpenBook_mapDiffeo hψ hα, ?_, ?_,
    _, fun i => ψ 1 ∘ F i, p, isPageTurn_mapDiffeo hH (ψ 1), ?_, hup', hlow', ?_,
    fun i => congrArg (ψ 1) (hp i), hx⟩
  · show ψ 1 '' D.upperBody = _
    rw [hup, him]
    ext q
    exact or_congr (hmem q).symm Iff.rfl
  · show ψ 1 '' D.lowerBody = _
    rw [hlow, him]
    ext q
    exact or_congr (hmem q).symm Iff.rfl
  · rw [hpage]
    exact isArcBasis_mapDiffeo hF (ψ 1)
  · rw [hpage]
    refine ⟨mem_image_of_mem _ hw.1, fun hc => hw.2 ?_⟩
    obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨i, q, hq, hi he⟩

end FurtherProofs.ContactClass
