/-
Simple graph claspers: those of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.For
import Canon.Bridge.Proofs.Clasper.Models

/-!
# Simple graph claspers

The proofs have graph claspers `Canon.GraphClasper` given by charts of a regular neighbourhood; such
a clasper may be one for a link, and simple for it, `Canon.GraphClasper.IsSimpleFor`.  The official
`Clasper.GraphClasper o γ` are surfaces with an atlas of star charts in standard position with
respect to the link `γ`, and such a clasper may be simple, `Clasper.GraphClasper.IsSimple`.  An
atlas gives a clasper of the proofs with the same constituents and edges,
`Clasper.IsAtlas.toOtherClasper`.

## Main results

* `Published2.Links.GraphClasper.isSimpleFor_toOtherClasper_iff`: an official clasper is simple
  exactly when the clasper of the proofs that any of its atlases gives is simple for the link.
* `Published2.Links.GraphClasper.exists_isSimple`: every clasper of the proofs that is simple for
  a link has the framed link of a simple official clasper.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- The points in which a link meets a disk-leaf are determined. -/
theorem eq_of_diskLeafMeets {o : Canon.ManifoldOrientation (𝓡 3) M} {G : Canon.GraphClasper o}
    {v : Fin G.numConstituents} {P Q : Finset (ℝ × ℝ)} (hP : G.DiskLeafMeets γ v P)
    (hQ : G.DiskLeafMeets γ v Q) : P = Q := by
  have key : ∀ {P Q : Finset (ℝ × ℝ)}, G.DiskLeafMeets γ v P → G.DiskLeafMeets γ v Q → P ⊆ Q := by
    intro P Q hP hQ a ha
    obtain ⟨h1, h2⟩ := hP.1 a ha
    have hslab : !₂[a.1, a.2, (0 : ℝ)] ∈ Canon.Clasper.slab := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h3 := (hQ.2 _ hslab).1 ((hP.2 _ hslab).2 (by simpa using ha))
    simpa using h3
  exact (key hP hQ).antisymm (key hQ hP)

/-- **Simple graph claspers agree.**  Let `G` be an official graph clasper for the link `γ` in an
oriented manifold of dimension three, and `h` any atlas of star charts for it.  The clasper of the
proofs given by `h` is simple for `γ` exactly when `G` is simple. -/
theorem isSimpleFor_toOtherClasper_iff {G : Clasper.GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    (h.toOtherClasper Clasper.ModelBridge.forthModel).IsSimpleFor γ ↔ G.IsSimple := by
  refine ⟨fun hs d => ?_, fun hs => h.toOtherClasper_isSimpleFor _ hs⟩
  obtain ⟨v, hv⟩ := (Clasper.constituentEquiv G.numLeaves G.numDiskLeaves G.numNodes).surjective
    (Sum.inr (Sum.inl d))
  obtain ⟨F, P, hPF, hP, hF, hγ⟩ :=
    h.exists_diskLeafMeets_toOtherClasper Clasper.ModelBridge.forthModel v d hv
  obtain ⟨Q, hQ, hcard⟩ := hs.2 v (by
    show Clasper.kindOf (Clasper.constituentEquiv _ _ _ v) = _
    rw [hv]
    rfl)
  rw [← eq_of_diskLeafMeets hP hQ, hPF] at hcard
  obtain ⟨ζ, rfl⟩ := Finset.card_eq_one.1 hcard
  have hζ : ((0 : ℝ), ζ) ∈ Clasper.stdDisc := by
    have h1 := hF ζ (Finset.mem_singleton_self ζ)
    refine ⟨rfl, by linarith, fun k => (Complex.re_le_norm _).trans ?_⟩
    rw [norm_mul, Complex.norm_conj, Clasper.slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith
  refine ⟨χ (Sum.inr (Sum.inl d)) (0, ζ), Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)⟩
  · rintro x ⟨hx, hxγ⟩
    rw [h.2.2.2.1 d] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have h2 := Finset.mem_singleton.1 ((hγ p (Clasper.stdDisc_subset_diskLeafDomain hp)).1 hxγ)
    exact congrArg _ (Prod.ext hp.1 h2)
  · rw [h.2.2.2.1 d]
    exact mem_image_of_mem _ hζ
  · exact (hγ _ (Clasper.stdDisc_subset_diskLeafDomain hζ)).2 (Finset.mem_singleton_self ζ)

/-- Every clasper of the proofs that is simple for a set `γ` corresponds to a simple official
clasper for `γ`: the framed link of the latter lies in the region of the former, and an
orientation-preserving diffeomorphism, the identity off the region and on `γ`, carries it onto the
framed link of the former. -/
theorem exists_isSimple [T2Space M] {P : Canon.GraphClasper o.toOther} (hs : P.IsSimpleFor γ) :
    ∃ (G : Clasper.GraphClasper o γ) (U : Set M) (τ : Fin G.numEdges × Bool → Circle × ℂ → M)
      (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
      G.IsSimple ∧ G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧ U ⊆ P.region ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧
        (∀ x ∉ P.region, D x = x) ∧ (∀ x ∈ γ, D x = x) ∧ P.IsCarriedLink D e τ := by
  obtain ⟨ψ, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  set m := Clasper.ModelBridge.backModel
  have haxis := Clasper.ModelBridge.backModel_axis
  obtain ⟨Q, hQs, hcen, -, -, -, -, -, hQreg, i, hQc⟩ := P.exists_centred hs
  obtain ⟨nl, nd, nn, f, hf⟩ := Clasper.exists_kindEquiv Q.kind
  have hatlas := m.isAtlas_starChart_for f hf haxis hQs.1 hcen
  obtain ⟨τ, D, hD, hDout, hDsupp, hτ, -, hcar⟩ := m.exists_carriedLink hψ f hf
  let G : Clasper.GraphClasper o γ :=
    { numLeaves := nl
      numDiskLeaves := nd
      numNodes := nn
      numEdges := Q.numEdges
      leaf := (m.clasper Q f hf).leaf
      diskLeaf := (m.clasper Q f hf).diskLeaf
      node := (m.clasper Q f hf).node
      edge := (m.clasper Q f hf).edge
      exists_atlas' := ⟨_, _, _, hatlas⟩ }
  refine ⟨G, ⋃ c, m.starChart Q f c '' Clasper.chartDomain c, τ, D, (Equiv.refl _).trans i,
    Clasper.GraphClasper.isSimple_of_axis (G := G) hatlas fun d p hp =>
      (m.starChart_mem_iff f hf haxis hQs.1 hcen (.inr (.inl d)) hp).trans (and_iff_right rfl),
    ⟨_, _, _, hatlas, rfl, hτ⟩, hQreg ▸ iUnion_subset (m.image_starChart_subset Q f hf), hD,
    fun x hx => hDout x (hQreg.symm ▸ hx), fun x hx => ?_, hQc D.continuous hcar⟩
  exact hDsupp x fun c p hp he => hatlas.notMem_of_mem_supportRegion hp (he ▸ hx)

end Published2.Links.GraphClasper
