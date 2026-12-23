/-
Regular neighbourhoods of graph claspers and claspers for a link: those of the proofs and the
official ones.
-/
import Canon.Lemmas.Links2.Proofs.GraphClasper.Simple
import Canon.Published2.GraphClasper.ForLink
import Canon.Published2.GraphClasper.Neighbourhood

/-!
# Neighbourhoods of graph claspers and claspers for a link

A graph clasper of the proofs is given by charts of a fixed regular neighbourhood,
`Canon.GraphClasper.region`, and it is a clasper for a link, `Canon.GraphClasper.IsFor`, when the
link avoids this neighbourhood or crosses it in vertical segments at the disk-leaves.  Officially a
graph clasper is a surface.  It has many regular neighbourhoods,
`Published2.GraphClasper.IsRegularNeighbourhood`, and it is a clasper for a link,
`Published2.GraphClasper.IsFor`, when the link is in such a position for some of them.

## Main results

* `Published2.Links.GraphClasper.exists_region_subset`,
  `Published2.Links.GraphClasper.exists_isRegularNeighbourhood_subset`: the neighbourhoods of the
  one kind contain neighbourhoods of the other kind.
* `Published2.Links.GraphClasper.isFor_iff`: an official clasper is one for a link exactly when some
  atlas of star charts turns it into a clasper of the proofs for this link.
* `Published2.Links.GraphClasper.exists_isFor`: a simple clasper of the proofs for a link has the
  framed link of an official clasper for this link.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

open Published2.GraphClasper (IsFor IsRegularNeighbourhood)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- Every official regular neighbourhood of a graph clasper comes from an atlas of star charts, and
it contains the regular neighbourhood of the clasper of the proofs that this atlas gives. -/
theorem exists_region_subset {G : Clasper.GraphClasper o γ} {N : Set M}
    (hN : IsRegularNeighbourhood G N) :
    ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M)
        (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ),
      N = ⋃ c, χ c '' Clasper.chartDomain c ∧
        (h.toOtherClasper Clasper.ModelBridge.forthModel).region ⊆ N := by
  obtain ⟨ends, twist, χ, h, rfl⟩ := hN
  exact ⟨ends, twist, χ, h, rfl, h.region_toOtherClasper_subset _⟩

/-- The regular neighbourhood of a graph clasper `P` of the proofs contains an official regular
neighbourhood of the official clasper of its star charts, whose constituents are those of `P` in
another order, given by `f`. -/
theorem exists_isRegularNeighbourhood_subset (P : Canon.GraphClasper o.toOther) {nl nd nn : ℕ}
    (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
    (hf : ∀ c, P.kind (f c) = Clasper.kindOf c) :
    ∃ N ⊆ P.region, IsRegularNeighbourhood (Clasper.ModelBridge.backModel.clasper P f hf) N :=
  ⟨_, iUnion_subset (Clasper.ModelBridge.backModel.image_starChart_subset P f hf), _, _, _,
    Clasper.ModelBridge.backModel.isAtlas_starChart P f hf, rfl⟩

/-- **Claspers for a link agree.**  An official graph clasper `G` is a clasper for the set `γ'`
exactly when it has an atlas of star charts in standard position with respect to `γ'` such that the
clasper of the proofs given by the atlas is one for `γ'`. -/
theorem isFor_iff {G : Clasper.GraphClasper o γ} {γ' : Set M} : IsFor G γ' ↔
    ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M)
        (h : Clasper.IsAtlas o γ' G.leaf G.diskLeaf G.node G.edge ends twist χ),
      (h.toOtherClasper Clasper.ModelBridge.forthModel).IsFor γ' :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun h => ⟨h, h.toOtherClasper_isFor _⟩, fun ⟨h, _⟩ => h⟩

/-- A clasper `P` of the proofs that is simple for a link `γ` corresponds to an official graph
clasper that is one for `γ`: the framed link of the latter lies in the region of `P`, and an
orientation-preserving diffeomorphism, the identity off the region and on `γ`, carries it onto the
framed link of `P`. -/
theorem exists_isFor [T2Space M] {P : Canon.GraphClasper o.toOther} (hs : P.IsSimpleFor γ) :
    ∃ (G : Clasper.GraphClasper o (∅ : Set M)) (U : Set M)
      (τ : Fin G.numEdges × Bool → Circle × ℂ → M) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
      IsFor G γ ∧ G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧ U ⊆ P.region ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧
        (∀ x ∉ P.region, D x = x) ∧ (∀ x ∈ γ, D x = x) ∧ P.IsCarriedLink D e τ := by
  obtain ⟨ψ, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  set m := Clasper.ModelBridge.backModel
  obtain ⟨Q, hQs, hcen, -, -, -, -, -, hQreg, i, hQc⟩ := P.exists_centred hs
  obtain ⟨nl, nd, nn, f, hf⟩ := Clasper.exists_kindEquiv Q.kind
  have hatlas := m.isAtlas_starChart_for f hf Clasper.ModelBridge.backModel_axis hQs.1 hcen
  obtain ⟨τ, D, hD, hDout, hDsupp, hτ, -, hcar⟩ := m.exists_carriedLink hψ f hf
  exact ⟨m.clasper Q f hf, ⋃ c, m.starChart Q f c '' Clasper.chartDomain c, τ, D,
    (Equiv.refl _).trans i, ⟨_, _, _, hatlas⟩, ⟨_, _, _, m.isAtlas_starChart Q f hf, rfl, hτ⟩,
    hQreg ▸ iUnion_subset (m.image_starChart_subset Q f hf), hD,
    fun x hx => hDout x (hQreg.symm ▸ hx), fun x hx => hDsupp x fun c p hp he =>
      hatlas.notMem_of_mem_supportRegion hp (he ▸ hx), hQc D.continuous hcar⟩

end Published2.Links.GraphClasper
