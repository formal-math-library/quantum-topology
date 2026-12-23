import Canon.Lemmas.FurtherProofs.BlobAction.EmbeddedParts
import Canon.Lemmas.FurtherProofs.BlobAction.HomeoRegions
import Canon.Lemmas.FurtherProofs.BlobAction.LeastRegions
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.ClassSqueezes
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.RegionEnlargement

/-!
# Diagrams in small regions

The blob diagrams of a region modulo degenerate ones are the homotopy colimit of those of the small
regions inside it.

## Main definitions

* `FurtherProofs.BlobAction.smallRegionsIn μ C`: the small regions whose fields have boundary
  values in `C`.

## Main results

* `FurtherProofs.BlobAction.exists_enlarges_smallRegionsIn`: they can be enlarged near each point.
* `FurtherProofs.BlobAction.contractsBelow_smallRegionsIn`: the diagrams in a region are the
  homotopy colimit of those in the small ones.
* `FurtherProofs.BlobAction.homotopy_strictModel_regionClasses`: families of homeomorphisms do not
  matter in the strict model.
-/

open MeasureTheory PLBlob PLBlob.SystemOfFields Set

universe w

noncomputable section

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]

/-- The **small regions** whose fields have boundary values in `C`. -/
def smallRegionsIn (μ : OuterMeasure X) (C : Set (S.Field X.boundary)) :
    Set (WithTop (Region S X)) :=
  (↑) '' (smallRegions μ ∩ {v : Region S X | S.bd v.field ∈ C})

theorem smallRegionsIn_subset (μ : OuterMeasure X) (C : Set (S.Field X.boundary)) :
    smallRegionsIn μ C ⊆ regionsIn C :=
  image_mono inter_subset_right

theorem exists_enlarges_smallRegionsIn {μ : OuterMeasure X} (hμ : IsDiffuse μ)
    (C : Set (S.Field X.boundary)) (v₀ : WithTop (Region S X)) :
    ∃ ν : OuterMeasure X, IsDiffuse ν ∧ smallRegionsIn ν C ⊆ smallRegionsIn μ C ∧
      Enlarges (Region.interiorHom S X) X.rim v₀ (smallRegionsIn ν C) (smallRegionsIn μ C) := by
  obtain ⟨ν, hν, hsub, h⟩ := Region.exists_enlarges (S := S) hμ v₀
  refine ⟨ν, hν, image_mono (inter_subset_inter_left _ hsub), fun F _ _ r hr p => ?_⟩
  obtain ⟨D, hD, e, he⟩ := h F r (fun a => ⟨image_mono inter_subset_left (hr a).1, (hr a).2⟩) p
  refine ⟨D, hD, e, fun a => ⟨(he a).1, ?_, (he a).2.2⟩⟩
  obtain ⟨v, hv, hva⟩ := (he a).2.1
  obtain ⟨u, hu, hua⟩ := (hr a).1
  have huv : u ≤ v := WithTop.coe_le_coe.1 (by rw [hva, hua]; exact (he a).1)
  exact ⟨v, ⟨hv, show S.bd v.field ∈ C from huv.bd_eq ▸ hu.2⟩, hva⟩

variable (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- **The diagrams in a region**, modulo degenerate ones, are the homotopy colimit of those in the
small regions. -/
theorem contractsBelow_smallRegionsIn {μ : OuterMeasure X} (hμ : IsDiffuse μ) :
    ∀ v ∈ regionsIn C,
      ContractsBelow ((regionClasses U C).resolution (smallRegionsIn μ C)) v ⊤ := by
  rintro _ ⟨v, hv, rfl⟩
  refine contractsBelow_image (i := ⟨WithTop.some, fun _ _ => WithTop.coe_le_coe.2⟩) _
    WithTop.coe_le_coe.1 WithTop.coe_injective (contractsBelow_congr (fun q hq => ?_)
      (contractsBelow_regionClasses U C (fun _ => rfl) hμ v))
  exact ⟨fun h => ⟨h, show S.bd q.field ∈ C from hq.bd_eq ▸ hv⟩, fun h => h.1⟩

open CategoryTheory Simplicial in
/-- **Families of homeomorphisms do not matter** in the strict model of the diagrams modulo
degenerate ones. -/
theorem homotopy_strictModel_regionClasses
    {move : (homeoGroup X) _⦋0⦌ →* (WithTop (Region S X) ≃o WithTop (Region S X))}
    (hO : ∀ g a, Region.interiorHom S X (move g a) =
      homeoGroup.member g default '' Region.interiorHom S X a)
    (R : RegionAction move (regionClasses U C))
    (hR : ∀ n b, R.supp n b = supportedIn n (Region.interiorHom S X b)) (hs : ∀ n, R.supp n ⊤ = ⊤)
    (hU : ∀ g, ∀ a ∈ regionsIn C, move g a ∈ regionsIn C) (q : ℕ) :
    Nonempty (Homotopy ((R.strictModel (regionsIn C) (fun _ => le_top) hs).map
      (SimplexCategory.const ⦋q⦌ ⦋q⦌ 0).op) (𝟙 _)) := by
  refine homotopy_strictModel hO R hR _ hs hU
    (𝒮 := {s | ∃ μ : OuterMeasure X, IsDiffuse μ ∧ smallRegionsIn μ C = s}) ⟨_, 0, ?_, rfl⟩ ?_ ?_ ?_
    (fun i => ?_) q
  · exact fun _ => tendsto_const_nhds
  · rintro v _ ⟨μ, hμ, rfl⟩
    obtain ⟨ν, hν, h⟩ := exists_enlarges_smallRegionsIn hμ C v
    exact ⟨_, ⟨ν, hν, rfl⟩, h⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact smallRegionsIn_subset μ C
  · rintro _ ⟨μ, hμ, rfl⟩
    exact contractsBelow_smallRegionsIn U C hμ
  · exact Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_top _)

end FurtherProofs.BlobAction
