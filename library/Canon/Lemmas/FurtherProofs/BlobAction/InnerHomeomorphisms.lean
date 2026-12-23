/-
Homeomorphisms inside regions act trivially on diagrams modulo degenerate ones.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.EquivalentDiagrams
import Canon.Lemmas.FurtherProofs.BlobAction.HomeoRegions
import Canon.Lemmas.FurtherProofs.BlobAction.LiftedFamilies
import Canon.Lemmas.FurtherProofs.BlobAction.MovedFields
import Canon.Lemmas.FurtherProofs.BlobAction.RegionInteriors
import Canon.Lemmas.FurtherProofs.BlobAction.RegionNormalForms
import Canon.Lemmas.StatementNotions.PLBlobLabels.Extend

/-!
# Homeomorphisms inside regions

A homeomorphism that is joined to the identity by a family of homeomorphisms inside a region maps
the balls of the region to themselves, by homeomorphisms that are isotopic to the identity.  So it
moves diagrams in the region to equivalent ones.

## Main definitions

* `PLBlob.Region.IsInner v g e`: the homeomorphism `g` maps the balls `b` of the region `v` to
  themselves, by homeomorphisms `e b` that are isotopic to the identity, and fixes the points
  outside.

## Main results

* `PLBlob.Region.exists_isInner`: homeomorphisms joined to the identity inside a region.
* `FurtherProofs.BlobAction.sub_mem_degenerateChains`: these homeomorphisms act trivially on the
  diagrams in the region modulo degenerate ones.
-/

open CategoryTheory Opposite Set Simplicial

universe w

noncomputable section

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {b : Blob X} {Q : Finset (Blob X)}
  {x : S.Field X}

namespace Region

variable {v : Region S X}

theorem minimal_of_mem (hb : b ∈ v.blobs) : Minimal (· ∈ v.blobs) b :=
  ⟨hb, fun _ ha hab => (v.isAntichain.eq ha hb hab).ge⟩

/-- Boundary points of the balls of a region do not lie in its interior. -/
theorem map_notMem_interior (hb : b ∈ v.blobs) {y : b.ball} (hy : y ∈ b.ball.rim) :
    b.map y ∉ v.interior := by
  rw [interior, mem_iUnion₂]
  rintro ⟨a, ha, z, hz, hzy⟩
  rcases eq_or_ne b a with rfl | hba
  · exact hz (b.isPart_map.eq_of_apply_eq hz hzy ▸ hy)
  · exact hz (v.isCut.mem_rim (minimal_of_mem hb) (minimal_of_mem ha) hba ⟨y, hzy.symm⟩)

/-- The homeomorphism `g` maps the balls of the region `v` to themselves, by homeomorphisms `e b`
that are isotopic to the identity, and fixes the points outside. -/
structure IsInner (v : Region S X) (g : X.Homeo X) (e : ∀ b : Blob X, b.ball.Homeo b.ball) :
    Prop where
  isIsotopicToId : ∀ b ∈ v.blobs, IsIsotopicToId (e b)
  map_apply : ∀ b ∈ v.blobs, ∀ y, b.map (e b y) = g (b.map y)
  apply_of_notMem : ∀ x ∉ v.interior, g x = x

open FurtherProofs.BlobAction in
/-- The end of a family of homeomorphisms inside a region. -/
theorem exists_isInner {f : (homeoGroup X) _⦋1⦌} (hf : f ∈ supportedIn (op ⦋1⦌) v.interior)
    (h0 : vertex (n := op ⦋1⦌) 0 f = 1) {g : X.Homeo X}
    (hg : ∀ x, g x = homeoGroup.member f (stdSimplex.vertex 1) x) : ∃ e, v.IsInner g e := by
  have h (b : Blob X) : ∃ e : b.ball.Homeo b.ball, b ∈ v.blobs →
      IsIsotopicToId e ∧ ∀ y, b.map (e y) = g (b.map y) := by
    by_cases hb : b ∈ v.blobs
    · obtain ⟨e, he, he'⟩ := b.isPart_map.exists_isIsotopicToId f
        (fun x => (vertex_apply 0 f default x).symm.trans (by rw [h0]; rfl))
        fun t y hy => hf t _ (map_notMem_interior hb hy)
      exact ⟨e, fun _ => ⟨he, fun y => (he' y).trans (hg _).symm⟩⟩
    · exact ⟨.refl _, fun h => absurd h hb⟩
  choose e he using h
  exact ⟨e, fun b hb => (he b hb).1, fun b hb => (he b hb).2, fun x hx => (hg x).trans (hf _ x hx)⟩

namespace IsInner

variable {g : X.Homeo X} {e : ∀ b : Blob X, b.ball.Homeo b.ball} (h : v.IsInner g e)
include h

theorem isLift (hb : b ∈ v.blobs) : IsLift b g (e b) :=
  ⟨fun _ => (h.1 b hb).apply_of_mem_rim, h.2 b hb⟩

theorem isChange (hx : S.IsCut v.blobs x) : S.IsChange v.blobs x (S.map g x) :=
  hx.isChange_map (fun _ => minimal_of_mem) (fun _ => h.isLift) fun z hz =>
    h.3 z <| by
      rw [interior, mem_iUnion₂]
      rintro ⟨b, hb, y, -, rfl⟩
      exact hz b hb (mem_range_self y)

/-- The moved field lies inside the region. -/
theorem isInside (hx : v.IsInside Q x) (hQ : Q ⊆ v.blobs) : v.IsInside Q (S.map g x) := by
  classical
  have hc := hx.2.1.mono (Finset.subset_union_right : v.blobs ⊆ Q ∪ v.blobs)
  refine ⟨hx.1, ?_, ((h.isChange hc).symm v.isAntichain).trans hx.2.2⟩
  rw [Finset.union_eq_right.2 hQ]
  exact (h.isChange hc).isCut (fun _ => minimal_of_mem) hc

theorem restrict_map (hx : S.IsCut v.blobs x) (hb : b ∈ v.blobs) :
    S.restrict b (S.map g x) = S.map (e b) (S.restrict b x) := by
  refine SystemOfFields.restrict_eq ?_
  have h1 := S.restricts_comp (S.restricts_comp (S.restricts_map g x) (hx.restricts hb))
    (S.restricts_map_symm (e b) _)
  convert h1 using 1
  exact funext fun y => by
    change _ = g (b.map ((e b).symm y))
    rw [← h.2 b hb, (e b).apply_symm_apply]

end IsInner

end Region

end PLBlob

namespace FurtherProofs.BlobAction

open PLBlob
open SignedTuples (entries gen)

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)}

/-- Isotopic fields on a ball are equivalent. -/
theorem fieldSetoid_map {D : Blob X} {e : D.ball.Homeo D.ball} (he : IsIsotopicToId e)
    (f : S.Field D.ball) : fieldSetoid U D f (S.map e f) := by
  have hb := SystemOfFields.bd_map_eq (fun y => he.apply_of_mem_rim) f
  exact ⟨hb.symm, U.sub_mem_of_extendedIsotopic _ _ _
    ⟨⟨rfl, hb⟩, .rel _ _ (.inl ⟨e, he, S.restricts_map e f⟩)⟩⟩

/-- **Moving diagrams inside a region.**  Homeomorphisms inside a region move diagrams on balls of
the region to equivalent ones. -/
theorem gen_sub_map_mem {r : Region S X} {g : X.Homeo X} {e : ∀ b : Blob X, b.ball.Homeo b.ball}
    (h : r.IsInner g e) {m : ℕ} {B : Fin m ↪ Blob X} (hB : entries B ⊆ r.blobs) {x : S.Field X}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : r.IsInside (entries B) x)
    (hv : U.IsDiagram C (entries B) x v) : gen (U.labels C) B le_rfl (config U C (entries B) x v -
      config U C (entries B) (S.map g x) (S.pushLabels g v)) ∈ degenerateChains U C r m := by
  classical
  have h1 := gen_sub_mem hB hx (h.isInside hx hB) hv
    (fun D hD f _ => fieldSetoid_map (h.1 D hD) f)
    fun D hD => h.restrict_map (hx.2.1.mono Finset.subset_union_right) hD
  have hg : IsPart g := (GluingSequence.homeo g).isPart_proj
  rwa [config_congr fun D hD => (SystemOfFields.pushLabels_eq hg (e D)
    (funext (h.2 D (hB hD.1)))).symm] at h1

/-- **Homeomorphisms inside a region act trivially** on its diagrams modulo degenerate ones. -/
theorem sub_mem_degenerateChains {r : Region S X} {g : X.Homeo X}
    {e : ∀ b : Blob X, b.ball.Homeo b.ball} (h : r.IsInner g e) {m : ℕ}
    {T : SignedTuples.Chains (U.labels C) m →ₗ[K] SignedTuples.Chains (U.labels C) m}
    (hT : ∀ y ∈ degenerateChains U C r m, T y ∈ degenerateChains U C r m)
    (hT' : ∀ (B : Fin m ↪ Blob X) x v, entries B ⊆ r.blobs → U.IsDiagram C (entries B) x v →
      T (gen (U.labels C) B le_rfl (config U C (entries B) x v)) = gen (U.labels C) B le_rfl
        (config U C (entries B) (S.map g x) (S.pushLabels g v)))
    {y : SignedTuples.Chains (U.labels C) m} (hy : y ∈ chainsIn (labelsIn U C r) m) :
    y - T y ∈ degenerateChains U C r m := by
  classical
  have key : chainsIn (labelsIn U C r) m ≤
      (degenerateChains U C r m).comap (LinearMap.id - T) := by
    refine (chainsIn_labelsIn_le m).trans (sup_le (fun y hy => sub_mem hy (hT y hy))
      (chainsIn_le fun B y hy => ?_))
    obtain rfl | ⟨hB, hy⟩ := mem_outermost_iff.1 hy
    · rw [map_zero]
      exact zero_mem _
    · refine labelsIn_induction (N := ((degenerateChains U C r m).comap (LinearMap.id - T)).comap
        (gen (U.labels C) B le_rfl)) (fun x v hx hv => ?_) hy
      have h1 := gen_sub_map_mem h hB hx hv
      rwa [map_sub, ← hT' B x v hB hv] at h1
  exact key hy

end FurtherProofs.BlobAction

end
