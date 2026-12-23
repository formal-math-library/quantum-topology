/-
Straightening open embeddings of three-manifolds relative to what is regular already.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Straightening topological pieces of a three-manifold

A finite family of open embeddings of smooth three-manifolds into a smooth three-manifold, such
as the thickened one-skeleton, the slabs of the two-cells and the cone neighbourhoods of the
three-cells of a cellulation, is made regular on compact sets piece after piece: each step moves
only points in the image of a compact set away from what is regular already.

## Main results

* `LatticeConjectures.Skein.exists_homeomorph_regular_rel`: one piece, relative to a closed set
  of regular points.
* `LatticeConjectures.Skein.exists_homeomorph_regular_family`: a family whose moving parts lie
  off the images of what is regular already.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace LatticeConjectures.Skein

open Canon Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N]

/-- An open embedding of smooth three-manifolds, regular at the points of a closed set `K`, is
made regular on a compact set `C` by a homeomorphism of the target that moves only points in the
image of a compact subset of a given neighbourhood of `C` away from `K`. -/
theorem exists_homeomorph_regular_rel {f : M → N} (hf : IsOpenEmbedding f) {C K U : Set M}
    (hC : IsCompact C) (hK : IsClosed K) (hKr : K ⊆ regularSet f) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (Ψ : N ≃ₜ N) (S : Set M), IsCompact S ∧ S ⊆ U \ K ∧ (∀ y ∉ f '' S, Ψ y = y) ∧
      C ∪ K ⊆ regularSet (Ψ ∘ f) := by
  let O : Opens N := ⟨range f, hf.isOpen_range⟩
  let F : M ≃ₜ O := hf.isEmbedding.toHomeomorph
  have hF : K ⊆ regularSet F := fun x hx => by
    exact IsLocalDiffeomorphAt.of_comp (O.isLocalDiffeomorph_val (F x))
      F.continuous.continuousAt (hKr hx)
  obtain ⟨φ, -, ⟨S, hS, hSU, hφ⟩, hreg⟩ :=
    exists_isIsotopicToIdRel_regular F hC hK hF hU hCU
  obtain ⟨Ψ, hΨf, hΨ⟩ := exists_homeomorph_extend hf φ hS hφ
  refine ⟨Ψ, S, hS, hSU, hΨ, fun x hx => ?_⟩
  have h2 := IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := N) (hreg hx)
    (O.isLocalDiffeomorph_val _)
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z => hΨf z)

/-- Open embeddings whose moving parts lie off the images of each other's sets of interest are
made regular together by one homeomorphism of the target, which moves no point outside the images
of the moving parts. -/
theorem exists_homeomorph_regular_family {ι : Type*} [Finite ι] {f : ι → M → N}
    (hf : ∀ i, IsOpenEmbedding (f i)) {C K U : ι → Set M} (hC : ∀ i, IsCompact (C i))
    (hK : ∀ i, IsClosed (K i)) (hKr : ∀ i, K i ⊆ regularSet (f i)) (hU : ∀ i, IsOpen (U i))
    (hCU : ∀ i, C i ⊆ U i)
    (hdisj : Pairwise fun i j => Disjoint (f i '' (C i ∪ K i ∪ U i)) (f j '' (U j \ K j))) :
    ∃ (Ψ : N ≃ₜ N) (Z : Set N), IsCompact Z ∧ Z ⊆ ⋃ i, f i '' (U i \ K i) ∧
      (∀ y ∉ Z, Ψ y = y) ∧ ∀ i, C i ∪ K i ⊆ regularSet (Ψ ∘ f i) := by
  classical
  have := Fintype.ofFinite ι
  choose Φ S hS hSU hΦ hreg using fun i =>
    exists_homeomorph_regular_rel (hf i) (hC i) (hK i) (hKr i) (hU i) (hCU i)
  have hZ : ∀ t : Finset ι, IsCompact (⋃ i ∈ t, f i '' S i) := fun t =>
    t.finite_toSet.isCompact_biUnion fun i _ => (hS i).image (hf i).continuous
  have key : ∀ t : Finset ι, ∃ Ψ : N ≃ₜ N,
      (∀ y ∉ ⋃ i ∈ t, f i '' S i, Ψ y = y) ∧
        ∀ i ∈ t, ∀ y ∈ f i '' (C i ∪ K i ∪ U i), ∀ᶠ z in 𝓝 y, Ψ z = Φ i z := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨.refl N, fun _ _ => rfl, by simp⟩
    | @insert a t ha ih =>
      obtain ⟨Ψ, hΨ, hΨi⟩ := ih
      refine ⟨(Φ a).trans Ψ, fun y hy => ?_, fun i hi y hy => ?_⟩
      · rw [Finset.set_biUnion_insert, mem_union, not_or] at hy
        rw [Homeomorph.trans_apply, hΦ a y hy.1, hΨ y hy.2]
      · have hoff : ∀ j, j ≠ i → ∀ z ∈ f i '' (C i ∪ K i ∪ U i), z ∉ f j '' S j :=
          fun j hj z hz h =>
            disjoint_left.1 (hdisj hj.symm) hz (image_mono (hSU j) h)
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have hy' : Φ i y ∈ f i '' (C i ∪ K i ∪ U i) := by
            by_cases h : Φ i y ∈ f i '' S i
            · exact image_mono (fun x hx => Or.inr (hSU i hx).1) h
            · have h2 := (Φ i).injective (hΦ i _ h)
              rwa [h2]
          have hout : Φ i y ∈ (⋃ j ∈ t, f j '' S j)ᶜ := fun h => by
            obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
            exact hoff j (fun e => ha (e ▸ hj)) _ hy' h
          filter_upwards [(Φ i).continuous.continuousAt.preimage_mem_nhds
            ((hZ t).isClosed.isOpen_compl.mem_nhds hout)] with z hz
          exact hΨ _ hz
        · have hout : y ∈ (f a '' S a)ᶜ := hoff a (fun e => ha (e ▸ hi)) y hy
          filter_upwards [hΨi i hi y hy,
            ((hS a).image (hf a).continuous).isClosed.isOpen_compl.mem_nhds hout] with z h1 h2
          rw [Homeomorph.trans_apply, hΦ a z h2, h1]
  obtain ⟨Ψ, hΨ, hΨi⟩ := key Finset.univ
  refine ⟨Ψ, ⋃ i ∈ Finset.univ, f i '' S i, hZ _,
    iUnion₂_subset fun i _ => subset_iUnion_of_subset i (image_mono (hSU i)), hΨ,
    fun i x hx => ?_⟩
  exact IsLocalDiffeomorphAt.congr_of_eventuallyEq (hreg i hx)
    ((hf i).continuous.continuousAt.eventually
      (hΨi i (Finset.mem_univ i) (f i x) (mem_image_of_mem _ (Or.inl hx))))

end LatticeConjectures.Skein
