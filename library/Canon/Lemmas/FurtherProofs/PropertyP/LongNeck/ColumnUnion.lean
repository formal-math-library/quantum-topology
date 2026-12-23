/-
Columns of tori on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap

/-!
# Columns of tori on disjoint unions

If a framed three-manifold is the disjoint union of open parts, then columns of tori in all
components of the parts are such columns for the union.

## Main definition

* `FurtherProofs.PropertyP.TorusColumn.map`: columns in a larger manifold.

## Main result

* `FurtherProofs.PropertyP.isColumnSystem_union`: the columns of the union.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {G : Type*} [Group G] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- The column in a manifold which contains the given one as an open part. -/
def TorusColumn.map {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [MulAction G K]
    {e : Fin 3 → (y : K) → TangentSpace J y} {φ : K → N} (Ψ : TorusColumn J K G)
    (h : IsFrameEmbedding J J G e f φ) : TorusColumn J N G where
  coord := φ ∘ Ψ.coord
  first := Ψ.first
  second := Ψ.second
  isLocalDiffeomorph x := (Ψ.isLocalDiffeomorph x).comp J N (h.isLocalDiffeomorph _)
  coord_add_first x := (congrArg φ (Ψ.coord_add_first x)).trans (h.map_smul _ _)
  coord_add_second x := (congrArg φ (Ψ.coord_add_second x)).trans (h.map_smul _ _)
  exists_eq_pow := Ψ.exists_eq_pow
  exists_eq_add hxy := Ψ.exists_eq_add (h.injective hxy)

variable {ι : Type*} {K : ι → Type*} [∀ l, TopologicalSpace (K l)] [∀ l, ChartedSpace H (K l)]
  [∀ l, MulAction G (K l)] {e : ∀ l, Fin 3 → (y : K l) → TangentSpace J y} {φ : ∀ l, K l → N}
  (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
  (hb : Bijective fun p : Σ l, K l => φ p.1 p.2)
include h hb

theorem connectedComponent_union_subset {l : ι} (y : K l) :
    connectedComponent (φ l y) ⊆ range (φ l) := by
  have ho := fun l => (h l).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  refine IsClopen.connectedComponent_subset ⟨⟨?_⟩, (ho l).isOpen_range⟩ ⟨y, rfl⟩
  have h2 : (range (φ l))ᶜ = ⋃ m : {m // m ≠ l}, range (φ m) := by
    ext z
    obtain ⟨⟨m, z⟩, rfl⟩ := hb.2 z
    refine ⟨fun hz => mem_iUnion.2 ⟨⟨m, ?_⟩, z, rfl⟩, fun hz => ?_⟩
    · rintro rfl
      exact hz ⟨z, rfl⟩
    · obtain ⟨⟨m', hm'⟩, z', hz'⟩ := mem_iUnion.1 hz
      rintro ⟨w, hw⟩
      exact hm' (congrArg Sigma.fst (hb.1 (a₁ := ⟨m', z'⟩) (a₂ := ⟨l, w⟩) (hz'.trans hw.symm)))
  rw [h2]
  exact isOpen_iUnion fun m => (ho m).isOpen_range

/-- The components of a disjoint union are those of the parts. -/
theorem mem_connectedComponent_union {l : ι} {x y : K l} :
    φ l x ∈ connectedComponent (φ l y) ↔ x ∈ connectedComponent y := by
  refine ⟨fun hx => ?_, fun hx => (isPreconnected_connectedComponent.image _
    (h l).isLocalDiffeomorph.contMDiff.continuous.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hx)⟩
  exact (isPreconnected_connectedComponent.preimage_of_isOpenMap (h l).injective
    (h l).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
      (connectedComponent_union_subset h hb y)).subset_connectedComponent
        (mem_connectedComponent (x := φ l y)) hx

/-- **The columns of the parts** are columns of the union. -/
theorem isColumnSystem_union {V : ∀ l, Set (K l)} {κ : ι → Type*}
    {Ψ : ∀ l, κ l → TorusColumn J (K l) G}
    (hΨ : ∀ l, IsColumnSystem (V l) (Ψ l)) :
    IsColumnSystem (⋃ l, φ l '' V l) fun k : Σ l, κ l => (Ψ k.1 k.2).map (h k.1) where
  coord_mem k x := mem_iUnion.2 ⟨k.1, _, (hΨ k.1).coord_mem k.2 x, rfl⟩
  existsUnique z := by
    obtain ⟨⟨l, y⟩, rfl⟩ := hb.2 z
    obtain ⟨k, hk, hk'⟩ := (hΨ l).existsUnique y
    refine ⟨⟨l, k⟩, (mem_connectedComponent_union h hb).2 hk, ?_⟩
    rintro ⟨m, j⟩ hj
    obtain ⟨w, hw⟩ := connectedComponent_union_subset h hb y hj
    obtain rfl : l = m := congrArg Sigma.fst (hb.1 (a₁ := ⟨l, w⟩) (a₂ := ⟨m, _⟩) hw)
    rw [hk' j ((mem_connectedComponent_union h hb).1 hj)]

end FurtherProofs.PropertyP
