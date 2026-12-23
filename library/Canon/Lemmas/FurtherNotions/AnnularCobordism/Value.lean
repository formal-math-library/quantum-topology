/-
The value of a closed dotted surface.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The value of a closed dotted surface

A closed surface with dots has as value the product over its components of a number which depends
on the Euler characteristic and on the number of dots: `1` for a sphere with one dot, `2` for a
torus without dots and `0` otherwise.

## Main definitions and results

* `FurtherNotions.pieces F`: the components of a set.
* `FurtherNotions.dottedValue F P`: the value of `F` with dots at the points of `P`.
* `FurtherNotions.dottedValue_union`: it is multiplicative.
* `FurtherNotions.dottedValue_image`: it is invariant under homeomorphisms.
-/

open Set AlgebraicTopology

noncomputable section

namespace FurtherNotions

section Pieces

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] {F G P : Set E} {x : E}

/-- The components of a subset of a space. -/
def pieces (F : Set E) : Set (Set E) := connectedComponentIn F '' F

/-- A component of a set is a part of it. -/
theorem subset_of_mem_pieces {K : Set E} (hK : K ∈ pieces F) : K ⊆ F := by
  obtain ⟨x, -, rfl⟩ := hK
  exact connectedComponentIn_subset F x

/-- A component of a set is not empty. -/
theorem nonempty_of_mem_pieces {K : Set E} (hK : K ∈ pieces F) : K.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hK
  exact ⟨x, mem_connectedComponentIn hx⟩

/-- A connected set has one component. -/
theorem pieces_of_isConnected (h : IsConnected F) : pieces F = {F} := by
  have hx : ∀ x ∈ F, connectedComponentIn F x = F := fun x hx =>
    (connectedComponentIn_subset F x).antisymm
      (h.isPreconnected.subset_connectedComponentIn hx Subset.rfl)
  ext K
  constructor
  · rintro ⟨x, hxF, rfl⟩
    exact hx x hxF
  · rintro rfl
    obtain ⟨x, hxF⟩ := h.nonempty
    exact ⟨x, hxF, hx x hxF⟩

/-- The components of one of two disjoint closed sets are components of the union. -/
theorem connectedComponentIn_union_left (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G)
    (hx : x ∈ F) : connectedComponentIn (F ∪ G) x = connectedComponentIn F x := by
  have hm : x ∈ connectedComponentIn (F ∪ G) x := mem_connectedComponentIn (Or.inl hx)
  refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn hm ?_).antisymm
    (connectedComponentIn_mono x subset_union_left)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1
    isPreconnected_connectedComponentIn F G hF hG
    (connectedComponentIn_subset _ _) (by rw [hd.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact hd.le_bot ⟨hx, h hm⟩

/-- The components of the union of two disjoint closed sets. -/
theorem pieces_union (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G) :
    pieces (F ∪ G) = pieces F ∪ pieces G := by
  unfold pieces
  rw [image_union]
  refine congr_arg₂ _ (image_congr fun x hx => connectedComponentIn_union_left hF hG hd hx)
    (image_congr fun x hx => ?_)
  rw [union_comm]
  exact connectedComponentIn_union_left hG hF hd.symm hx

/-- Disjoint sets have different components. -/
theorem disjoint_pieces (hd : Disjoint F G) : Disjoint (pieces F) (pieces G) :=
  disjoint_left.2 fun K hF hG => by
    obtain ⟨x, hx⟩ := nonempty_of_mem_pieces hF
    exact hd.le_bot ⟨subset_of_mem_pieces hF hx, subset_of_mem_pieces hG hx⟩

/-- A homeomorphism maps components to components. -/
theorem pieces_image (h : E ≃ₜ E') : pieces (h '' F) = image h '' pieces F := by
  unfold pieces
  rw [image_image, image_image]
  refine image_congr fun x hx => ?_
  rw [← h.image_connectedComponentIn hx]

/-- A component of a closed set is closed. -/
theorem isClosed_of_mem_pieces (hF : IsClosed F) {K : Set E} (hK : K ∈ pieces F) : IsClosed K := by
  obtain ⟨x, hx, rfl⟩ := hK
  rw [connectedComponentIn_eq_image hx]
  exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- The rest of a closed locally connected set after a component is closed. -/
theorem isClosed_sdiff_of_mem_pieces (hF : IsClosed F) [LocallyConnectedSpace F] {K : Set E}
    (hK : K ∈ pieces F) : IsClosed (F \ K) := by
  obtain ⟨x, hx, rfl⟩ := hK
  have h : F \ connectedComponentIn F x = Subtype.val '' (connectedComponent (⟨x, hx⟩ : F))ᶜ := by
    rw [connectedComponentIn_eq_image hx, image_compl_eq_range_sdiff_image Subtype.val_injective,
      Subtype.range_coe]
  rw [h]
  exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isOpen_connectedComponent.isClosed_compl

/-- A compact locally connected set has finitely many components. -/
theorem finite_pieces (hF : IsCompact F) [LocallyConnectedSpace F] : (pieces F).Finite := by
  have := isCompact_iff_compactSpace.1 hF
  have : Finite (ConnectedComponents F) := finite_of_compact_of_discrete
  refine (finite_range fun c : ConnectedComponents F =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
  dsimp only
  rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hx]

end Pieces

section Value

variable {E E' : Type} [TopologicalSpace E] [TopologicalSpace E'] {F G P Q : Set E}

/-- The value of a closed connected surface of Euler characteristic `χ` with `n` dots. -/
def dotFactor (χ : ℤ) (n : ℕ) : ℤ :=
  if χ = 2 ∧ n = 1 then 1 else if χ = 0 ∧ n = 0 then 2 else 0

/-- The value of a surface of genus `g`. -/
theorem dotFactor_genus (g n : ℕ) : dotFactor (2 - 2 * g) n = if g + n = 1 then 2 ^ g else 0 := by
  unfold dotFactor
  rcases g with _ | _ | g
  · rcases eq_or_ne n 1 with rfl | h <;> simp [*]
  · rcases eq_or_ne n 0 with rfl | h <;> simp [*]
  · have h1 : ¬ (2 - 2 * ((g + 1 + 1 : ℕ) : ℤ) = 2 ∧ n = 1) := by push_cast; omega
    have h2 : ¬ (2 - 2 * ((g + 1 + 1 : ℕ) : ℤ) = 0 ∧ n = 0) := by push_cast; omega
    have h3 : ¬ g + 1 + 1 + n = 1 := by omega
    rw [if_neg h1, if_neg h2, if_neg h3]

/-- **The value of a closed surface** `F` with dots at the points of `P` on it. -/
def dottedValue (F P : Set E) : ℤ :=
  ∏ᶠ K ∈ pieces F, dotFactor (eulerCharacteristic K) (P ∩ K).ncard

/-- The value of a connected surface. -/
theorem dottedValue_of_isConnected (h : IsConnected F) :
    dottedValue F P = dotFactor (eulerCharacteristic F) (P ∩ F).ncard := by
  rw [dottedValue, pieces_of_isConnected h, finprod_mem_singleton]

/-- Only the numbers of dots on the components matter. -/
theorem dottedValue_congr (h : ∀ K ∈ pieces F, (P ∩ K).ncard = (Q ∩ K).ncard) :
    dottedValue F P = dottedValue F Q := finprod_mem_congr rfl fun K hK => by rw [h K hK]

/-- **The value is multiplicative.** -/
theorem dottedValue_union (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G)
    (hFf : (pieces F).Finite) (hGf : (pieces G).Finite) :
    dottedValue (F ∪ G) P = dottedValue F P * dottedValue G P := by
  rw [dottedValue, pieces_union hF hG hd, finprod_mem_union (disjoint_pieces hd) hFf hGf]
  rfl

/-- **The value is invariant under homeomorphisms.** -/
theorem dottedValue_image (h : E ≃ₜ E') : dottedValue (h '' F) (h '' P) = dottedValue F P := by
  rw [dottedValue, pieces_image,
    finprod_mem_image fun K _ K' _ hK => h.injective.image_injective hK]
  refine finprod_mem_congr rfl fun K _ => ?_
  rw [← image_inter h.injective, ncard_image_of_injective _ h.injective,
    eulerCharacteristic_eq_of_homeomorph (h.image K).symm]

/-- A component with two dots makes the value zero. -/
theorem dottedValue_eq_zero (hF : (pieces F).Finite) {K : Set E} (hK : K ∈ pieces F)
    (h : 2 ≤ (P ∩ K).ncard) : dottedValue F P = 0 := by
  rw [dottedValue, finprod_mem_eq_finite_toFinset_prod _ hF]
  refine Finset.prod_eq_zero (hF.mem_toFinset.2 hK) ?_
  rw [dotFactor, if_neg (by omega), if_neg (by omega)]

end Value

end FurtherNotions
