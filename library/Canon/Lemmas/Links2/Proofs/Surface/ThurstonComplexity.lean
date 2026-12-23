/-
The complexity of a compact orientable surface: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Surface.SurfaceType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Manifold.ThurstonNorm
import Canon.Surface.ChiMinus

/-!
# The complexity `χ₋` of a compact orientable surface

`Canon.HasThurstonComplexity S c` lists the components of a subset `S` and adds up the numbers
`max 0 (-χ)` of their types.  The official `Surface.HasChiMinus S c` cuts the space `S` into open
pieces, which are its components, and adds up the same numbers.

## Main results

* `Published2.Links.ThurstonComplexity.isComponentFamily_image`: disjoint open connected pieces that
  cover a subset are a list of its components.
* `Published2.Links.ThurstonComplexity.hasThurstonComplexity_iff`: the two notions agree.
-/

open Set Topology

namespace Published2.Links.ThurstonComplexity

variable {M : Type*} [TopologicalSpace M] {S : Set M} {k : ℕ}

/-- Disjoint open connected pieces that cover a subset are a list, without repetition, of its
connected components. -/
theorem isComponentFamily_image {C : Fin k → Set S} (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = univ)
    (hconn : ∀ j, IsConnected (C j)) :
    Canon.IsComponentFamily S fun j => Subtype.val '' C j := by
  have hcomp : ∀ j, ∀ x ∈ C j, connectedComponent x = C j := fun j x hx => by
    refine Subset.antisymm ?_ ((hconn j).isPreconnected.subset_connectedComponent hx)
    refine IsClopen.connectedComponent_subset ⟨?_, hopen j⟩ hx
    have hce : C j = (⋃ i ∈ {i | i ≠ j}, C i)ᶜ := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hy i hi hyi => (hdisj hi).le_bot ⟨hyi, hy⟩, fun hy => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y)
      by_cases hij : i = j
      · exact hij ▸ hi
      · exact absurd hi (hy i hij)
    rw [hce]
    exact (isOpen_biUnion fun i _ => hopen i).isClosed_compl
  refine ⟨fun i j hij => ?_, Set.ext fun T => ⟨?_, ?_⟩⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    exact (hdisj hne).le_bot ⟨hx, Subtype.val_injective.image_injective hij ▸ hx⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨x, hx⟩ := (hconn j).nonempty
    exact ⟨x, x.2, by rw [connectedComponentIn_eq_image x.2, hcomp j x hx]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ (⟨x, hx⟩ : S))
    exact ⟨j, by rw [connectedComponentIn_eq_image hx, hcomp j _ hj]⟩

/-- The members of a finite list of all the connected components of a subset are disjoint open
pieces that cover it. -/
theorem exists_pieces {C : Fin k → Set M}
    (h : Canon.IsComponentFamily S C) :
    ∃ D : Fin k → Set S, (∀ j, IsOpen (D j)) ∧ (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ⋃ j, D j = univ ∧ ∀ j, Subtype.val '' D j = C j := by
  choose x hxS hx using fun j => h.2.subset (mem_range_self j)
  let D : Fin k → Set S := fun j => connectedComponent (⟨x j, hxS j⟩ : S)
  have hD : ∀ j, Subtype.val '' D j = C j := fun j => by
    rw [← hx j, connectedComponentIn_eq_image (hxS j)]
  have hdisj : Pairwise fun i j => Disjoint (D i) (D j) := fun i j hij => by
    refine connectedComponent_disjoint fun hc => hij (h.1 ?_)
    rw [← hD i, ← hD j]
    exact congrArg _ hc
  have hcover : ⋃ j, D j = univ := eq_univ_of_forall fun y => by
    obtain ⟨j, hj⟩ := h.2.superset ⟨y, y.2, rfl⟩
    refine mem_iUnion.2 ⟨j, ?_⟩
    have hy : (y : M) ∈ Subtype.val '' D j := by
      rw [hD, hj]
      exact mem_connectedComponentIn y.2
    exact (Subtype.val_injective.mem_set_image).1 hy
  refine ⟨D, fun j => ?_, hdisj, hcover, hD⟩
  have hce : D j = (⋃ i ∈ {i | i ≠ j}, D i)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hy i hi hyi => (hdisj hi).le_bot ⟨hyi, hy⟩, fun hy => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y)
    by_cases hij : i = j
    · exact hij ▸ hi
    · exact absurd hi (hy i hij)
  rw [hce]
  exact ((toFinite _).isClosed_biUnion fun i _ => isClosed_connectedComponent).isOpen_compl

/-- The contributions of a surface of genus `g` with `n` boundary circles agree. -/
theorem cast_chiMinusOfType (g n : ℕ) :
    (Surface.chiMinusOfType g n : ℤ) = max 0 (-Canon.surfaceEulerChar g n) := by
  rw [Surface.chiMinusOfType, Canon.surfaceEulerChar]
  omega

/-- **The complexities agree.**  A subset `S` of a topological space is a compact orientable surface
of complexity `c` in the sense of the proofs if and only if `c` is a natural number and the official
complexity `χ₋` of the subspace `S`. -/
theorem hasThurstonComplexity_iff {c : ℤ} :
    Canon.HasThurstonComplexity S c ↔ ∃ m : ℕ, c = m ∧ Surface.HasChiMinus S m := by
  constructor
  · rintro ⟨k, C, g, b, hC, htype, rfl⟩
    obtain ⟨D, hopen, hdisj, hcover, hD⟩ := exists_pieces hC
    refine ⟨∑ j, Surface.chiMinusOfType (g j) (b j), ?_, k, D, g, b, hopen, hdisj, hcover,
      fun j => ?_, rfl⟩
    · simp [cast_chiMinusOfType]
    · exact (Surface.isSurfaceOfType_iff_isOfType.1 (htype j)).of_homeomorph
        ((IsEmbedding.subtypeVal.homeomorphImage (D j)).trans (Homeomorph.setCongr (hD j))).symm
  · rintro ⟨_, rfl, k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩
    refine ⟨k, _, g, n, isComponentFamily_image hopen hdisj hcover fun j =>
      isConnected_iff_connectedSpace.2 (htype j).connectedSpace, fun j => ?_, ?_⟩
    · exact Surface.isSurfaceOfType_iff_isOfType.2
        ((htype j).of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage (C j)))
    · simp [cast_chiMinusOfType]

end Published2.Links.ThurstonComplexity
