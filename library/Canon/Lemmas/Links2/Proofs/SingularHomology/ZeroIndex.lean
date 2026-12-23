import Canon.Lemmas.Links2.Proofs.SingularHomology.SpaceDegree
import Canon.Lemmas.Links2.SingularHomology.ZeroIndex

/-!
# The intersection number of a chain with the zeros of three coordinates

The proofs take a map to the space of triples, defined on an open subset, and send a chain whose
boundary misses the zeros to an integer, through the class of the chain in relative homology. This
is the official intersection number with the zeros.

## Main results

* `Published2.Links.ZeroIndex.chainIndex_eq`
-/

noncomputable section

namespace Published2.Links.ZeroIndex

open AlgebraicTopology Published2.SingularHomology Set TopologicalSpace
open Published2.Links.SpaceDegree

variable {X : Type} [TopologicalSpace X] (c : ZeroSetChart X (Fin 3 → ℝ))

/-- The neighbourhood of the zeros, as an open subset. -/
def nhd : Opens X :=
  ⟨c.nhd, c.isOpen_nhd⟩

/-- The coordinates, with values in Euclidean space. -/
def coords : C(nhd c, EuclideanSpace ℝ (Fin 3)) :=
  (triples.symm : C(Fin 3 → ℝ, EuclideanSpace ℝ (Fin 3))).comp c.toMap

/-- The coordinates vanish at the same points. -/
theorem coords_eq_zero {x : nhd c} : coords c x = 0 ↔ c.toMap x = 0 :=
  triples.symm_apply_eq.trans (iff_of_eq (congrArg (c.toMap x = ·) triples_zero))

/-- The zeros are the same. -/
theorem zeros_coords : zeros (coords c) = c.zeroSet :=
  congrArg (Subtype.val '' ·) (Set.ext fun _ => coords_eq_zero c)

/-- The zeros are closed. -/
theorem isClosed_zeros : IsClosed (zeros (coords c)) :=
  (zeros_coords c).symm ▸ c.isClosed_zeroSet

/-- The chains whose boundaries miss the zeros are the relative cycles. -/
theorem mem_relativeCycles_zeros {P : singularChain X 3} :
    P ∈ relativeCycles ℤ (zeros (coords c))ᶜ 3 ↔
      singularChainBoundary X 3 P ∈ singularChainsIn X c.zeroSetᶜ 2 := by
  rw [← zeros_coords]
  exact mem_relativeCycles_int

/-- The points of the neighbourhood which are no zeros. -/
theorem compl_preimage_coords : (coords c ⁻¹' {0})ᶜ = c.puncturedNhd :=
  congrArg compl (Set.ext fun x => (coords_eq_zero c).trans (c.mem_zeroSet_iff x.2).symm)

/-- The coordinates with values in the space of triples. -/
theorem push_coords (w : singularChain (nhd c) 3) :
    push (singularChainPush 3 (coords c) w) = singularChainPush 3 c.toMap w :=
  (singularChainPush_comp 3 _ _ w).symm.trans (congrArg (singularChainPush 3 · w)
    (ContinuousMap.ext fun x => triples.apply_symm_apply (c.toMap x)))

/-- The boundary of a relative cycle of the neighbourhood misses the zeros. -/
theorem boundary_mem (w : relativeCycles ℤ (coords c ⁻¹' {0})ᶜ 3) :
    singularChainBoundary c.nhd 3 w.1 ∈ singularChainsIn c.nhd c.puncturedNhd (3 - 1) := by
  rw [← compl_preimage_coords]
  exact mem_relativeCycles_int.1 w.2

/-- **The index of the proofs is the official intersection number with the zeros**, for every chain
whose boundary misses the zeros. -/
theorem chainIndex_eq {P : singularChain X 3}
    (hP : singularChainBoundary X 3 P ∈ singularChainsIn X c.zeroSetᶜ 2) :
    c.chainIndex P =
      zeroIndex (coords c) (isClosed_zeros c) ⟨P, (mem_relativeCycles_zeros c).2 hP⟩ := by
  obtain ⟨-, ⟨w, hw, -⟩, -⟩ := existsUnique_localDegree_map (coords c) (isClosed_zeros c)
    ⟨P, (mem_relativeCycles_zeros c).2 hP⟩
  have h : HomologousRel (zeros (coords c))ᶜ P (singularChainPush 3 c.incl w.1) :=
    sub_mem_relativeBoundaries_int.1 hw
  rw [zeros_coords] at h
  rw [zeroIndex_eq (isClosed_zeros c) hw, ← localDegree_eq, c.chainIndex_eq_of_homologousRel hP h,
    c.chainIndex_incl (boundary_mem c w)]
  exact congrArg (fun z => AlgebraicTopology.localDegree (relChainClass {0}ᶜ 3 z))
    (push_coords c w.1).symm

end Published2.Links.ZeroIndex
