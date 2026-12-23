import Canon.Lemmas.Links3.Proofs.CellularClasses.Parts
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.KhovanovClasses
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SubcomplexChains

/-!
# Relative cycles of the elements

The complex of a cube functor maps to the chains of a realisation modulo those at the base point.
This map is homotopic to one that sends every element to a relative cycle of the part of the
realisation over it modulo the part over the lower vertices.
-/

noncomputable section

open Set Metric Topology
open Canon Canon.LinkHomology Canon.LinkHomology.RealizationCohomology Canon.ElementComplex

namespace Published3.Links.CellularClasses

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : Canon.LinkHomology.SpatialRefinement F k)

/-- The elements at the vertices below the vertex of an element. -/
def below (a : Σ v, F.obj v) : Set (Σ v, F.obj v) := {b | b.1 < a.1}

/-- The elements at the vertices below a vertex form a lower set. -/
theorem isLower_below (a : Σ v, F.obj v) : IsLower (below a) := fun _ hb _ hc => lt_trans hc hb

/-- Together with the element they form a lower set. -/
theorem isLower_insert (a : Σ v, F.obj v) : IsLower (insert a (below a)) := by
  rintro b (rfl | hb) c hc
  · exact Or.inr hc
  · exact Or.inr (lt_trans hc hb)

/-- An element at a lower vertex with those below it lies below. -/
theorem insert_subset_below {a b : Σ v, F.obj v} (h : b ∈ below a) :
    insert b (below b) ⊆ below a :=
  insert_subset h (isLower_below a b h)

variable {r}

/-- The boundary of an element involves elements at lower vertices only. -/
theorem vertexBoundary_single_mem {q : ℕ} (z : VertexIndex F k (q + 1)) :
    vertexBoundary F k q (Finsupp.single z 1) ∈ supportedOn fun y => y.1 ∈ below z.1 := by
  rw [vertexBoundary, ofValues_single, one_smul]
  refine neg_mem (sum_mem fun i _ => zsmul_mem ?_ _)
  refine mem_supportedOn.2 fun y hy => Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨x, rfl⟩
  exact hy (clearBit_lt i.2)

/-- The chain of an element lies in the part over the element. -/
theorem cellChain_fundMap_single_mem {q : ℕ} (z : VertexIndex F k q) :
    cellChain r q (fundMap F k q (Finsupp.single z 1)) ∈
      chainsWithin (part r _ (isLower_insert z.1) : Set r.Realization) q := by
  refine cellChain_mem_part r fun y hy => ?_
  rw [fundMap_single, one_smul]
  exact cubesOver_apply_of_ne _ _ fun e => hy (Or.inl e.symm)

variable (r) in
/-- The complex of the functor as chains of the realisation modulo the base point, in a degree. -/
abbrev realizationChain (hk : 0 < k) (q : ℕ) :
    (VertexIndex F k q →₀ ℤ) →+ (OffBase (base r) q →₀ ℤ) :=
  (realizationHom r hk).f q

/-- The chains of the realisation respect the boundaries. -/
theorem offBaseBoundary_realizationChain {hk : 0 < k} {q : ℕ} (y : VertexIndex F k (q + 1) →₀ ℤ) :
    offBaseBoundary (base r) q (realizationChain r hk (q + 1) y) =
      realizationChain r hk q (vertexBoundary F k q y) := by
  have h := (realizationHom r hk).comm (q + 1) q y
  rw [ofBasis_d, ofBasis_d] at h
  exact h.symm

variable (r) in
/-- A homotopy in a degree after which the boundaries of elements lie over lower vertices. -/
structure IsDeformation (hk : 0 < k) (q : ℕ)
    (T : (VertexIndex F k q →₀ ℤ) →+ (OffBase (base r) (q + 1) →₀ ℤ)) : Prop where
  mem_skeletonPart : ∀ y, T y ∈ skeletonPart r (q + 1) (q + 1)
  mem_part : ∀ z : VertexIndex F k (q + 1),
    realizationChain r hk q (vertexBoundary F k q (Finsupp.single z 1)) -
        offBaseBoundary (base r) q (T (vertexBoundary F k q (Finsupp.single z 1))) ∈
      (chainsWithin (part r _ (isLower_below z.1) : Set r.Realization) q).map
        (offBasePart (base r) q)

/-- A homotopy in one degree makes every element of the next degree a relative cycle, up to a
boundary. -/
theorem IsDeformation.exists_relativeCycle {hk : 0 < k} {q : ℕ}
    {T : (VertexIndex F k q →₀ ℤ) →+ (OffBase (base r) (q + 1) →₀ ℤ)} (hT : IsDeformation r hk q T)
    (z : VertexIndex F k (q + 1)) :
    ∃ g ∈ chainsWithin (part r _ (isLower_insert z.1) : Set r.Realization) (q + 1),
      ∃ u ∈ chainsWithin (skeleton r (q + 1)) (q + 2),
        realizationChain r hk (q + 1) (Finsupp.single z 1) =
          T (vertexBoundary F k q (Finsupp.single z 1)) + offBasePart (base r) (q + 1) g +
            offBasePart (base r) (q + 1) (singularBoundary r.Realization (q + 1) u) ∧
        g - cellChain r (q + 1) (fundMap F k (q + 1) (Finsupp.single z 1)) ∈
          chainsWithin (skeleton r (q + 1)) (q + 1) := by
  set f := cellChain r (q + 1) (fundMap F k (q + 1) (Finsupp.single z 1)) with hf
  obtain ⟨p, hp, hpe⟩ := AddSubgroup.mem_map.1 (sub_mem
    ((stage r hk (q + 1)).approx (fundMap F k (q + 1) (Finsupp.single z 1)))
    (hT.mem_skeletonPart (vertexBoundary F k q (Finsupp.single z 1))))
  have hpe' : offBasePart (base r) (q + 1) p = realizationChain r hk (q + 1) (Finsupp.single z 1) -
      offBasePart (base r) (q + 1) f - T (vertexBoundary F k q (Finsupp.single z 1)) := hpe
  have hfz := cellChain_fundMap_single_mem (r := r) z
  have hd : singularBoundary r.Realization q p ∈
      chainsWithin (part r _ (isLower_insert z.1) : Set r.Realization) q := by
    refine mem_chainsWithin_of_offBasePart_mem (base r) (base_mem_part r) ?_
    rw [← offBaseBoundary_part, hpe', map_sub, map_sub, offBaseBoundary_realizationChain,
      offBaseBoundary_part, sub_right_comm]
    refine sub_mem (AddSubgroup.map_mono (chainsWithin_mono (part_mono r (subset_insert _ _)))
      (hT.mem_part z)) (AddSubgroup.mem_map_of_mem _ (singularBoundary_mem_chainsWithin hfz))
  obtain ⟨β, hβ, hβp⟩ := exists_boundary_eq_in_subcomplex (part r _ (isLower_insert z.1)) hp hd
  have hβ' := chainsWithin_skeletonLT_le _ _ hβ
  obtain ⟨u, hu, hup⟩ := exists_boundary_eq_of_mem_skeletonLT le_rfl (sub_mem hp hβ')
    (by rw [map_sub, hβp, sub_self])
  refine ⟨f + β, add_mem hfz (chainsWithin_mono
    (RelCWComplex.skeletonLT _ _).subset_complex hβ), u, hu, ?_, by rwa [add_sub_cancel_left]⟩
  rw [hup, map_add, map_sub, hpe']
  abel

/-- The homotopy goes on in the next degree. -/
theorem IsDeformation.exists_next {hk : 0 < k} {q : ℕ}
    {T : (VertexIndex F k q →₀ ℤ) →+ (OffBase (base r) (q + 1) →₀ ℤ)}
    (hT : IsDeformation r hk q T) :
    ∃ (G : (VertexIndex F k (q + 1) →₀ ℤ) →+ singularChains r.Realization (q + 1))
      (U : (VertexIndex F k (q + 1) →₀ ℤ) →+ (OffBase (base r) (q + 2) →₀ ℤ)),
      IsDeformation r hk (q + 1) U ∧
      (∀ y, realizationChain r hk (q + 1) y = T (vertexBoundary F k q y) +
        offBasePart (base r) (q + 1) (G y) + offBaseBoundary (base r) (q + 1) (U y)) ∧
      ∀ z, G (Finsupp.single z 1) ∈
          chainsWithin (part r _ (isLower_insert z.1) : Set r.Realization) (q + 1) ∧
        G (Finsupp.single z 1) - cellChain r (q + 1) (fundMap F k (q + 1) (Finsupp.single z 1)) ∈
          chainsWithin (skeleton r (q + 1)) (q + 1) := by
  choose g hg u hu hgu hgf using hT.exists_relativeCycle
  have hG : ∀ z, ofValues g (Finsupp.single z 1) = g z := fun z => by rw [ofValues_single, one_smul]
  let U := ofValues fun z => offBasePart (base r) (q + 2) (u z)
  have key : ∀ y, realizationChain r hk (q + 1) y = T (vertexBoundary F k q y) +
      offBasePart (base r) (q + 1) (ofValues g y) + offBaseBoundary (base r) (q + 1) (U y) :=
    fun y => eq_of_mem_supportedOn (P := fun _ => True) (f := realizationChain r hk (q + 1))
      (g := T.comp (vertexBoundary F k q) + (offBasePart (base r) (q + 1)).comp (ofValues g) +
        (offBaseBoundary (base r) (q + 1)).comp U) (fun z _ => by
          simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, hG, U, ofValues_single,
            one_smul, offBaseBoundary_part]
          exact hgu z) fun z hz => absurd trivial hz
  refine ⟨ofValues g, U, ⟨fun y => ?_, fun z => ?_⟩, key, fun z => ?_⟩
  · refine map_mem_of_mem_supportedOn (P := fun _ => True) U (fun z _ => ?_)
      fun z hz => absurd trivial hz
    simp only [U, ofValues_single, one_smul]
    exact skeletonPart_mono r (q + 1).le_succ (part_mem_skeletonPart r (hu z))
  · rw [key, vertexBoundary_vertexBoundary (cubicalBoundary_cubicalBoundary r hk), map_zero,
      zero_add, add_sub_cancel_right]
    refine AddSubgroup.mem_map_of_mem _ (map_mem_of_mem_supportedOn _ (fun y hy => ?_)
      (vertexBoundary_single_mem z))
    rw [hG]
    exact chainsWithin_mono (part_mono r (insert_subset_below hy)) (hg y)
  · rw [hG]
    exact ⟨hg z, hgf z⟩

/-- There is a homotopy in every degree. -/
theorem exists_isDeformation (hk : 0 < k) : ∀ q : ℕ, ∃ T, IsDeformation r hk q T
  | 0 => by
    have := subsingleton_vertexIndex_finsupp (F := F) hk
    refine ⟨0, fun _ => zero_mem _, fun z => ?_⟩
    rw [Subsingleton.elim (vertexBoundary F k 0 _) 0, map_zero, map_zero, map_zero, sub_zero]
    exact zero_mem _
  | q + 1 => by
    obtain ⟨T, hT⟩ := exists_isDeformation hk q
    obtain ⟨-, U, hU, -⟩ := hT.exists_next
    exact ⟨U, hU⟩

end Published3.Links.CellularClasses
