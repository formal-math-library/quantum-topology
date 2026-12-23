/-
Cocycles with compact support and cohomology with compact supports.
-/
import Canon.Lemmas.CassonGordon.Signature.FiniteQuotient
import Canon.Lemmas.CassonGordon.Signature.OpenPiece
import Canon.Published3.AlgebraicTopology.CompactSupportMaps
import Canon.Published3.AlgebraicTopology.RestrictClasses

/-!
# Cocycles with compact support

The proofs on the signatures of open pieces work with the rational cocycles of compact support.
Each of them has a class in the cohomology with compact supports, and the restriction of classes to
an open piece, the extension of classes from it and the transfer of a finite quotient are the
official maps of cohomology with compact supports.

## Main results

* `Published3.Links.CompactClasses.restrictClasses_eq`
* `Published3.Links.CompactClasses.classExtension_eq`
* `Published3.Links.CompactClasses.finiteTransfer_eq`
-/

open AlgebraicTopology TopologicalSpace Set

noncomputable section

namespace Published3.Links.CompactClasses

section Class

variable {M : Type} [TopologicalSpace M] {k : ℕ}

/-- A cocycle that vanishes outside `K` is a relative cocycle modulo the complement of `K`. -/
theorem mem_relativeCocycles {K : Set M} {φ : singularCochain M ℚ k} (h : IsVanishingOn φ Kᶜ)
    (hφ : singularCoboundary ℚ M ℚ k φ = 0) : φ ∈ relativeCocycles ℚ M ℚ Kᶜ k :=
  ⟨mem_relativeCochains_iff_forall.2 h, hφ⟩

/-- A relative cocycle modulo the complement of `K` is one modulo that of every larger set. -/
theorem relativeCocycles_mono {K L : Compacts M} {φ : singularCochain M ℚ k}
    (hφ : φ ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k) (h : (K : Set M) ⊆ L) :
    φ ∈ relativeCocycles ℚ M ℚ (L : Set M)ᶜ k :=
  mem_relativeCocycles (IsVanishingOn.mono (mem_relativeCochains_iff_forall.1 hφ.1)
    (compl_subset_compl.2 h)) hφ.2

/-- The class modulo the complement of a compact set `K` of a cocycle that vanishes there. -/
def relativeClass {K : Compacts M} {φ : singularCochain M ℚ k}
    (hφ : φ ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k) : relativeCohomology ℚ M ℚ (K : Set M)ᶜ k :=
  Submodule.Quotient.mk ⟨φ, hφ⟩

/-- A cocycle with compact support vanishes outside a compact set. -/
theorem exists_compacts {U : Set M} {φ : singularCochain M ℚ k}
    (hφ : φ ∈ compactSupportCocycles U k) :
    ∃ K : Compacts M, (K : Set M) ⊆ U ∧ φ ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k := by
  obtain ⟨⟨K, hK, hKU, h⟩, h0⟩ := hφ
  exact ⟨⟨K, hK⟩, hKU, mem_relativeCocycles h h0⟩

/-- **The class** in the cohomology with compact supports of a cocycle with compact support. -/
def compactClass (φ : compactSupportCocycles (univ : Set M) k) : compactSupportCohomology ℚ M ℚ k :=
  compactSupportCohomology.ι ℚ ℚ k _ (relativeClass (exists_compacts φ.2).choose_spec.2)

/-- The class of a cocycle with compact support can be read off any compact set outside of which it
vanishes. -/
theorem compactClass_eq (φ : compactSupportCocycles (univ : Set M) k) {K : Compacts M}
    (hφ : φ.1 ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k) :
    compactClass φ = compactSupportCohomology.ι ℚ ℚ k K (relativeClass hφ) := by
  have key : ∀ {K L : Compacts M} (hK : φ.1 ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ k)
      (hL : φ.1 ∈ relativeCocycles ℚ M ℚ (L : Set M)ᶜ k), (K : Set M) ⊆ L →
        compactSupportCohomology.ι ℚ ℚ k K (relativeClass hK) =
          compactSupportCohomology.ι ℚ ℚ k L (relativeClass hL) := fun hK hL h =>
    (compactSupportCohomology.ι_apply_complRestrict k h _).symm
  obtain ⟨-, hL⟩ := (exists_compacts φ.2).choose_spec
  have hKL := relativeCocycles_mono (L := K ⊔ (exists_compacts φ.2).choose) hφ (by simp)
  exact (key hL hKL (by simp)).trans (key hφ hKL (by simp)).symm

/-- The classes of the cocycles with compact support in `U` are the official ones. -/
theorem classesIn_eq (U : Set M) (k : ℕ) : classesIn U k = supportedClasses ℚ ℚ U k := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
    obtain ⟨K, hKU, hK⟩ := exists_compacts hφ
    exact ⟨K, hKU, relativeClass hK, rfl⟩
  · rintro _ ⟨K, hKU, c, rfl⟩
    obtain ⟨⟨φ, h, h0⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hφ : φ ∈ compactSupportCocycles U k :=
      ⟨⟨K, K.isCompact, hKU, mem_relativeCochains_iff_forall.1 h⟩, h0⟩
    exact mk_mem_classesIn hφ

end Class

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] {k : ℕ}

/-- **The restriction of classes** with compact support in an open piece is the official one. -/
theorem restrictClasses_eq {i : C(Y, M)} (hi : Topology.IsOpenEmbedding i)
    (x : classesIn (range i) k) :
    (AlgebraicTopology.restrictClasses hi k x : singularCohomologyB ℚ Y ℚ k) =
      restrictClasses ℚ ℚ i hi k ⟨x, classesIn_eq (range i) k ▸ x.2⟩ :=
  rfl

/-! ### Values of the official maps -/

section Values

variable {N : Type} [TopologicalSpace N]

/-- Forgetting supports, on the classes of a compact set. -/
theorem toCohomology_ι (K : Compacts M) (c : relativeCohomology ℚ M ℚ (K : Set M)ᶜ k) :
    CompactSupport.toCohomology ℚ ℚ k (compactSupportCohomology.ι ℚ ℚ k K c) =
      relativeCohomology.forget ℚ M ℚ (K : Set M)ᶜ k c :=
  compactSupportCohomology.lift_ι k _ _ K c

/-- The map of an open embedding, on the classes of a compact set. -/
theorem openMap_ι [T2Space M] (i : C(N, M)) (hi : Topology.IsOpenEmbedding i) (K : Compacts N)
    (c : relativeCohomology ℚ N ℚ (K : Set N)ᶜ k) :
    CompactSupport.openMap ℚ ℚ i hi k (compactSupportCohomology.ι ℚ ℚ k K c) =
      compactSupportCohomology.ι ℚ ℚ k (K.map i i.continuous) (compactExcision ℚ ℚ i hi k K c) :=
  compactSupportCohomology.lift_ι k _ _ K c

/-- The map of a proper map, on the classes of a compact set. -/
theorem properMap_ι (f : C(N, M)) (hf : f.IsProper) (K : Compacts M)
    (c : relativeCohomology ℚ M ℚ (K : Set M)ᶜ k) :
    CompactSupport.properMap ℚ ℚ f hf k (compactSupportCohomology.ι ℚ ℚ k K c) =
      compactSupportCohomology.ι ℚ ℚ k (properPreimage f hf K)
        (relativeCohomology.map ℚ ℚ k f (mapsTo_compl_properPreimage f hf K) c) :=
  compactSupportCohomology.lift_ι k _ _ K c

end Values

variable {W : Set M}

/-- An open subset is openly embedded. -/
theorem isOpenEmbedding_inclusion (hW : IsOpen W) :
    Topology.IsOpenEmbedding (subsetInclusion W) :=
  hW.isOpenEmbedding_subtypeVal

variable [T2Space M]

/-- **The extension of classes** from an open subset is the official one, followed by the map that
forgets supports. -/
theorem classExtension_eq (hW : IsOpen W) (φ : compactSupportCocycles (univ : Set W) k) :
    CassonGordon.classExtension hW k φ =
      CompactSupport.toCohomology ℚ ℚ k (CompactSupport.openMap ℚ ℚ (subsetInclusion W)
        (isOpenEmbedding_inclusion hW) k (compactClass φ)) := by
  obtain ⟨ψ, hψ, hres⟩ := CassonGordon.exists_extendCocycle hW φ.2
  obtain ⟨L, hLW, hL⟩ := exists_compacts hψ
  obtain ⟨K, -, hK⟩ := exists_compacts φ.2
  have hi := isOpenEmbedding_inclusion hW
  let N : Compacts W := K ⊔ inducedPreimage (subsetInclusion W) hi.isInducing L
    (hLW.trans Subtype.range_val.ge)
  have hφN := relativeCocycles_mono (L := N) hK (by simp [N])
  have hψN := relativeCocycles_mono (L := N.map _ (subsetInclusion W).continuous) hL
    fun x hx => ⟨⟨x, hLW hx⟩, Or.inr hx, rfl⟩
  have h : compactExcision ℚ ℚ (subsetInclusion W) hi k N (relativeClass hφN) =
      relativeClass hψN := by
    refine (bijective_map_compl_map ℚ ℚ (subsetInclusion W) hi k N).1 ?_
    rw [map_compactExcision]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hres.symm)
  rw [compactClass_eq φ hφN, openMap_ι, toCohomology_ι, h,
    CassonGordon.classExtension_eq hW φ hψ hres]
  rfl

omit [T2Space M] in
/-- The class of a cocycle with compact support is pulled back along a proper map to the class of
the cocycle that is pulled back. -/
theorem properMap_compactClass {N : Type} [TopologicalSpace N] (f : C(N, M)) (hf : f.IsProper)
    (φ : compactSupportCocycles (univ : Set M) k)
    (h : singularCochainMap ℚ ℚ k f φ.1 ∈ compactSupportCocycles (univ : Set N) k) :
    CompactSupport.properMap ℚ ℚ f hf k (compactClass φ) = compactClass ⟨_, h⟩ := by
  obtain ⟨K, -, hK⟩ := exists_compacts φ.2
  have h' : singularCochainMap ℚ ℚ k f φ.1 ∈
      relativeCocycles ℚ N ℚ (properPreimage f hf K : Set N)ᶜ k :=
    mem_relativeCocycles (IsVanishingOn.singularCochainMap ℚ f
      (mem_relativeCochains_iff_forall.1 hK.1)) h.2
  rw [compactClass_eq φ hK, properMap_ι, compactClass_eq ⟨_, h⟩ h']
  rfl

section Transfer

variable [CompactSpace M] {X H : Type} [TopologicalSpace X] [T2Space X] [CommGroup H] [Fintype H]
  [MulAction H M] [ContinuousConstSMul H M] {π : C(↥W, X)}

/-- The quotient by a finite group is a proper map. -/
theorem isProper_rangeMap (hπ : CassonGordon.IsOrbitMap W π H) :
    (CassonGordon.rangeMap π).IsProper := fun K hK => by
  let _ := CassonGordon.invariantAction hπ.mem
  have : LocallyCompactSpace ↥W := hπ.isOpen.locallyCompactSpace
  exact CassonGordon.isCompact_preimage_quotient hπ.isQuotientCoveringMap hK

/-- **The transfer of a finite quotient** is the pull-back along the quotient map, a proper map,
followed by the extension from the open piece. -/
theorem finiteTransfer_eq (hπ : CassonGordon.IsOrbitMap W π H)
    (θ : compactSupportCocycles (range π) k) :
    CassonGordon.finiteTransfer hπ k θ =
      CompactSupport.toCohomology ℚ ℚ k (CompactSupport.openMap ℚ ℚ (subsetInclusion W)
        (isOpenEmbedding_inclusion hπ.isOpen) k (CompactSupport.properMap ℚ ℚ
          (CassonGordon.rangeMap π) (isProper_rangeMap hπ) k (compactClass
            ⟨_, CassonGordon.restrict_mem_compactSupportCocycles
              hπ.isLocalHomeomorph.isOpenMap.isOpen_range θ.2⟩))) := by
  rw [CassonGordon.finiteTransfer, LinearMap.comp_apply, classExtension_eq, properMap_compactClass]
  rfl

end Transfer

end Published3.Links.CompactClasses
