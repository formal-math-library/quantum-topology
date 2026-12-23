/-
The chains of surfaces with given entries and rims.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Entries
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Summand

/-!
# Surfaces with given entries and rims

Properties of surfaces that do not change when an edge is contracted define projections of the
complexes of cellular chains.

## Main definitions

* `FurtherNotions.CircleCap.IsInvariant.projection`: the projection of the complex.
* `FurtherNotions.CircleCap.entriesProjection`: the case of surfaces with given entries.
* `FurtherNotions.CircleCap.endsProjection`: the case of surfaces with given rims and entries.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.DerivedExtension

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {T T' : CellList α β → Prop}

/-- Two properties together. -/
theorem IsInvariant.and (hT : IsInvariant T) (hT' : IsInvariant T') :
    IsInvariant fun l => T l ∧ T' l where
  congr hn ho hm hm' h := ⟨hT.congr hn ho hm hm' h.1, hT'.congr hn ho hm hm' h.2⟩
  map_slots hl f h := ⟨hT.map_slots hl f h.1, hT'.map_slots hl f h.2⟩
  contract_iff hl h hq := and_congr (hT.contract_iff hl h hq) (hT'.contract_iff hl h hq)

omit [CharZero K] in
/-- The projection for two properties. -/
theorem IsInvariant.proj_and (hT : IsInvariant T) (hT' : IsInvariant T')
    (x : SurfaceChains K d α β) :
    (hT.and hT').proj K d x = hT.proj K d (hT'.proj K d x) := by
  refine LinearMap.congr_fun (f := (hT.and hT').proj K d) (g := hT.proj K d ∘ₗ hT'.proj K d)
    (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply]
  by_cases h' : T' l
  · rw [hT'.proj_chainClass hl h']
    by_cases h : T l
    · rw [hT.proj_chainClass hl h, (hT.and hT').proj_chainClass hl ⟨h, h'⟩]
    · rw [hT.proj_chainClass_of_not hl h, (hT.and hT').proj_chainClass_of_not hl (mt And.left h)]
  · rw [hT'.proj_chainClass_of_not hl h', map_zero,
      (hT.and hT').proj_chainClass_of_not hl (mt And.right h')]

variable (K d) in
/-- The projection of the complex of chains to those of the surfaces with a property that does not
change when an edge is contracted. -/
@[reducible]
def IsInvariant.projection (hT : IsInvariant T) (h : ∀ {l l' : CellList α β} {p q : ℕ}, l.IsNodal →
      IsContraction l l' p q → (T l' ↔ T l)) :
    (GComplex.ofFamily (CellChains K d L) (α, β)).Projection where
  proj := hT.proj K d
  proj_proj := hT.proj_proj
  proj_mem := hT.proj_mem
  d_proj := hT.boundaryChain_proj h

variable (K d β) in
/-- The projection to the chains of the surfaces with given entries. -/
abbrev entriesProjection (I : Set (Fin α.numOpen)) :
    (GComplex.ofFamily (CellChains K d L) (α, β)).Projection :=
  (isInvariant_hasEntries I).projection K d hasEntries_contract_iff

variable (K d) in
/-- The projection to the chains of the surfaces with given rims and entries. -/
abbrev endsProjection (I : Set (Fin α.numOpen)) (J : Set (Fin β.numOpen)) :
    (GComplex.ofFamily (CellChains K d L) (α, β)).Projection :=
  ((isInvariant_hasRims (J := J)).and (isInvariant_hasEntries I)).projection K d
    fun hl h => and_congr (hasRims_contract_iff hl h) (hasEntries_contract_iff hl h)

end FurtherNotions.CircleCap

end
