import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceOpens
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The components of a closed substack

The variety over a closed substack of a quotient stack need not be irreducible. One of its
irreducible components has the same dimension, and it contains a nonempty open part of the variety.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isIrreducible`: the component of a closed subset of a
  Noetherian space.
* `FurtherNotions.WebsterWilliamson.exists_isIrreducibleComplement_spaceStack`: the component of the
  variety over a closed substack.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

/-- A chain of irreducible closed sets in the range of an inducing map bounds the dimension. -/
theorem length_le_topologicalKrullDim {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : Y → X} (hg : IsInducing g) (l : LTSeries (IrreducibleCloseds X))
    (h : (l.last : Set X) ⊆ Set.range g) : l.length ≤ topologicalKrullDim Y := by
  have hr (i) : (l i : Set X) ⊆ Set.range g := fun _ hx ↦ h (l.monotone (Fin.le_last i) hx)
  refine Order.le_krullDim_iff.2 ⟨.mk l.length (fun i ↦ ⟨g ⁻¹' l i, ⟨?_, fun u v hu hv ↦ ?_⟩,
    (l i).isClosed.preimage hg.continuous⟩) fun i j hij ↦ ?_, rfl⟩
  · exact (l i).isIrreducible.nonempty.preimage' (hr i)
  · obtain ⟨u, hu', rfl⟩ := hg.isOpen_iff.1 hu
    obtain ⟨v, hv', rfl⟩ := hg.isOpen_iff.1 hv
    rintro ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
    obtain ⟨_, hz, hzu, hzv⟩ := (l i).isIrreducible.isPreirreducible u v hu' hv'
      ⟨_, hx, hxu⟩ ⟨_, hy, hyv⟩
    obtain ⟨z, rfl⟩ := hr i hz
    exact ⟨z, hz, hzu, hzv⟩
  · have h' := l.strictMono hij
    refine lt_of_le_not_ge (fun z hz ↦ h'.le hz) fun h ↦ h'.not_ge ?_
    exact (Set.preimage_subset_preimage_iff (hr _)).1 h

/-- A closed subset `Z` of a Noetherian space has an irreducible component `Z₀` of the same
dimension. Outside a closed subset `C` that does not contain `Z₀`, they agree. -/
theorem exists_isIrreducible {X : Type*} [TopologicalSpace X] [NoetherianSpace X] {Z : Set X}
    (hZ : IsClosed Z) {d : ℕ} (hd : topologicalKrullDim Z = d) : ∃ Z₀ C : Set X, IsClosed Z₀ ∧
      IsClosed C ∧ Z₀ ⊆ Z ∧ IsIrreducible Z₀ ∧ topologicalKrullDim Z₀ = d ∧ ¬ Z₀ ⊆ C ∧
        Z ⊆ C ∪ Z₀ := by
  obtain ⟨S, hS, hc, hi, hSZ⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  obtain ⟨l, rfl⟩ := Order.le_krullDim_iff.1 hd.ge
  have hl := l.last.isIrreducible.image Subtype.val continuous_subtype_val.continuousOn
  obtain ⟨t, ht, hlt⟩ := isIrreducible_iff_sUnion_isClosed.1 hl hS.toFinset (by simpa using hc)
    (by simp [← hSZ])
  obtain ⟨Z₀, htZ, hZ₀⟩ := hS.exists_le_maximal (by simpa using ht)
  have hle : Z₀ ⊆ Z := hSZ ▸ Set.subset_sUnion_of_mem hZ₀.1
  refine ⟨Z₀, ⋃₀ (S \ {Z₀}), hc _ hZ₀.1, ?_, hle, hi _ hZ₀.1, ?_, fun h ↦ ?_, ?_⟩
  · rw [Set.sUnion_eq_biUnion]
    exact hS.sdiff.isClosed_biUnion fun W hW ↦ hc W hW.1
  · refine ((IsEmbedding.inclusion hle).isInducing.topologicalKrullDim_le.trans_eq hd).antisymm
      (length_le_topologicalKrullDim (IsEmbedding.inclusion hle).isInducing l fun x hx ↦ ?_)
    exact ⟨⟨x, htZ (hlt ⟨x, hx, rfl⟩)⟩, rfl⟩
  · obtain ⟨s, hs, h⟩ := isIrreducible_iff_sUnion_isClosed.1 (hi _ hZ₀.1) hS.sdiff.toFinset
      (by simpa using fun s hs _ ↦ hc s hs) (by simpa using h)
    rw [Set.Finite.mem_toFinset] at hs
    exact hs.2 (hZ₀.eq_of_ge hs.1 h)
  · rw [hSZ]
    refine Set.sUnion_subset fun s hs ↦ ?_
    by_cases h : s = Z₀
    · exact h ▸ Set.subset_union_right
    · exact (Set.subset_sUnion_of_mem (show s ∈ S \ {Z₀} from ⟨hs, h⟩)).trans
        Set.subset_union_left

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic] {U : OpenPart S} {d : ℕ}

/-- The variety over a closed substack of dimension `d` has an irreducible component of this
dimension, which contains a nonempty open part of the variety. -/
theorem exists_isIrreducibleComplement_spaceStack (hd : Adic.IsComplementDim U d) :
    ∃ U₀ V : OpenPart S.spaceStack, (openPreimage S.fromSpace U).1 ≤ U₀.1 ∧
      Adic.IsIrreducibleComplement U₀ ∧ Adic.IsComplementDim U₀ d ∧ ¬ V.1 ≤ U₀.1 ∧
        V.1 ⊓ U₀.1 ≤ (openPreimage S.fromSpace U).1 := by
  obtain ⟨X, hX, hX', -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).1 hX'
  have : IsNoetherian X.left := { }
  let e' : S.spaceStack.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X := e
  obtain ⟨Y, i, hi⟩ := hd
  have hd : topologicalKrullDim (Adic.complement (openPreimage S.fromSpace U) e') = d :=
    (Adic.topologicalKrullDim_complement_eq U e i).trans hi
  obtain ⟨Z₀, C, hZ₀, hC, hle, hirr, hdim, hZC, h⟩ :=
    exists_isIrreducible (isClosed_complement e') hd
  obtain ⟨U₀, rfl⟩ := exists_complement_eq e' hZ₀
  obtain ⟨V, rfl⟩ := exists_complement_eq e' hC
  exact ⟨U₀, V, (openPart_le_iff e').2 hle, (isIrreducibleComplement_iff e').2 hirr,
    ⟨X, e', hdim⟩, fun h ↦ hZC ((openPart_le_iff e').1 h), (openPart_inf_le_iff e').2 h⟩

end FurtherNotions.WebsterWilliamson
