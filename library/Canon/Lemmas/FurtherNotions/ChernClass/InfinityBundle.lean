/-
The line bundle around the divisor at infinity.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Existence

/-!
# The line bundle around the divisor at infinity

The lines through a vector other than zero and a number form a line bundle, which is an open part of
the projective completion.  Its zero section is the divisor at infinity, and the class of this
divisor restricts to the Thom class.  So the class is unique.

## Main definitions

* `FurtherNotions.ChernClass.InfinityBundle`, `FurtherNotions.ChernClass.infinityBundleMap`.

## Main results

* `FurtherNotions.ChernClass.isOpenEmbedding_infinityBundleMap`.
* `FurtherNotions.ChernClass.map_infinityBundleMap_eq`: the class restricts to the Thom class.
* `FurtherNotions.ChernClass.isInfinityClass_unique`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon OpenCochains GromovWitten

noncomputable section

namespace FurtherNotions.ChernClass

variable (V : Type) [MulAction ℂ V] [TopologicalSpace V]

/-- The line bundle of the pairs of a vector other than zero and a number, up to common factors. -/
abbrev InfinityBundle : Type :=
  CharacterLine ⊤ scalarCharacter (NonzeroVector V)

/-- The lines through a vector other than zero and a number. -/
def infinityBundleMap : C(InfinityBundle V, ProjectiveCompletion V) :=
  ⟨Quotient.lift (fun a : NonzeroVector V × ℂ => CompletionCone.toCompletion V
      (NonzeroVector.pair V a)) fun a b ⟨t, h1, h2⟩ => by
      have h : t.1 • NonzeroVector.pair V b = NonzeroVector.pair V a :=
        Subtype.ext (Prod.ext (congrArg (fun x : NonzeroVector V => x.1) h1) h2)
      exact (CompletionCone.toCompletion_eq_iff.2 ⟨t.1, h⟩).symm,
    ((CompletionCone.toCompletion V).continuous.comp
      (NonzeroVector.pair V).continuous).quotient_lift _⟩

variable {V} in
/-- These lines form an open part of the projective completion. -/
theorem isOpenEmbedding_infinityBundleMap (hV : IsOpen {x : V | (0 : ℂ) • x ≠ x}) :
    IsOpenEmbedding (infinityBundleMap V) := by
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun a b h => ?_)
    fun O hO => ?_
  · obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨⟨x', z'⟩, rfl⟩ := Quotient.mk_surjective b
    obtain ⟨t, ht⟩ := CompletionCone.toCompletion_eq_iff.1 h
    exact ((characterLineMk_eq_iff (a := (x', z')) (b := (x, z))).2 ⟨⟨t, Subgroup.mem_top t⟩,
      Subtype.ext (congrArg (fun q => q.1.1) ht), congrArg (fun q => q.1.2) ht⟩).symm
  · rw [← (CompletionCone.isQuotientMap_toCompletion V).isOpen_preimage]
    have hv : Continuous fun q : {q : CompletionCone V // (0 : ℂ) • q.1.1 ≠ q.1.1} =>
        (characterLineMk (Q := NonzeroVector V) (⟨q.1.1.1, q.2⟩, q.1.1.2) : InfinityBundle V) := by
      have h := (continuous_coneVal V).comp (continuous_subtype_val
        (p := fun q : CompletionCone V => (0 : ℂ) • q.1.1 ≠ q.1.1))
      have hx : Continuous fun q : {q : CompletionCone V // (0 : ℂ) • q.1.1 ≠ q.1.1} =>
        (⟨q.1.1.1, q.2⟩ : NonzeroVector V) := h.fst.subtype_mk _
      exact (characterLineMk (Q := NonzeroVector V)).continuous.comp (hx.prodMk h.snd)
    have ho : IsOpen {q : CompletionCone V | (0 : ℂ) • q.1.1 ≠ q.1.1} :=
      hV.preimage (continuous_coneVal V).fst
    convert ho.isOpenMap_subtype_val _ (hO.preimage hv) using 1
    ext q
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨t, ht⟩ := CompletionCone.toCompletion_eq_iff.1 h
      subst ht
      refine ⟨⟨_, zero_smul_smul_ne x.2 (t ()).ne_zero⟩, ?_, rfl⟩
      change characterLineMk _ ∈ O
      rwa [show characterLineMk _ = (characterLineMk (x, z) : InfinityBundle V) from
        characterLineMk_eq_iff.2 ⟨⟨t, Subgroup.mem_top t⟩, rfl, rfl⟩]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩

/-- They cover the projective completion together with the finite part. -/
theorem mem_range_infinityBundleMap_or (p : ProjectiveCompletion V) :
    p ∈ range (infinityBundleMap V) ∨ p ∈ ProjectiveCompletion.finitePart V := by
  obtain ⟨q, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion V).surjective p
  exact q.2.imp (fun h => ⟨characterLineMk (⟨q.1.1, h⟩, q.1.2), rfl⟩)
    CompletionCone.toCompletion_mem_finitePart_iff.2

/-- Its zero section is the divisor at infinity. -/
theorem preimage_infinityBundleMap : offZero (NonzeroVector V) ⊤ scalarCharacter =
    infinityBundleMap V ⁻¹' ProjectiveCompletion.finitePart V := by
  ext a
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
  exact mem_offZero_iff.trans (CompletionCone.toCompletion_mem_finitePart_iff
    (q := NonzeroVector.pair V a)).symm

/-- The rest of the bundle goes to the finite part. -/
theorem mapsTo_infinityBundleMap : MapsTo (infinityBundleMap V)
    (offZero (NonzeroVector V) ⊤ scalarCharacter) (ProjectiveCompletion.finitePart V) :=
  fun _ h => by rwa [preimage_infinityBundleMap] at h

variable {V} [ContinuousSMul ℂ V]

/-- The Thom class near the divisor at infinity. -/
theorem map_infinityBundleMap_eq (F : CharacterFrame (NonzeroVector V) ⊤ scalarCharacter)
    {c : relativeCohomology ℂ _ ℂ (ProjectiveCompletion.finitePart V) 2}
    (hc : ∀ x, relativeCohomology.map ℂ ℂ 2 (infinityDisc x) (mapsTo_infinityDisc x) c =
      complexClass ℂ) : relativeCohomology.map ℂ ℂ 2 (infinityBundleMap V)
        (mapsTo_infinityBundleMap V) c = F.lineAtlas.thomClass ℂ :=
  eq_thomClass_of_characterFibre F fun x =>
    (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ _).trans (hc x)

/-- **The class of the divisor at infinity is unique** when the lines through the vectors form a
line bundle. -/
theorem isInfinityClass_unique (hV : IsOpen {x : V | (0 : ℂ) • x ≠ x})
    (F : CharacterFrame (NonzeroVector V) ⊤ scalarCharacter)
    {ζ ζ' : ComplexCohomology (ProjectiveCompletion V)}
    (h : ProjectiveCompletion.IsInfinityClass ζ) (h' : ProjectiveCompletion.IsInfinityClass ζ') :
    ζ = ζ' := by
  obtain ⟨c, hc, rfl⟩ := isInfinityClass_iff.1 h
  obtain ⟨c', hc', rfl⟩ := isInfinityClass_iff.1 h'
  rw [injective_map_of_isOpenEmbedding (isOpenEmbedding_infinityBundleMap hV)
    (preimage_infinityBundleMap V) (CompletionCone.isOpen_finitePart V)
    (mem_range_infinityBundleMap_or V) 2 (mapsTo_infinityBundleMap V)
    ((map_infinityBundleMap_eq F hc).trans (map_infinityBundleMap_eq F hc').symm)]

end FurtherNotions.ChernClass
