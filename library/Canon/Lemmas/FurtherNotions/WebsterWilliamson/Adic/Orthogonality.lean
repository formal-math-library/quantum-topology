import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DegreeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ExtendedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HasDegree
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LargeMaps

/-!
# Maps between complexes with different perverse shifts

Let shifts of two complexes be perverse. If the second one lies in larger degrees than the first
one, then there are no maps from the first one to the second one.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_hasDegree_pair`: on a component of a closed substack, the
  two complexes have lattices in one degree each.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_shift_lt`: there are no maps.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance : (toLarge S F E).Faithful :=
  have : (ScalarExtension.mapKaroubi (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (Weil.latticeComplex S F E).ι).Faithful := faithful_mapKaroubi _
  inferInstance

/-- A direct summand of a lattice is a direct summand of its complex. -/
theorem nonempty_retract_toLarge {X : Weil.RationalComplex S F E}
    {L : (Weil.latticeComplex S F E).FullSubcategory}
    (r : Retract X ((Weil.ofLattice S F E).obj L)) :
    Nonempty (Retract ((toLarge S F E).obj X)
      ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj L.obj)) :=
  nonempty_retract_of_iso (toLargeIso S F E) r

variable (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
  (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
  {X Y : Weil.RationalComplex S F E} {d d' : ℤ}
  (hX : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧))
  (hY : Weil.HasLattice (HasPerverseDegrees ℓ) (Y⟦d'⟧))

include hS hd hX hY

/-- Two complexes with perverse shifts on a component of a closed substack. -/
theorem exists_hasDegree_pair {U : OpenPart S} (hU : U.1 ≠ ⊤) :
    ∃ (U' V : OpenPart S) (m : ℕ) (L M : (Weil.latticeComplex S F E).FullSubcategory),
      Adic.IsIrreducibleComplement U' ∧ U.1 ≤ U'.1 ∧ ¬ V.1 ≤ U'.1 ∧ V.1 ⊓ U'.1 ≤ U.1 ∧
        Nonempty (Retract ((toLarge S F E).obj X)
          ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj L.obj)) ∧
        Nonempty (Retract ((toLarge S F E).obj Y)
          ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj M.obj)) ∧
        HasDegree ℓ U' V (d - m) L.obj ∧ HasDegree ℓ U' V (d' - m) M.obj := by
  obtain ⟨V₀, hV₀⟩ := exists_openPart_eq_top S
  obtain ⟨U', V', hU', h₁, -, h₃, h₄⟩ := exists_isIrreducibleComplement hS (U := U) (V := V₀)
    fun h ↦ hU (top_le_iff.1 (hV₀ ▸ h))
  obtain ⟨m, hm⟩ := hd U' hU'
  obtain ⟨L, ⟨r⟩, hL⟩ := exists_hasDegree hX
  obtain ⟨M, ⟨s⟩, hM⟩ := exists_hasDegree hY
  obtain ⟨V₁, hV₁, hL⟩ := hL U' m hU' hm
  obtain ⟨V₂, hV₂, hM⟩ := hM U' m hU' hm
  obtain ⟨W, hW₁, hW₂, hW⟩ := exists_le_of_isIrreducibleComplement hU' hV₁ hV₂
  obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU' h₃ hW
  exact ⟨U', V, m, L, M, hU', h₁, hVU, (inf_le_inf_right _ hV).trans h₄,
    nonempty_retract_toLarge r, nonempty_retract_toLarge s, hL.mono (hV'.trans hW₁),
    hM.mono (hV'.trans hW₂)⟩

/-- There are no maps between two complexes with perverse shifts, if the second one lies in larger
degrees. -/
theorem eq_zero_of_shift_lt (h : d < d') (f : X ⟶ Y) : f = 0 := by
  refine (toLarge S F E).map_injective ((eq_zero_of_forall_largeSupport hS
    (fun U hU g ↦ ?_) _).trans (Functor.map_zero _ _ _).symm)
  obtain ⟨U', V, m, L, M, -, h₁, h₂, h₃, ⟨r⟩, ⟨s⟩, hL, hM⟩ :=
    exists_hasDegree_pair hS hd hX hY hU
  obtain ⟨b, hb⟩ := exists_isLE L.property
  exact ⟨V, fun h ↦ h₂ (h.trans h₁), largeOpen_map_eq_zero_of_lt r s h₁ h₃ hb hL hM (by lia) g⟩

end FurtherNotions.WebsterWilliamson
