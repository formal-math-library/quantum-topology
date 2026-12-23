import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HypercohomologyExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.InverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Perverse
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Sections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.GeneratedFullness
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.LowerWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.SpectralObject

/-!
# Filtrations of complexes on equivalent quotient stacks

The inverse image under an equivalence of quotient stacks is fully faithful. It keeps the weights
and the hypercohomology of complexes. So it takes filtrations of shifted perverse complexes with
pure graded pieces to such filtrations.

## Main results

* `FurtherNotions.WebsterWilliamson.isPure_inverseImage`: the weights.
* `FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_map_iso`: the hypercohomology.
* `FurtherNotions.WebsterWilliamson.isFiltration_inverseImage`: the filtrations.
-/

open CategoryTheory Functor Limits DerivedCategory WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} [S.IsAlgebraic] [T.IsAlgebraic]
  {φ : Map S T} (hφ : φ.IsSmooth) {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

section Weights

variable {K : Adic.RationalComplex T F E} {v : ℤ}

/-- The inverse image of a complex with weights at most `v` has weights at most `v`. -/
theorem hasWeightLE_inverseImage (h : Adic.HasWeightLE v K) :
    Adic.HasWeightLE v ((complexInverseImage F hφ E).obj K) :=
  hasLattice_inverseImage hφ (fun L hL j ↦ (hasPointwiseWeights_inverseImage hφ (hL j)).of_iso
    ((ObjectProperty.ι _).mapIso (((adicInverseImage F hφ E).mapDerivedPlusHomologyIso j).app L))) h

/-- The inverse image of a complex with weights at least `v` has weights at least `v`. -/
theorem hasWeightGE_inverseImage (h : Adic.HasWeightGE v K) :
    Adic.HasWeightGE v ((complexInverseImage F hφ E).obj K) :=
  Adic.hasWeightGE_iff.2 (hasLattice_inverseImage hφ (fun L hL ↦ by
    intro B _ _ _ I x hx j
    exact (hL B I _ (hφ hx) j).of_iso ((verdierDualMapIso hφ F E hx j).app (.op L)))
      (Adic.hasWeightGE_iff.1 h))

/-- The inverse image of a pure complex is pure. -/
theorem isPure_inverseImage (h : Adic.IsPure v K) :
    Adic.IsPure v ((complexInverseImage F hφ E).obj K) :=
  ⟨hasWeightLE_inverseImage hφ h.1, hasWeightGE_inverseImage hφ h.2⟩

end Weights

section Squares

variable {L P R L' P' R' A V : Type*} [Category* L] [Category* P] [Category* R] [Category* L']
  [Category* P'] [Category* R'] [Category* A] [Category* V] {ι : L ⥤ P} {q : L ⥤ R} {ι' : L' ⥤ P'}
  {q' : L' ⥤ R'} {G : P ⥤ A} {G' : P' ⥤ A} {H : R ⥤ V} {H' : R' ⥤ V} {X : A ⥤ V} {m : L ⥤ L'}
  {M : P ⥤ P'} {N : R ⥤ R'}

/-- Two functors `H` and `H'` agree on lattices, if the functors `G` and `G'` that induce them
agree. -/
def latticeFunctorIso (h : q ⋙ H ≅ ι ⋙ G ⋙ X) (h' : q' ⋙ H' ≅ ι' ⋙ G' ⋙ X) (e : G ≅ M ⋙ G')
    (i : ι ⋙ M ≅ m ⋙ ι') (j : q ⋙ N ≅ m ⋙ q') : q ⋙ H ≅ q ⋙ N ⋙ H' :=
  h ≪≫ isoWhiskerLeft ι (isoWhiskerRight e X) ≪≫ isoWhiskerRight i (G' ⋙ X) ≪≫
    isoWhiskerLeft m h'.symm ≪≫ isoWhiskerRight j.symm H'

end Squares

variable [Fact φ.IsEquivalence]

variable (F E) in
/-- The hypercohomology of a complex is that of its inverse image. -/
theorem nonempty_hypercohomology_map_iso (j : ℤ) : Nonempty (Adic.hypercohomology T F E j ≅
    complexInverseImage F hφ E ⋙ Adic.hypercohomology S F E j) := by
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  obtain ⟨e⟩ := nonempty_pushforward_map_iso hφ F E
  have e' : Adic.derivedPushforward T F E j ≅
      (adicInverseImage F hφ E).mapDerivedPlus ⋙ Adic.derivedPushforward S F E j :=
    isoWhiskerRight e _
  exact ⟨ScalarExtension.karoubiNatIso <| latticeFunctorIso (q := Adic.ofLattice T F E)
    (hypercohomologyLatticeIso T F E j) (hypercohomologyLatticeIso S F E j) e' (.refl _)
      (ofLatticeInverseImageIso F hφ E)⟩

/-- The inverse image under an isomorphism is fully faithful. -/
theorem full_and_faithful_complexInverseImage :
    (complexInverseImage F hφ E).Full ∧ (complexInverseImage F hφ E).Faithful := by
  have h₁ : (latticeInverseImage F hφ E).Full :=
    inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ _) _).Full
  have h₂ : (latticeInverseImage F hφ E).Faithful :=
    inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ _) _).Faithful
  exact full_and_faithful_mapKaroubi (latticeInverseImage F hφ E) one_ne_zero (P := ⊤)
    (fun _ _ _ h X ↦ h X trivial) fun _ _ n ↦
      ⟨fun hf ↦ ⟨0, by simpa using (Functor.map_eq_zero_iff _).1 hf⟩, fun g ↦
        ⟨0, (latticeInverseImage F hφ E).preimage g, by simp⟩⟩

instance : (complexInverseImage F hφ E).Full :=
  (full_and_faithful_complexInverseImage hφ).1

instance : (complexInverseImage F hφ E).Faithful :=
  (full_and_faithful_complexInverseImage hφ).2

variable {K : Adic.RationalComplex T F E} {K' : Adic.RationalComplex S F E}
  {W : Triangulated.SpectralObject (Adic.RationalComplex T F E) EInt}

omit [Fact φ.IsEquivalence] in
/-- Let the inverse image under a smooth map of quotient stacks take complexes with the property `P`
to such with the property `P'`, after a shift. Then it takes the filtrations with pure graded pieces
that have the property `P` after a common shift to such filtrations. -/
theorem isFiltration_inverseImage {c : ℤ}
    {P : ObjectProperty (Adic.RationalComplex T F E)}
    {P' : ObjectProperty (Adic.RationalComplex S F E)} [P'.IsClosedUnderIsomorphisms]
    (hP : ∀ L, P L → P' (((complexInverseImage F hφ E).obj L)⟦c⟧))
    (e : (complexInverseImage F hφ E).obj K ≅ K')
    (hW : SpectralObject.IsFiltration P Adic.IsPure K W) :
    SpectralObject.IsFiltration P' Adic.IsPure K'
      (W.mapTriangulatedFunctor (complexInverseImage F hφ E)) := by
  obtain ⟨h₁, h₂, ⟨d, hd, hd'⟩, h₃⟩ := hW.map (complexInverseImage F hφ E)
    (P' := P'.shift c) hP (fun _ _ ↦ isPure_inverseImage hφ) e
  exact ⟨h₁, h₂, ⟨d + c, P'.prop_of_iso ((shiftFunctorAdd _ d c).symm.app _) hd,
    fun i ↦ P'.prop_of_iso ((shiftFunctorAdd _ d c).symm.app _) (hd' i)⟩, h₃⟩

end FurtherNotions.WebsterWilliamson
