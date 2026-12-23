import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.EquivalenceTransport
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.StatementAssembly
import Canon.Bridge.Proofs.LanglandsStatement.IndCohNilp.Assembly
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.StackInvariance

/-!
# Local systems as a global complete intersection: the consequences

Let the stack of local systems be equivalent to a fibre product `X ×_V U` as in the theorem on
support conditions: `X`, `U`, `V` quasi-compact Artin stacks, `X` and `U` smooth, `s` a section of
a smooth separated schematic map `V ⟶ X`.  Then it is quasi-smooth, and that theorem carries over
to it along the equivalence, so that ind-coherent sheaves with nilpotent singular support are as
the theorem on them says once the nilpotent cone is a conical support condition.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 10.6 and 11.1.

## Main results

* `LanglandsSpectral.exists_isQuasiSmoothStack_presentation`: quasi-smoothness and the sections
  clause.
* `LanglandsSpectral.indCoh_nilpotentSupport_of_presentation`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry.Prestack

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- A prestack equivalent to the fibre product of a presentation as a global complete
intersection is quasi-smooth, and on it coCartesian sections over smooth affines exhibit
Ind-completions of the coherent sheaves with conical support. -/
theorem exists_isQuasiSmoothStack_presentation {Y : Prestack k}
    (hY : ∃ (X U V : Prestack k) (f : V ⟶ X) (s : X ⟶ V) (g : U ⟶ V),
      (∀ Z : Prestack k, Z = X ∨ Z = U ∨ Z = V → IsArtinStack Z ∧
        IsLocallyAlmostOfFiniteType Z ∧
          ∃ u : PUnit.{u + 2} → Z.points _⦋0⦌, IsSmoothAtlas Z u) ∧
      IsSmoothStack X ∧ IsSmoothStack U ∧ IsSmoothSchematic f ∧ IsSeparatedMap f ∧
      AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points) ∧
      (∀ (N : SupportCondition (fibreProduct s g)),
        IsConicalSupportCondition (fibreProduct s g) N →
        ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints (fibreProduct s g) : SSet.{u + 1}))
          (i : (supportedModules (fibreProduct s g) N : SSet.{u + 1}) ⟶ Z),
          IsFibrewiseIndCompletion.{u} (supportedModulesProj (fibreProduct s g) N) q i →
          ∃ Θ : (supportedCoherent (fibreProduct s g) N : SSet.{u + 1}) ⟶
              (coCartesianSections q (fst (smoothPoints (fibreProduct s g) : SSet.{u + 1}) Δ[0]) :
                SSet.{u + 1}),
            Θ ≫ (coCartesianSections q
                (fst (smoothPoints (fibreProduct s g) : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
                MonoidalClosed.curry (supportedRestriction (fibreProduct s g) N ≫ i) ∧
              IsIndCompletion.{u} Θ) ∧
      ∃ G : fibreProduct s g ⟶ Y, InfinityCat.IsEquivalence (Hom.points G)) :
    IsQuasiSmoothStack Y ∧
      ∀ (N : SupportCondition Y), IsConicalSupportCondition Y N →
        ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
          (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
          IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
          ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
              (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
            Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
                MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
              IsIndCompletion.{u} Θ := by
  obtain ⟨X, U, V, f, s, g, hstacks, hX, hU, hf, hfsep, hs, hsec, G, hG⟩ := hY
  have hqs := isQuasiSmoothStack_of_isEquivalence G hG (isArtinStack_fibreProduct s g
      (hstacks X (.inl rfl)).1 (hstacks U (.inr (.inl rfl))).1 (hstacks V (.inr (.inr rfl))).1)
    (isQuasiSmoothStack_of_section X U V hstacks hX hU f hf hfsep s hs g (fibreProduct s g) rfl)
  exact ⟨hqs, exists_isIndCompletion_of_isEquivalence G hG hqs hsec⟩

/-- **Ind-coherent sheaves with nilpotent singular support**, from the sections clause and
quasi-smoothness for each classifying stack and from the nilpotent cone being conical. -/
theorem indCoh_nilpotentSupport_of_presentation (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    (hLS : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsQuasiSmoothStack (localSystems X BG) ∧ HasAffineDiagonal (localSystems X BG).proj ∧
        IsConicalSupportCondition (localSystems X BG) (nilpotentSupport X H η) ∧
        ∀ (N : SupportCondition (localSystems X BG)),
          IsConicalSupportCondition (localSystems X BG) N →
          ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints (localSystems X BG) : SSet.{u + 1}))
            (i : (supportedModules (localSystems X BG) N : SSet.{u + 1}) ⟶ Z),
            IsFibrewiseIndCompletion.{u} (supportedModulesProj (localSystems X BG) N) q i →
            ∃ Θ : (supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶
                (coCartesianSections q
                  (fst (smoothPoints (localSystems X BG) : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
              Θ ≫ (coCartesianSections q
                  (fst (smoothPoints (localSystems X BG) : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
                  MonoidalClosed.curry (supportedRestriction (localSystems X BG) N ≫ i) ∧
                IsIndCompletion.{u} Θ) :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS := localSystems X BG
      let N := nilpotentSupport X H η
      let C := supportedCoherent LS N
      let Q' := rightOrthogonal (QCoh LS : SSet.{u + 1}) (connectiveSheaves LS)
      (∀ x, IsPerfectObject LS x → x ∈ C.obj (op ⦋0⦌)) ∧
      (SSet.IsStableCategory (C : SSet.{u + 1}) ∧ SSet.IsRightExact C.ι ∧
        SSet.IsLeftExact C.ι ∧ SSet.IsIdempotentComplete (C : SSet.{u + 1})) ∧
      IsTStructure (QCoh LS : SSet.{u + 1}) (connectiveSheaves LS) Q' ∧
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j) ∧
      (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints LS : SSet.{u + 1}))
          (i : (supportedModules LS N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj LS N) q i) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j →
        (∃ Ψ : I ⟶ (QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ ∧ AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
        (∀ Ψ : I ⟶ (QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ → AreEquivalentFunctors (j ≫ Ψ) C.ι →
          let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves LS}
          let Q := rightOrthogonal I P
          IsTStructure I P Q ∧ ∀ n : ℤ, IsEquivalenceBetween Ψ (coconnectiveUpTo I Q (-n))
            (coconnectiveUpTo (QCoh LS : SSet.{u + 1}) Q' (-n))) ∧
        ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints LS : SSet.{u + 1}))
          (i : (supportedModules LS N : SSet.{u + 1}) ⟶ Z),
          IsFibrewiseIndCompletion.{u} (supportedModulesProj LS N) q i →
          let L := coCartesianSections q (fst (smoothPoints LS : SSet.{u + 1}) Δ[0])
          ∃ Θ : (C : SSet.{u + 1}) ⟶ (L : SSet.{u + 1}),
            Θ ≫ L.ι ≫ fst _ _ =
                MonoidalClosed.curry (supportedRestriction LS N ≫ i) ∧
              ∃ E : I ⟶ (L : SSet.{u + 1}),
                InfinityCat.IsEquivalence E ∧ AreEquivalentFunctors (j ≫ E) Θ := by
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k H (isEquivalence_toAnimated k)
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ?_⟩
  obtain ⟨hY, hΔ, hN, hsec⟩ := hLS BG η hη
  exact supportedCoherent_clauses_of_isQuasiSmoothStack hY hΔ
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack _
      (hY.isArtinStack hΔ)) hsec hN
    (zeroSectionLocus_subset_nilpotentSupport_of_smooth X hG.1 hη)

end LanglandsSpectral

end
