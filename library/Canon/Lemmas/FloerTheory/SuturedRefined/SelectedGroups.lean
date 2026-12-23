/-
The hat groups of selected generators of based diagrams, compared between diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups

/-!
# Hat groups of selected generators

A set of generators of a based diagram that no class of the hat differential leaves spans a part
of the signed hat complex.  Two diagrams with such sets have selected partners when every system
on the second has one on the first with the same homology of the parts for generic paths.  The
relation is transitive, so it follows chosen generators through moves.

## Main definitions

* `FarFloer.Sutured.IsClassClosed`: no hat class joins the set to the other generators.
* `FarFloer.Sutured.hatGroupOn`: the homology of the part.
* `FarFloer.Sutured.HasSelectedPartners`: the relation.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.Based

noncomputable section

namespace FarFloer.Sutured

/-- No class counted by the hat differential joins a generator in the set to one outside. -/
def IsClassClosed {D : BasedDiagram} (S : Set D.Generator) : Prop :=
  ∀ x y φ, IsHatClass D x y φ → (x ∈ S ↔ y ∈ S)

/-- The homology of the signed hat complex on a set of generators. -/
abbrev hatGroupOn {D : BasedDiagram} {A : AnalyticData D} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) : ModuleCat ℤ :=
  o.signedHomology J (IsHatClass D) S

/-- Every system of the second diagram has one on the first with the same group of the selected
generators for generic paths. -/
def HasSelectedPartners (P Q : BasedDiagram) (S : Set P.Generator) (S' : Set Q.Generator) : Prop :=
  ∀ (A : AnalyticData P) (A' : AnalyticData Q) (o' : Systems A'), ∃ o : Systems A,
    A'.HoldsForGenericPath fun J' => A.HoldsForGenericPath fun J =>
      Nonempty (hatGroupOn o' J' S' ≃+ hatGroupOn o J S)

/-- Selected partners compose through a middle diagram. -/
theorem HasSelectedPartners.trans {P Q R : BasedDiagram} {S : Set P.Generator}
    {S' : Set Q.Generator} {S'' : Set R.Generator} (h : HasSelectedPartners P Q S S')
    (h' : HasSelectedPartners Q R S' S'') : HasSelectedPartners P R S S'' := fun A A'' o'' => by
  obtain ⟨A'⟩ := nonempty_analyticData Q
  obtain ⟨o', hiso'⟩ := h' A' A'' o''
  obtain ⟨o, hiso⟩ := h A A' o'
  refine ⟨o, NearlySymmetricData.HoldsForGenericPath.mono hiso' fun J'' hJ'' => ?_⟩
  obtain ⟨J', hJ', ⟨e⟩⟩ := A'.exists_of_holdsForGenericPath hiso hJ''
  exact NearlySymmetricData.HoldsForGenericPath.mono hJ' fun J ⟨f⟩ => ⟨e.trans f⟩

end FarFloer.Sutured

end
