/-
The twisted graded 2-vector spaces are the only semisimple completion of the twisted linearised
group.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.Coboundary
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.Semisimple
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.SimpleGroup
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.NormalisedCochain
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Recognition
import Canon.Lemmas.HigherFusion.FusionTwo.SemisimpleCompletionComp

/-!
# Uniqueness of the semisimple completion of the twisted linearised group

A linear monoidal 2-category is monoidally equivalent to the twisted graded 2-vector spaces
`2Vect_G^ω` exactly when it is a semisimple completion of the linearised group `G` with the
pentagonator of `ω`.

The values of a completion represent its simple objects, so it is monoidally equivalent to `2Vect`
over `G` with some 4-cocycle.  The completion lifts along this equivalence to a monoidal functor
with lines as values, and its associativity cells show that this cocycle differs from `ω` by a
coboundary.

## Main results

* `HigherFusion.GradedTwoVect.areMonoidallyEquivalent_iff_exists_completion`: the statement.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits Bicategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)]

/-- A member of a family as a sum over the line of its degree. -/
def lineLegs {G : Type} (X : G → D) (g : G) : Legs (k := k) X (lineObj g) (X g) where
  leg _ := 𝟙 _
  proj _ := 𝟙 _
  unit _ := ⟨λ_ _⟩
  orth _ _ h := absurd rfl h
  total := ⟨fun _ => (λ_ (𝟙 (X g))).inv, fun _ => (λ_ (𝟙 (X g))).hom,
    (Fintype.sum_unique (ι := Unit) _).trans (Iso.inv_hom_id _)⟩

variable [LocallyLinear k D] [IsAlgClosed k] {MD : MonoidalBicategory D} {G : Type} [Group G]
  {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω}

/-- A semisimple completion of the twisted linearised group is monoidally equivalent to the twisted
graded 2-vector spaces. -/
theorem areMonoidallyEquivalent_of_completion (hM : MD.IsLinear k)
    (K : MonoidalHomomorphism (twistedGroup ω hω) MD)
    (hK : IsSemisimpleCompletion k K.toPseudofunctor) :
    AreMonoidallyEquivalent k (monoidal ω hω) MD := by
  have := fun a b : D =>
    (hK.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  have hS := hK.isSimpleGroup K
  obtain ⟨L⟩ := hS.nonempty_coherentLifts hM
  obtain ⟨φ, s, h⟩ := L.exists_unitNormalised
  have hω' := (L.twist φ s).isNormalizedCocycle_chartOmega (fun a b => (h a b).1)
    (fun a b => (h a b).2.1) (fun a b => (h a b).2.2)
  let H : MonoidalHomomorphism (monoidal _ hω') MD := (L.twist φ s).homomorphism
    (fun a b => (h a b).1) (fun a b => (h a b).2.1) (fun a b => (h a b).2.2)
  have hH : IsLinearBiequivalence k H.toPseudofunctor := hS.isLinearBiequivalence_objFunctor
  have hb : H.toMonoidalHomomorphismData.toPseudofunctor.IsBiequivalence :=
    hH.isEquivalence.isBiequivalence
  have := hb.2
  let E : Pseudofunctor.Ends H.toMonoidalHomomorphismData.toPseudofunctor
      K.toMonoidalHomomorphismData.toPseudofunctor :=
    { obj := fun A => lineObj A.as.as
      app := fun A => (Chart.shapeLift
        ⟨lineObj A.as.as, K.obj A, lineLegs (fun g => K.obj ⟨⟨g⟩⟩) A.as.as⟩
        (hS.shapeChart (lineObj A.as.as)) (𝟙 _)).hom
      isEquivalence := fun A =>
        Chart.isEquivalence_shapeLift hS.isSimpleFamily (ψ := 𝟙 _) (λ_ _).symm (λ_ _) }
  have hE : E.lift.IsLinear k := E.isLinear_lift k hH.isLinear
    ⟨fun _ _ => ⟨fun {_ _ η θ} => hK.locallyLinear.map₂_add η θ⟩,
      fun _ _ => ⟨fun η r => hK.locallyLinear.map₂_smul r η⟩⟩
  let F : MonoidalHomomorphismData (Linearisation.tensorUnit k (Discrete G)) (tensorUnit k G) :=
    MonoidalHomomorphismData.liftData E
  have : F.toPseudofunctor.LocallyLinear k :=
    ⟨fun {a b _ _} _ _ => (hE.additive a b).map_add,
      fun {a b _ _} r η => (hE.linear a b).map_smul η r⟩
  obtain ⟨ψ, hψ⟩ := exists_coboundary (F := F)
    (fun _ => inferInstanceAs (Subsingleton Unit)) (fun _ => inferInstanceAs (Nonempty Unit))
    (fun _ _ => rfl) (hω := hω) (hω' := hω')
    (MonoidalHomomorphismData.liftData_hta1 E K.hta1 H.hta1)
  obtain ⟨ψ', h₁, h₂⟩ := exists_normalised_coboundary hω hω' ψ hψ
  refine FurtherTheory.areMonoidallyEquivalent_trans ⟨twistHomomorphism ψ' hω hω' h₁ h₂,
    ⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩, Pseudofunctor.IsBiequivalence.isEquivalence _
      ⟨fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩, fun a b => ?_⟩⟩ ⟨H, hH⟩
  exact inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence

/-- **The twisted graded 2-vector spaces are the semisimple completion of the twisted linearised
group**: a linear monoidal 2-category is monoidally equivalent to them exactly when it receives a
monoidal homomorphism from the linearised group, with the pentagonator of `ω`, that is a semisimple
completion. -/
theorem areMonoidallyEquivalent_iff_exists_completion [Finite G] (hM : MD.IsLinear k) :
    AreMonoidallyEquivalent k (monoidal ω hω) MD ↔
      ∃ K : MonoidalHomomorphism (twistedGroup ω hω) MD,
        IsSemisimpleCompletion k K.toPseudofunctor := by
  refine ⟨fun h => ?_, fun ⟨K, hK⟩ => areMonoidallyEquivalent_of_completion hM K hK⟩
  obtain ⟨H', hH'⟩ := areMonoidallyEquivalent_symm k h
  obtain ⟨H, hH⟩ := h
  have hb := Pseudofunctor.IsEquivalence.isBiequivalence hH'.isEquivalence
  have := hH'.isLinear.additive
  have := hH'.isLinear.linear
  have hD : IsFiniteSemisimpleTwoCategory D k :=
    ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence H'.toPseudofunctor hb.2
      hb.1 (isFiniteSemisimpleTwoCategory k G)
  exact ⟨MonoidalHomomorphism.ofData
      (SymBicatComp.compMonoidal (lineData k G) H.toMonoidalHomomorphismData)
      (MonoidalHomomorphismData.compMonoidal_hta1 _ _ (lineData_hta1 hω) H.hta1)
      (MonoidalHomomorphismData.compMonoidal_hta2 _ _ (lineData_hta2 hω) H.hta2),
    isSemisimpleCompletion_line.comp hH hD⟩

end HigherFusion.GradedTwoVect
