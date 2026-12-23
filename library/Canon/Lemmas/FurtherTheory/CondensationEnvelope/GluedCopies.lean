import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.Lemmas.HigherFusion.Condensation.SourcePushout

/-!
# Replacing the diagrams glued at the vertices

In a pushout along a levelwise monomorphism the glued piece may be replaced by any one with the
same coherent transformations into diagrams of Kan complexes, and a copy of a diagram at each
vertex may be so replaced copy by copy: transformations out of the copies are the families of
transformations out of the diagram that the vertices index.

## Main results

* `FurtherTheory.CondensationEnvelope.isWeakEquivalence_precomp_of_pushouts`
* `FurtherTheory.CondensationEnvelope.isWeakEquivalence_precomp_copies`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

namespace FurtherTheory.CondensationEnvelope

section Pushout

variable {D : Type} [SmallCategory D] {S T Q P Q' P' : D ⥤ SSet.{u}} {α : S ⟶ T} {π : S ⟶ Q}
  {β : T ⟶ P} {γ : Q ⟶ P} {π' : S ⟶ Q'} {β' : T ⟶ P'} {γ' : Q' ⟶ P'} {G : D ⥤ SSet.{u}}

/-- A map of pushouts along one levelwise monomorphism that is an equivalence of the glued pieces,
as seen by `G`, is an equivalence of the pushouts, as seen by `G`. -/
theorem isWeakEquivalence_precomp_of_pushouts (h : IsPushout α π β γ)
    (h' : IsPushout α π' β' γ') [∀ d, Mono (α.app d)] (hG : ∀ d, SSet.KanComplex (G.obj d))
    {q : Q ⟶ Q'} {w : P ⟶ P'} (hπ : π ≫ q = π') (hβ : β ≫ w = β') (hγ : γ ≫ w = q ≫ γ')
    (hq : IsWeakEquivalence (HigherCat.coherentNat.precomp q G)) :
    IsWeakEquivalence (HigherCat.coherentNat.precomp w G) :=
  (HigherFusion.coherentNat.isHomotopyPullback_precomp h' hG).isWeakEquivalence_of_map
    (HigherFusion.coherentNat.isHomotopyPullback_precomp h hG)
    (isWeakEquivalence_of_isIso (𝟙 _)) hq (isWeakEquivalence_of_isIso (𝟙 _))
    (by rw [Category.comp_id, ← coherentNat.precomp_comp, hβ])
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, hγ])
    (by simp) (by rw [Category.comp_id, ← coherentNat.precomp_comp, hπ])

end Pushout

variable {n : ℕ} {A B : NUpleSimplicialSpace.{u} (n + 1)}

/-- Transformations out of one copy of a diagram for each vertex are the families, indexed by the
vertices, of transformations out of the diagram. -/
theorem isIso_copies (k : Fin (n + 1) → SimplexCategory) (A X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsIso (vertexPower.lift (op (k 0)) fun j : Fin ((k 0).len + 1) => coherentNat.precomp
      (lift (𝟙 A) (constantAt (P := (vertexPoints.{u} n).obj k) (ULift.up j) A)) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro L
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext J z
    obtain ⟨⟨p, ⟨j⟩⟩, t, l⟩ := z
    exact congrArg (fun s => ((s j).1 m σ).app J (p, t, l)) h
  · intro ψ
    refine ⟨⟨fun m σ =>
      { app := fun J => ↾fun z => ((ψ z.1.2.down).1 m σ).app J ⟨z.1.1, z.2⟩
        naturality := fun J J' θ => by
          refine ConcreteCategory.hom_ext _ _ fun z => ?_
          exact NatTrans.naturality_apply ((ψ z.1.2.down).1 m σ) θ ⟨z.1.1, z.2⟩ }, ?_⟩, rfl⟩
    intro l m θ σ
    ext J z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((ψ z.1.2.down).2 l m θ σ) J)
      ⟨z.1.1, z.2⟩

/-- An equivalence of diagrams, as seen by `X`, is one of their copies at the vertices. -/
theorem isWeakEquivalence_precomp_copies (f : A ⟶ B) (k : Fin (n + 1) → SimplexCategory)
    {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : ∀ K, SSet.KanComplex (X.obj K))
    (hf : IsWeakEquivalence (coherentNat.precomp f X)) :
    IsWeakEquivalence (coherentNat.precomp (f ▷ (vertexPoints.{u} n).obj k) X) := by
  have := HigherCat.coherentNat.kanComplex_of_kanComplex (F := A) hX
  have := HigherCat.coherentNat.kanComplex_of_kanComplex (F := B) hX
  let copy := fun (C : NUpleSimplicialSpace.{u} (n + 1)) (j : Fin ((k 0).len + 1)) =>
    lift (𝟙 C) (constantAt (P := (vertexPoints.{u} n).obj k) (ULift.up j) C)
  have hc : ∀ j, copy A j ≫ (f ▷ (vertexPoints.{u} n).obj k) = f ≫ copy B j := fun j => by
    change lift _ _ ≫ (f ▷ _) = f ≫ lift _ _
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id]
    exact congrArg (lift f) (comp_constantAt _ _).symm
  let power := fun (C : NUpleSimplicialSpace.{u} (n + 1)) =>
    vertexPower.lift (op (k 0)) fun j => coherentNat.precomp (copy C j) X
  have e : coherentNat.precomp (f ▷ (vertexPoints.{u} n).obj k) X ≫ power A =
      power B ≫ (vertexPower.obj (op (k 0))).map (coherentNat.precomp f X) := by
    refine vertexPower.hom_ext fun j => ?_
    have h := congrArg (fun t => coherentNat.precomp t X) (hc j)
    simp only [coherentNat.precomp_comp] at h
    exact h
  have hB : IsWeakEquivalence (power B) :=
    @isWeakEquivalence_of_isIso _ _ _ (isIso_copies k B X)
  have hA : IsWeakEquivalence (power A) :=
    @isWeakEquivalence_of_isIso _ _ _ (isIso_copies k A X)
  have h := hB.comp (hf.vertexPower_map (op (k 0)))
  rw [← e] at h
  exact IsWeakEquivalence.of_comp_right hA h

end FurtherTheory.CondensationEnvelope
