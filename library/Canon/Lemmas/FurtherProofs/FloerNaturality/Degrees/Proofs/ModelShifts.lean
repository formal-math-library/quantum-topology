/-
Composites of surgeries there and back shift the absolute degrees alike.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.StepShifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.PairSurgeryModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryChains

/-!
# The degrees of retracts by surgeries

The complexes of pairs of handlebodies have the absolute degrees of the diagrams over the model
surfaces.  Composites of surgeries there and back shift them alike.  So the two morphisms of a
retract by surgeries do not shift them.

## Main definitions

* `FurtherProofs.FloerNaturality.BodyPair.degrees`: the absolute degrees.

## Main results

* `FurtherProofs.FloerNaturality.exists_hasShift_of_isComposite`: composites of surgeries.
* `FurtherProofs.FloerNaturality.hasShift_zero_of_isQuotient`: retracts.
-/

open CategoryTheory Canon HeegaardFloer
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (Ms : GradingModels) (f : Flavour)

/-- The absolute degrees on the complex of a pair of handlebodies over a model surface. -/
def modelDegrees : {g : ℕ} → (P : BodyPair (modelSurface g)) → Degrees ((pairModel f).obj P)
  | 0, P => isEmptyElim P
  | g + 1, P => ((modelStage g).vertex f P).degrees Ms

variable {F : BasedSurface} {P Q R : BodyPair F}

/-- The absolute degrees on the complex of a pair of handlebodies. -/
def BodyPair.degrees (P : BodyPair F) : Degrees ((pairModel f).objAll P) :=
  modelDegrees Ms f (BodyPair.move ((pairModel f).chart F) P)

variable {Ms} {f} (h : IsGradingFamily Ms)
include h

private theorem isGraded_modelDegrees {g : ℕ} {P : BodyPair (modelSurface g)} (hP : P.IsTorsion) :
    (modelDegrees Ms f P).IsGraded :=
  match g with
  | 0 => isEmptyElim P
  | g + 1 => isGraded_pairDegrees h (modelStage g).k_eq_one (modelStage g).isReadOn_chart hP _

/-- The complex of a pair with a torsion class is graded by the absolute degrees. -/
theorem BodyPair.IsTorsion.isGraded (hP : P.IsTorsion) : (P.degrees Ms f).IsGraded :=
  isGraded_modelDegrees h (hP.move _)

private theorem exists_hasShift_model {g : ℕ} {P Q : BodyPair (modelSurface g)}
    (h₁ : P.IsUpperSurgery Q) (h₂ : Q.IsUpperSurgery P)
    {γ : SimpleClosedCurve (𝓡 2) (modelSurface g)} (hγ : IsCircleExchange P.upper Q.upper γ)
    (hg : 2 ≤ g) : ∃ r,
      (modelDegrees Ms f P).HasShift (modelDegrees Ms f Q) r ((upperSurgeries f).hom h₁) ∧
        (modelDegrees Ms f Q).HasShift (modelDegrees Ms f P) r ((upperSurgeries f).hom h₂) :=
  match g with
  | 0 => (isEmpty_bodyPair.false P).elim
  | g + 1 =>
    let ⟨r, h₃, h₄⟩ := exists_hasShift_forth_back h (modelStage g).k_eq_one
      (modelStage g).isReadOn_chart h₁ h₂ hγ (isOfType_modelStage g) hg
    ⟨r, h₃ _ _, h₄ _ _⟩

/-- **A surgery there and back** shifts the absolute degrees alike. -/
theorem exists_hasShift_of_isStep {γ : SimpleClosedCurve (𝓡 2) F}
    (hP : (pairSurgeryModel f).toSurgeryTheory.IsStep P Q γ) : ∃ r,
      (P.degrees Ms f).HasShift (Q.degrees Ms f) r
        ((pairSurgeryModel f).toSurgeryTheory.upperHom hP.forth) ∧
      (Q.degrees Ms f).HasShift (P.degrees Ms f) r
        ((pairSurgeryModel f).toSurgeryTheory.upperHom hP.back) := by
  obtain ⟨g, hg, hF⟩ := hP.exists_isOfType
  obtain rfl : g = (pairModel f).genus F := (hF.of_homeomorph
    ((pairModel f).chart F).toDiffeomorph.toHomeomorph).genus_unique (isOfType_modelSurface _)
  exact exists_hasShift_model h _ _ (hP.exchange.map ((pairModel f).chart F)) hg

variable {r : BodyPair F → BodyPair F → Prop}

/-- Composites of surgeries there and back shift the absolute degrees alike. -/
theorem exists_hasShift_of_isComposite {P Q : (pairSurgeryModel f).toSurgeryTheory.Pair F}
    {l : List (Bruschlinsky.H1 F →ₗ[ℤ] ℤ)}
    {φ : (pairSurgeryModel f).toSurgeryTheory.obj P ⟶ (pairSurgeryModel f).toSurgeryTheory.obj Q}
    {ψ : (pairSurgeryModel f).toSurgeryTheory.obj Q ⟶ (pairSurgeryModel f).toSurgeryTheory.obj P}
    (hc : (pairSurgeryModel f).toSurgeryTheory.IsComposite r l φ ψ) (hQ : BodyPair.IsTorsion Q) :
    BodyPair.IsTorsion P ∧ ∃ a,
      (BodyPair.degrees Ms f P).HasShift (BodyPair.degrees Ms f Q) a φ ∧
        (BodyPair.degrees Ms f Q).HasShift (BodyPair.degrees Ms f P) a ψ := by
  induction hc with
  | nil => exact ⟨hQ, 0, Degrees.hasShift_id _, Degrees.hasShift_id _⟩
  | cons hP _ _ ih =>
    obtain ⟨-, a, h₁, h₂⟩ := ih
    obtain ⟨b, h₃, h₄⟩ := exists_hasShift_of_isStep h hP
    exact ⟨hP.forth.left, b + a, h₃.comp h₁, add_comm a b ▸ h₂.comp h₄⟩

/-- **Retracts by surgeries** keep the absolute degrees. -/
theorem hasShift_zero_of_isQuotient
    {G : (pairSurgeryModel f).toSurgeryTheory.obj P ⟶ (pairSurgeryModel f).toSurgeryTheory.obj Q}
    {G' : (pairSurgeryModel f).toSurgeryTheory.obj Q ⟶ (pairSurgeryModel f).toSurgeryTheory.obj P}
    (hG : (pairSurgeryModel f).toSurgeryTheory.IsQuotient r G G') (hG' : G ≫ G' = 𝟙 _)
    (hP : P.IsTorsion) (hQ : Q.IsTorsion) :
    (P.degrees Ms f).HasShift (Q.degrees Ms f) 0 G ∧
      (Q.degrees Ms f).HasShift (P.degrees Ms f) 0 G' := by
  obtain ⟨R, l, l', φ, ψ, -, hφ, hψ, h₁, h₂⟩ := hG
  have : Epi (X := (pairModel f).objAll R) (Y := (pairModel f).objAll P) φ := hφ
  have : Mono (X := (pairModel f).objAll P) (Y := (pairModel f).objAll R) ψ := hψ
  obtain ⟨hR, a, h₃, h₄⟩ := exists_hasShift_of_isComposite h h₁ hP
  obtain ⟨-, b, h₅, h₆⟩ := exists_hasShift_of_isComposite h h₂ hQ
  exact Degrees.HasShift.zero_of_comp_eq_id (r := b - a) (hP.isGraded h)
    (.of_epi (hR.isGraded h) (hP.isGraded h) (hQ.isGraded h) h₃ (by rwa [add_sub_cancel]))
    (.of_mono (hQ.isGraded h) (hP.isGraded h) (hR.isGraded h) h₄ (by rwa [sub_add_cancel])) hG'

end FurtherProofs.FloerNaturality
