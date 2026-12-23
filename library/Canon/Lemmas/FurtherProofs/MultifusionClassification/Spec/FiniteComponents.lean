import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Orbits
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Tannaka
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The components of a free model of the fibre functors

A free model of the fibre functors of a symmetric multifusion category has finitely many connected
components, since their indicators are independent endomorphisms of the unit object.

## Main results

* `FreeModel.finite_connectedComponents`
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

/-- The orbits of an involution have finitely many connected components if the category has. -/
theorem finite_connectedComponents_orbits {P : Type*} [Category* P] (τ : IdInvolution P)
    [Finite (ConnectedComponents P)] : Finite (ConnectedComponents (Orbits τ)) :=
  Finite.of_surjective (Orbits.proj τ).mapConnectedComponents fun x => by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    exact ⟨Quotient.mk _ p.as, rfl⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]

/-- A free model has finitely many connected components. -/
theorem FreeModel.finite_connectedComponents (P : FreeModel k E) :
    Finite (ConnectedComponents P.Obj) := by
  classical
  have := P.full_faithful_evaluation.1
  have : Module.Finite k (𝟙_ E ⟶ 𝟙_ E) := IsLocallyFinite.finite_hom _ _
  let δ (x : ConnectedComponents P.Obj) : P.evaluation.obj (𝟙_ E) ⟶ P.evaluation.obj (𝟙_ E) :=
    { app := fun p => (if Quotient.mk _ p = x then (1 : k) else 0) • 𝟙 _
      naturality := fun p q u => by
        have h : (Quotient.mk _ p : ConnectedComponents P.Obj) = Quotient.mk _ q :=
          Quotient.sound (Zigzag.of_hom u)
        rw [h, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] }
  choose v hv using fun x => P.evaluation.map_surjective (δ x)
  have h : LinearIndependent k v := linearIndependent_iff'.2 fun s g hg x hx => by
    obtain ⟨p, hp⟩ : ∃ p, Quotient.mk _ p = x := Quotient.exists_rep x
    let F := (P.fiber.obj p).functor
    have : F.Additive := (P.fiber.obj p).linear.1
    have : F.Linear k := (P.fiber.obj p).linear.2
    have : IsFusion k (SuperVec k).1 := VecG.isFusion
    have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
    have h₁ (y : ConnectedComponents P.Obj) :
        F.map (v y) = (if x = y then (1 : k) else 0) • 𝟙 (F.obj (𝟙_ E)) := hp ▸ congr_app (hv y) p
    have h₂ : g x • 𝟙 (F.obj (𝟙_ E)) = 0 := by
      have h₃ := congrArg F.map hg
      rw [F.map_sum, F.map_zero, Finset.sum_eq_single x] at h₃
      · rwa [F.map_smul, h₁, if_pos rfl, one_smul] at h₃
      · exact fun y _ hy => by rw [F.map_smul, h₁, if_neg hy.symm, zero_smul, smul_zero]
      · exact fun h => absurd hx h
    refine (smul_eq_zero.1 h₂).resolve_right fun h₃ => ?_
    exact Simple.not_isZero (𝟙_ (SuperVec k).1)
      (((IsZero.iff_id_eq_zero _).2 h₃).of_iso (Functor.Monoidal.εIso F))
  exact h.finite_of_isNoetherian

end FurtherProofs.MultifusionClassification
