import Canon.Lemmas.FoundationalLemmas.NonIdempotentComplete.Fibration
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.InfinityCat.Cofinal

/-!
# Chain homotopies and invertible edges

An edge of a mapping object is a chain homotopy between its ends, so a chain homotopy equivalence
gives an invertible edge of the coherent nerve of the even differential modules.

## Main results

* `FoundationalLemmas.DifferentialModules.exists_edge_iff`
* `FoundationalLemmas.DifferentialModules.isInvertibleEdge_ofNerve`
-/

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

noncomputable section

namespace FoundationalLemmas.DifferentialModules

attribute [local instance] EvenModule.addCommGroup EvenModule.module
  EvenModule.finiteDimensional

variable {X Y : EvenModule}

/-- Two morphisms are homotopic when a linear map has their sum as its differential. -/
def Homotopic (f g : X ⟶ Y) : Prop :=
  ∃ h : X.carrier →ₗ[ZMod 2] Y.carrier, Y.d ∘ₗ h + h ∘ₗ X.d = linearMap f + linearMap g

/-- The ends of an edge of a mapping object, as linear maps. -/
theorem linearMap_δ (e : (sHom X Y) _⦋1⦌) (i : Fin 2) :
    linearMap ((homEquiv' X Y).symm ((sHom X Y).δ i e)) =
      (toCycle e).val {i.succAbove 0} := by
  have h : ((homEquiv' X Y).symm ((sHom X Y).δ i e) : X ⟶ Y) =
      Cycle.restrict (SimplexCategory.δ i) (toCycle e) := by
    rw [Equiv.symm_apply_eq, homEquiv'_eq]
    rfl
  rw [h]
  change pull _ (toCycle e).val ({0} : Finset (Fin 1)) = _
  simp only [pull, Finset.image_singleton, Finset.card_singleton, if_true]
  rfl

/-- **An edge between two morphisms is a homotopy between them.** -/
theorem exists_edge_iff (f g : X ⟶ Y) :
    (∃ e : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e = homEquiv' X Y f ∧
      (sHom X Y).δ 0 e = homEquiv' X Y g) ↔ Homotopic f g := by
  constructor
  · rintro ⟨e, h₁, h₀⟩
    have e₁ := linearMap_δ e 1
    have e₀ := linearMap_δ e 0
    rw [h₁, Equiv.symm_apply_apply] at e₁
    rw [h₀, Equiv.symm_apply_apply] at e₀
    refine ⟨(toCycle e).val Finset.univ, ?_⟩
    have h := (toCycle e).total_val Finset.univ
    simp only [total] at h
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left (ZModModule.add_self _), e₁, e₀]
    change ∑ j : Fin 2, (toCycle e).val (Finset.univ.erase j) = _
    rw [Fin.sum_univ_two, add_comm]
    rfl
  · rintro ⟨h, hh⟩
    let a : Cochain (Fin 2) X Y := fun S =>
      if S = {0} then linearMap f else if S = {1} then linearMap g else
        if S = Finset.univ then h else 0
    have key : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by decide
    have a₀ : a ∅ = 0 := by
      simp only [a]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    have a₁ : a Finset.univ = h := by
      simp only [a]
      rw [if_neg (by decide), if_neg (by decide)]
      exact if_pos trivial
    have af : a {0} = linearMap f := if_pos rfl
    have ag : a {1} = linearMap g := (if_neg (by decide)).trans (if_pos rfl)
    have ha : ∀ S, total a S = 0 := fun S => by
      rcases key S with rfl | rfl | rfl | rfl
      · simp [total, a₀]
      · simp only [total, Finset.sum_singleton, Finset.erase_singleton, a₀, af, add_zero,
          d_comp_linearMap]
        exact ZModModule.add_self _
      · simp only [total, Finset.sum_singleton, Finset.erase_singleton, a₀, ag, add_zero,
          d_comp_linearMap]
        exact ZModModule.add_self _
      · simp only [total, a₁, Fin.sum_univ_two, hh]
        rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
          show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, af, ag]
        abel_nf
        simp [two_smul, ZModModule.add_self]
    refine ⟨(⟨a, a₀, ha⟩ : Cycle X Y ⦋1⦌), ?_, ?_⟩
    · refine (Equiv.symm_apply_eq _).1 (hom_ext ((linearMap_δ _ 1).trans ?_))
      exact af
    · refine (Equiv.symm_apply_eq _).1 (hom_ext ((linearMap_δ _ 0).trans ?_))
      exact ag

/-- **A homotopy equivalence gives an invertible edge.** -/
theorem isInvertibleEdge_ofNerve (f : X ⟶ Y) (g : Y ⟶ X) (hX : Homotopic (𝟙 X) (f ≫ g))
    (hY : Homotopic (𝟙 Y) (g ≫ f)) :
    SSet.IsInvertibleEdge (SimplicialNerve EvenModule)
      ((CoherentNerve.ofNerve EvenModule).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  obtain ⟨s, hs₁, hs₀⟩ := (exists_edge_iff _ _).2 hX
  obtain ⟨t, ht₁, ht₀⟩ := (exists_edge_iff _ _).2 hY
  obtain ⟨e, he, ⟨I⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies f g s hs₁ hs₀ t ht₁ ht₀
  exact he ▸ ⟨I.ofEq rfl⟩

/-- Homotopy of morphisms is reflexive. -/
theorem Homotopic.refl (f : X ⟶ Y) : Homotopic f f :=
  ⟨0, by simp [ZModModule.add_self]⟩

/-- An isomorphism gives an invertible edge. -/
theorem isInvertibleEdge_ofNerve_id (X : EvenModule) :
    SSet.IsInvertibleEdge (SimplicialNerve EvenModule)
      ((CoherentNerve.ofNerve EvenModule).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 X))) :=
  isInvertibleEdge_ofNerve (𝟙 X) (𝟙 X) (by rw [Category.id_comp]; exact Homotopic.refl _)
    (by rw [Category.id_comp]; exact Homotopic.refl _)

end FoundationalLemmas.DifferentialModules

end
