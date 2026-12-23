/-
The evaluation of every dual pair of a fully dualizable object has all adjoints, up to isomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.CalabiYauHom
import Canon.Lemmas.Bicategory.MapDualPair
import Canon.Lemmas.Bicategory.TransportExists

/-!
# The evaluations of a fully dualizable object

An object of a monoidal bicategory is fully dualizable when the evaluation and the coevaluation of
one of its dual pairs have all adjoints. The evaluations of two dual pairs of an object differ by an
equivalence, so the choice of the dual pair does not matter.

* `FurtherTheorems.FrobeniusTheories.exists_hasAllAdjoints_iso_ev`
-/

universe w v u

open CategoryTheory Bicategory MonoidalBicategory

namespace FurtherTheorems.FrobeniusTheories

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

/-- The evaluation of every dual pair of a fully dualizable object is isomorphic to a 1-cell with
all adjoints. -/
theorem exists_hasAllAdjoints_iso_ev (P : M.DualPair) (h : M.IsFullyDualizableObject P.left) :
    ∃ f : M.tensorObj P.left P.right ⟶ M.tensorUnit.unit,
      HasAllAdjoints f ∧ Nonempty (f ≅ P.ev) := by
  obtain ⟨⟨L, R, ev, coev, c₁, c₂⟩, hL, hev, -⟩ := h
  dsimp only at hL hev
  subst hL
  let P' : M.DualPair := ⟨P.left, R, ev, coev, c₁, c₂⟩
  obtain ⟨g, ⟨e⟩⟩ := P'.exists_tensorHom_comp_ev_iso (IsEquivalence.id _) P.ev
  obtain ⟨g', ⟨e'⟩⟩ := P.exists_tensorHom_comp_ev_iso (IsEquivalence.id _) P'.ev
  obtain ⟨a⟩ := P.nonempty_comp_iso_id P' (λ_ (𝟙 P.left)).symm e e'
  obtain ⟨b⟩ := P'.nonempty_comp_iso_id P (λ_ (𝟙 P.left)).symm e' e
  obtain ⟨d, hd⟩ := (isEquivalence_iff_exists_equivalence _).1
    (M.isEquivalence_tensorHom (IsEquivalence.id P.left) ⟨g', ⟨a.symm⟩, ⟨b⟩⟩)
  exact ⟨_, (hd ▸ HasAllAdjoints.hom d).comp hev, ⟨e⟩⟩

end FurtherTheorems.FrobeniusTheories
