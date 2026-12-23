import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.Links2.SegalSpace.ChainRecursion

/-!
# The Segal map for two arrows

The Segal map for two arrows of a simplicial space is a weak equivalence when a triangle is, up to
homotopy, the same as two composable edges. This condition does not change when the simplicial space
is replaced by a weakly equivalent one.

## Main results

* `Published2.isWeakEquivalence_segalMap_one_iff`: the condition for Kan levels.
* `Published2.exists_segalMap_one_iff`: the condition for every simplicial space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2

variable {X : SimplicialObject SSet.{u}}

/-- The Segal map for two arrows of a simplicial space with Kan levels is a weak equivalence exactly
when the faces of a triangle make `X₂` the homotopy fibre product of two copies of `X₁`. -/
theorem isWeakEquivalence_segalMap_one_iff (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    IsWeakEquivalence (segalMap X 1) ↔
      IsHomotopyPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) (X.δ (0 : Fin 2))
        (X.δ (1 : Fin 2)) := by
  have := hX
  have hX' := isIso_segalMap_zero X
  have e₁ : SimplexCategory.subinterval (n := 0 + 1 + 1) 0 (0 + 1) (by omega) =
      SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have e₂ : SimplexCategory.subinterval (n := 0 + 1 + 1) (0 + 1) 1 le_rfl =
      SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  have w : X.δ (2 : Fin 3) ≫ X.δ (0 : Fin 2) = X.δ (0 : Fin 3) ≫ X.δ (1 : Fin 2) :=
    SimplicialObject.δ_comp_δ (i := 0) (j := 1) X (by decide)
  obtain ⟨e, -, he⟩ := chainSpace.exists_iso_succ (X := X) (m := 0) (t := X.δ 0) (s := 𝟙 _)
    (asIso (segalMap X 0)) ((congrArg (· ≫ X.δ 0) (segalMap_zero_last X)).trans
      (Category.id_comp _)) (Category.id_comp _) rfl rfl (by
        rw [Category.comp_id, e₁, e₂]
        exact w)
  have h : hoPullback.lift w ≫ e.hom = segalMap X 1 := by
    refine Eq.trans (congrArg (· ≫ e.hom) (hoPullback.lift_congr _ ?_ ?_)) he
    · rw [Category.comp_id, e₁]
      rfl
    · rw [e₂]
      rfl
  rw [isHomotopyPullback_iff w, ← h]
  exact ⟨.of_comp_right (isWeakEquivalence_of_isIso _),
    fun h ↦ h.comp (isWeakEquivalence_of_isIso _)⟩

variable (X) in
/-- A simplicial space is weakly equivalent to one with Kan levels whose Segal map for two arrows is
a weak equivalence exactly when the faces of a triangle make `X₂` the homotopy fibre product of two
copies of `X₁`. -/
theorem exists_segalMap_one_iff : (∃ (Y : SimplicialObject SSet.{u}) (f : X ⟶ Y),
    (∀ k, SSet.KanComplex (Y.obj k)) ∧ (∀ k, IsWeakEquivalence (f.app k)) ∧
      IsWeakEquivalence (segalMap Y 1)) ↔
    IsHomotopyPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) := by
  have w : ∀ Z : SimplicialObject SSet.{u},
      Z.δ (2 : Fin 3) ≫ Z.δ (0 : Fin 2) = Z.δ (0 : Fin 3) ≫ Z.δ (1 : Fin 2) :=
    fun Z ↦ SimplicialObject.δ_comp_δ (i := 0) (j := 1) Z (by decide)
  have key : ∀ {Y : SimplicialObject SSet.{u}} (f : X ⟶ Y), (∀ k, IsWeakEquivalence (f.app k)) →
      (IsHomotopyPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) ↔
        IsHomotopyPullback (Y.δ (2 : Fin 3)) (Y.δ (0 : Fin 3)) (Y.δ (0 : Fin 2))
          (Y.δ (1 : Fin 2))) := fun f hf ↦
    isHomotopyPullback_iff_of_isWeakEquivalence (hf (op ⦋2⦌)) (hf (op ⦋1⦌)) (hf (op ⦋1⦌))
      (hf (op ⦋0⦌)) (f.naturality _) (f.naturality _) (f.naturality _) (f.naturality _) (w X) (w _)
  constructor
  · rintro ⟨Y, f, hY, hf, h⟩
    exact (key f hf).2 ((isWeakEquivalence_segalMap_one_iff hY).1 h)
  · intro h
    obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
    exact ⟨X ⋙ R, Functor.whiskerLeft X η, fun k ↦ hR _, fun k ↦ hη _,
      (isWeakEquivalence_segalMap_one_iff fun k ↦ hR _).2
        ((key (Functor.whiskerLeft X η) fun k ↦ hη _).1 h)⟩

end Published2
