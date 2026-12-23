import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.SSet.IsofibrationExamples
import Canon.Lemmas.SSet.UliftUniverse

/-!
# A split monomorphism over `⟨1⟩`

The self maps of the natural numbers, as a category with one object lying over `⟨1⟩`: the
successor has a left inverse and no inverse.  With the identities as weak equivalences all edges
of `W^⊗` are invertible, so the successor is not inverted; it would be if the comparison edge at
the target were not required to be coCartesian.

## Main results

* `FoundationalLemmas.LocalizationFibre.isInvertibleEdge_of_isTensorWeakEquivalence_selfMap`
* `FoundationalLemmas.LocalizationFibre.not_isInvertibleEdge_succEdge`
* `FoundationalLemmas.LocalizationFibre.exists_squares_succEdge_target`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- The self maps of the natural numbers, as a category with one object. -/
abbrev SelfMap : Type := SingleObj (Function.End ℕ)

/-- The nerve of the self maps of the natural numbers. -/
abbrev selfMapTotal : SSet.{0} := SSet.uliftFunctor.{0}.obj (nerve SelfMap)

/-- The nerve of the self maps, lying constantly over `⟨1⟩`. -/
abbrev selfMapProj : selfMapTotal ⟶ finPointedNerve.{0} :=
  SSet.uliftFunctor.{0}.map (nerveMap ((Functor.const SelfMap).obj (FinPointed.of 1)))

/-- The edge of a self map. -/
abbrev selfMapEdge (f : Function.End ℕ) : selfMapTotal _⦋1⦌ :=
  ULift.up (@ComposableArrows.mk₁ SelfMap _ (SingleObj.star _) (SingleObj.star _) f)

/-- The triangle of two self maps. -/
abbrev selfMapTriangle (f g : Function.End ℕ) : selfMapTotal _⦋2⦌ :=
  ULift.up (@ComposableArrows.mk₂ SelfMap _ (SingleObj.star _) (SingleObj.star _)
    (SingleObj.star _) f g)

/-- The faces of the triangle of two self maps. -/
theorem δ_selfMapTriangle (f g : Function.End ℕ) :
    selfMapTotal.δ 2 (selfMapTriangle f g) = selfMapEdge f ∧
      selfMapTotal.δ 0 (selfMapTriangle f g) = selfMapEdge g ∧
      selfMapTotal.δ 1 (selfMapTriangle f g) = selfMapEdge (g * f) :=
  ⟨congrArg ULift.up (nerve.δ₂_mk₂_eq _ _), congrArg ULift.up (nerve.δ₀_mk₂_eq _ _),
    congrArg ULift.up (nerve.δ₁_mk₂_eq _ _)⟩

/-- The edge of the successor. -/
abbrev succEdge : selfMapTotal _⦋1⦌ := selfMapEdge Nat.succ

/-- The class of the degenerate edges of the fibre. -/
def IsDegenerateEdge (w : (underlyingCategory selfMapProj) _⦋1⦌) : Prop :=
  ∃ x, w = (underlyingCategory selfMapProj).σ 0 x

/-- The self maps form an inner fibration over `N(Fin∗)`. -/
theorem innerFibrations_selfMapProj : innerFibrations selfMapProj :=
  (InfinityCat.quasicategory_iff_innerFibrations (ψ := Iso.refl selfMapTotal) (p := selfMapProj)
    (q := selfMapProj ≫ InfinityCat.nfinIso.inv) (by simp)).1 inferInstance

/-- Every simplex lies over the degenerate simplex at `⟨1⟩`. -/
theorem selfMapProj_app {n : ℕ} (s : selfMapTotal _⦋n⦌) :
    selfMapProj.app _ s =
      finPointedNerve.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (finStarVertex 1) :=
  ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp; rfl)

/-- The identities are degenerate. -/
theorem selfMapEdge_one :
    selfMapEdge 1 = selfMapTotal.σ 0 (ULift.up (ComposableArrows.mk₀ (SingleObj.star _))) :=
  congrArg ULift.up (nerve.σ₀_mk₀_eq (SingleObj.star (Function.End ℕ))).symm

/-- The identities are coCartesian. -/
theorem isCocartesianEdge_selfMapEdge_one : IsCocartesianEdge selfMapProj (selfMapEdge 1) := by
  have : Quasicategory finPointedNerve.{0} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  rw [selfMapEdge_one]
  exact (isCocartesianEdge_iff _ _).2
    (InfinityCat.isCoCartesianEdge_σ ⟨innerFibrations_selfMapProj⟩ _)

/-- All edges of `W^⊗` for the identities are invertible. -/
theorem isInvertibleEdge_of_isTensorWeakEquivalence_selfMap {e : selfMapTotal _⦋1⦌}
    (he : IsTensorWeakEquivalence selfMapProj IsDegenerateEdge e) :
    selfMapTotal.IsInvertibleEdge e := by
  have : Quasicategory selfMapTotal :=
    quasicategory_of_innerFibrations_finPointedNerve _ innerFibrations_selfMapProj
  have := quasicategory_underlying_of_innerFibrations (p := selfMapProj) innerFibrations_selfMapProj
  obtain ⟨e, rfl⟩ := exists_underlyingι_app_eq selfMapProj e (selfMapProj_app e)
  refine isInvertibleEdge_of_isTensorWeakEquivalence_underlyingι innerFibrations_selfMapProj
    (underlyingι selfMapProj) ?_ he
  rintro w ⟨x, rfl⟩
  rw [σ_naturality_apply]
  exact isInvertibleEdge_degenerateEdge _ _

/-- The successor is not invertible. -/
theorem not_isInvertibleEdge_succEdge : ¬ selfMapTotal.IsInvertibleEdge succEdge := by
  rintro ⟨I⟩
  let down : selfMapTotal ⟶ nerve SelfMap :=
    { app := fun _ => ↾ULift.down, naturality := fun _ _ _ => rfl }
  have h : IsIso ((Nat.succ : Function.End ℕ) :
      SingleObj.star (Function.End ℕ) ⟶ SingleObj.star (Function.End ℕ)) :=
    isIso_of_isInvertibleEdge_nerve_mk₁ _ ⟨(I.map down).ofEq rfl⟩
  obtain ⟨⟨g, -, hg⟩⟩ := h
  exact Nat.succ_ne_zero _ (congrFun hg 0)

/-- Were the comparison edge at the target not required to be coCartesian, the successor would
be a weak equivalence, through the predecessor. -/
theorem exists_squares_succEdge_target :
    selfMapProj.app _ succEdge = finStarEdge (𝟙 (FinPointed.of 1)) ∧ ∀ i : Fin 1,
      ∃ (c c' : selfMapTotal _⦋1⦌) (w : (underlyingCategory selfMapProj) _⦋1⦌)
        (σ σ' : selfMapTotal _⦋2⦌), IsCocartesianEdge selfMapProj c ∧
        selfMapProj.app _ c = finStarEdge (FinPointed.proj 1 i) ∧
        selfMapProj.app _ c' = finStarEdge (FinPointed.proj 1 i) ∧ IsDegenerateEdge w ∧
        selfMapTotal.δ 2 σ = succEdge ∧ selfMapTotal.δ 0 σ = c' ∧ selfMapTotal.δ 2 σ' = c ∧
        selfMapTotal.δ 0 σ' = (underlyingι selfMapProj).app _ w ∧
        selfMapTotal.δ 1 σ = selfMapTotal.δ 1 σ' := by
  refine ⟨(selfMapProj_app _).trans finStarEdge_id_one.symm, fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [proj_one_zero, finStarEdge_id_one]
  obtain ⟨x, hx⟩ := exists_underlyingι_app_eq selfMapProj _
    (selfMapProj_app (ULift.up (ComposableArrows.mk₀ (SingleObj.star (Function.End ℕ)))))
  refine ⟨selfMapEdge 1, selfMapEdge Nat.pred, (underlyingCategory selfMapProj).σ 0 x,
    selfMapTriangle Nat.succ Nat.pred, selfMapTriangle 1 1, isCocartesianEdge_selfMapEdge_one,
    selfMapProj_app _, selfMapProj_app _, ⟨x, rfl⟩, (δ_selfMapTriangle _ _).1,
    (δ_selfMapTriangle _ _).2.1, (δ_selfMapTriangle _ _).1, ?_, ?_⟩
  · rw [σ_naturality_apply, hx, ← selfMapEdge_one]
    exact (δ_selfMapTriangle _ _).2.1
  · exact (δ_selfMapTriangle _ _).2.2.trans
      ((congrArg selfMapEdge (funext fun n => rfl)).trans (δ_selfMapTriangle 1 1).2.2.symm)

end FoundationalLemmas.LocalizationFibre
