import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Left fibrations over a coCartesian fibration

Let `q : M ⟶ T` be a coCartesian fibration and `i : A ⟶ M` a left fibration.  Then `i ≫ q` is a
coCartesian fibration, and its coCartesian edges are those that `i` carries to `q`-coCartesian ones.

## Main results

* `InfinityCat.LinearFunctors.isCoCartesianFibration_comp_leftFibrations`
* `InfinityCat.LinearFunctors.isCoCartesianEdge_comp_leftFibrations_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.LinearFunctors

variable {A M T : SSet.{u}} {i : A ⟶ M} {q : M ⟶ T}

/-- An edge of a left fibration over a coCartesian edge is coCartesian over the base. -/
theorem isCoCartesianEdge_comp_of_leftFibrations (hi : leftFibrations i) {e : A _⦋1⦌}
    (he : IsCoCartesianEdge q (i.app _ e)) : IsCoCartesianEdge (i ≫ q) e :=
  (CatTransfer.isCoCartesianEdge_of_leftFibrations hi e).comp_of_app he

/-- An edge of the base has a lift over a coCartesian edge. -/
theorem exists_lift_of_leftFibrations (hi : leftFibrations i) (hq : IsCoCartesianFibration q)
    (x : A _⦋0⦌) (f : T _⦋1⦌) (hf : T.δ 1 f = (i ≫ q).app _ x) :
    ∃ e : A _⦋1⦌, A.δ 1 e = x ∧ (i ≫ q).app _ e = f ∧ IsCoCartesianEdge q (i.app _ e) := by
  obtain ⟨e, he, hef, hce⟩ := hq.2 (i.app _ x) f hf
  obtain ⟨e', he', hie, -⟩ := hi.isCoCartesianFibration.2 x e he
  exact ⟨e', he', (congrArg (q.app _) hie).trans hef, hie.symm ▸ hce⟩

/-- A left fibration followed by a coCartesian fibration is one. -/
theorem isCoCartesianFibration_comp_leftFibrations (hq : IsCoCartesianFibration q)
    (hi : leftFibrations i) : IsCoCartesianFibration (i ≫ q) :=
  ⟨⟨innerFibrations.comp_mem _ _ hi.isCoCartesianFibration.1.mem hq.1.mem⟩, fun x f hf => by
    obtain ⟨e, he, hef, hce⟩ := exists_lift_of_leftFibrations hi hq x f hf
    exact ⟨e, he, hef, isCoCartesianEdge_comp_of_leftFibrations hi hce⟩⟩

/-- Its coCartesian edges are those over coCartesian edges. -/
theorem isCoCartesianEdge_comp_leftFibrations_iff [Quasicategory T] (hi : leftFibrations i)
    (hq : IsCoCartesianFibration q) (e : A _⦋1⦌) :
    IsCoCartesianEdge (i ≫ q) e ↔ IsCoCartesianEdge q (i.app _ e) := by
  refine ⟨fun he => ?_, isCoCartesianEdge_comp_of_leftFibrations hi⟩
  have hp := isCoCartesianFibration_comp_leftFibrations hq hi
  have := hq.1
  have := hp.1
  obtain ⟨e₀, hsrc, he₀, hce⟩ := exists_lift_of_leftFibrations hi hq (A.δ 1 e) ((i ≫ q).app _ e)
    (δ_naturality_apply (i ≫ q) 1 _).symm
  obtain ⟨σ, h₂, h₁, hσ⟩ :=
    (isCoCartesianEdge_comp_of_leftFibrations hi hce).exists_two_simplex e hsrc.symm
      (T.σ 1 ((i ≫ q).app _ e₀)) (δ_comp_σ_succ_apply (i := 1) _)
      ((δ_comp_σ_self_apply (i := 1) _).trans he₀)
  have hr : IsCoCartesianEdge (i ≫ q) (A.δ 0 σ) := Straightening.isCoCartesianEdge_second hp σ
    (h₂.symm ▸ isCoCartesianEdge_comp_of_leftFibrations hi hce) (h₁.symm ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := T.δ 0 ((i ≫ q).app _ e₀)) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)
  have key := IsCoCartesianEdge.long_of_triangle hq.1 (i.app _ σ)
    (by rw [← δ_naturality_apply, h₂]; exact hce)
    (isCoCartesianEdge_of_invStruct q ⟨(I.map i).ofEq (δ_naturality_apply i 0 σ)⟩)
  rwa [← δ_naturality_apply, h₁] at key

end InfinityCat.LinearFunctors
