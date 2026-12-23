import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FullSubfamily

/-!
# CoCartesian edges of a full part

An edge that is coCartesian for a full part of an inner fibration is coCartesian as soon as some
coCartesian edge over the same edge and out of the same vertex ends in the part.

## Main results

* `InfinityCat.isCoCartesianEdge_of_fullPart`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {X B : SSet.{u}} {q : X ⟶ B} {P : Set (X _⦋0⦌)}

/-- An edge that is coCartesian for a full part is coCartesian if a coCartesian edge over the same
edge and out of the same vertex ends in the part. -/
theorem isCoCartesianEdge_of_fullPart [Quasicategory B] (hq : InnerFibration q)
    {e : (fullSubcomplex X P : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge ((fullSubcomplex X P).ι ≫ q) e) {e₀ : X _⦋1⦌}
    (hsrc : X.δ 1 e₀ = X.δ 1 e.1) (he₀ : q.app _ e₀ = q.app _ e.1) (hce : IsCoCartesianEdge q e₀)
    (hmem : X.δ 0 e₀ ∈ P) : IsCoCartesianEdge q e.1 := by
  have hp : InnerFibration ((fullSubcomplex X P).ι ≫ q) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι P).mem hq.mem⟩
  let e' : (fullSubcomplex X P : SSet.{u}) _⦋1⦌ :=
    ⟨e₀, mem_fullSubcomplex_of_edge (Edge.mk' e₀) (hsrc ▸
      (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex X P : SSet.{u}).δ 1 e).2) hmem⟩
  have hce' := isCoCartesianEdge_fullSubcomplex_ι_comp q P e' hce
  obtain ⟨σ, h₂, h₁, hσ⟩ := hce'.exists_two_simplex
    e (Subtype.ext hsrc.symm) (B.σ 1 (q.app _ e₀)) (δ_comp_σ_succ_apply (i := 1) _)
    ((δ_comp_σ_self_apply (i := 1) _).trans he₀)
  have hr : IsCoCartesianEdge ((fullSubcomplex X P).ι ≫ q)
      ((fullSubcomplex X P : SSet.{u}).δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp σ (h₂.symm ▸ hce') (h₁.symm ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := B.δ 0 (q.app _ e₀)) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)
  rw [show e.1 = X.δ 1 σ.1 from (congrArg Subtype.val h₁).symm]
  refine IsCoCartesianEdge.long_of_triangle hq σ.1
    (by rw [show X.δ 2 σ.1 = e₀ from congrArg Subtype.val h₂]; exact hce) ?_
  exact isCoCartesianEdge_of_invStruct q ⟨(I.map (fullSubcomplex X P).ι).ofEq rfl⟩

end InfinityCat
