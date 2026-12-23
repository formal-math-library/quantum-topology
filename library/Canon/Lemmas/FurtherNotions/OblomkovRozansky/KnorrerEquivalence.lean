import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerContraction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.MapCone

/-!
# The Knörrer functor is an equivalence

A map of factorizations of the potential of `𝒳_2` is an isomorphism up to homotopy if the Knörrer
reduction makes it one: the reduction of its cone is the cone of its reduction, and a contraction of
this one gives a contraction of the cone.  So the Knörrer functor, whose composition with the
reduction is the identity, is an equivalence.

## Main results

* `FurtherNotions.OblomkovRozansky.isIso_of_knorrerReduction`: the Knörrer reduction reflects
  isomorphisms.
* `FurtherNotions.OblomkovRozansky.exists_equivalence_knorrerFunctor`: the Knörrer functor is an
  equivalence.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {X Y : MixedFactorization (configurationSpace n 2) (potential n)}

/-- A map from the fibre to the cone is a pair. -/
def fibreProd (f : X ⟶ Y) : fibreMaps n (mapCone f).carrier ≃ₗ[ℂ]
    fibreMaps n X.carrier × fibreMaps n Y.carrier where
  toLinearMap := (fibreMap (coneFst f)).prod (fibreMap (coneSnd f))
  invFun p := ⟨fun A => (p.1.1 A, p.2.1 A), mk_mem_regularMaps p.1.2 p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A map is an isomorphism up to homotopy if its Knörrer reduction is one. -/
theorem isIso_of_knorrerReduction (f : X ⟶ Y)
    (hf : IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map
      ((knorrerReduction n).map f))) :
    IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map f) := by
  have hε : (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) *
      (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  let C := knorrerReductionObj (mapCone f)
  let X' := (knorrerReduction n).obj X
  let Y' := (knorrerReduction n).obj Y
  have hd : ∀ r (u : C.carrier), fibreProd f (C.diff ∅ r u) = (X'.diff ∅ r (fibreProd f u).1,
      (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) •
        ((knorrerReduction n).map f).field ∅ r (X'.sign (fibreProd f u).1) +
          Y'.diff ∅ r (fibreProd f u).2) := fun r u => by
    have h : ∀ A : strictUpper n, (mapCone f).diff ∅ (slicePoint r A) (u.1 A) = _ := fun A =>
      diff_mapCone_empty f (slicePoint r A) (u.1 A)
    refine Prod.ext (Subtype.ext (funext fun A => congrArg Prod.fst (h A)))
      (Subtype.ext (funext fun A => (congrArg Prod.snd (h A)).trans (congrArg (· + _) ?_)))
    show _ = (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • f.field ∅ (slicePoint r A)
      ((-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • X.sign (coneFst f (u.1 A)))
    rw [map_smul, smul_smul, hε, one_smul]
  have hs : ∀ u : C.carrier, fibreProd f (C.sign u) =
      (-X'.sign (fibreProd f u).1, Y'.sign (fibreProd f u).2) := fun u => by
    refine Prod.ext (Subtype.ext (funext fun A => ?_)) rfl
    show (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • (-1 : ℂ) ^ 1 • X.sign (coneFst f (u.1 A)) =
      -((-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • X.sign (coneFst f (u.1 A)))
    rw [pow_one, neg_one_smul, smul_neg]
  have hr : ∀ s (u : C.carrier), fibreProd f (C.rep (strongIncl Unit n 2 s) u) =
      ((s.2.2.2 : ℂ) • X'.rep (strongIncl Unit n 2 s) (fibreProd f u).1,
        Y'.rep (strongIncl Unit n 2 s) (fibreProd f u).2) := fun s u => by
    refine Prod.ext (Subtype.ext (funext fun A => ?_)) rfl
    exact smul_comm (topCharacter n (strongIncl Unit n 2 s)) (s.2.2.2 : ℂ) _
  obtain ⟨h, hh, h0⟩ := exists_contracted_of_isIso hf (C := C) (fibreProd f) hε hd hs hr
  obtain ⟨K, hK, hK'⟩ := exists_contraction_of_knorrerReduction hh h0
  exact isIso_of_mapCone (potential_mem n) f hK hK'

instance : (knorrerReductionHomotopy n).ReflectsIsomorphisms where
  reflects := by
    rintro ⟨X⟩ ⟨Y⟩ f hf
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    exact isIso_of_knorrerReduction f hf

variable (n) in
/-- The Knörrer functor and the Knörrer reduction are inverse equivalences. -/
theorem exists_equivalence_knorrerFunctor :
    ∃ e : LargeHomotopyCategory (reducedSpace n) (fun r => -reducedPotential n r) (split := false) ≌
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false),
      e.functor = knorrerFunctor n ∧ e.inverse = knorrerReductionHomotopy n := by
  obtain ⟨adj⟩ := nonempty_knorrerAdjunction n
  have := isIso_unit_of_knorrerReduction adj
  have hc (X) : IsIso (adj.counit.app X) := by
    have h := adj.right_triangle_components X
    have : IsIso ((knorrerReductionHomotopy n).map (adj.counit.app X)) := by
      rw [← IsIso.inv_eq_of_hom_inv_id h]
      infer_instance
    exact isIso_of_reflects_iso _ (knorrerReductionHomotopy n)
  exact ⟨adj.toEquivalence, rfl, rfl⟩

end FurtherNotions.OblomkovRozansky

end
