import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Pairings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# The stalks of the dual complex near a general point

Near a general point outside an open substack `U`, the dual of a uniform sheaf without stalks on `U`
has stalks in one degree only. So the eigenvalues on the stalks of the dual of a complex are those
of the stalks of its cohomology sheaves.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.HasDualStalks F E U c`: the property of uniform sheaves.
* `FurtherNotions.WebsterWilliamson.HasDualStalks.exists_isKilledBy`: its consequence for complexes.
-/

open CategoryTheory DerivedCategory Idempotents Limits Opposite WebsterWilliamson
open QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (F E) in
/-- Near a general point outside `U`, the dual of a uniform sheaf without stalks on `U` has stalks
in degree `2 * c` only, with the eigenvalues that are dual to those of the sheaf. -/
structure HasDualStalks (U : OpenPart S) (c : ℕ) : Prop where
  exists_openPart (W : WeilSystem S F (IntegerRing E)) : uniformSystem S F _ W →
    (∀ P : GeometricPoint S F, IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj W)) →
    (∀ P : GeometricPoint S F, P.point ∈ U.1 F → ∀ m, IsZero ((memberStalk P.toPoint m).obj W)) →
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∉ U.1 F →
      ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint),
        (∀ n ≠ 2 * (c : ℤ), IsZero ((dualStalk φ n).obj (op ((Plus.singleFunctor _ 0).obj W)))) ∧
        (∀ B : Set (AlgebraicClosure ℚ_[ℓ]), HasEigenvaluesIn B ((extendRep _ _ _).obj
            ((systemStalk φ ⋙ productRep _).obj W)) →
          IsKilledBy {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ c}
            ((dualStalk φ (2 * c)).obj (op ((Plus.singleFunctor _ 0).obj W)))) ∧
        ∀ e : ℤ, IsDualAt (K := AlgebraicClosure ℚ_[ℓ]) ((Nat.card k ^ s : ℕ) ^ c)
          (largeDual E φ (2 * c - e)) (largeCohomology φ e) ((ScalarExtension.of _ _ _ ⋙
            toKaroubi _).obj (((Plus.singleFunctor _ 0).obj W)⟦-e⟧))

section Functors

variable {P : (lisseEtaleTopology S F).Point} {s : ℕ} (φ : frobeniusPoint^[s] P ≅ P)

instance (n : ℤ) :
    (dualStalk φ n : (Plus (WeilSystem S F (IntegerRing E)))ᵒᵖ ⥤ _).rightOp.IsHomological := by
  have := flat_algebraicClosure (E := E)
  exact isHomological_comp (Weil.dualHomology S F (IntegerRing E) ℓ n).rightOp
    ((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).op fun X hX ↦
      (exact_map_extendRep _ (exact_map_productRep φ X.unop hX.unop)).op

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The stalks of the dual of a shift. -/
theorem nonempty_shift_dualStalk_iso {a b j : ℤ} (h : b + a = j) :
    Nonempty ((shiftFunctor _ a).op ⋙ dualStalk (E := E) φ j ≅ dualStalk φ b) := by
  obtain ⟨i⟩ := Weil.nonempty_shift_dualHomology_iso (S := S) (F := F) (R := IntegerRing E)
    (ℓ := ℓ) h
  exact ⟨Functor.isoWhiskerRight i ((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _)⟩

end Functors

/-- Near a general point outside `U`, the eigenvalues on the stalks of the dual of a complex without
stalks on `U` are those of the stalks of its cohomology sheaves. -/
theorem HasDualStalks.exists_isKilledBy {U : OpenPart S} {c : ℕ} (h : HasDualStalks F E U c)
    (hU : Adic.IsIrreducibleComplement U) {M : Plus (WeilSystem S F (IntegerRing E))} {b : ℤ}
    (hb : M.IsLE b) (hM : ∀ j, uniformSystem S F _ ((Plus.homologyFunctor _ j).obj M))
    (hM' : ∀ (j : ℤ) (P : GeometricPoint S F), IsNearlyAdic (ℓ : IntegerRing E)
      ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj M)))
    (h₀ : ∀ (j : ℤ) (P : GeometricPoint S F), P.point ∈ U.1 F → ∀ m,
      IsZero ((memberStalk P.toPoint m).obj ((Plus.homologyFunctor _ j).obj M))) :
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∉ U.1 F →
      ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (n : ℤ)
        {B : Set (AlgebraicClosure ℚ_[ℓ])},
        HasEigenvaluesIn B ((extendRep _ (AlgebraicClosure ℚ_[ℓ]) _).obj
          ((systemStalk φ ⋙ productRep _).obj ((Plus.homologyFunctor _ (2 * c - n)).obj M))) →
        IsKilledBy {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ c}
          ((dualStalk φ n).obj (op M)) := by
  obtain ⟨a, ha⟩ := M.property
  have ha : M.IsGE a := (M.isGE_ι_obj_iff a).1 ha
  choose V hV hV' using fun j ↦ h.exists_openPart _ (hM j) (hM' j) (h₀ j)
  obtain ⟨V', h₁, h₂⟩ := exists_forall_le_of_isIrreducibleComplement hU
    ((Set.finite_Icc a b).image V) (Set.forall_mem_image.2 fun j _ ↦ hV j)
  refine ⟨V', h₁, fun P hP hP' s φ n B hB ↦ ?_⟩
  have key (j : ℤ) : IsZero ((Plus.homologyFunctor _ j).obj M) ∨ P.point ∈ (V j).1 F := by
    obtain hj | hj := lt_or_ge j a
    · exact .inl (Plus.isZero_homology_of_isGE M a j hj)
    obtain hj' | hj' := lt_or_ge b j
    · exact .inl (Plus.isZero_homology_of_isLE M b j hj')
    · exact .inr (h₂ _ ⟨j, ⟨hj, hj'⟩, rfl⟩ _ _ _ hP)
  have hs (K : Plus (WeilSystem S F (IntegerRing E))) (i j : ℤ) (h : j + -i = n) :
      Nonempty ((dualStalk φ n).obj (op (K⟦-i⟧)) ≅ (dualStalk φ j).obj (op K)) :=
    (nonempty_shift_dualStalk_iso φ h).map fun e ↦ e.app (op K)
  have hK (j i : ℤ) (hi : i ≠ 2 * c - n) : IsZero ((dualStalk φ n).rightOp.obj
      (((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ j).obj M))⟦-i⟧)) := by
    refine IsZero.op ?_
    obtain hj | hj := key j
    · exact (dualStalk φ n).map_isZero (((shiftFunctor _ (-i)).map_isZero
        ((Plus.singleFunctor _ 0).map_isZero hj)).op)
    · exact ((hV' j P hj hP' φ).1 (n + i) (by omega)).of_iso (hs _ i (n + i) (by omega)).some
  obtain ⟨e⟩ := nonempty_obj_iso_single (dualStalk φ n).rightOp hK hb
  obtain ⟨e'⟩ := hs ((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ (2 * c - n)).obj M))
    (2 * c - n) (2 * c) (by omega)
  refine (IsKilledBy _).prop_of_retract (.ofIso (e.unop.symm ≪≫ e')) ?_
  obtain h | h := key (2 * c - n)
  · exact .of_isZero ((dualStalk φ _).map_isZero ((Plus.singleFunctor _ 0).map_isZero h).op)
  · exact (hV' _ P h hP' φ).2.1 B hB

end FurtherNotions.WebsterWilliamson
