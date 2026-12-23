/-
Complete defining systems of a homology cylinder descend to the closure.
-/
import Canon.Lemmas.AlgebraicTopology.MasseyTransportSystem
import Canon.Lemmas.HomologyCylinder.ClosureDescent
import Canon.Lemmas.HomologyCylinder.MasseyDetermined

/-!
# Systems on the closure from systems on the cylinder

In level `k` a complete system of length at most `k` on the cylinder takes the same values on the
two images of every loop of the surface, so its path transport descends: the closure has a
complete system with the same values on the loops of the surface.  In particular the sums of cup
products that lead to it are exact, without duality.

## Main results

* `HomologyCylinder.exists_isSystem_closure`
-/

open CategoryTheory AlgebraicTopology TopManifold Set
open AlgebraicTopology.Massey (IsSystem)

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} {M : HomologyCylinder S}

/-- **Systems descend.**  In level `k` the closure has, for every complete system of length
`n ≤ k` on the cylinder, a complete system with the same values on the loops of the surface. -/
theorem exists_isSystem_closure {n k : ℕ} (hM : M.InJohnsonTerm (k + 1)) (hn : n ≤ k)
    {A : ℕ → ℕ → singularCochain M.carrier ℤ 1} (hA : IsSystem n n A) :
    ∃ B : ℕ → ℕ → singularCochain M.Closure ℤ 1, IsSystem n n B ∧
      ∀ (γ : Path S.basepoint S.basepoint) (i j : ℕ), i < j → j ≤ n →
        singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) (B i j) (Hurewicz.pathSimplex γ) =
          singularCochainMap ℤ ℤ 1 M.plus (A i j) (Hurewicz.pathSimplex γ) := by
  have := M.pathConnectedSpace_carrier
  obtain ⟨σ, hσ⟩ := Massey.exists_pathTransport hA (M.plus S.basepoint)
  obtain ⟨τ, hτ⟩ := M.exists_pathTransport_closure σ fun γ => by
    rw [← σ.map_cast (γ.map M.minus.continuous) M.plus_basepoint M.plus_basepoint]
    refine Subtype.ext (Units.ext ((hσ _).trans ?_))
    rw [hσ]
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [Massey.matrix_apply_of_lt hij, Massey.matrix_apply_of_lt hij,
        Hurewicz.pathSimplex_map_cast M.minus M.plus_basepoint γ,
        show γ.map M.plus.continuous = (γ.map M.plus.continuous).cast rfl rfl from rfl,
        Hurewicz.pathSimplex_map_cast M.plus rfl γ]
      exact congrArg Neg.neg (plus_apply_eq_minus_apply hA γ γ
        (DFunLike.congr_fun (Group.map_lowerCentralQuotient_eq_of_le hn hM) _) hij
        (Nat.lt_succ_iff.1 j.isLt))
    · rw [Massey.matrix_apply_self, Massey.matrix_apply_self]
    · rw [Massey.matrix_apply_of_gt hij, Massey.matrix_apply_of_gt hij]
  obtain ⟨B, hB, hBτ⟩ := Massey.exists_isSystem_of_pathTransport τ
  refine ⟨B, hB, fun γ i j hij hj => ?_⟩
  have h1 := Hurewicz.pathSimplex_map_cast (M.toClosure.comp M.plus) rfl γ
  have h2 := Hurewicz.pathSimplex_map_cast M.plus rfl γ
  change B i j _ = A i j _
  rw [← h1, ← h2, Path.cast_rfl_rfl, Path.cast_rfl_rfl, hBτ _ i j hij hj, hτ, hσ,
    Massey.matrix_apply_of_lt (show (⟨i, _⟩ : Fin (n + 1)) < ⟨j, _⟩ from hij), neg_neg]

end HomologyCylinder

end
