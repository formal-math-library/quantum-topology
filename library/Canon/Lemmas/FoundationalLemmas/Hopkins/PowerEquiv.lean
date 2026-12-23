import Canon.AlgebraicTopology.Spectrum.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.SetTheory.Cardinal.Basic

/-!
# A universe is isometric to its powers

For `i ≥ 1` the `i`-th power of a universe `U` has a countable orthonormal basis, so it is
isometrically isomorphic to `U` (EKMM, Lemma I.5.4).
-/

universe u

open CategoryTheory CoordinateFree WithLp

noncomputable section

namespace FoundationalLemmas.Hopkins

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A universe has an orthonormal basis indexed by `ℕ`. -/
theorem exists_orthonormalBasis_nat [IsUniverse U] :
    ∃ b : Module.Basis ℕ ℝ U, Orthonormal ℝ b := by
  let c := Module.Free.chooseBasis ℝ U
  have hc : Cardinal.mk (Module.Free.ChooseBasisIndex ℝ U) = Cardinal.aleph0 :=
    c.mk_eq_rank''.trans IsUniverse.rank_eq_aleph0
  obtain ⟨hd⟩ := Cardinal.denumerable_iff.2 hc
  let b₀ : Module.Basis ℕ ℝ U := c.reindex (Denumerable.eqv _)
  have ho : Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ b₀) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal b₀.linearIndependent
  refine ⟨Module.Basis.mk ho.linearIndependent ?_, by rwa [Module.Basis.coe_mk]⟩
  rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
    b₀.span_eq]

/-- The orthonormal basis of `Uⁱ` formed from one of `U`. -/
theorem exists_orthonormalBasis_pi [IsUniverse U] (i : ℕ) (hi : 0 < i) :
    ∃ c : Module.Basis ℕ ℝ (PiLp 2 fun _ : Fin i => U), Orthonormal ℝ c := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_nat (U := U)
  let c : Module.Basis (Σ _ : Fin i, ℕ) ℝ (PiLp 2 fun _ : Fin i => U) :=
    (Pi.basis fun _ => b).map (WithLp.linearEquiv 2 ℝ (Fin i → U)).symm
  have hc : ∀ p, c p = toLp 2 (Pi.single p.1 (b p.2)) := fun p => by
    simp only [c, Module.Basis.map_apply, Pi.basis_apply]
    rfl
  have ho : Orthonormal ℝ c := by
    refine ⟨fun p => ?_, fun p q hpq => ?_⟩
    · rw [hc]
      exact (PiLp.norm_single 2 (fun _ : Fin i => U) p.1 (b p.2)).trans (hb.1 p.2)
    · dsimp only
      rw [hc, hc, PiLp.inner_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      change inner ℝ (Pi.single (M := fun _ : Fin i => U) p.1 (b p.2) l)
        (Pi.single (M := fun _ : Fin i => U) q.1 (b q.2) l) = 0
      by_cases hp : l = p.1
      · by_cases hq : l = q.1
        · subst hp
          rw [← hq, Pi.single_eq_same, Pi.single_eq_same]
          exact hb.2 fun h => hpq (Sigma.ext hq (heq_of_eq h))
        · rw [Pi.single_eq_of_ne hq, inner_zero_right]
      · rw [Pi.single_eq_of_ne hp, inner_zero_left]
  have : Nonempty (Fin i) := ⟨⟨0, hi⟩⟩
  obtain ⟨e⟩ : Nonempty ((Σ _ : Fin i, ℕ) ≃ ℕ) := nonempty_equiv_of_countable
  exact ⟨c.reindex e, by simpa [Module.Basis.coe_reindex] using ho.comp _ e.symm.injective⟩

/-- For `i ≥ 1`, a universe is isometrically isomorphic to its `i`-th power. -/
theorem nonempty_isometryEquiv_pi [IsUniverse U] (i : ℕ) (hi : 0 < i) :
    Nonempty ((PiLp 2 fun _ : Fin i => U) ≃ₗᵢ[ℝ] U) :=
  let ⟨_, hc⟩ := exists_orthonormalBasis_pi (U := U) i hi
  let ⟨_, hb⟩ := exists_orthonormalBasis_nat (U := U)
  ⟨hc.equiv hb (Equiv.refl ℕ)⟩

end FoundationalLemmas.Hopkins
