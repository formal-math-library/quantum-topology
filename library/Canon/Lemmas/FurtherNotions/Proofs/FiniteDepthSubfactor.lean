/-
Finite depth of a subfactor and of its planar algebra.
-/
import Canon.Lemmas.Checks.Proofs.SubfactorDepth
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.PlanarGraph
import Canon.Lemmas.FurtherNotions.FiniteDepth

/-!
# Finite depth of a subfactor, read on its planar algebra

A subfactor has finite depth when its principal graph, the graph of irreducible bimodules, is
finite.  The planar algebra of the subfactor has finite depth exactly then.

## Main results

* `FurtherNotions.FiniteDepth.hasFiniteDepth_iff_isFiniteDepth`: for the planar algebra with the algebras
  of the standard invariant.
* `FurtherNotions.FiniteDepth.hasFiniteDepth_iff_isFiniteDepth_of_tower`: for the planar algebra of a
  Jones tower.
-/

namespace FurtherNotions.FiniteDepth

open SharedLemmasB.LatticePrincipalGraph FurtherTheorems.IndexFour PlanarAlgebraB PlanarEmbedding
  ShadedPlanar Subfactor

universe u v

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **A subfactor has finite depth exactly when its planar algebra has**: the planar algebra whose
algebras are those of the standard invariant of the subfactor. -/
theorem hasFiniteDepth_iff_isFiniteDepth {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} {φ : ∀ k, P (false, k) →ₗ[ℂ] 𝔄} (h : IsSubfactor O δ)
    (hφ : IsRealization O L φ) (hL : IsStandardInvariant N M L.toCommutingSquareLattice) :
    O.HasFiniteDepth ↔ IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := by
  obtain ⟨e, -, -⟩ := hφ.exists_equiv_principalVertex h
  rw [hasFiniteDepth_iff_finite_vertices h, ← ChecksSubfactorDepth.hasFiniteDepth_iff_isFiniteDepth
    hL]
  exact e.finite_iff

/-- **A subfactor has finite depth exactly when its planar algebra has**: the planar algebra of a
Jones tower of the subfactor. -/
theorem hasFiniteDepth_iff_isFiniteDepth_of_tower {δ' : ℝ} {B : Type v} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    {Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl} (h : IsSubfactor O δ')
    (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ)
    (θ : ∀ k, (subfactorCalculus h).EndBox k ≃⋆ₐ[ℂ] relativeCommutant (T 0) (T k))
    (hθ : (subfactorCalculus h).presentation.IsPlanarHom Ψ fun k => (θ k).toAlgEquiv.toLinearMap) :
    O.HasFiniteDepth ↔ IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := by
  rw [hasFiniteDepth_iff_finite_vertices h]
  obtain ⟨hN, hM, hNM, hidx, -⟩ := (isPrincipalGraph_iff_isomorphic_operations h hΨ θ hθ
    ⟨(Operations.principalGraph h).1.adj, (Operations.principalGraph h).1.adj_comm,
      (Operations.principalGraph h).2⟩).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  constructor
  · intro
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin O.GraphVertex
    let Γ : PointedGraph (Fin n) :=
      { adj := fun i j => (Operations.principalGraph h).1.adj (e.symm i) (e.symm j)
        adj_comm := fun i j => (Operations.principalGraph h).1.adj_comm _ _
        base := e (Operations.principalGraph h).2 }
    have hΓ := (isPrincipalGraph_iff_isomorphic_operations h hΨ θ hθ Γ).2 ⟨e, rfl, fun v w => by
      show (Operations.principalGraph h).1.adj (e.symm (e v)) (e.symm (e w)) = _
      rw [e.symm_apply_apply, e.symm_apply_apply]⟩
    exact ⟨Fin n, inferInstance, Γ, hΓ.2.2.2.2⟩
  · rintro ⟨V, hV, Γ, hΓ⟩
    obtain ⟨e, -, -⟩ := (isPrincipalGraph_iff_isomorphic_operations h hΨ θ hθ Γ).1
      ⟨hN, hM, hNM, hidx, hΓ⟩
    exact Finite.of_equiv _ e.symm

end FurtherNotions.FiniteDepth
