/-
The Alexander polynomials of a link in an oriented integral homology 3-sphere exist and are unique
up to units.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.FurtherTheorems.Torres.Homology
import Canon.Lemmas.FurtherTheorems.TorresFormula.AlexanderOrder

/-!
# Existence and uniqueness of Alexander polynomials

## Main results

* `FurtherTheorems.TorresFormula.exists_monoidHom_meridian`: the group of a link with `n` components
  maps onto `ℤⁿ` with kernel the commutator subgroup, the positive meridians going to the basis
  vectors.
* `FurtherTheorems.TorresFormula.exists_forall_isAlexanderPolynomial_iff`: every link has an
  Alexander polynomial, and the others are its products with units.
-/

open scoped Manifold ContDiff
open FundamentalGroup

namespace FurtherTheorems.TorresFormula

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- A positive meridian, read from any tube that preserves orientation, represents the meridian
curve of a given one. -/
theorem IsMeridian.representsLoop {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n}
    {T : Knot.Tube L} (hT : T.PreservesOrientation o) {i : Fin n} {x : L.complement}
    {g : FundamentalGroup L.complement x} (hg : IsMeridian o L i g) :
    RepresentsLoop g (Torres.meridianCurve T i) := by
  obtain ⟨T', hT', γ, rfl⟩ := hg
  obtain ⟨-, δ, hδ, -⟩ := T.exists_path_meridian_parallel T' hT hT' i (T.torusLoop i 1 0)
    (T.torusLoop i 0 1) (T'.torusLoop i 1 0) (T'.torusLoop i 0 1)
    (fun s => by simp [Knot.Tube.torusLoop]) (fun s => by simp [Knot.Tube.torusLoop])
    (fun s => by simp [Knot.Tube.torusLoop]) (fun s => by simp [Knot.Tube.torusLoop])
  refine (representsLoop_mulEquivOfPath_iff γ).2 ((representsLoop_mulEquivOfPath_iff δ).1 ?_)
  exact hδ ▸ Torres.representsLoop_meridianClass T i

/-- The group of a link with `n` components in an integral homology sphere maps onto `ℤⁿ` with
kernel the commutator subgroup, the positive meridians of the component `i` going to the basis
vector `i`. -/
theorem exists_monoidHom_meridian (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) (x : L.complement) :
    ∃ ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ),
      Function.Surjective ψ ∧ ψ.ker = commutator (FundamentalGroup L.complement x) ∧
        ∀ (i : Fin n) (g : FundamentalGroup L.complement x), IsMeridian o L i g →
          ψ g = Multiplicative.ofAdd (Pi.single i 1) := by
  have := hM.2.2.1
  obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L o
  obtain ⟨ψ, hψ, hker, hmer⟩ := Torres.exists_monoidHom_meridianCurve hM o T x
  exact ⟨ψ, hψ, hker, fun i g hg => hmer i g (hg.representsLoop hT)⟩

/-- Every link in an oriented integral homology sphere has an Alexander polynomial, and the others
are its products with units. -/
theorem exists_forall_isAlexanderPolynomial_iff
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M)
    (L : Knot.Link (𝓡 3) M n) : ∃ Δ, ∀ Δ', IsAlexanderPolynomial o L Δ' ↔ Associated Δ Δ' := by
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T, -⟩ := exists_tube_preservesOrientation L o
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨x⟩ := (inferInstance : Nonempty L.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := exists_monoidHom_meridian hM o L x
  have := AddMonoidAlgebra.isGCDMonoid_int_pi n
  obtain ⟨Δ, hΔ⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
    (M := Alexander.MultiModule ψ hψ)
  refine ⟨AddMonoidAlgebra.mapDomain (fun s => -s) Δ, fun Δ' => ?_⟩
  rw [isAlexanderPolynomial_iff_isOrder hM ψ hψ hker hmer, associated_mapDomain_neg_iff]
  exact hΔ.iff_associated

end FurtherTheorems.TorresFormula
