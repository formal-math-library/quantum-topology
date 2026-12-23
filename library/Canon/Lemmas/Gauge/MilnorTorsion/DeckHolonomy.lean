/-
The holonomy representation on the group of the universal covering.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.Gauge.MilnorTorsion.CoverPotentials

/-!
# The holonomy on the group of the universal covering

A path transport of a space with values in a group gives a homomorphism on its fundamental group,
the inverse of the transport of a loop.  Read on the group of the universal covering, it sends `γ`
to the value at `γ e₀` of the potential on the covering.

## Main result

* `PathTransport.coverPotential_smul_eq`
-/

noncomputable section

namespace PathTransport

universe u v

variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X] {K : Type v} [Group K]
  {τ : PathTransport M K} {p : X → M} {Γ : Type*} [Group Γ] [MulAction Γ X]

/-- **The holonomy on the group of the universal covering.** -/
theorem coverPotential_smul_eq [SimplyConnectedSpace X] (hp : IsQuotientCoveringMap p Γ) {x₀ : M}
    (e₀ : p ⁻¹' {x₀}) {H : X → K} (h1 : H e₀ = 1)
    (hH : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp.continuous) = (H a)⁻¹ * H b) (γ : Γ) :
    ∃ c : Path x₀ x₀, (hp.deckEquiv e₀).symm γ =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))⁻¹ ∧ τ.toFun c = H (γ • e₀.1) := by
  obtain ⟨d⟩ := PathConnectedSpace.joined e₀.1 (γ • e₀.1)
  have he : p e₀.1 = x₀ := e₀.2
  have he' : p (γ • e₀.1) = x₀ := (hp.map_smul γ).trans he
  refine ⟨(d.map hp.continuous).cast he.symm he'.symm, ?_, ?_⟩
  · rw [MulEquiv.symm_apply_eq, map_inv, eq_inv_iff_mul_eq_one, mul_eq_one_iff_inv_eq, eq_comm,
      hp.deckEquiv_eq_iff, inv_inv]
    exact (hp.isCoveringMap.monodromy_mk_eq_of_lift _ e₀ d.continuous (fun _ => rfl) d.source).trans
      d.target
  · rw [map_cast, hH, h1, inv_one, one_mul]

end PathTransport
