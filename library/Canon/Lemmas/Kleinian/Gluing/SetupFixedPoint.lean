/-
The fixed point of the gluing map from the inputs of the contraction.
-/
import Canon.Lemmas.Kleinian.Gluing.GluingMap
import Canon.Lemmas.Kleinian.Gluing.TypicalChain

/-!
# The fixed point of the gluing map

The gluing map has the metric properties the fixed point theorem asks for, so the duality of
coefficients and differentials and the inputs of the chain argument give exactly one fixed point,
and that is a family glued from an equivalent one.

## Main results

* `Kleinian.Gluing.Setup.existsUnique_isFixedPt_gluingMap`: the fixed point.
* `Kleinian.Gluing.Setup.exists_isGlued_unique`: the glued deformations it gives.
-/

noncomputable section

open Filter Function MeasureTheory Set Topology
open Kleinian.Teichmueller

namespace Kleinian.Gluing.Setup

variable {I J : Type*} [Fintype I] [Finite J] {S : Setup I J}

omit [Fintype I] in
/-- **The unique fixed point as deformations.**  If the gluing map has exactly one fixed point,
some family is glued from an equivalent one, and every other such family is equivalent to it. -/
theorem exists_isGlued_unique (hS : S.IsValid) (h : ∃! w, IsFixedPt (gluingMap hS) w) :
    ∃ x z : ∀ i, Deformation (S.frame i), (∀ i, x i ≈ z i) ∧ S.IsGlued x z ∧
      ∀ x' z' : ∀ i, Deformation (S.frame i),
        (∀ i, x' i ≈ z' i) → S.IsGlued x' z' → ∀ i, x' i ≈ x i := by
  obtain ⟨w, hw, hu⟩ := h
  obtain ⟨x, z, hxz, hg, hx⟩ := exists_isGlued_of_isFixedPt hS hw
  refine ⟨x, z, hxz, hg, fun x' z' hxz' hg' i => Space.mk_eq_mk.1 ?_⟩
  rw [hx i, ← hu (fun i => Space.mk (x' i))
    ((gluingMap_mk hS hg').trans (funext fun i => (Space.mk_eq_mk.2 (hxz' i)).symm))]

/-- **The fixed point of the gluing map.**  The differentials `Q` with the operator `θ` transposed
to the map of the parameters, the measures `m` and descents `π` of the points, and the curves with
their lengths give the hypotheses of the contraction; the rest holds for the gluing map. -/
theorem existsUnique_isFixedPt_gluingMap (hS : S.IsValid)
    {Q : (∀ i, Space (S.frame i)) → Type*} [∀ w, NormedAddCommGroup (Q w)]
    [∀ w, NormedSpace ℂ (Q w)] {θ : ∀ w, Q (gluingMap hS w) →ₗ[ℂ] Q w}
    (pair : ∀ w : ∀ i, Space (S.frame i), (∀ i, coefficientSpace (w i).rep) → Q w → ℂ)
    {Pt : (∀ i, Space (S.frame i)) → Type*} [∀ w, MeasurableSpace (Pt w)]
    (m : ∀ w, Q w → Measure (Pt w)) (π : ∀ w, Pt (gluingMap hS w) → Pt w)
    {C : Type*} {ℓ : (∀ i, Space (S.frame i)) → C → ℝ} {near : ∀ w, ℝ → Pt w → C → Prop}
    {joined : C → C → Prop}
    (hθ : ∀ w φ, ‖θ w φ‖ ≤ ‖φ‖) (hmass : ∀ w φ, ENNReal.ofReal ‖φ‖ ≤ m w φ univ)
    (hdown : ∀ w φ A, m (gluingMap hS w) φ (π w ⁻¹' A) ≤
      m w (θ w φ) A + ENNReal.ofReal (‖φ‖ - ‖θ w φ‖))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {N : ℕ}
    (hℓ : ∀ w w' c, ℓ w' c ≤ Real.exp (2 * dist w w') * ℓ w c)
    (hfin : ∀ w, ∃ T : Finset C, T.card ≤ N ∧ ∀ c, ℓ w c < ε₀ → c ∈ T)
    (hshort : ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ ε > 0, ∃ R : ℝ, ∃ η > 0, ∀ w φ,
      dist w (gluingMap hS w) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖θ w φ‖ < η →
      ∃ B, m (gluingMap hS w) φ B ≤ ENNReal.ofReal κ ∧
        ∀ z ∉ B, ∃ c, ℓ w c < ε ∧ near w R (π w z) c)
    (hjoin : ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ R : ℝ, ∃ ε' > 0, ∃ η > 0, ∀ w φ,
      dist w (gluingMap hS w) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖θ w φ‖ < η →
      ∃ B, m (gluingMap hS w) φ B ≤ ENNReal.ofReal κ ∧
        ∀ z ∉ B, ∀ c, ℓ w c < ε' → near w R (π w z) c →
          ∃ c', joined c c' ∧ ℓ (gluingMap hS w) c' ≤ ℓ w c ∧ near (gluingMap hS w) R z c')
    (hacyclic : ∀ c, ¬ Relation.TransGen joined c c)
    (hpair : ∀ w ν φ, ‖pair w ν φ‖ ≤ ‖ν‖ * ‖φ‖)
    (hadj : ∀ w ν φ, pair (gluingMap hS w) (gluingCoefficient hS w ν) φ = pair w ν (θ w φ))
    (hdual : ∀ w : ∀ i, Space (S.frame i), ∀ η > (0 : ℝ),
      ∀ᶠ μ in 𝓝 (0 : ∀ i, coefficientSpace (w i).rep), ∀ b ≥ (0 : ℝ),
        (∀ φ, ‖pair w μ φ‖ ≤ b * ‖φ‖) →
        dist (fun i => param (w i).rep (μ i)) w ≤ b + η * ‖μ‖) :
    ∃! w, IsFixedPt (gluingMap hS) w :=
  existsUnique_isFixedPt_of_typical
    (V := fun w : ∀ i, Space (S.frame i) => ∀ i, coefficientSpace (w i).rep)
    m π (fun w ν i => param (w i).rep (ν i)) pair
    (gluingCoefficient hS) (lipschitzWith_gluingMap hS) hθ hmass hdown
    (fun v w _ hε => Space.exists_path_pi v w hε) hε₀ hℓ hfin hshort hjoin hacyclic hpair
    (norm_gluingCoefficient_le hS) hadj (gluingMap_param hS)
    (fun w _ hη => Space.eventually_exists_param_pi w hη) hdual

end Kleinian.Gluing.Setup
