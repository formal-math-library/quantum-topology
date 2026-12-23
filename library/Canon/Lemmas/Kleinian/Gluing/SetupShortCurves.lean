/-
The short curves of one step for the curve model of a setting.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupCusp
import Canon.Lemmas.Kleinian.Gluing.SetupLifts
import Canon.Lemmas.Kleinian.Gluing.SetupStepPlane

/-!
# The short curves of the curve model

For the curve model of a setting, homomorphisms `r` of its groups of matrices that follow the
deformations at each point give the torsion-free groups over the deformed groups, the lifts of the
liftable elements and the bound on the index; the deep cusps carry little mass and the plane
pictures exist.  So one step of little loss has, below all but little of the mass, curves as short
as one likes, once the surfaces and the tiles have bounded area.

## Main results

* `Kleinian.Gluing.Setup.IsLiftFamily.injective_of_conjugates`: such an `r` is injective.
* `Kleinian.Gluing.Setup.IsNormalisation.exists_short_curveModel`: the short curves.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Teichmueller Kleinian.Skinning
open scoped ENNReal UpperHalfPlane MatrixGroups OnePoint

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- A homomorphism of the matrices of a lift family that follows a deformation is injective. -/
theorem IsLiftFamily.injective_of_conjugates {K : I → Subgroup SL(2, ℂ)} (hK : S.IsLiftFamily K)
    {i : I} {z : Deformation (S.frame i)} {r : K i →* SL(2, ℂ)}
    (hr : ∀ a : K i, Conjugates z.map
      ((a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (r a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) : Injective r := fun a b e =>
  hK.injective_coe i ((hr a).symm.unique (by rw [e]; exact (hr b).symm))

namespace IsNormalisation

variable {ℋ : GluingData I J} {n : I → SL(2, ℂ)} {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}
  {K : I → Subgroup SL(2, ℂ)} [Fintype I] [Fintype J] [∀ i, Countable (S.frame i).group]
  [MeasurableSpace J] [MeasurableSingletonClass J] (hS : S.IsValid)
  (hN : S.IsNormalisation ℋ n Φ) (hop : ∀ i, ℋ.G i ≤ orientationPreserving)
  (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))) (hK : S.IsLiftFamily K)
  (hdisc : ∀ i, DiscreteTopology (S.frame i).group)

attribute [local instance] Deformation.countable_deformedGroup

/-- **The short curves of one step for the curve model.**  Let the homomorphisms `r` follow the
deformations, with discrete torsion-free ranges normal in the matrices over the deformed groups,
in which the stabiliser of a disc is never all in that of another translate, and let the surfaces
and the tiles have area at most `A`.  Then below all but little of the mass of a step of little
loss some curve as short as one likes passes at bounded distance. -/
theorem exists_short_curveModel {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hΦ : (curveModel hS hN hop hQ hK).IsValid A)
    (hlox : ∀ w j (g : (curveModel hS hN hop hQ hK).sub j),
      (∃ e > 0, ∀ v, e ≤ dist v ((curveModel hS hN hop hQ hK).act w j g v)) →
        IsLoxodromic (g : UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (htile : ∀ (w : ∀ i, Space (S.frame i)) (j : J), volume ((fun τ : ℍ =>
      (discChart hS hQ j (w (S.piece j)).rep).toFun τ) ⁻¹' discTile hS hQ hdisc w j) ≤ A)
    (r : (∀ i, Space (S.frame i)) → ∀ i, K i →* SL(2, ℂ))
    (hr : ∀ w i (a : K i), Conjugates (w i).rep.map
      ((a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (r w i a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
    (hΓdisc : ∀ w i, DiscreteTopology (r w i).range)
    (hΓtf : ∀ w i, ∀ g ∈ (r w i).range, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1)
    (hnormal : ∀ w i (m : SL(2, ℂ)),
      (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (w i).rep.deformedGroup →
        ∀ g ∈ (r w i).range, m * g * m⁻¹ ∈ (r w i).range)
    (hout : ∀ w j k (b : (w (S.piece j)).rep.deformedGroup), S.piece k = S.piece j →
      (∃ u ∈ (w (S.piece j)).rep.domain \ S.discImage j (w (S.piece j)).rep,
        planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u ∈
          S.discImage k (w (S.piece j)).rep) →
      ∃ a ∈ stabiliserLift (w (S.piece j)).rep (r w (S.piece j)).range j,
        (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out * a *
          (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out⁻¹ ∉
            stabiliserLift (w (S.piece j)).rep (r w (S.piece j)).range k) :
    ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ ε > 0, ∃ R : ℝ, ∃ η > 0,
      ∀ w (φ : Differentials hS hQ hdisc (gluingMap hS w)), dist w (gluingMap hS w) ≤ D →
        ‖φ‖ ≤ 1 → ‖φ‖ - ‖gluingOperator w φ‖ < η →
        ∃ B, pointMass hS hQ hdisc (gluingMap hS w) φ B ≤ ENNReal.ofReal κ ∧
          ∀ q ∉ B, ∃ c, (curveModel hS hN hop hQ hK).length w c < ε ∧
            (curveModel hS hN hop hQ hK).Near w R (pointDescent hS hQ hdisc w q) c := by
  classical
  set R₀ : I → Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun i =>
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (K i).subtype).range
  set N := Finset.univ.sup fun i => (R₀ i).relIndex (S.frame i).group
  have hindex : ∀ w j, ((((r w (S.piece j)).range).map
      (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))).comap
        ((w (S.piece j)).rep.deformedGroup.subtype.comp
          (S.discGroup j (w (S.piece j)).rep).subtype)).index ∈ Set.Icc 1 N := fun w j => by
    refine Icc_subset_Icc le_rfl (Finset.le_sup (f := fun i => (R₀ i).relIndex (S.frame i).group)
      (Finset.mem_univ (S.piece j)))
      (index_deformed_le hS (w (S.piece j)).rep (R := R₀ (S.piece j))
        (hK.relIndex_ne_zero _) ?_)
    rintro _ ⟨a, rfl⟩ b hab
    exact ⟨r w _ a, ⟨a, rfl⟩, (hr w _ a).unique hab⟩
  set L : (∀ i, Space (S.frame i)) → ∀ j, (curveModel hS hN hop hQ hK).sub j →* SL(2, ℂ) :=
    fun w j => (r w (S.piece j)).comp (liftHom hS hN hop hK j)
  have hLinj : ∀ w j, Injective (L w j) := fun w j =>
    (hK.injective_of_conjugates (hr w (S.piece j))).comp (liftHom_injective hS hN hop hK j)
  have hLrange : ∀ w j, (L w j).range =
      stabiliserLift (w (S.piece j)).rep (r w (S.piece j)).range j := fun w j =>
    range_comp_liftHom hS hN hop hK (hr w (S.piece j))
  have hLh : ∀ w j (g : (curveModel hS hN hop hQ hK).sub j) (v : ℍ),
      moebiusMap (L w j g) ((discChart hS hQ j (w (S.piece j)).rep).toFun v) =
        (discChart hS hQ j (w (S.piece j)).rep).toFun
          ((curveModel hS hN hop hQ hK).act w j g v : ℍ) := fun w j g v =>
    moebiusMap_comp_liftHom hS hN hop hQ hK (hr w (S.piece j)) g v
  exact exists_short_setup hΦ hA hlox
    (exists_deepPoints_le (fun w i => (r w i).range) hΓtf hindex L hLinj hLrange hLh)
    (fun w i => (r w i).range) hΓdisc hΓtf
    (fun w i _ ⟨a, ha⟩ => ha ▸ ⟨_, hK.mem i _ a.2, hr w i a⟩)
    hnormal hindex L hLinj hLrange hLh hout
    fun w φ j η hφ hη => exists_stepPlane hS hQ hdisc w φ j (htile (gluingMap hS w) j) hφ hη

end IsNormalisation

end Kleinian.Gluing.Setup
