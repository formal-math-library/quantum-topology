/-
The gluing theorem for gluing data.
-/
import Canon.Lemmas.Kleinian.Gluing.OrientedGenerated
import Canon.Lemmas.Kleinian.Gluing.SetupArea
import Canon.Lemmas.Kleinian.Gluing.SetupContraction
import Canon.Lemmas.Kleinian.Gluing.SetupGroups
import Canon.Lemmas.Kleinian.Gluing.SetupJoin
import Canon.Lemmas.Kleinian.Gluing.SetupShortCurves
import Canon.Lemmas.Kleinian.Gluing.SolutionExists
import Canon.Lemmas.Kleinian.Gluing.HyperbolicLoxodromic

/-!
# The gluing theorem

Valid atoroidal gluing data with finitely many finitely generated groups have a solution: on the
setting of the oriented data the stabilisers of the discs form a valid curve model of bounded area,
one step of little loss has short curves at most points and these are joined to curves one step up,
while no chain of joined curves closes up; so the gluing map has one fixed point, and this gives
the solution, each of its homeomorphisms joined to the identity through deformations.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.existsUnique_isFixedPt`: the fixed point.
* `Kleinian.Gluing.GluingData.IsValid.exists_solution`: the solution.
-/

noncomputable section

open Function Hyperbolic MeasureTheory Set Topology
open Kleinian.Deformation Kleinian.Teichmueller
open scoped MatrixGroups OnePoint ENNReal UpperHalfPlane

namespace Kleinian.Gluing

attribute [local instance] Teichmueller.Deformation.countable_deformedGroup

/-- **The fixed point of the gluing map.** -/
theorem Setup.IsNormalisation.existsUnique_isFixedPt {I J : Type*} [Fintype I] [Fintype J]
    {ℋ : GluingData I J} {S : Setup I J} {n : I → SL(2, ℂ)} {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hN : S.IsNormalisation ℋ n Φ) (hv : ℋ.IsValid) (hat : ℋ.IsAtoroidal)
    (hop : ∀ i, ℋ.G i ≤ orientationPreserving) (hfg : ∀ i, (ℋ.G i).FG)
    (hS : S.IsValid) (hdisc : ∀ i, DiscreteTopology (S.frame i).group)
    (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
    (hequiv : ∀ y h h', h ∈ ℋ.stab y → h' ∈ ℋ.stab (ℋ.τ y) → ℋ.Carries y h h' →
      ∀ x, Φ y (sphereMap h x) = sphereMap h' (Φ y x)) :
    ∃! w, IsFixedPt (Setup.gluingMap hS) w := by
  let : MeasurableSpace J := ⊤
  have : ∀ i, Countable (S.frame i).group := hS.countable
  obtain ⟨K, hK, r, hr, hΓdisc, hΓtf, -, hnormal, hout⟩ :=
    hN.exists_stepGroups hS hv hat hop hfg
  obtain ⟨A, hA, harea⟩ := exists_curveModel_area hS hv hN hop hdisc hQ hK
  obtain ⟨C, hC, htile⟩ := exists_area_bound hS hv hop hN
  have hM := isValid_curveModel hS hN hop hQ hK hdisc
    (fun x _ g hl => exists_dilation_of_isLoxodromic hS hN hop hQ _ g hl)
    fun x y => (harea x y).imp fun _ h => ⟨h.1, h.2.trans (le_max_left A C)⟩
  have hAC : max A C ≠ ⊤ := (max_lt hA.lt_top hC.lt_top).ne
  have htile' : ∀ (w : ∀ i, Space (S.frame i)) (j : J), volume ((fun τ : ℍ =>
      (discChart hS hQ j (w (S.piece j)).rep).toFun τ) ⁻¹' discTile hS hQ hdisc w j) ≤ max A C :=
    fun w j => (htile j (w (S.piece j)).rep (discChart hS hQ j _).toFun _
      (discChart hS hQ j _).differentiableOn_toFun (discChart hS hQ j _).injOn_toFun
      (discChart hS hQ j _).image_eq
      (Skinning.isTiling_subgroup (isTiling_fundamentalSet hS hQ hdisc _) (S.discGroup j _)
        (isOpen_discImage hS) (discImage_subset hS rfl)
        (fun b hb v hv => (mem_discImage_iff hS hb (discImage_subset hS rfl hv)).2 hv)
        (isComplement_discReps S j _))).trans (le_max_right A C)
  obtain ⟨ε₀, hε₀, N, hfin⟩ := CurveModel.exists_short_curves hAC _ hv hM
  have hlen := length_le_exp_mul hS hN hop hQ hK hM
  have hshort := exists_short_curveModel hS hN hop hQ hK hdisc hAC hM
    (fun w j g hd =>
      isLoxodromic_of_le_dist hS hN hop hQ (w (S.piece j)).rep (g : ℋ.stab j) hd)
    htile' r hr hΓdisc hΓtf hnormal hout
  have hjoin := exists_join_setup hS hQ hdisc hK hN hop hv hequiv hAC hM
    fun w φ j _ hφ hη => exists_stepPlane hS hQ hdisc w φ j (htile' (gluingMap hS w) j) hφ hη
  exact Setup.existsUnique_isFixedPt_of_short_of_join hS hQ hdisc hε₀ hlen hfin hshort hjoin
    (GluingData.Curve.not_transGen_joined hat)

/-- **The gluing theorem.**  Valid atoroidal gluing data with finitely many pieces and discs and
finitely generated matrix groups have a solution, and each of its homeomorphisms is joined to the
identity through homeomorphisms that deform the orientation-preserving part of the group. -/
theorem GluingData.IsValid.exists_solution {I J : Type*} [Finite I] [Finite J] {𝒢 : GluingData I J}
    (hv : 𝒢.IsValid) (hat : 𝒢.IsAtoroidal) (hfg : ∀ i, ((𝒢.G i).comap moebius).FG) :
    ∃ sol : 𝒢.Solution, ∀ i, ∃ Ψ : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ u, Continuous fun t => Ψ t u) ∧ Ψ 0 = Homeomorph.refl _ ∧ Ψ 1 = sol.ψ i ∧
      ∀ t, ∀ g ∈ 𝒢.G i, g ∈ orientationPreserving →
        ∃ B : SL(2, ℂ), ∀ u, Ψ t (sphereMap g u) = moebiusAtInfinity B (Ψ t u) := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  exact hv.exists_solution_of_unique_fixedPoint hat fun S hS n Φ hdisc hQ hN hequiv =>
    hN.existsUnique_isFixedPt hv.oriented (hat.oriented hv)
      (fun x g hg => ((GluingData.mem_oriented_G hv).1 hg).2) (fun x => by
        rw [← Subgroup.map_comap_eq_self (f := moebius) (H := (𝒢.oriented hv).G x)
          fun g hg => ((GluingData.mem_oriented_G hv).1 hg).2]
        exact (Subgroup.fg_iff_submonoid_fg _).2
          (((Subgroup.fg_iff_submonoid_fg _).1 (hv.fg_oriented hfg x)).map moebius))
      hS hdisc hQ hequiv

end Kleinian.Gluing
