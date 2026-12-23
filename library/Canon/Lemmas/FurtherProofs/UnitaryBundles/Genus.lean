/-
The genus of a curve with a uniformisation.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartCohomology
import Canon.Lemmas.FurtherProofs.BundleQuotient.MarkedPoints
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Uniform
import Canon.Lemmas.FurtherProofs.UnitaryBundles.CircleClasses
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Pointed
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RiemannRoch

/-!
# The genus of a curve over the half-plane

The first cohomology of the structure sheaf of the curve that a point of Teichmüller space defines
has the genus of the surface group as dimension.

## Main results

* `UnitaryBundles.finrank_holomorphicOneForms_eq`: the holomorphic forms.
* `UnitaryBundles.Cover.finrank_quotient_eq`: the curve in two charts.
-/

noncomputable section

open CurveField Filter FlatConnection LowDimensionalTopology.TwistedHodge LaszloLoops LaszloTheta
open Module QuantumRep.SUn FurtherProofs.LaszloSection StableMappingClass.Moduli Topology
open UpperHalfPlane
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The genus of the curve** of a point of Teichmüller space, by holomorphic forms. -/
theorem finrank_holomorphicOneForms_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] {P : ℂ → X}
    (hP : IsUniformisation (mirrorMarking h) P) :
    finrank ℂ (RiemannSurface.holomorphicOneForms X) = g := by
  let p : C(ℍ, X) := ⟨fun z ↦ P z, continuous_iff_continuousAt.2 fun z ↦
    (hP.mdifferentiableAt z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt⟩
  have hp : IsQuotientMap p := by
    refine IsOpenMap.isQuotientMap (IsOpenMap.of_nhds_le fun z U hU ↦ ?_) p.continuous hP.surjective
    have h1 := hP.image_mem_nhds (isOpenEmbedding_coe.image_mem_nhds.2 (mem_map.1 hU))
    refine mem_of_superset h1 ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hw
  obtain ⟨e⟩ := nonempty_H1_equiv (isProperCocompact_mirrorHom hg hh) hp (apply_eq_iff hg hh hP)
  obtain ⟨e'⟩ := nonempty_surfaceGroup_hom_equiv g
  have := Module.Finite.equiv (e.trans e').symm
  have h1 := finrank_H1_eq_two_mul_finrank (X := X) fun _ hσ h ↦ (exists_dbar_eq_iff hσ).2 h
  rw [(e.trans e').finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_left two_pos h1).symm

/-- **The genus of the curve** of a point of Teichmüller space. -/
theorem Cover.finrank_quotient_eq {C : TwoChartCurve ℂ} (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {d : ℕ} {U : Cover (mirrorHom h) C} (hU : U.IsPointed d) : finrank ℂ (C.A ⧸
      (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) = g := by
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨c, hc⟩ := RiemannSurface.exists_forall_finrank_riemannRochSpace (X := X)
  obtain ⟨n, hn⟩ := exists_functionCount_eq hP (mirrorMarking_centre hh) hc
  rw [finrank_holomorphicOneForms_eq hg hh hP] at hn
  let K := FractionRing C.A
  have := C.isCurveField K
  rw [← C.genus_eq_finrank_quotient K]
  obtain ⟨D, -, h₀, h₁⟩ := exists_poles (k := ℂ) (C.coordField K)
  obtain ⟨m, hm⟩ := C.exists_surjective_twistedDifference
  have key (r : ℕ) (hr : m + n ≤ r) : (r : ℤ) * degree D - genus ℂ K = r * d - g := by
    have h1 := chi_divisorLattice ((r : ℤ) • D)
    obtain ⟨e₀⟩ := C.nonempty_ker_equiv_H0 h₀ h₁ (r : ℤ)
    obtain ⟨e₁⟩ := C.nonempty_quotient_equiv_H1 h₀ h₁ (r : ℤ)
    have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 (hm r (by omega)))
    have h2 : degree ((r : ℤ) • D) = r * degree D := by
      simp [degree, Finsupp.sum_smul_index', Finsupp.mul_sum]
    rw [chi, ← e₁.finrank_eq, finrank_zero_of_subsingleton (M := C.A ⧸ _), ← e₀.finrank_eq,
      hU.finrank_ker hg hh, hn _ (by nlinarith [hU.pos]), h2] at h1
    push_cast at h1
    linarith
  have h1 := key (m + n) le_rfl
  have h2 := key (m + n + 1) (Nat.le_succ _)
  have h3 : degree D = d := by push_cast at h1 h2; linarith
  rw [h3] at h1
  omega

end UnitaryBundles
