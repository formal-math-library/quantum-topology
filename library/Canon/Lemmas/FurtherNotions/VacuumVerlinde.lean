/-
Verlinde's formula for the vacua of a marked curve.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive
import Canon.Lemmas.FurtherNotions.VacuumVerlinde.SlDatum
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Curve
import Canon.Lemmas.FurtherProofs.UnitaryBundles.CircleClasses
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# Verlinde's formula for the vacua of a marked curve

The vacua of a point of Teichmüller space are the vacua of the compact curve that the half-plane
covers.  This curve has the genus of the surface group, so that Verlinde's formula gives the
dimension of the vacua.

## Main results

* `FurtherNotions.isOfType_of_isUniformisation`: the genus of the curve.
* `FurtherNotions.finrank_vacua`: Verlinde's formula.
-/

noncomputable section

open CFT FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge LaszloLoops LieAlgebra
open Module QuantumGroup QuantumRep.SUn StableMappingClass.Moduli UpperHalfPlane
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The curve of a point of Teichmüller space has the genus of the surface group.** -/
theorem isOfType_of_isUniformisation (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {X : Type}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    {P : ℂ → X} (hP : IsUniformisation h P) : Surface.IsOfType X g 0 0 := by
  obtain ⟨g', hX, -, hr⟩ := exists_isOfType_and_finrank_H1 X
  let p : C(ℍ, X) := ⟨fun z ↦ P z, continuous_iff_continuousAt.2 fun z ↦
    (hP.mdifferentiableAt z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt⟩
  have hp : Topology.IsQuotientMap p := by
    refine IsOpenMap.isQuotientMap (IsOpenMap.of_nhds_le fun z U hU ↦ ?_) p.continuous hP.surjective
    have h1 := hP.image_mem_nhds (isOpenEmbedding_coe.image_mem_nhds.2 (Filter.mem_map.1 hU))
    refine Filter.mem_of_superset h1 ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hw
  have h1 : (markingHom h).comp (SurfaceGroupExtension.toSurfaceGroup g) = h :=
    PresentedGroup.ext fun o => by
      rcases o with _ | x
      · refine Eq.trans ?_ hh.1.symm
        simp [SurfaceGroupExtension.toSurfaceGroup]
      · simp [SurfaceGroupExtension.toSurfaceGroup, markingHom_of hg hh, markedGenerator]
  obtain ⟨e⟩ := UnitaryBundles.nonempty_H1_equiv (isProperCocompact_markingHom hg hh) hp
    fun z w => (hP.eq_iff z w).trans <| by
      conv_lhs => rw [← h1]
      exact ((FurtherTheory.Faithful.Marking.toSurfaceGroup_surjective g).exists
        (p := fun γ => markingHom h γ • z = w)).symm
  obtain ⟨e'⟩ := UnitaryBundles.nonempty_surfaceGroup_hom_equiv g
  rw [(e.trans e').finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm] at hr
  obtain rfl := Nat.eq_of_mul_eq_mul_left two_pos hr
  exact hX

/-- **Verlinde's formula** for the vacua of `sl(N)` with one insertion of the weight zero. -/
theorem finrank_conformalBlocks_vacuumRep {N : ℕ} (hN : 2 ≤ N) (K : ℕ) {X : Type}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    {γ : ℕ} (hX : Surface.IsOfType X γ 0 0) (P : InsertionData X Unit) :
    Module.Finite ℂ (conformalBlocks P fun _ => vacuumRep hN K) ∧
      (finrank ℂ (conformalBlocks P fun _ => vacuumRep hN K) : ℂ) =
        Verlinde.number (CartanDatum.typeA (N - 1)) K γ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have := SlTrace.isSimple_sl n
  obtain ⟨M, _, _, ρ, v, hv⟩ := (slDatum n).exists_isIntegrable K ⟨0, by simp⟩
  have hv' : (slDatum n).IsIntegrable ρ 0 v := by
    convert hv using 1
    funext i
    simp
  obtain ⟨h1, h2⟩ := FurtherProofs.VerlindeRow.finrank_conformalBlocks_vacuum (slDatum n)
    (CartanDatum.isFiniteType_typeA (n + 1)) (isIndecomposable_typeA n)
    (fun i j => by
      rw [show (slDatum n).gen.A = CartanMatrix.A (n + 1) from
        (exists_slBasis n).choose_spec.choose_spec.1]
      exact ((CartanMatrix.A_isSymm (n + 1)).apply i j).symm)
    (funext fun i => (CartanDatum.typeA_comark (n + 1) i).symm) hv' hX P
  obtain ⟨-, hv0, hp, hu, hH, hS⟩ := isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)
  obtain ⟨-, hv0', hp', hu', hH', hS'⟩ := isIntegrableHighestWeight_of_isIntegrable hv'
  obtain ⟨e, he, -⟩ := AffineLaurent.exists_linearEquiv_highestWeight_sl (vacuumRep hN K) ρ
    (fun _ _ => rfl) (by exact_mod_cast Nat.succ_ne_zero (K + (n + 1))) (fun _ => (0 : ℂ)) hv0 hv0'
    (fun f x hf => hp f hf x) (fun f x hf => hp' f hf x) (fun i j _ hij => hu i j hij)
    (fun i j _ hij => hu' i j hij) (fun i => (hH i).trans (congrArg (· • _) Int.cast_zero))
    (fun i => (hH' i).trans (congrArg (· • _) Int.cast_zero)) hS hS'
  obtain ⟨E⟩ := nonempty_conformalBlocks_equiv P (fun _ => e) fun _ => he
  exact ⟨@Module.Finite.equiv _ _ _ _ _ _ _ _ h1 E, by rw [← E.finrank_eq]; exact h2⟩

/-- **Verlinde's formula for the vacua of a point of Teichmüller space.** -/
theorem finrank_vacua (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    Module.Finite ℂ (vacua hN K h) ∧
      (finrank ℂ (vacua hN K h) : ℂ) = Verlinde.number (CartanDatum.typeA (N - 1)) K g := by
  obtain ⟨hfree, C, hC, hcov⟩ := LaszloRoute.isTeichmullerPoint_action hg hh
  have := hh.2.2.1
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation hfree hC hcov
  obtain ⟨Q, hQ, hQs⟩ := hP.exists_insertionData Unit
  obtain ⟨h1, h2⟩ :=
    finrank_conformalBlocks_vacuumRep hN K (isOfType_of_isUniformisation hg hh hP) Q
  let e := (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => vacuumModule hN K)
    default).dualMap
  have he : (vacuaFibre hN K h).map e.toLinearMap = conformalBlocks Q fun _ => vacuumRep hN K := by
    ext ψ
    rw [Submodule.mem_map_equiv]
    refine (hP.mem_vacuaFibre_iff hh.1 hQ (.of_forall hQs) hN K _).trans ?_
    exact iff_of_eq (congrArg (· ∈ conformalBlocks Q fun _ => vacuumRep hN K)
      (e.apply_symm_apply ψ))
  have E := LinearEquiv.ofSubmodules e _ _ he
  exact ⟨Module.Finite.equiv E.symm, by rw [← h2, ← E.finrank_eq]; rfl⟩

end FurtherNotions
