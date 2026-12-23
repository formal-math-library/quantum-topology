/-
Every representation of the fundamental group in `SU(2)` is the holonomy of a flat connection in
dimension at most three.
-/
import Canon.Lemmas.Gauge.Holonomy.Classification
import Canon.Lemmas.Gauge.Holonomy.FromPrimitives
import Canon.Lemmas.Gauge.Holonomy.Section

/-!
# Flat connections with a given holonomy

On a connected compact manifold of dimension at most three every homomorphism of the fundamental
group to `SU(2)` is the holonomy of a flat connection on the trivial bundle.  With the
classification, the gauge classes of the flat connections are in bijection with the conjugacy
classes of these homomorphisms.

## Main results

* `Gauge.exists_isFlat_holonomyHom_eq`: the connection of a homomorphism.
* `Gauge.exists_finset_monoidHom_of_finite_gauge_classes`: finitely many gauge classes of flat
  connections give finitely many conjugacy classes of homomorphisms.
* `Gauge.exists_not_commute_of_exists_isIrreducible`: an irreducible flat connection gives a
  homomorphism whose image is not abelian.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
include I in
/-- A connected manifold without boundary is path-connected. -/
theorem pathConnectedSpace_of_boundaryless : PathConnectedSpace M :=
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- **Every representation is a holonomy.**  On a connected compact manifold of dimension less
than four, every homomorphism of the fundamental group to `SU(2)` is the holonomy of a flat
connection. -/
theorem exists_isFlat_holonomyHom_eq (hE : Module.finrank ℝ E < 4) (x₀ : M)
    (ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ))
      (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)),
      A.IsFlat ∧ IsTransport A τ ∧ τ.holonomyHom x₀ = ρ := by
  have : PathConnectedSpace M := pathConnectedSpace_of_boundaryless (I := I)
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq x₀ ρ
  obtain ⟨ι, U, u, g, hU, hcov, hu, hsm⟩ := exists_smooth_potential_mul (I := I) τ hE
  set k : M → specialUnitaryGroup (Fin 2) ℂ := fun y => g y * (g x₀)⁻¹ with hk
  have hs : ∀ i, ∀ x ∈ U i, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun y => ((u i y * k y : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) x := by
    intro i x hx
    refine ((contDiff_id.mul (contDiff_const
      (c := (((g x₀)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)))
      ).comp_contMDiffAt (hsm i x hx)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)
    simp only [hk, Function.comp_apply, id, Submonoid.coe_mul, mul_assoc]
  have hq : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x,
      u j y * k y * (u i y * k y)⁻¹ = u j x * k x * (u i x * k x)⁻¹ := by
    intro i j x hx
    obtain ⟨C, hC⟩ := ((hu i).mono
      (pathComponentIn_subset.trans inter_subset_left)).exists_const_mul
      ((hu j).mono (pathComponentIn_subset.trans inter_subset_right))
      (isPathConnected_pathComponentIn hx)
    filter_upwards [(((hU i).inter (hU j)).pathComponentIn x).mem_nhds
      (mem_pathComponentIn_self hx)] with y hy
    rw [hC y hy, hC x (mem_pathComponentIn_self hx)]
    group
  obtain ⟨A, hA, hprim⟩ :=
    exists_connection_of_local_primitives (I := I) hU hcov (h := fun i y => u i y * k y) hs hq
  refine ⟨A, τ.gauge k, hA, IsTransport.of_forall_exists fun x => ?_, MonoidHom.ext fun γ => ?_⟩
  · obtain ⟨i, hi⟩ := hcov x
    refine ⟨U i, fun y => u i y * k y, hU i, hi, hprim i, fun a b γ hγ => ?_⟩
    rw [PathTransport.gauge_toFun, hu i γ hγ]
    group
  · simp only [PathTransport.holonomyHom_gauge, hk, hτ, mul_inv_cancel, inv_one, one_mul,
      mul_one]

/-- If the flat connections fall into finitely many gauge classes, the homomorphisms of the
fundamental group to `SU(2)` fall into finitely many conjugacy classes. -/
theorem exists_finset_monoidHom_of_finite_gauge_classes (hE : Module.finrank ℝ E < 4)
    (hfin : ∃ T : Finset (Connection I M (specialUnitaryGroup (Fin 2) ℂ)),
      ∀ A : Connection I M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
        ∃ B ∈ T, GaugeEquivalent A B) (x₀ : M) :
    ∃ T : Finset (FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ),
      ∀ φ : FundamentalGroup M x₀ →* _, ∃ ψ ∈ T, ∃ g, ∀ a, φ a = g * ψ a * g⁻¹ := by
  classical
  have : PathConnectedSpace M := pathConnectedSpace_of_boundaryless (I := I)
  obtain ⟨T, hT⟩ := hfin
  let hol : Connection I M (specialUnitaryGroup (Fin 2) ℂ) →
      (FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ) := fun B =>
    if hB : ∃ A : Connection I M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧ GaugeEquivalent A B
    then (exists_isTransport hB.choose hB.choose_spec.1).choose.holonomyHom x₀ else 1
  refine ⟨T.image hol, fun φ => ?_⟩
  obtain ⟨A, τ, hA, hτ, rfl⟩ := exists_isFlat_holonomyHom_eq (I := I) hE x₀ φ
  obtain ⟨B, hBT, hAB⟩ := hT A hA
  refine ⟨hol B, Finset.mem_image_of_mem _ hBT, ?_⟩
  have hB : ∃ A : Connection I M (specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ GaugeEquivalent A B := ⟨A, hA, hAB⟩
  obtain ⟨hA', hA'B⟩ := hB.choose_spec
  obtain ⟨c, hc⟩ := ((exists_isTransport _ hA').choose_spec.gaugeEquivalent_iff hA' hA hτ x₀).1
    (hA'B.trans_specialUnitary hAB.symm_specialUnitary)
  refine ⟨c⁻¹, fun a => ?_⟩
  simp only [hol, dif_pos hB, inv_inv]
  exact hc a

omit [T2Space M] in
/-- An irreducible flat connection gives a homomorphism of the fundamental group to `SU(2)` whose
image is not abelian. -/
theorem exists_not_commute_of_exists_isIrreducible
    (hirr : ∃ A : Connection I M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧ A.IsIrreducible)
    (x₀ : M) :
    ∃ φ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ,
      ∃ a c, ¬ Commute (φ a) (φ c) := by
  have : PathConnectedSpace M := pathConnectedSpace_of_boundaryless (I := I)
  obtain ⟨A, hA, hi⟩ := hirr
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  exact ⟨τ.holonomyHom x₀, (hτ.isIrreducible_iff hA x₀).1 hi⟩

end

end Gauge
