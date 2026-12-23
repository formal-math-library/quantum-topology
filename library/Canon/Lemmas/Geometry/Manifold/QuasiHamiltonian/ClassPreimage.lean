/-
The reduced space as the quotient of the preimage of a conjugacy class, with transported
symplectic structure.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Constructions
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.Manifold.HomeomorphPullbackMFDeriv

/-!
# Reduced spaces and preimages of conjugacy classes

For an equivariant continuous map to a compact group the reduced space at `μ` is homeomorphic to
the orbit space of the preimage of the conjugacy class of `μ`. A symplectic structure moves along
a homeomorphism, with the charts moved along it.

## Main statements

* `LieGroup.exists_homeomorph_classPreimage`: the homeomorphism.
* `SymplecticForm.exists_of_homeomorph`: the transported structure.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]

open Pointwise in
/-- **Reduction at a value is reduction at its conjugacy class**: the inclusion of the level set
induces a homeomorphism from `Φ⁻¹(μ) / G_μ` to `Φ⁻¹(C) / G`, for the conjugacy class `C` of `μ`. -/
theorem exists_homeomorph_classPreimage {Φ : M → G} (hΦ : Continuous Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹) (μ : G) :
    ∃ e : reducedSpace Φ μ ≃ₜ classReducedSpace Φ μ, ∀ z : {x : M // Φ x = μ},
      e (Quotient.mk _ z) = Quotient.mk _ ⟨z.1, z.2.symm ▸ IsConj.refl μ⟩ := by
  let ι : {x : M // Φ x = μ} → {x : M // Φ x ∈ conjugatesOf μ} :=
    fun z => ⟨z.1, z.2.symm ▸ IsConj.refl μ⟩
  let f : reducedSpace Φ μ → classReducedSpace Φ μ := Quotient.map ι fun _ _ ⟨g, hg⟩ => ⟨g.1, hg⟩
  have hf : Continuous f := (continuous_subtype_val.subtype_mk _).quotient_map' _
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      obtain ⟨g, hg : g • y.1 = x.1⟩ := Quotient.exact h
      refine Quotient.sound ⟨⟨g, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, hg⟩
      have h1 := heq g y.1
      rw [hg, x.2, y.2] at h1
      exact eq_mul_inv_iff_mul_eq.1 h1 |>.symm
    · rintro ⟨y⟩
      obtain ⟨c, hc⟩ := isConj_iff.1 (show IsConj μ (Φ y.1) from y.2)
      refine ⟨Quotient.mk _ ⟨c⁻¹ • y.1, ?_⟩, Quotient.sound ⟨c⁻¹, rfl⟩⟩
      rw [heq, ← hc]
      group
  have hc : IsClosedMap f := fun K hK => by
    have h1 : IsClosed (Subtype.val '' ((Quotient.mk _ : {x : M // Φ x = μ} → _) ⁻¹' K)) :=
      (isClosed_singleton.preimage hΦ).isClosedMap_subtype_val _ (hK.preimage continuous_quot_mk)
    refine isClosed_coinduced.2 ?_
    convert (h1.smul_left_of_isCompact (isCompact_univ (X := G))).preimage continuous_subtype_val
    ext y
    constructor
    · rintro ⟨⟨z⟩, hz, h⟩
      obtain ⟨g, hg : g • y.1 = z.1⟩ := Quotient.exact h
      exact ⟨g⁻¹, trivial, z.1, ⟨z, hz, rfl⟩, hg ▸ inv_smul_smul g y.1⟩
    · rintro ⟨g, -, _, ⟨z, hz, rfl⟩, hg : g • z.1 = y.1⟩
      exact ⟨_, hz, Quotient.sound ⟨g⁻¹, hg ▸ inv_smul_smul g z.1⟩⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hc, fun _ => rfl⟩

end LieGroup

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {M' : Type*} [TopologicalSpace M']

/-- A symplectic structure moves along a homeomorphism `e`, which becomes a diffeomorphism. -/
theorem exists_of_homeomorph (τ : SymplecticForm I M) (e : M ≃ₜ M') :
    ∃ (_ : ChartedSpace H M') (_ : IsManifold I ∞ M'), ContMDiff I I ∞ e ∧
      ContMDiff I I ∞ e.symm ∧ ∃ τ' : SymplecticForm I M', ∀ x u v,
        τ'.toFun (e x) ![mfderiv I I e x u, mfderiv I I e x v] = τ.toFun x ![u, v] := by
  let _ := e.symm.chartedSpacePullback (H := H)
  have := e.symm.isManifold_pullback I ∞
  have hloc : ∀ x : M', Manifold.localTwoForm I M' (fun y => τ.toFun (e.symm y)) x =
      Manifold.localTwoForm I M τ.toFun (e.symm x) := by
    intro x
    funext y
    have hg : e.symm ∘ (extChartAt I x).symm = ((extChartAt I (e.symm x)).symm : E → M) := by
      funext z
      show e.symm ((e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm x))).symm
        (I.symm z)) = _
      simp
    have hy : e.symm ((extChartAt I x).symm y) = (extChartAt I (e.symm x)).symm y := congrFun hg y
    have hd : (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y : E →L[ℝ] E) =
        mfderivWithin 𝓘(ℝ, E) I (extChartAt I (e.symm x)).symm (range I) y := by
      have hiff : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y ↔
          MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I (e.symm x)).symm (range I) y := by
        rw [← hg]
        exact ⟨fun h => ((e.symm.hasMFDerivWithinAt_pullback_iff I 𝓘(ℝ, E)).1
            h.hasMFDerivWithinAt).mdifferentiableWithinAt,
          fun h => ((e.symm.hasMFDerivWithinAt_pullback_iff I 𝓘(ℝ, E)).2
            h.hasMFDerivWithinAt).mdifferentiableWithinAt⟩
      by_cases h : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y
      · refine h.mfderivWithin.trans (Eq.trans ?_ (hiff.1 h).mfderivWithin.symm)
        rw [← hg]
        rfl
      · rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt h,
          mfderivWithin_zero_of_not_mdifferentiableWithinAt fun h' => h (hiff.2 h')]
        rfl
    show (τ.toFun (e.symm ((extChartAt I x).symm y))).compContinuousLinearMap _ =
      (τ.toFun ((extChartAt I (e.symm x)).symm y)).compContinuousLinearMap _
    rw [hy, hd]
  refine ⟨e.symm.chartedSpacePullback, this, e.symm.contMDiff_pullback_symm I ∞,
    e.symm.contMDiff_pullback I ∞,
    ⟨⟨fun y => τ.toFun (e.symm y), fun x => ?_, fun x => ?_,
      fun x => τ.nondegenerate (e.symm x)⟩, fun x u v => ?_⟩⟩
  · rw [hloc]
    exact τ.contDiffWithinAt (e.symm x)
  · rw [hloc]
    exact τ.closed (e.symm x)
  · have hd : (mfderiv I I e x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      refine (e.symm.mfderiv_pullback I I (e : M → M') x).trans ?_
      rw [show e.symm ∘ e = (id : M → M) from funext e.symm_apply_apply, mfderiv_id]
      rfl
    show (show E [⋀^Fin 2]→L[ℝ] ℝ from τ.toFun (e.symm (e x)))
      ![(mfderiv I I e x : E →L[ℝ] E) u, (mfderiv I I e x : E →L[ℝ] E) v] = _
    rw [hd, e.symm_apply_apply]
    rfl

end SymplecticForm
