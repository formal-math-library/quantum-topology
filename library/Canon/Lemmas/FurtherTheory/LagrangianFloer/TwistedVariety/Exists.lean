/-
Existence of the twisted character variety.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Symplectic
import Canon.Lemmas.FurtherTheory.SkeinFloer.SymplecticSubmanifold

/-!
# The twisted character variety exists

The traces of the twisted representations of the group of a surface of genus `n + 1` without a
point form a complex symplectic manifold of dimension `6 * n`, whose points are the classes up to
conjugation.

## Main results

* `FurtherTheory.LagrangianFloer.exists_isTwistedCharacterVariety`
-/

open Set Topology FarTopology.SkeinFloer FurtherTheory.SkeinFloer Manifold
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {π : Type u} [Group π]

/-- The matrices of a twisted representation have product of commutators `-1`. -/
theorem TwistedRep.matrices_mem {g : ℕ} {e : FreeGroup (Fin g ⊕ Fin g) ≃* π} (ρ : TwistedRep e) :
    ρ.matrices ∈ twistedRepresentations g := by
  refine ⟨fun s => (ρ.1 (e (.of s))).2, ?_⟩
  have h : FreeGroup.lift (fun s => ρ.1 (e (.of s))) = ρ.1.comp e.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun s => by simp
  refine (commutatorProduct_tupleArray fun s => ρ.1 (e (.of s))).trans ?_
  rw [h]
  exact congrArg Subtype.val ρ.2

/-- Every tuple with product of commutators `-1` belongs to a twisted representation. -/
theorem TwistedRep.exists_matrices_eq {g : ℕ} (e : FreeGroup (Fin g ⊕ Fin g) ≃* π)
    {y : SurfaceTuple g} (hy : y ∈ twistedRepresentations g) :
    ∃ ρ : TwistedRep e, ρ.matrices = y := by
  refine ⟨⟨(tupleRep hy.1).comp e.symm.toMonoidHom, ?_⟩, funext fun s => ?_⟩
  · refine Subtype.ext (Eq.trans ?_ ((commutatorProduct_tupleArray (specialAt hy.1)).symm.trans
      hy.2))
    simp
  · show (tupleRep hy.1 (e.symm (e (.of s)))).1 = y s
    rw [e.symm_apply_apply, FreeGroup.lift_apply_of]
    rfl

/-- The representations with conjugate matrices are the conjugate ones. -/
theorem TwistedRep.conjugation_matrices_eq_iff {g : ℕ} {e : FreeGroup (Fin g ⊕ Fin g) ≃* π}
    {ρ ρ' : TwistedRep e} {A : SL(2, ℂ)} :
    conjugation A ρ.matrices = ρ'.matrices ↔ ∀ γ, ρ'.1 γ = A * ρ.1 γ * A⁻¹ := by
  have h : ∀ γ, (A * ρ.1 γ * A⁻¹).1 = conjAction A (ρ.1 γ).1 := fun γ => by
    rw [conjAction_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv]
  refine ⟨fun h' γ => ?_, fun h' => funext fun s => ?_⟩
  · have h1 : ρ'.1.comp e.toMonoidHom = (MulAut.conj A).toMonoidHom.comp (ρ.1.comp e.toMonoidHom) :=
      FreeGroup.ext_hom _ _ fun s => Subtype.ext
        ((congrArg Matrix.of (congrFun h' s)).symm.trans (h _).symm)
    have h2 := DFunLike.congr_fun h1 (e.symm γ)
    simpa using h2
  · exact ((h _).symm.trans (congrArg Subtype.val (h' (e (.of s)))).symm)

/-- **Existence of the twisted character variety.** -/
theorem exists_isTwistedCharacterVariety {n : ℕ}
    (e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (Coord (n * 3) × Coord (n * 3)) M)
      (_ : IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M)
      (σ : (x : M) → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ)
      (c : TwistedRep e → M),
      Manifold.IsHolomorphicSymplecticForm σ ∧ IsTwistedCharacterVariety σ c := by
  obtain ⟨β, hβ, hβf⟩ := exists_traceForm (n + 1)
  let M : Set (TraceSpace (n + 1)) := twistedTraces (n + 1)
  choose a ha hx hana hcl hnd using fun x : M =>
    exists_symplecticChart x (isSymplecticAt_twistedTraces hβf x.2)
  let _ : ChartedSpace (Coord (n * 3) × Coord (n * 3)) M :=
    { atlas := immersedCharts _ (Subtype.val : M → TraceSpace (n + 1))
      chartAt := a
      mem_chart_source := hx
      chart_mem_atlas := ha }
  have hM : IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M :=
    isManifold_of_immersedCharts subset_rfl
  have hS : IsSmoothEmbedding 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, TraceSpace (n + 1)) ω
      (Subtype.val : M → TraceSpace (n + 1)) :=
    isSmoothEmbedding_of_immersedCharts subset_rfl IsEmbedding.subtypeVal
  let c : TwistedRep e → M := fun ρ => ⟨tupleTraces ρ.matrices, _, ρ.matrices_mem, rfl⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, hM, restrictForm β hβ Subtype.val, c,
    isHolomorphicSymplecticForm_restrictForm hβ hS.contMDiff hana hcl hnd, ?_, fun ρ ρ' => ?_,
    fun m ρ t hρ => ?_⟩
  · rintro ⟨_, y, hy, rfl⟩
    obtain ⟨ρ, rfl⟩ := TwistedRep.exists_matrices_eq e hy
    exact ⟨ρ, rfl⟩
  · simp only [← TwistedRep.conjugation_matrices_eq_iff]
    exact ⟨fun h => exists_conjugation_eq ρ.matrices_mem ρ'.matrices_mem.1
        (congrArg Subtype.val h),
      fun ⟨A, h⟩ => Subtype.ext ((tupleTraces_conjugation A _).symm.trans (congrArg tupleTraces h))⟩
  · have hc : AnalyticAt ℂ (fun t => tupleTraces (ρ t).matrices) t :=
      (analyticAt_tupleTraces _).comp hρ.analyticAt
    have hm := (ContMDiffAt.iff_comp_isImmersionAt (I := 𝓘(ℂ, Coord m)) (x := t)
      (f := fun t => c (ρ t)) (hS.isImmersion.isImmersionAt _)).2
        ⟨IsEmbedding.subtypeVal.continuousAt_iff.2 hc.continuousAt, hc.contDiffAt.contMDiffAt⟩
    have hd : ∀ v : Coord m, mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, TraceSpace (n + 1))
        Subtype.val (c (ρ t)) (mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
          (fun t => c (ρ t)) t v) =
        fderiv ℂ tupleTraces (ρ t).matrices (fderiv ℂ (fun t => (ρ t).matrices) t v) := fun v => by
      rw [← fderiv_tupleTraces_comp hρ.analyticAt, ← mfderiv_eq_fderiv]
      exact congrArg (fun L : Coord m →L[ℂ] TraceSpace (n + 1) => L v) (mfderiv_comp t
        (hS.contMDiff.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))).symm
    have hT := fun v => fderiv_mem_twistedTangent hρ.analyticAt
      (Filter.Eventually.of_forall fun t => (ρ t).matrices_mem) v
    refine ⟨hm, fun v w => ?_⟩
    exact (congrArg₂ (fun a b : TraceSpace (n + 1) => β (tupleTraces (ρ t).matrices) a b)
      (hd v) (hd w)).trans (hβf _ (ρ t).matrices_mem _ (hT v) _ (hT w))

end FurtherTheory.LagrangianFloer

end
