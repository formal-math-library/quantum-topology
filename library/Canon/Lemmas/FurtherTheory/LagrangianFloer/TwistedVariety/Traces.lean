/-
Trace coordinates of tuples of matrices.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CleanPoint
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.TangentForm

/-!
# Trace coordinates of tuples of matrices

The traces of the ordered products of the matrices of a tuple are polynomials which separate the
classes of twisted representations up to conjugation.  At a twisted representation their
derivatives vanish on the infinitesimal conjugations only, and classes with nearby traces have
nearby representatives.

## Main definitions

* `FurtherTheory.LagrangianFloer.tupleTraces y`: the traces.

## Main results

* `FurtherTheory.LagrangianFloer.exists_eq_conjVector_of_fderiv_tupleTraces`
* `FurtherTheory.LagrangianFloer.exists_conjugation_mem`
-/

open Matrix FarTopology.SkeinFloer CharacterVariety Filter Topology TrivSqZeroExt
open scoped MatrixGroups DualNumber Matrix.Norms.Operator

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {g : ℕ} {y : SurfaceTuple g}

/-- The space of the trace coordinates of tuples. -/
abbrev TraceSpace (g : ℕ) : Type := {I : Finset (Fin (g + g)) // I.Nonempty} → ℂ

/-- The traces of the ordered products of the matrices of a tuple. -/
def tupleTraces (y : SurfaceTuple g) : TraceSpace g := fun I =>
  (orderedProd (fun i => matrixAt y (finSumFinEquiv.symm i)) I.1).trace

/-- The generators of the free group in a row. -/
def rowGenerator (g : ℕ) (i : Fin (g + g)) : FreeGroup (Fin g ⊕ Fin g) :=
  .of (finSumFinEquiv.symm i)

/-- The row consists of generators. -/
theorem closure_range_rowGenerator (g : ℕ) :
    Subgroup.closure (Set.range (rowGenerator g)) = ⊤ := by
  rw [← FreeGroup.closure_range_of (Fin g ⊕ Fin g)]
  exact congrArg _ (finSumFinEquiv.symm.surjective.range_comp _)

/-- The traces are the trace coordinates of the representation of the free group. -/
theorem tupleTraces_eq (hy : ∀ s, (matrixAt y s).det = 1) :
    tupleTraces y = traceCoordinates (rowGenerator g) (tupleRep hy) := by
  funext I
  let c : SL(2, ℂ) →* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun x => x.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine congrArg Matrix.trace ?_
  show _ = c (tupleRep hy (orderedProd (rowGenerator g) I.1))
  rw [orderedProd, orderedProd, map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp [c, rowGenerator, specialAt]

/-- The traces are polynomials. -/
theorem analyticAt_tupleTraces (y : SurfaceTuple g) : AnalyticAt ℂ (tupleTraces (g := g)) y := by
  refine AnalyticAt.pi fun I => ?_
  simp only [tupleTraces, orderedProd, trace_fin_two]
  have h := fun i j => analyticAt_list_prod (x := y) ((List.finRange (g + g)).filter (· ∈ I.1))
    (fun k z => matrixAt z (finSumFinEquiv.symm k)) (fun k _ i j => analyticAt_matrixAt _ i j y) i j
  exact (h 0 0).add (h 1 1)

/-- The word of an ordered product. -/
def orderedWord (I : Finset (Fin (g + g))) : List ((Fin g ⊕ Fin g) × Bool) :=
  ((List.finRange (g + g)).filter (· ∈ I)).map fun i => (finSumFinEquiv.symm i, true)

/-- The value of the word is the ordered product. -/
theorem evalWord_orderedWord {R : Type*} [CommRing R] (I : Finset (Fin (g + g)))
    (x : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) R) :
    evalWord (orderedWord I) x = orderedProd (fun i => x (finSumFinEquiv.symm i)) I := by
  rw [evalWord, orderedWord, List.map_map]
  rfl

/-- **A tangent vector that changes no trace is an infinitesimal conjugation** at a twisted
representation. -/
theorem exists_eq_conjVector_of_fderiv_tupleTraces (hy : y ∈ twistedRepresentations g)
    {v : SurfaceTuple g} (hv : ∀ s, (letterVariation y v s).trace = 0)
    (h : fderiv ℂ tupleTraces y v = 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ v = conjVector y X := by
  let x : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ := matrixAt y
  let V : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ := matrixAt v
  let z : Fin g ⊕ Fin g → SL(2, ℂ[ε]) := fun s => ⟨(x s).map inl + (V s).map inr, by
    have h1 : ((x s).adjugate * V s).trace = 0 := by
      rw [trace_mul_comm]
      exact hv s
    rw [det_deformation, h1, show (x s).det = 1 from hy.1 s, inr_zero, add_zero, inl_one]⟩
  let σ : FreeGroup (Fin g ⊕ Fin g) →* SL(2, ℂ[ε]) := FreeGroup.lift z
  -- the traces of the ordered products are constant
  have hord : ∀ I : Finset (Fin (g + g)), I.Nonempty →
      (σ (orderedProd (rowGenerator g) I)).1.trace ∈ (⊥ : Subalgebra ℂ ℂ[ε]) := fun I hI => by
    obtain ⟨D, hD, hDv⟩ := exists_hasStrictFDerivAt_evalWord (orderedWord I) x
    have h1 : FreeGroup.mk (orderedWord I) = orderedProd (rowGenerator g) I := by
      rw [← FreeGroup.lift_of_apply (FreeGroup.mk _), FreeGroup.lift_mk, orderedWord, List.map_map]
      rfl
    have h2 : (D V).trace = 0 := by
      let M : SurfaceTuple g →L[ℂ] (Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ) :=
        ContinuousLinearMap.pi fun s => arrayToMatrix.comp (ContinuousLinearMap.proj s)
      have e1 := matrixTrace.toContinuousLinearMap.hasFDerivAt.comp y
        (hD.hasFDerivAt.comp (f := M) y M.hasFDerivAt)
      have e2 := (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : {I : Finset (Fin (g + g)) // I.Nonempty} => ℂ) ⟨I, hI⟩).hasFDerivAt.comp y
          (analyticAt_tupleTraces y).differentiableAt.hasFDerivAt
      have e3 := e1.unique (e2.congr_of_eventuallyEq (Eventually.of_forall fun w => by
        exact congrArg Matrix.trace (evalWord_orderedWord I (matrixAt w))))
      have e4 := congrArg (fun L : SurfaceTuple g →L[ℂ] ℂ => L v) e3
      exact e4.trans (congrFun h ⟨I, hI⟩)
    rw [← h1, ← evalWord_coe (orderedWord I) z]
    refine Algebra.mem_bot.2 ⟨(evalWord (orderedWord I) x).trace, ?_⟩
    refine Eq.trans ?_ (congrArg Matrix.trace (hDv V)).symm
    rw [trace_fin_two] at h2
    ext <;> simp [trace_fin_two, h2, algebraMap_eq_inl]
  have hall : ∀ γ, (σ γ).1.trace ∈ (⊥ : Subalgebra ℂ ℂ[ε]) := fun γ =>
    traceIdentity_mem_of_mem_closure (rowGenerator g) (f := fun γ => (σ γ).1.trace) (by simp)
      (fun a b => by
        simp only [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
        exact Matrix.trace_mul_add_trace_mul_adjugate _ _) ⊥ hord
      (closure_range_rowGenerator g ▸ Subgroup.mem_top γ)
  have hfst : ∀ γ, (σ γ).1.map fst = (tupleRep hy.1 γ).1 := by
    have h : (SpecialLinearGroup.map ((fstHom ℂ ℂ ℂ) : ℂ[ε] →+* ℂ)).comp σ = tupleRep hy.1 :=
      FreeGroup.ext_hom _ _ fun s => by
        refine Subtype.ext ?_
        ext a c
        show fst ((FreeGroup.lift z (.of s)).1 a c) =
          (FreeGroup.lift (specialAt hy.1) (.of s)).1 a c
        rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        simp [z, x, specialAt]
    exact fun γ => congrArg Subtype.val (DFunLike.congr_fun h γ)
  obtain ⟨X, hX, hD⟩ := exists_commutator_eq_of_forall_trace_eq_zero
    (D := fun γ => (σ γ).1.map snd) (tupleRep_not_exists_eigenvector hy) (map_snd_mul hfst)
    fun γ => by
      obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hall γ)
      have h := congrArg snd hc
      rw [algebraMap_eq_inl, snd_inl, trace_fin_two, snd_add] at h
      rw [trace_fin_two]
      exact h.symm
  refine ⟨X, hX, funext fun s => ?_⟩
  have h := hD (.of s)
  simp only [σ, FreeGroup.lift_apply_of] at h
  refine Matrix.of.injective (Eq.trans ?_ h)
  ext a c
  simp [z, V, matrixAt]

/-- A conjugated representation has the conjugated matrices. -/
theorem tupleArray_conjRep (A : SL(2, ℂ)) (ρ : FreeGroup (Fin g ⊕ Fin g) →* SL(2, ℂ)) :
    tupleArray (fun s => conjRep A ρ (.of s)) = conjugation A (tupleArray fun s => ρ (.of s)) := by
  funext s
  refine congrArg Matrix.of.symm ?_
  show (conjRep A ρ (.of s)).1 = conjAction A (ρ (.of s)).1
  rw [conjRep_apply_eq, conjAction_apply, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv]

/-- **Classes with nearby traces have nearby representatives.** -/
theorem exists_conjugation_mem (hy : y ∈ twistedRepresentations g) {N : Set (SurfaceTuple g)}
    (hN : N ∈ 𝓝 y) : ∃ O ∈ 𝓝 (tupleTraces y), ∀ z, (∀ s, (matrixAt z s).det = 1) →
      tupleTraces z ∈ O → ∃ A : SL(2, ℂ), conjugation A z ∈ N := by
  let _ := repTopology (FreeGroup (Fin g ⊕ Fin g))
  obtain ⟨U, hUN, hU, hyU⟩ := mem_nhds_iff.1 hN
  let m : (FreeGroup (Fin g ⊕ Fin g) →* SL(2, ℂ)) → SurfaceTuple g := fun ρ =>
    tupleArray fun s => ρ (.of s)
  have hc : Continuous fun (ρ : FreeGroup (Fin g ⊕ Fin g) →* SL(2, ℂ)) γ => (ρ γ).1 :=
    continuous_induced_dom
  have hm : Continuous m := continuous_pi fun s => continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply (FreeGroup.of s)).comp hc).matrix_elem i j
  have hmt : ∀ {z : SurfaceTuple g} (hz : ∀ s, (matrixAt z s).det = 1), m (tupleRep hz) = z :=
    fun hz => by
      simp only [m, FreeGroup.lift_apply_of]
      rfl
  let F : Set (FreeGroup (Fin g ⊕ Fin g) →* SL(2, ℂ)) := {ρ | ∀ A, m (conjRep A ρ) ∉ U}
  have hF : IsClosed F := by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun A => (hU.preimage (hm.comp (continuous_conjRep A))).isClosed_compl
  have hconj : ∀ ρ ∈ F, ∀ A, conjRep A ρ ∈ F := fun ρ hρ A B => by
    rw [← conjRep_mul_eq]
    exact hρ _
  have hcl := isClosed_image_traceCoordinates (rowGenerator g) (closure_range_rowGenerator g) hF
    hconj
  refine ⟨_, hcl.isOpen_compl.mem_nhds ?_, fun z hz hzO => ?_⟩
  · rintro ⟨ρ, hρ, h⟩
    rw [tupleTraces_eq hy.1] at h
    obtain ⟨A, hA⟩ := exists_conjRep_eq_of_character_eq
      (character_eq_of_traceCoordinates_eq _ (closure_range_rowGenerator g) h.symm)
      (tupleRep_not_exists_eigenvector hy)
    refine hρ A⁻¹ ?_
    rw [← hA, ← conjRep_mul_eq, inv_mul_cancel, conjRep_one_eq, hmt]
    exact hyU
  · rw [tupleTraces_eq hz] at hzO
    have h : tupleRep hz ∉ F := fun h => hzO ⟨_, h, rfl⟩
    simp only [F, Set.mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨A, hA⟩ := h
    refine ⟨A, hUN ?_⟩
    rw [← hmt hz, ← tupleArray_conjRep]
    exact hA

end FurtherTheory.LagrangianFloer

end
