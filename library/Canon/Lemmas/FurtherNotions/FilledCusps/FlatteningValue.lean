/-
The class of a flattening at filled cusps as a value on a relative cycle.
-/
import Canon.Lemmas.FurtherNotions.FilledCusps.DecoratedValue
import Canon.Lemmas.FurtherNotions.FilledCusps.FramedCycle

/-!
# Values of framed cycles

A cycle of framed tetrahedra has the values of a cycle of decorated tetrahedra. So one linear map on
the chains of the hyperbolic manifold, killing the chains in the cusp ends and the boundaries, gives
its class in the extended pre-Bloch group, and this class lies in the extended Bloch group.

## Main results

* `DecoratedSimplex.evalChain_mem_blochGroup`.
* `FurtherNotions.FilledCusps.exists_framed_value`.
-/

noncomputable section

open Set CuspChains Finsupp SingularSubdivision Hyperbolic Hyperbolic.CompleteStructure
  IsCuspCoordinates DecoratedSimplex
open scoped MatrixGroups

namespace DecoratedSimplex

/-- The wedge of the log parameters of a decorated simplex. -/
theorem nu_symbolOrZero_simplex (σ : Simplex 4) :
    FlattenedBloch.nu (FlattenedBloch.symbolOrZero σ.shape σ.flatP σ.flatQ) =
      FlattenedBloch.numberWedge σ.w0 σ.w1 := by
  rw [FlattenedBloch.symbolOrZero, dif_pos ⟨σ.shape_ne_zero, σ.shape_ne_one⟩,
    ← Simplex.flatFst_flatP, ← Simplex.flatSnd_flatQ]
  show FlattenedBloch.nu (QuotientAddGroup.mk' _ (single _ 1)) = _
  simp [FlattenedBloch.nu, FlattenedBloch.numberWedge, FlattenedBloch.Flattening.logParam,
    RogersSheets.flatFst, RogersSheets.flatSnd]

/-- **The class of a cycle of decorated tetrahedra lies in the extended Bloch group.** -/
theorem evalChain_mem_blochGroup {G : Type*} [Group G] (ρ : ProjectiveLift G)
    {c : DecoratedSimplex.Chain 4} :
    letI := ρ.compAction (X := Simplex 3) Simplex.neg_one_smul_simplex
    mapDomain (Quotient.mk'' : Simplex 3 → MulAction.orbitRel.Quotient G (Simplex 3))
      (boundary 3 c) = 0 →
    evalChain FlattenedBloch.symbolOrZero c ∈ FlattenedBloch.blochGroup := by
  let _ := ρ.compAction (X := Simplex 3) Simplex.neg_one_smul_simplex
  intro hc
  have h : ∀ c : DecoratedSimplex.Chain 4,
      FlattenedBloch.nu (evalChain FlattenedBloch.symbolOrZero c) =
        linearCombination ℤ (triangleWedge FlattenedBloch.numberWedge) (boundary 3 c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ m =>
      rw [evalChain_single, map_zsmul, nu_symbolOrZero_simplex,
        wedge_w0_w1 _ FlattenedBloch.numberWedge_self, boundary_single, map_zsmul, map_sum]
      simp only [map_smul, linearCombination_single, one_smul]
  exact (h c).trans (EquivariantChain.linearCombination_eq_zero_of_mapDomain_eq_zero _
    (fun (x : G) τ => triangleWedge_smul _ (ρ.toFun x) τ) hc)

end DecoratedSimplex

namespace FurtherNotions.FilledCusps

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The class of a framed cycle is a value on a relative cycle**, and it lies in the extended
Bloch group. -/
theorem exists_framed_value (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    letI := framedAction hΓ 3
    ∃ W : SChain X 3 →ₗ[ℤ] FlattenedBloch.PreBlochGroup,
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ c : FramedSimplex S.Γ 4 →₀ ℤ,
        mapDomain (Quotient.mk'' : FramedSimplex S.Γ 3 →
            MulAction.orbitRel.Quotient S.Γ (FramedSimplex S.Γ 3))
          (linearCombination ℤ (framedBoundary 3) c) = 0 →
        evalChain FlattenedBloch.symbolOrZero (c.mapDomain FramedSimplex.toSimplex) ∈
            FlattenedBloch.blochGroup ∧
          ∃ z : SChain X 3, (∀ τ ∈ (sbdry X 2 z).support,
            range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) ∧
            W z = evalChain FlattenedBloch.symbolOrZero (c.mapDomain FramedSimplex.toSimplex) := by
  obtain ⟨W, hWe, hWb, hW⟩ := h.exists_chain_value hΓ FlattenedBloch.symbolOrZero
    FlattenedBloch.symbolOrZero_fiveTerm
  refine ⟨W, hWe, hWb, fun c hc => ?_⟩
  obtain ⟨c', hc', e⟩ := exists_decorated_cycle hΓ hc
  rw [e _ FlattenedBloch.symbolOrZero_fiveTerm]
  exact ⟨evalChain_mem_blochGroup _ hc', hW c' hc'⟩

end FurtherNotions.FilledCusps

end
