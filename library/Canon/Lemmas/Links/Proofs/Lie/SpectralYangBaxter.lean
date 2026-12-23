import Canon.Lemmas.Checks.YangBaxter.SkewSymmetry
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Tensor
import Canon.Published.Lie.OperatorYangBaxter

/-!
# The classical Yang–Baxter equation for endomorphisms and for tensors

The Killing form turns a function `r` with values in `g ⊗ g` into a family `R` of endomorphisms of
`g`, and the classical Yang–Baxter equation with spectral parameter into an equation for `R`.

This equation is defined twice in the library, as `LieAlgebra.SpectralEquation` for a simple Lie
algebra and as `Published.Lie.OperatorYangBaxterEquation`; the two are the same. The families `R`
with `LieAlgebra.IsSolutionOn R U` are those of the nondegenerate solutions `r` with
`LieAlgebra.IsDifferenceYangBaxterSolution r U`, for the open sets `U` that contain the origin.

## Main results

* `Published.Links.SpectralYangBaxter.spectralEquation_iff`: the equations for `R` agree.
* `Published.Links.SpectralYangBaxter.spectralEquation_contractCLM_iff`: the equations for `R` and
  for `r` agree.
* `Published.Links.SpectralYangBaxter.isSolutionOn_iff`: the solutions agree.
-/

noncomputable section

open TensorProduct Module Filter Topology Set LieAlgebra UniversalEnvelopingAlgebra

namespace Published.Links.SpectralYangBaxter

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The adjoints of an endomorphism for the Killing form agree. -/
theorem coe_killingAdjoint (f : g →L[ℂ] g) :
    (LieAlgebra.killingAdjoint f : Module.End ℂ g) = Lie.killingAdjoint (f : Module.End ℂ g) :=
  (LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate _ _ _ _).1
    fun x y => killingForm_killingAdjoint_left f x y

/-- **The equations for endomorphisms agree**: a family of endomorphisms of a simple Lie algebra
satisfies `LieAlgebra.SpectralEquation` exactly when it satisfies
`Published.Lie.OperatorYangBaxterEquation`. -/
theorem spectralEquation_iff (R : ℂ → g →L[ℂ] g) (x y : ℂ) :
    SpectralEquation R x y ↔
      Lie.OperatorYangBaxterEquation (fun z => (R z : Module.End ℂ g)) x y := by
  refine forall₂_congr fun η ζ => ?_
  rw [← coe_killingAdjoint]
  rfl

/-- The contraction of a tensor with the Killing form in its second leg. -/
theorem contractCLM_apply_eq (t : g ⊗[ℂ] g) (x : g) :
    contractCLM g t x = (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g t) x := by
  rw [contractCLM_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [LieModule.traceForm_comm ℂ g g b x]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The family of endomorphisms of a function with values in `g ⊗ g` satisfies the equation exactly
when the function satisfies the classical Yang–Baxter equation. -/
theorem spectralEquation_contractCLM_iff (r : ℂ → g ⊗[ℂ] g) (x y : ℂ) :
    SpectralEquation (fun z => contractCLM g (r z)) x y ↔
      ⁅legPair ℂ g 3 0 1 (r x), legPair ℂ g 3 0 2 (r (x + y))⁆ +
        ⁅legPair ℂ g 3 0 1 (r x), legPair ℂ g 3 1 2 (r y)⁆ +
        ⁅legPair ℂ g 3 0 2 (r (x + y)), legPair ℂ g 3 1 2 (r y)⁆ = 0 := by
  simp only [Ring.lie_def]
  refine ⟨fun h => ?_, fun h η ζ => ?_⟩
  · rw [sum_commutators_eq_tripleLegs, (BelavinDrinfeld.yangBaxterTriple_eq_zero_iff
      (IsKilling.killingForm_nondegenerate ℂ g) ⟨LieModule.traceForm_comm ℂ g g⟩
      (LieModule.traceForm_lieInvariant ℂ g g) _ _ _).2 fun η ζ => ?_, map_zero]
    have := h η ζ
    simpa only [killingAdjoint_contractCLM, ← contractCLM_apply, contractCLM_apply_eq,
      TensorProduct.comm_comm] using this
  · rw [killingAdjoint_contractCLM]
    exact killingContract_equation h η ζ

/-- A tensor is nondegenerate exactly when its endomorphism is bijective. -/
theorem bijective_contractCLM_iff (t : g ⊗[ℂ] g) :
    Function.Bijective (contractCLM g t) ↔ Function.Bijective
      (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g t)) := by
  refine ⟨fun h => ?_, bijective_contractCLM t⟩
  have hD (x : g) : dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g t)
      (killingForm ℂ g x) = LieAlgebra.killingAdjoint (contractCLM g t) x := by
    rw [killingAdjoint_contractCLM]
    clear h
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have hinj := (injective_iff_map_eq_zero (dualTensorHom ℂ (Dual ℂ g) g
    ((Dual.eval ℂ g).rTensor g t))).2 fun φ hφ => by
      obtain ⟨x, rfl⟩ :=
        (LinearMap.BilinForm.toDual (killingForm ℂ g) killingForm_nondegenerate').surjective φ
      have hx : x = 0 := killingForm_ext fun z => by
        obtain ⟨y, rfl⟩ := h.2 z
        rw [← killingForm_killingAdjoint_left, ← hD]
        exact (congrArg (fun v => killingForm ℂ g v y) hφ).trans (by simp)
      rw [hx, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).1 hinj⟩

/-- **The solutions agree**: the family of endomorphisms of a function `r` with values in `g ⊗ g`
satisfies `LieAlgebra.IsSolutionOn` on a set exactly when the set is open and contains the origin,
`r` satisfies `LieAlgebra.IsDifferenceYangBaxterSolution` there, and `r` is nondegenerate on the
connected component of the origin. As `LieAlgebra.contractCLM` is an equivalence, every family of
endomorphisms is that of exactly one `r`. -/
theorem isSolutionOn_iff (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) :
    IsSolutionOn (fun z => contractCLM g (r z)) U ↔ IsOpen U ∧ 0 ∈ U ∧
      IsDifferenceYangBaxterSolution r U ∧ IsNondegenerateOn r (connectedComponentIn U 0) := by
  constructor
  · intro h
    have hC : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ connectedComponentIn U 0 := nhdsWithin_le_nhds
      (h.isOpen.connectedComponentIn.mem_nhds (mem_connectedComponentIn h.zero_mem))
    obtain ⟨x, hx, hxC, -, hax⟩ :=
      (h.nondegenerate.and (hC.and h.eventually_mem_analyticAt)).exists
    refine ⟨h.isOpen, h.zero_mem, Checks.SpectralYangBaxter.isDifferenceYangBaxterSolution_iff r U
      |>.2 ⟨fun φ u hu => ?_, fun x hx y hy hxy h₁ h₂ h₁₂ =>
        (spectralEquation_contractCLM_iff r x y).1 (h.equation x y hx hy hxy
          (analyticAt_contractCLM_iff.2 h₁) (analyticAt_contractCLM_iff.2 h₂)
          (analyticAt_contractCLM_iff.2 h₁₂))⟩,
      x, hxC, analyticAt_contractCLM_iff.1 hax, (bijective_contractCLM_iff _).1 hx⟩
    let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (φ ∘ₗ (contractCLM g).symm.toLinearMap)
    exact ((h.meromorphic u hu).continuousLinearMap_apply L).congr
      (Eventually.of_forall fun z => by simp [L])
  · rintro ⟨hU, h0, hr, hnd⟩
    have hsub := connectedComponentIn_subset U 0
    have hC := isSolutionOn_contractCLM hU.connectedComponentIn isPreconnected_connectedComponentIn
      (mem_connectedComponentIn h0) ⟨fun φ u hu => hr.1 φ u (hsub hu), fun a b c h₁ h₂ h₃ =>
        hr.2 a b c (hsub h₁) (hsub h₂) (hsub h₃)⟩ hnd
    refine ⟨hU, h0, meromorphicOn_contractCLM hr.1, fun x y hx hy hxy h₁ h₂ h₁₂ =>
      (spectralEquation_contractCLM_iff r x y).2 ?_, hC.nondegenerate⟩
    exact ((Checks.SpectralYangBaxter.isDifferenceYangBaxterSolution_iff r U).1 hr).2 x hx y hy hxy
      (analyticAt_contractCLM_iff.1 h₁) (analyticAt_contractCLM_iff.1 h₂)
      (analyticAt_contractCLM_iff.1 h₁₂)

end Published.Links.SpectralYangBaxter
