/-
A product of a disjoint union with a further factor.
-/
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Map
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum

/-!
# Disjoint unions times a further factor

A manifold identified with `(M ⊕ N) × C` is the disjoint union of manifolds identified with
`M × C` and `N × C`.

## Main definitions

* `HandleCalculus.ClosedFactor.distribute dM dN dP`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {P' : Type*} [TopologicalSpace P'] [ChartedSpace H' P']
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {HC : Type*} [TopologicalSpace HC] {K : ModelWithCorners ℝ EC HC}
  {C : Type*} [TopologicalSpace C] [ChartedSpace HC C]

/-- A copy of `(M ⊕ N) × C` is the disjoint union of copies of `M × C` and of `N × C`. -/
def distribute (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C) (dN : N' ≃ₘ^∞⟮I', I.prod K⟯ N × C)
    (dP : P' ≃ₘ^∞⟮I', I.prod K⟯ (M ⊕ N) × C) : P' ≃ₘ^∞⟮I', I'⟯ M' ⊕ N' :=
  dP.trans ((Diffeomorph.prodComm I K (M ⊕ N) C ∞).trans
    ((Diffeomorph.prodSumDistrib I K M N C ∞).trans
      (Diffeomorph.sumCongrModel ((Diffeomorph.prodComm K I C M ∞).trans dM.symm)
        ((Diffeomorph.prodComm K I C N ∞).trans dN.symm))))

variable (dM : M' ≃ₘ^∞⟮I', I.prod K⟯ M × C) (dN : N' ≃ₘ^∞⟮I', I.prod K⟯ N × C)
  (dP : P' ≃ₘ^∞⟮I', I.prod K⟯ (M ⊕ N) × C)

/-- The inverse on the first summand. -/
@[simp]
theorem distribute_symm_inl (x : M') :
    (distribute dM dN dP).symm (Sum.inl x) = lift dM dP Sum.inl x :=
  rfl

/-- The inverse on the second summand. -/
@[simp]
theorem distribute_symm_inr (x : N') :
    (distribute dM dN dP).symm (Sum.inr x) = lift dN dP Sum.inr x :=
  rfl

/-- The distributivity on a point of the first summand. -/
theorem distribute_inl (a : M) (c : C) :
    distribute dM dN dP (dP.symm (Sum.inl a, c)) = Sum.inl (dM.symm (a, c)) := by
  refine (distribute dM dN dP).symm.injective ?_
  simp [lift]

/-- The distributivity on a point of the second summand. -/
theorem distribute_inr (b : N) (c : C) :
    distribute dM dN dP (dP.symm (Sum.inr b, c)) = Sum.inr (dN.symm (b, c)) := by
  refine (distribute dM dN dP).symm.injective ?_
  simp [lift]

/-- The distributivity preserves orientation. -/
theorem preserves_distribute [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ EC] [IsManifold I 1 M] [IsManifold I 1 N] [IsManifold I' 1 M']
    [IsManifold I' 1 N'] [IsManifold I' 1 P'] [IsManifold K 1 C]
    {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
    {oM' : Manifold.Orientation I' M'} {oN' : Manifold.Orientation I' N'}
    {oP' : Manifold.Orientation I' P'} {oC : Manifold.Orientation K C}
    (hM : oM'.Preserves (oM.prod oC) dM) (hN : oN'.Preserves (oN.prod oC) dN)
    (hP : oP'.Preserves ((oM.sum oN).prod oC) dP) :
    oP'.Preserves (oM'.sum oN') (distribute dM dN dP) := by
  have h : (oM'.sum oN').Preserves oP' (distribute dM dN dP).symm :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨fun x => preservesAt_lift dM dP hM hP (Manifold.Orientation.preserves_inl oM oN _)
        ((ContMDiff.inl (n := 1)).mdifferentiable (by simp) _),
      fun x => preservesAt_lift dN dP hN hP (Manifold.Orientation.preserves_inr oM oN _)
        ((ContMDiff.inr (n := 1)).mdifferentiable (by simp) _)⟩
  exact h.diffeomorph_symm

end HandleCalculus.ClosedFactor
