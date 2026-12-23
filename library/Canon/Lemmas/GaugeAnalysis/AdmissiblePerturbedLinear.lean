/-
With any perturbation the end operator of a connection is linear on the weighted sections.
-/
import Canon.InstantonFloer.Framing
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.GaugeAnalysis.WeightedSubmodule

/-!
# Linearity of the end operators with a perturbation

On an oriented atlas the complex structure of a unit field carries pairs of forms to pairs of
forms.  At a connection the perturbed extended Hessian is linear on such pairs, hence so is the
operator that orients the connection, on the weighted sections.

## Main results

* `GaugeAnalysis.pairI_mem_pairForms`: the complex structure keeps pairs of forms.
* `GaugeAnalysis.isLinearOn_endOperator_of_isConnection`: linearity for every perturbation.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb InstantonFloer.Admissible
open InstantonWeb.FlatModel (smul_zero_end)
open SingularInstanton (IsLinearOn)

noncomputable section

namespace GaugeAnalysis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}

/-- The field in a second chart is the image of the field by the Jacobian. -/
theorem field_jacobian (ξ : UnitField g) {i j : A.Index} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (ν : Fin 3) :
    ξ.toFun j (ψ r) ν = ∑ μ, jacobian ψ r ν μ * ξ.toFun i r μ := by
  have e : ∑ μ, ξ.toFun i r μ • EuclideanSpace.single μ (1 : ℝ) = ξ.toFun i r := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (ξ.toFun i r)
  rw [← ξ.fderiv_lift i j U ψ hl r hr]
  conv_lhs => rw [← e, map_sum]
  simp [jacobian, mul_comm]

/-- The dual 1-form of the field transforms as a 1-form. -/
theorem flat_jacobian (ξ : UnitField g) {i j : A.Index} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (μ : Fin 3) :
    ξ.flat i r μ = ∑ ν, jacobian ψ r ν μ * ξ.flat j (ψ r) ν := by
  simp only [UnitField.flat, ← g.gram_lift i j U ψ hl r hr, field_jacobian ξ hl hr,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- On an oriented atlas the complex structure of the field carries pairs of a section and a
1-form to such pairs. -/
theorem pairI_mem_pairForms (hA : A.IsOriented) (ξ : UnitField g) {u : FramePair A}
    (hu : u ∈ pairForms P) : ξ.pairI u ∈ pairForms P := by
  classical
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hu
  have ht : ∀ i μ, ContDiffOn ℝ ∞ (fun x => ξ.toFun i x μ) (A.domain i) := fun i μ =>
    (contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i)) μ
  have hf : ∀ i μ, ContDiffOn ℝ ∞ (fun x => ξ.flat i x μ) (A.domain i) := fun i μ =>
    ContDiffOn.sum fun ν _ => (g.contDiffOn_gram i μ ν).mul (ht i ν)
  have hfst : P.IsZeroForm (ξ.pairI u).1 := by
    refine ⟨fun i => (ContDiffOn.sum fun μ _ => (ht i μ).smul (b1 i μ)).neg,
      fun i x hx => by simp [UnitField.pairI, b2 i x hx, smul_zero_end],
      fun i x => by simp [UnitField.pairI, star_neg_end3, star_sum_end3, b3],
      fun i j U ψ hl r hr hfree => ?_⟩
    have hb := b4 i j U ψ hl r hr hfree
    simp only [UnitField.pairI, field_jacobian ξ hl hr, Fin.sum_univ_three, neg_mul_end3,
      mul_neg_end3, add_mul, mul_add, smul_mul_end3, mul_smul_end3] at hb ⊢
    rw [← hb 0, ← hb 1, ← hb 2]
    module
  have hv : P.IsOneForm fun i x μ => ξ.flat i x μ • u.1 i x := by
    refine ⟨fun i μ => (hf i μ).smul (a1 i), fun i x hx =>
      funext fun μ => by simp [a2 i x hx, smul_zero_end],
      fun i x μ => by simp [a3], fun i j U ψ hl r hr hfree μ => ?_⟩
    simp only [flat_jacobian ξ hl hr μ, Fin.sum_univ_three, add_mul, smul_mul_end3, mul_smul_end3,
      ← a4 i j U ψ hl r hr hfree]
    module
  set β : FrameTwoForm A := fun i x α κ =>
    ξ.flat i x α • u.2 i x κ - ξ.flat i x κ • u.2 i x α
  have hβ : P.IsTwoForm β := by
    refine ⟨fun i α κ => ((hf i α).smul (b1 i κ)).sub ((hf i κ).smul (b1 i α)),
      fun i x hx => funext fun α => funext fun κ => by simp [β, b2 i x hx, smul_zero_end],
      fun i x α κ => ?_, fun i x α κ => by simp [β], fun i j U ψ hl r hr hfree α κ => ?_⟩
    · simp only [β, star_sub_end3, star_smul_end3, b3]
      module
    · have hb := b4 i j U ψ hl r hr hfree
      simp only [β, mul_sub, mul_smul_end3, ← hb, flat_jacobian ξ hl hr, Fin.sum_univ_three,
        add_mul, sub_mul, smul_mul_end3]
      module
  have hs : (fun i => (A.domain i).indicator (starTwo g β i)) = starTwo g β := by
    funext i x
    by_cases hx : x ∈ A.domain i
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      funext μ
      simp [starTwo, β, b2 i x hx, smul_zero_end]
  have hstar : P.IsOneForm (starTwo g β) := hs ▸ isOneForm_starTwo g hA hβ
  have h := (pairForms P).add_mem (x := ((ξ.pairI u).1, fun i x μ => ξ.flat i x μ • u.1 i x))
    (y := (0, starTwo g β)) ⟨hfst, hv⟩ ⟨(pairForms P).zero_mem.1, hstar⟩
  convert h using 1
  exact Prod.ext (add_zero _).symm rfl

variable [IsManifold I ∞ M] [T2Space M] {w : Set M} (π : Perturbation A univ w)
  (L : SpinLift P ((univ : Set M) \ (S ∪ w)))

/-- The deformed Hessian at a connection is linear on pairs of forms, at the points of the
charts. -/
theorem deformedHessian_linear (hA : A.IsOriented) (ξ : UnitField g) (s : ℝ) {B : FrameOneForm A}
    (hB : P.IsConnection B) {u v : FramePair A} (hu : u ∈ pairForms P) (hv : v ∈ pairForms P)
    (c : ℝ) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    let D := deformedHessian ξ π L s B
    (D (u + c • v)).1 i x = (D u + c • D v).1 i x ∧
      ∀ μ, (D (u + c • v)).2 i x μ = (D u + c • D v).2 i x μ := by
  set E := extendedHessian g π L B
  obtain ⟨a₁, a₂⟩ := extendedHessian_linear g π L hB hu hv c hx
  obtain ⟨e₁, e₂⟩ := extendedHessian_linear g π L hB (pairI_mem_pairForms hA ξ hu)
    (pairI_mem_pairForms hA ξ hv) c hx
  rw [← pairI_add_smul] at e₁ e₂
  obtain ⟨p₁, p₂⟩ := pairI_congr ξ (u := E (ξ.pairI (u + c • v)))
    (v := E (ξ.pairI u) + c • E (ξ.pairI v)) e₁ fun μ => congrFun e₂ μ
  rw [pairI_add_smul ξ (E (ξ.pairI u))] at p₁
  refine ⟨?_, fun μ => ?_⟩
  · simp only [deformedHessian, E, pairI_add_smul ξ u, Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at a₁ p₁ ⊢
    rw [a₁, p₁]
    module
  · have p := p₂ μ
    rw [pairI_add_smul ξ (E (ξ.pairI u))] at p
    have a := congrFun a₂ μ
    simp only [deformedHessian, E, pairI_add_smul ξ u, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at a p ⊢
    rw [a, p]
    module

omit [IsManifold I ∞ M] [T2Space M] in
/-- The operator along connections at a point of a chart, and outside its domain. -/
private theorem pathOperator_apply (ξ : UnitField g) (B : ℝ → FrameOneForm A) (s : ℝ → ℝ)
    (u : FramePairPath A) (t : ℝ) (i : A.Index) (x : Coord 3) :
    (x ∈ A.domain i →
      (pathOperator ξ π L B s u t).1 i x =
        deriv (fun r => (u r).1 i x) t + (deformedHessian ξ π L (s t) (B t) (u t)).1 i x ∧
      ∀ μ, (pathOperator ξ π L B s u t).2 i x μ =
        deriv (fun r => (u r).2 i x μ) t + (deformedHessian ξ π L (s t) (B t) (u t)).2 i x μ) ∧
    (x ∉ A.domain i → (pathOperator ξ π L B s u t).1 i x = 0 ∧
      ∀ μ, (pathOperator ξ π L B s u t).2 i x μ = 0) :=
  ⟨fun hx => ⟨if_pos hx, fun _ => if_pos hx⟩, fun hx => ⟨if_neg hx, fun _ => if_neg hx⟩⟩

private theorem add_smul_add (a b a' b' : End3) (c : ℝ) :
    a + c • a' + (b + c • b') = a + b + c • (a' + b') := by
  module

/-- An operator along connections is linear on the weighted sections. -/
theorem pathOperator_linear (hA : A.IsOriented) (ξ : UnitField g) {B : ℝ → FrameOneForm A}
    (hB : ∀ t, P.IsConnection (B t)) (s : ℝ → ℝ) {u v : FramePairPath A}
    (hu : u ∈ weightedSections P) (hv : v ∈ weightedSections P) (c : ℝ) :
    pathOperator ξ π L B s (u + c • v) =
      pathOperator ξ π L B s u + c • pathOperator ξ π L B s v := by
  funext t
  have hd : ∀ {q : FramePairPath A}, q ∈ weightedSections P → ∀ i, ∀ x ∈ A.domain i,
      DifferentiableAt ℝ (fun r => (q r).1 i x) t ∧
        ∀ μ, DifferentiableAt ℝ (fun r => (q r).2 i x μ) t := fun {q} hq i x hx => by
    have e : DifferentiableAt ℝ (fun r : ℝ => (r, x)) t := by fun_prop
    exact ⟨DifferentiableAt.comp (g := fun p : ℝ × Coord 3 => (q p.1).1 i p.2) t
        ((contDiffAt_fst hq hx t).differentiableAt (by simp)) e,
      fun μ => DifferentiableAt.comp (g := fun p : ℝ × Coord 3 => (q p.1).2 i p.2 μ) t
        ((contDiffAt_snd hq hx t μ).differentiableAt (by simp)) e⟩
  have key := pathOperator_apply π L ξ B s
  have ht : (u + c • v) t = u t + c • v t := rfl
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · change _ = (pathOperator ξ π L B s u t).1 i x + c • (pathOperator ξ π L B s v t).1 i x
    by_cases hx : x ∈ A.domain i
    · obtain ⟨h, -⟩ := deformedHessian_linear π L hA ξ (s t) (hB t) (hu.1 t) (hv.1 t) c hx
      have h' := (deriv_fun_add (g := fun r => c • (v r).1 i x) (hd hu i x hx).1
        ((hd hv i x hx).1.const_smul c)).trans
          (congrArg _ (deriv_fun_const_smul c (hd hv i x hx).1))
      rw [((key _ t i x).1 hx).1, ((key _ t i x).1 hx).1, ((key _ t i x).1 hx).1, ht, h]
      exact (congrArg (· + _) h').trans (add_smul_add _ _ _ _ c)
    · rw [((key _ t i x).2 hx).1, ((key _ t i x).2 hx).1, ((key _ t i x).2 hx).1, smul_zero_end,
        add_zero]
  · change _ = (pathOperator ξ π L B s u t).2 i x μ + c • (pathOperator ξ π L B s v t).2 i x μ
    by_cases hx : x ∈ A.domain i
    · obtain ⟨-, h⟩ := deformedHessian_linear π L hA ξ (s t) (hB t) (hu.1 t) (hv.1 t) c hx
      have h' := (deriv_fun_add (g := fun r => c • (v r).2 i x μ) ((hd hu i x hx).2 μ)
        (((hd hv i x hx).2 μ).const_smul c)).trans
          (congrArg _ (deriv_fun_const_smul c ((hd hv i x hx).2 μ)))
      rw [((key _ t i x).1 hx).2, ((key _ t i x).1 hx).2, ((key _ t i x).1 hx).2, ht, h]
      exact (congrArg (· + _) h').trans (add_smul_add _ _ _ _ c)
    · rw [((key _ t i x).2 hx).2, ((key _ t i x).2 hx).2, ((key _ t i x).2 hx).2, smul_zero_end,
        add_zero]

set_option synthInstance.maxHeartbeats 200000 in
-- the nested product of function spaces makes the search for the scalar action long
/-- **With any perturbation the end operator at a connection is linear on the weighted
sections.** -/
theorem isLinearOn_endOperator_of_isConnection (hA : A.IsOriented) (ξ : UnitField g)
    {α : FrameOneForm A} (hα : P.IsConnection α) :
    IsLinearOn (endOperator ξ π L α) (weightedSections P) (weightedSections P) := by
  have key := fun {u v : FramePairPath A} (hu : u ∈ weightedSections P)
      (hv : v ∈ weightedSections P) (c : ℝ) =>
    pathOperator_linear π L hA ξ (B := fun _ => α) (fun _ => hα)
      (fun t => Real.smoothTransition (-t)) hu hv c
  refine ⟨⟨weightedSubmodule P, rfl, fun u v => ?_, fun c u => ?_⟩, weightedSubmodule P, rfl⟩
  · simpa [endOperator] using key u.2 v.2 1
  · have h0 := key (zero_mem_weightedSections (P := P)) zero_mem_weightedSections 1
    simp only [one_smul, add_zero, left_eq_add] at h0
    simpa [endOperator, h0] using key (zero_mem_weightedSections (P := P)) u.2 c

end GaugeAnalysis

end
