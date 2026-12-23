/-
Hidden faces under smooth changes of the propagator.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.HiddenFaces
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.PairTotals
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.PointFibre
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.TwoVertexSum
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces

/-!
# All hidden faces under smooth changes

The hidden faces of an interaction that solves the classical master equation and is unimodular
vanish for every propagator that differs from a given one by a smooth form, if those of three or
more vertices vanish for the given one, and in dimension one those of two vertices, too.

## Main results

* `FurtherTheorems.BVBFVGluing.hiddenFacesVanish_add_smooth`
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {P : PolarisedManifold 0} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction 0 P.M ι}
  {G : GaugeData 0 P.M P.N} {x : P.M} {α : EuclideanSpace ℝ (Fin (0 + 1)) →
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) [⋀^Fin 0]→L[ℝ] ℝ}

/-- The faces of two points in terms of the two values of the propagator. -/
theorem edgesTotal_eq_pairFace (hα : IsClusterEdgeLimit G.eta x α)
    (hx : (𝓡∂ (0 + 1)).IsInteriorPoint x) (w : List (ι ⊕ ι)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (N : ℕ) :
    edgesTotal V G w x v N = (volume : Measure (ConfigurationVector 0 0 1)).real univ *
      pairFace V G x v (α lineUnit ![]) (α (-lineUnit) ![]) w.get N := by
  rw [edgesTotal, pairFace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pairTotal, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun place _ => ?_
  rw [collapsedGraphTotal_eq (F := fun τ es =>
      (volume : Measure (ConfigurationVector 0 0 1)).real univ *
        edgeValue (α lineUnit ![]) (α (-lineUnit) ![]) (es.count (0, 1)) (es.count (1, 0)) *
          pairValue V x v τ) _ w place v fun τ Q hQ => hiddenFaceIntegral_two hα hx hQ v,
    ← graphSum_const_mul, ← graphSum_const_mul]
  refine graphSum_congr_placed fun τ es hes => ?_
  rw [hes, hes, mul_assoc]
  rfl

/-- **All hidden faces in dimension one** vanish after a smooth change of the propagator if those of
two vertices do before. -/
theorem hiddenFacesVanish_add_smooth_of_dim_one (heta : IsSmoothOnTwoPoints P G.eta)
    (hcme : V.SatisfiesCME) (hU : V.IsUnimodular) (h : TwoVertexFacesVanish V G) {μ : P.PairForm 0}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) μ)
    (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1 - G.deg r)]→L[ℝ] ℝ) :
    HiddenFacesVanish V (G.withForms (G.eta + μ) χ χ') := by
  have heta' : IsSmoothOnTwoPoints P (G.eta + μ) :=
    isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 heta).add
        (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hμ)))
  intro j w x hx q v
  cases j with
  | succ j =>
    exact hiddenFaceTotal_succ_eq_zero_of_graphs j w x v fun E place =>
      hiddenFacesVanishBeyondTwo_of_integral (G := G.withForms (G.eta + μ) χ χ')
        (fun j x hx τ Q hQ q v => hiddenFaceIntegral_succ_eq_zero heta' hx hQ v) j w x hx q v E
        place
  | zero =>
    refine (twoVertexFacesVanish_iff (G := G.withForms (G.eta + μ) χ χ') heta' hcme).1
      (fun w x hx q v => (twoVertexFaceTotal_eq_zero_iff w x v).2 fun N => ?_) w x hx q v
    obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit heta hx
    obtain ⟨δ, hδ⟩ := exists_isClusterEdgeLimit_of_smooth hμ hx
    have hα' := isClusterEdgeLimit_add hα hδ
    rw [edgesTotal_eq_pairFace (G := G.withForms (G.eta + μ) χ χ') hα' hx]
    by_cases hC : (volume : Measure (ConfigurationVector 0 0 1)).real univ = 0
    · rw [hC, zero_mul]
    have hzero : ∀ (N : ℕ) {r : ℕ} (w : Fin r → ι ⊕ ι),
        pairFace V G x v (α lineUnit ![]) (α (-lineUnit) ![]) w N = 0 := fun N r w => by
      obtain ⟨l, hl, hw⟩ : ∃ (l : List (ι ⊕ ι)) (hl : l.length = r), l.get = w ∘ Fin.cast hl :=
        ⟨List.ofFn w, List.length_ofFn, funext fun c => List.get_ofFn w c⟩
      subst hl
      obtain rfl : l.get = w := hw
      have h1 := (twoVertexFaceTotal_eq_zero_iff l x v).1 (h l x hx q v) N
      rw [edgesTotal_eq_pairFace hα hx] at h1
      exact (mul_eq_zero.1 h1).resolve_left hC
    have h2 := pairFace_add hU x v _ _ hzero (δ ![]) N w.get
    refine mul_eq_zero_of_right _ (Eq.trans ?_ h2)
    let β : EuclideanSpace ℝ (Fin (0 + 1)) →
      (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) [⋀^Fin 0]→L[ℝ] ℝ :=
        fun _ => δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)
    have hval : ∀ y, (α + β) y ![] = α y ![] + δ ![] := fun y =>
      congrArg (α y ![] + ·) (congrArg δ (Subsingleton.elim _ _))
    refine Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) ?_
      (Finset.sum_congr rfl fun place _ => graphSum_withForms _ _ _ _)
    rw [hval, hval]

/-- **All hidden faces** vanish after a smooth change of the propagator if those of three or more
vertices, and in dimension one those of two vertices, do before. -/
theorem hiddenFacesVanish_add_smooth {n : ℕ} {P : PolarisedManifold n} {V : Interaction n P.M ι}
    {G : GaugeData n P.M P.N} (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hcme : V.SatisfiesCME) (hU : V.IsUnimodular) (h : HiddenFacesVanishBeyondTwo V G)
    (h0 : n = 0 → TwoVertexFacesVanish V G) {μ : P.PairForm n}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ) :
    HiddenFacesVanish V (G.withForms (G.eta + μ) χ χ') := by
  cases n with
  | zero => exact hiddenFacesVanish_add_smooth_of_dim_one heta hcme hU (h0 rfl) hμ χ χ'
  | succ n =>
    have h' := hiddenFacesVanishBeyondTwo_add_smooth (by omega) hincl heta h hμ χ χ'
    intro j w x hx q v
    cases j with
    | zero =>
      exact hiddenFaceTotal_zero_eq_zero (G := G.withForms (G.eta + μ) χ χ') (Nat.le_add_left 1 n)
        hincl (isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 heta).add
          (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hμ))))
        (fun _ => ⟨hcme, hU⟩) hx w v
    | succ j =>
      exact hiddenFaceTotal_succ_eq_zero_of_graphs j w x v fun E place => h' j w x hx q v E place

end FurtherTheorems.BVBFVGluing

end
