import Canon.Lemmas.LatticeConjectures.Modular.LoopChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeChains
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeFit
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeLink
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeVertexFusion
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeVertexSplit
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeWeights
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FusionVisitLayer
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitLayer

/-!
# Loop operators as nets

A loop operator on admissible configurations is the operator of the open vertices of its curve,
rescaled by the weights of the fusion vertices. In the junctions of the visits both are sums over
the junctions with which the visits enter and leave: on an edge the link of the open vertices is
the weight of the junctions times their bends, and at a vertex a visit is its fitted factor times
its bends and the ratio of the fusion weights.

## Main results

* `LatticeConjectures.Modular.prod_scalarOf_timeLink_mul_visitWeight`: all edges together.
* `LatticeConjectures.Modular.visitAmplitude_eq`: a visit in the weights of its vertex.
* `LatticeConjectures.Modular.loopOp_mul_admissibleProjection_eq`: the loop operator is the
  rescaled net.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : PlaquetteCurves Γ P}

/-- Where the visits fit, the links of the edges are the weights of the junctions with their
bends. -/
theorem prod_scalarOf_timeLink_mul_visitWeight (hΓ : Γ.IsTrivalent) (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : (∏ v, L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v
        (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)) ≠ 0) :
    (∏ e, scalarOf (rawVec (pointLabel L fun _ => s) _ (timeJunctions L dep arr (b.1 e))
          (T.dartLabel Γ c (b.1 e)) ≫
        timeLink T L b (fun _ => s) B p e ▷ simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
          adjointHom (rawVec (pointLabel L fun _ => s) _
            (timeJunctions L dep arr (Γ.flip (b.1 e))) (T.dartLabel Γ c (b.1 e))))) *
        ∏ i, visitWeight T b L p s dep arr i =
      ∏ e, L.edgeLink T B b p s dep arr e := by
  have hv := fun v => Finset.prod_ne_zero_iff.1 h v (Finset.mem_univ _)
  have hs : ∀ e, scalarOf (rawVec (pointLabel L fun _ => s) _ (timeJunctions L dep arr (b.1 e))
        (T.dartLabel Γ c (b.1 e)) ≫
      timeLink T L b (fun _ => s) B p e ▷ simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
        adjointHom (rawVec (pointLabel L fun _ => s) _
          (timeJunctions L dep arr (Γ.flip (b.1 e))) (T.dartLabel Γ c (b.1 e)))) =
      L.edgeLink T B b p s dep arr e * L.edgeBend T b p s dep arr e := fun e => by
    obtain ⟨ch, hch⟩ := PlaquetteCurves.exists_timeChain hΓ (b.1 e) (hv _)
    obtain ⟨ch', hch'⟩ := PlaquetteCurves.exists_timeChain hΓ (Γ.flip (b.1 e)) (hv _)
    have key : ∀ {a₁ a₂ g g' : M} (_ : a₁ = T.dartLabel Γ c (b.1 e))
        (_ : a₂ = T.dartLabel Γ c (b.1 e))
        (ch : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p (b.1 e)) g a₁)
        (ch' : Chain T (pointLabel L fun _ => s) (timeWord L b.1 p (Γ.flip (b.1 e))) g' a₂),
        chainJunctions ch = timeJunctions L dep arr (b.1 e) →
        chainJunctions ch' = timeJunctions L dep arr (Γ.flip (b.1 e)) →
        scalarOf (rawVec (pointLabel L fun _ => s) _ (timeJunctions L dep arr (b.1 e))
            (T.dartLabel Γ c (b.1 e)) ≫
          timeLink T L b (fun _ => s) B p e ▷ simpleObj T (T.dartLabel Γ c (b.1 e)) ≫
            adjointHom (rawVec (pointLabel L fun _ => s) _
              (timeJunctions L dep arr (Γ.flip (b.1 e))) (T.dartLabel Γ c (b.1 e)))) =
          L.edgeLink T B b p s dep arr e * L.edgeBend T b p s dep arr e := by
      rintro _ _ g g' rfl rfl ch ch' hch hch'
      exact scalarOf_timeLink e ch hch ch' hch'
    exact key (by rw [b.2.1]) (by rw [Γ.edge_flip_apply, b.2.1]) ch ch' hch hch'
  have hβ : ∀ i, visitWeight T b L p s dep arr i ≠ 0 := fun i =>
    div_ne_zero (bendRatio_ne_zero _ _) (bendRatio_ne_zero _ _)
  rw [Finset.prod_congr rfl fun e _ => hs e, Finset.prod_mul_distrib, L.prod_edgeBend T b,
    mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hβ i), mul_one]

omit [Fintype V] [Fintype E] [DecidableEq E] in
open Classical in
/-- The amplitude of a visit is its fitted factor, rescaled by the weights of its bends and of the
fusion vertices. -/
theorem visitAmplitude_eq (hΓ : Γ.IsTrivalent) (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) :
    visitAmplitude L b.1 p (fun _ => s)
        (fun r i => combedLayer T L b (fun _ => s) B p r (decide (b.1 (Γ.edge r) = r)) i) dep arr =
      fun i => Matrix.of fun y' y => visitWeight T b L p s dep arr i *
        ((localFusionWeight T b _ (stateConfig Γ b.1 (Γ.vert (L.entryPoint p i).1) y') : ℂ) /
          localFusionWeight T b _ (stateConfig Γ b.1 (Γ.vert (L.entryPoint p i).1) y)) *
        L.fittedFactor T B b p s dep arr i y' y := by
  funext i
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert (L.entryPoint p i).1)
  rw [visitAmplitude, Finset.sum_eq_single r
    (fun r' _ hne => if_neg fun h => hne (b.2.isRoot_unique hΓ (h.1.trans hrv.symm) h.2 hr))
    (by simp), if_pos ⟨hrv, hr⟩]
  simp only [localFusionWeight_stateConfig T b hΓ hrv hr]
  by_cases ho : b.1 (Γ.edge r) = r
  · rw [decide_eq_true ho]
    obtain ⟨w, hw⟩ := exists_fusionVisitWalk hΓ hr ho (L.entryPoint_side p i) hrv.symm
    exact frameMatrix_combedLayer_of_fusionVisitFamily hΓ hr ho hrv.symm B hw
      fun A A' => visitLayer_fusionVisitFamily L T (fun _ => s) hΓ hr ho i.isLt hrv.symm B hw A A'
  · rw [decide_eq_false ho]
    obtain ⟨w, hw⟩ := exists_visitWalk hΓ hr ho (L.entryPoint_side p i) hrv.symm
    rw [frameMatrix_combedLayer_of_visitFamily hΓ hr ho hrv.symm B hw dep arr
      fun A A' => visitLayer_visitFamily hΓ hr ho i.isLt hrv.symm (fun _ => s) B hw A A']
    ext y' y
    simp [rootWeight, ho]

open Classical in
/-- **The bridge.** On admissible configurations the loop operator of a plaquette is the net of its
curve alone, labelled by the string and rescaled by the weights of the fusion vertices. -/
theorem loopOp_mul_admissibleProjection_eq (hΓ : Γ.IsTrivalent) (p : P) (s : M) :
    (L.loopOp T B b p s).toLinearMap * admissibleProjection T b =
      (fusionScale T b).conjAlgEquiv ℂ
        (netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap := by
  rw [netOperator_eq_sum_timeVec (T := T) hΓ, conjAlgEquiv_fusionScale_toEuclideanCLM,
    PlaquetteCurves.loopOp_eq_sum_prod_edgeLink_mul_prod hΓ, admissibleProjection,
    ← ContinuousLinearMap.toLinearMap_mul, ← map_mul]
  refine congrArg (fun A => (Matrix.toEuclideanCLM (𝕜 := ℂ) A).toLinearMap)
    (Matrix.ext fun c' c => ?_)
  rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
  · rw [if_pos hc, if_pos hc, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dep _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun arr _ => ?_
    rw [visitAmplitude_eq hΓ p s, prod_siteTensor_weighted]
    obtain ⟨f, hf⟩ : ∃ f, f = ∏ v, L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v
      (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) := ⟨_, rfl⟩
    rw [← hf]
    by_cases h0 : f = 0
    · simp [h0]
    · rw [← prod_scalarOf_timeLink_mul_visitWeight hΓ p s dep arr (hf ▸ h0)]
      have h1 := Complex.ofReal_ne_zero.2 (fusionWeight_pos T b c).ne'
      have h2 := Complex.ofReal_ne_zero.2 (fusionWeight_pos T b c').ne'
      push_cast
      field_simp
  · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]

end LatticeConjectures.Modular
