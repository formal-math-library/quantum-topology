import Canon.Lemmas.LatticeConjectures.Modular.GroundTrace
import Canon.Lemmas.LatticeConjectures.Modular.LoopNetwork
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FusionScale
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetCongr

/-!
# Loop operators on admissible configurations as nets

Suppose that on admissible configurations the loop operator of a plaquette is the net of its curve,
rescaled by `fusionScale`, that the nets of disjoint selections multiply to the net of their union,
that the net of no curve is the projection onto admissible configurations and that two nets of one
curve fuse by the fusion rules. Then the loop operators keep admissibility, fuse and commute there,
so the plaquette operators are commuting idempotents on admissible vectors, and the dimension of the
ground space is a weighted sum of the traces of the nets of all curves.

## Main results

* `LatticeConjectures.Modular.admissibleProjection_mul_mul`: what commutes with every vertex
  projection keeps admissibility.
* `LatticeConjectures.Modular.plaquetteOp_apply_plaquetteOp_self`,
  `LatticeConjectures.Modular.plaquetteOp_apply_comm`: commuting idempotents.
* `LatticeConjectures.Modular.finrank_groundSpace_eq_sum_netOperator`: the dimension.
-/

open CategoryTheory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- An operator that commutes with every vertex projection keeps admissibility. -/
theorem admissibleProjection_mul_mul
    {X : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hX : ∀ v, Commute (T.vertexProj Γ b v) X) :
    admissibleProjection T b * X.toLinearMap * admissibleProjection T b =
      X.toLinearMap * admissibleProjection T b := by
  refine LinearMap.ext fun w => ?_
  simp only [Module.End.mul_apply, ContinuousLinearMap.coe_coe]
  rw [admissibleProjection_apply_eq_iff]
  intro v
  have h := LinearMap.congr_fun (admissibleProjection_mul_self T b) w
  rw [Module.End.mul_apply, admissibleProjection_apply_eq_iff] at h
  rw [← mul_apply_eq_comp, (hX v).eq, mul_apply_eq_comp, h v]

variable {P : Type*} [DecidableEq P] {L : PlaquetteCurves Γ P} {B : T.Braiding}
  (hΓ : Γ.IsTrivalent)
  (hbridge : ∀ p s, (L.loopOp T B b p s).toLinearMap * admissibleProjection T b =
    (fusionScale T b).conjAlgEquiv ℂ
      (netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
  (hunion : ∀ (lab : P → M) (act₁ act₂ : P → Bool), (∀ p, act₁ p = true → act₂ p = false) →
    netOperator L act₁ lab B b * netOperator L act₂ lab B b =
      netOperator L (fun p => act₁ p || act₂ p) lab B b)
  (hempty : ∀ lab : P → M,
    (netOperator L (fun _ => false) lab B b).toLinearMap = admissibleProjection T b)
  (hfusion : ∀ p s t, netOperator L (fun q => decide (q = p)) (fun _ => s) B b *
      netOperator L (fun q => decide (q = p)) (fun _ => t) B b =
    ∑ u, (Fintype.card (T.V s t u) : ℂ) •
      netOperator L (fun q => decide (q = p)) (fun _ => u) B b)

include hbridge in
/-- With any labels the loop of a curve is the rescaled net of that curve. -/
theorem loopOp_mul_admissibleProjection (lab : P → M) (p : P) :
    (L.loopOp T B b p (lab p)).toLinearMap * admissibleProjection T b =
      (fusionScale T b).conjAlgEquiv ℂ
        (netOperator L (fun q => decide (q = p)) lab B b).toLinearMap := by
  rw [hbridge, netOperator_congr (lab' := lab) L (fun q hq => ?_) B b]
  rw [of_decide_eq_true hq]

include hΓ in
omit [DecidableEq P] in
/-- Two loop operators after the projection are two loop operators each after the projection. -/
theorem loopOp_mul_loopOp_mul (p q : P) (s t : M) :
    (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b q t).toLinearMap *
        admissibleProjection T b =
      (L.loopOp T B b p s).toLinearMap * admissibleProjection T b *
        ((L.loopOp T B b q t).toLinearMap * admissibleProjection T b) := by
  rw [mul_assoc, mul_assoc, ← mul_assoc (admissibleProjection T b),
    admissibleProjection_mul_mul fun v => PlaquetteCurves.commute_vertexProj_loopOp hΓ v q t]

include hΓ hbridge hfusion in
/-- The loops of one plaquette fuse by the fusion rules on admissible configurations. -/
theorem loopOp_mul_loopOp_eq_sum (p : P) (s t : M) :
    (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b p t).toLinearMap *
        admissibleProjection T b =
      (∑ u, (Fintype.card (T.V s t u) : ℂ) • (L.loopOp T B b p u).toLinearMap) *
        admissibleProjection T b := by
  rw [loopOp_mul_loopOp_mul hΓ, hbridge, hbridge, ← map_mul,
    ← ContinuousLinearMap.toLinearMap_mul, hfusion, Finset.sum_mul,
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_mul_assoc, hbridge, ContinuousLinearMap.toLinearMap_smul, map_smul]

include hΓ hbridge hunion in
/-- The loops of two plaquettes commute on admissible configurations. -/
theorem loopOp_mul_loopOp_comm {p q : P} (hpq : p ≠ q) (s t : M) :
    (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b q t).toLinearMap *
        admissibleProjection T b =
      (L.loopOp T B b q t).toLinearMap * (L.loopOp T B b p s).toLinearMap *
        admissibleProjection T b := by
  set lab : P → M := Function.update (fun _ => s) q t with hlab
  have hp : lab p = s := Function.update_of_ne hpq _ _
  have hq : lab q = t := Function.update_self _ _ _
  rw [loopOp_mul_loopOp_mul hΓ, loopOp_mul_loopOp_mul hΓ, ← hp, ← hq,
    loopOp_mul_admissibleProjection hbridge, loopOp_mul_admissibleProjection hbridge,
    ← map_mul, ← map_mul,
    ← ContinuousLinearMap.toLinearMap_mul, ← ContinuousLinearMap.toLinearMap_mul,
    hunion lab _ _ (fun r hr => decide_eq_false (by rw [of_decide_eq_true hr]; exact hpq)),
    hunion lab _ _ (fun r hr => decide_eq_false (by rw [of_decide_eq_true hr]; exact hpq.symm))]
  simp only [Bool.or_comm]

include hΓ hbridge hfusion in
/-- A plaquette operator is idempotent on admissible vectors. -/
theorem plaquetteOp_apply_plaquetteOp_self
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) (p : P) :
    L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x := by
  have h := LinearMap.congr_fun
    (plaquetteOp_mul_self_mul T b L B p (loopOp_mul_loopOp_eq_sum hΓ hbridge hfusion p)) x
  simpa [Module.End.mul_apply, (admissibleProjection_apply_eq_iff T b x).2 hx] using h

include hΓ hbridge hunion in
/-- The plaquette operators commute on admissible vectors. -/
theorem plaquetteOp_apply_comm
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) (p q : P) :
    L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
      L.plaquetteOp T B b q (L.plaquetteOp T B b p x) := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  have h := LinearMap.congr_fun
    (plaquetteOp_mul_comm_mul T b L B p q (loopOp_mul_loopOp_comm hΓ hbridge hunion hpq)) x
  simpa [Module.End.mul_apply, (admissibleProjection_apply_eq_iff T b x).2 hx] using h

include hbridge hunion hempty in
/-- The product of the loops of different plaquettes is the rescaled net of their curves. -/
theorem prod_loopOp_mul_admissibleProjection (lab : P → M) : ∀ {l : List P}, l.Nodup →
    (l.map fun p => (L.loopOp T B b p (lab p)).toLinearMap).prod * admissibleProjection T b =
      (fusionScale T b).conjAlgEquiv ℂ (netOperator L (fun q => decide (q ∈ l)) lab B b).toLinearMap
  | [], _ => by
    rw [List.map_nil, List.prod_nil, one_mul, ← conjAlgEquiv_fusionScale_admissibleProjection,
      ← hempty lab]
    simp
  | p :: l, hl => by
    obtain ⟨hp, hl'⟩ := List.nodup_cons.1 hl
    have ih := prod_loopOp_mul_admissibleProjection lab hl'
    have hq : admissibleProjection T b *
        ((l.map fun p => (L.loopOp T B b p (lab p)).toLinearMap).prod * admissibleProjection T b) =
        (l.map fun p => (L.loopOp T B b p (lab p)).toLinearMap).prod *
          admissibleProjection T b := by
      rw [ih, ← conjAlgEquiv_fusionScale_admissibleProjection, ← map_mul, ← hempty lab,
        ← ContinuousLinearMap.toLinearMap_mul, hunion lab _ _ fun _ h => Bool.noConfusion h]
      simp
    rw [List.map_cons, List.prod_cons, mul_assoc, ← hq, ← mul_assoc, ih,
      loopOp_mul_admissibleProjection hbridge, ← map_mul, ← ContinuousLinearMap.toLinearMap_mul,
      hunion lab _ _ fun r hr => decide_eq_false (by rw [of_decide_eq_true hr]; exact hp)]
    simp [List.mem_cons]

include hΓ hbridge hunion hempty hfusion in
/-- **The dimension of the ground space from the nets of all curves.** -/
theorem finrank_groundSpace_eq_sum_netOperator [Fintype P] :
    (Module.finrank ℂ (L.groundSpace T B b) : ℂ) =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ Fintype.card P *
        ∑ σ : P → M, (∏ p, (T.qdim (σ p) : ℂ)) *
          LinearMap.trace ℂ _ (netOperator L (fun _ => true) σ B b).toLinearMap := by
  let e := (Fintype.equivFin P).symm
  rw [finrank_groundSpace_eq_trace T b L B
    (fun p s => admissibleProjection_mul_mul fun v =>
      PlaquetteCurves.commute_vertexProj_loopOp hΓ v p s)
    (loopOp_mul_loopOp_eq_sum hΓ hbridge hfusion)
    (fun p q hpq => loopOp_mul_loopOp_comm hΓ hbridge hunion hpq) e]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Eq.trans ?_ (LinearMap.trace_conj' _ (fusionScale T b))
  congr 1
  have hall : (fun q => decide (q ∈ List.ofFn e)) = fun _ => true :=
    funext fun q => decide_eq_true (List.mem_ofFn.2 ⟨e.symm q, e.apply_symm_apply q⟩)
  have h := prod_loopOp_mul_admissibleProjection hbridge hunion hempty σ
    (List.nodup_ofFn.2 e.injective)
  rw [List.map_ofFn, hall] at h
  exact h

end LatticeConjectures.Modular
