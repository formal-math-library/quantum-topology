import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lifting
import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Shift
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Outflow
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lifting
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.RootForm

/-!
# The gauge weight of lifted labels and its change over the vacuum

The gauge weight of lifted labels is the product over the vertices of their weights at the
roots. Balanced labels that lift the same configuration differ by a balanced chain `δ` over the
vacuum. Then the factors of the cochain that belong to an edge cancel between its two ends, and
the weight changes by the ribbon form of the two flows in the bicharacter and by a factor that
depends on `δ` alone.

## Main results

* `LatticeConjectures.PointedLift.outflow_balanced`: a chain without outflow balances at darts.
* `LatticeConjectures.PointedLift.ofMul_gaugeWeight_shift`: the change of the gauge weight.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

section Chains

variable {A : Type*} [AddCommGroup A] {D : Type*} [Fintype D] [DecidableEq D] {V E F : Type*}
  [DecidableEq V] {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- The flows of a chain without outflow balance round every dart. -/
theorem outflow_balanced (hΓ : Γ.IsTrivalent) {lam : E → A}
    (h : ∀ v, outflow Γ dir lam v = 0) (d : D) :
    flow Γ dir d (lam (Γ.edge d)) + flow Γ dir (Γ.rot d) (lam (Γ.edge (Γ.rot d))) +
      flow Γ dir (Γ.rot (Γ.rot d)) (lam (Γ.edge (Γ.rot (Γ.rot d)))) = 0 :=
  (outflow_eq hΓ lam d).symm.trans (h _)

omit [DecidableEq V] in
/-- A function of the edges, counted positive where an edge enters and negative where it leaves,
sums to zero over all darts. -/
theorem sum_signed_edge_eq_zero (hb : Γ.IsBranching dir) (h : E → A) :
    ∑ d, (if dir (Γ.edge d) = d then -h (Γ.edge d) else h (Γ.edge d)) = 0 := by
  refine Finset.sum_involution (fun d _ => Γ.flip d) (fun d _ => ?_) (fun d _ _ => Γ.flip_ne d)
    (fun d _ => Finset.mem_univ _) (fun d _ => Γ.flip_flip d)
  rw [Γ.edge_flip_apply]
  by_cases ho : dir (Γ.edge d) = d
  · simp [ho, (Γ.flip_ne d).symm]
  · simp [IsBranching.dir_edge_eq_flip hb ho, Γ.flip_ne d]

end Chains

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V]
  (Γ : CombinatorialMapB D V E F) (dir : E → D) (r : V → D)

/-- The gauge weight of lifted labels: the product of the weights of the vertices at the roots
`r`. -/
noncomputable def gaugeWeight (lam : E → A) : Circle :=
  ∏ v, K.vertexWeight Γ dir (fun d => lam (Γ.edge d)) (r v)

/-- The part of the change of the gauge weight that depends on the shift alone. -/
noncomputable def shiftConst (δ : E → A) : Additive Circle :=
  ∑ v, if dir (Γ.edge (r v)) = r v then
      -Additive.ofMul (K.μ (δ (Γ.edge (Γ.firstLeg dir (r v))))
        (δ (Γ.edge (Γ.secondLeg dir (r v)))))
    else Additive.ofMul (K.μ (δ (Γ.edge (Γ.firstLeg dir (r v))))
      (δ (Γ.edge (Γ.secondLeg dir (r v)))))

variable {Γ dir r}

/-- Moving balanced labels by a balanced chain over the vacuum changes the gauge weight by the
ribbon form of the two flows in the bicharacter and by a factor of the chain alone. -/
theorem ofMul_gaugeWeight_shift [DecidableEq V] (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hr : ∀ v, Γ.vert (r v) = v) (hroot : ∀ v, Γ.IsRoot dir (r v)) {lam δ : E → A}
    (hlam : ∀ v, outflow Γ dir lam v = 0) (hδ : ∀ v, outflow Γ dir δ v = 0)
    (hvac : ∀ e, K.proj (δ e) = T.one) :
    Additive.ofMul (K.gaugeWeight Γ dir r (lam + δ)) =
      Additive.ofMul (K.gaugeWeight Γ dir r lam) +
        ribbonForm Γ r dir K.bichar (fun d => flow Γ dir d (δ (Γ.edge d)))
          (fun d => flow Γ dir d (lam (Γ.edge d))) + K.shiftConst Γ dir r δ := by
  rw [ribbonForm_eq_sum_roots Γ r dir hΓ hr hroot _ _ (outflow_balanced hΓ hδ)
    (outflow_balanced hΓ hlam)]
  have hedge := sum_signed_edge_eq_zero hb (fun e => Additive.ofMul (K.μ (δ e) (lam e)))
  rw [sum_eq_sum_vert Γ r hΓ hr] at hedge
  conv_rhs => rw [← add_zero (Additive.ofMul (K.gaugeWeight Γ dir r lam)), ← hedge]
  simp only [gaugeWeight, shiftConst, ofMul_prod, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hl := ((isBalancedAt_iff hΓ lam (hroot v)).2 (hlam _))
  have hd := ((isBalancedAt_iff hΓ δ (hroot v)).2 (hδ _))
  simp only [IsBalancedAt] at hl hd
  obtain ⟨h1, h2⟩ := hroot v
  by_cases h : dir (Γ.edge (r v)) = r v
  · have e1 := h1.1 h
    have e2 := h2.1 h
    simp only [firstLeg, secondLeg, if_pos h] at hl hd ⊢
    simp only [vertexWeight, firstLeg, secondLeg, if_pos h, if_neg e1, if_neg e2, flow, hl, hd,
      Pi.add_apply, K.μ_shift (hvac _) (hvac _), ofMul_mul, ofMul_div, ofMul_inv, map_neg,
      AddMonoidHom.neg_apply, bichar_apply]
    abel
  · have e1 := not_not.1 (h1.not.1 h)
    have e2 := not_not.1 (h2.not.1 h)
    simp only [firstLeg, secondLeg, if_neg h] at hl hd ⊢
    simp only [vertexWeight, firstLeg, secondLeg, if_neg h, if_pos e1, if_pos e2, flow, hl, hd,
      Pi.add_apply, K.μ_shift (hvac _) (hvac _), ofMul_mul, ofMul_div, bichar_apply]
    abel

end LatticeConjectures.PointedLift
