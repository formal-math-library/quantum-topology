/-
The term of interpolating data in an order of the scale as a map of the connection.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameOrders
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FieldMap

/-!
# The lift of the term of interpolating data

In an order `n` of the scale the term of interpolating data at a time is a map of the connection
read in that order, Lipschitz on balls uniformly in the time: the brackets are bilinear, the
multiplications by the data are bounded in the time, and the derivatives of the gradients are
those of smooth maps with bounded derivatives at bounded parameters.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_gradientLift`: the derivative of the gradient.
* `FarTopology.InstantonClosed.Cylinder.exists_homotopyTermLift`: the map of the connection.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A map Lipschitz on balls, after a bounded operator, is Lipschitz on balls. -/
theorem norm_apply_comp_sub_le {E : Type*} [NormedAddCommGroup E] {T : X →L[ℝ] Y} {Φ : Y → E}
    {a R L : ℝ} (hL : 0 ≤ L) (hT : ‖T‖ ≤ a)
    (hΦ : ∀ x y, ‖x‖ ≤ a * R → ‖y‖ ≤ a * R → ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) {x y : X}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖Φ (T x) - Φ (T y)‖ ≤ L * a * ‖x - y‖ := by
  refine (hΦ _ _ ((T.le_of_opNorm_le hT x).trans (mul_le_mul_of_nonneg_left hx
    ((norm_nonneg T).trans hT))) ((T.le_of_opNorm_le hT y).trans (mul_le_mul_of_nonneg_left hy
      ((norm_nonneg T).trans hT)))).trans ?_
  rw [mul_assoc, ← map_sub]
  exact mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT _) hL

/-- Conjugation by bounded operators keeps a Lipschitz bound. -/
theorem norm_comp_comp_sub_le {O : Y →L[ℝ] X} {I : X →L[ℝ] Y} {A B : Y →L[ℝ] Y} {a b L : ℝ}
    (hO : ‖O‖ ≤ a) (hI : ‖I‖ ≤ b) (h : ‖A - B‖ ≤ L) :
    ‖O ∘L A ∘L I - O ∘L B ∘L I‖ ≤ a * L * b := by
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, mul_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hO ?_ (norm_nonneg _)
    ((norm_nonneg O).trans hO))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h hI (norm_nonneg _) ((norm_nonneg _).trans h))

/-- A combination of brackets and three Lipschitz maps, the first two with coefficients of size at
most one, between bounded multiplications is Lipschitz. -/
theorem norm_combination_sub_le {V O I : X →L[ℝ] X} {S : X →L[ℝ] X →L[ℝ] X}
    {Φ₁ Φ₂ Φ₃ : X → X →L[ℝ] X} {c₁ c₂ a b L : ℝ} (hO : ‖O‖ ≤ a) (hI : ‖I‖ ≤ b)
    (h₁ : |c₁| ≤ 1) (h₂ : |c₂| ≤ 1) {x y : X} (hΦ₁ : ‖Φ₁ x - Φ₁ y‖ ≤ L * ‖x - y‖)
    (hΦ₂ : ‖Φ₂ x - Φ₂ y‖ ≤ L * ‖x - y‖) (hΦ₃ : ‖Φ₃ x - Φ₃ y‖ ≤ L * ‖x - y‖) :
    ‖(V - S x - O ∘L (c₁ • Φ₁ x + c₂ • Φ₂ x + Φ₃ x) ∘L I) -
        (V - S y - O ∘L (c₁ • Φ₁ y + c₂ • Φ₂ y + Φ₃ y) ∘L I)‖ ≤
      (‖S‖ + a * (3 * L) * b) * ‖x - y‖ := by
  have hc : ∀ {c : ℝ} {Z : X →L[ℝ] X}, |c| ≤ 1 → ‖Z‖ ≤ L * ‖x - y‖ → ‖c • Z‖ ≤ L * ‖x - y‖ :=
    fun {c Z} hc hZ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg Z) hc).trans hZ
  have hsum : ‖(c₁ • Φ₁ x + c₂ • Φ₂ x + Φ₃ x) - (c₁ • Φ₁ y + c₂ • Φ₂ y + Φ₃ y)‖ ≤
      3 * L * ‖x - y‖ := by
    rw [add_sub_add_comm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (hc h₁ hΦ₁) (hc h₂ hΦ₂))) hΦ₃).trans_eq ?_)
    ring
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_left, ← map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add ((S.le_opNorm _).trans_eq (by rw [norm_sub_rev]))
    (norm_comp_comp_sub_le hO hI hsum)).trans_eq ?_)
  ring

/-- A family Lipschitz in both arguments on balls, conjugated to another space, is one. -/
theorem exists_lipschitz_conj {Z : Type*} [NormedAddCommGroup Z] {Φ : Z → Y → Y →L[ℝ] Y}
    (hΦ : ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ η η' x y, ‖η‖ ≤ R → ‖η'‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖Φ η x - Φ η' y‖ ≤ L * (‖η - η'‖ + ‖x - y‖)) (T : X →L[ℝ] Y) (W : Y →L[ℝ] X) (R : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ η η' x y, ‖η‖ ≤ R → ‖η'‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖W ∘L Φ η (T x) ∘L T - W ∘L Φ η' (T y) ∘L T‖ ≤ L * (‖η - η'‖ + ‖x - y‖) := by
  obtain ⟨L, hL, hLb⟩ := hΦ (max R (‖T‖ * R))
  refine ⟨‖W‖ * (L * (‖T‖ + 1)) * ‖T‖, by positivity, fun η η' x y hη hη' hx hy => ?_⟩
  have hT : ∀ z : X, ‖z‖ ≤ R → ‖T z‖ ≤ max R (‖T‖ * R) := fun z hz =>
    ((T.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg T))).trans (le_max_right _ _)
  refine (norm_comp_comp_sub_le le_rfl le_rfl ((hLb η η' _ _ (hη.trans (le_max_left _ _))
    (hη'.trans (le_max_left _ _)) (hT x hx) (hT y hy)).trans (mul_le_mul_of_nonneg_left
      (c := (‖T‖ + 1) * (‖η - η'‖ + ‖x - y‖)) ?_ hL))).trans_eq (by ring)
  rw [← map_sub]
  nlinarith [T.le_opNorm (x - y), norm_nonneg (η - η'), norm_nonneg (x - y), norm_nonneg T]

/-- A combination of brackets and three maps between multiplications through an embedding. -/
theorem combination_apply {S₀ : Type*} [AddCommGroup S₀] [Module ℝ S₀] (ι : S₀ →ₗ[ℝ] X)
    {V O I T : X →L[ℝ] X} {S : X →L[ℝ] X →L[ℝ] X} {Φ₁ Φ₂ Φ₃ : X → X →L[ℝ] X} {c₁ c₂ : ℝ}
    {v br o i g₁ g₂ g₃ : S₀ → S₀} {f f₁ u : S₀} (hV : V (ι u) = ι (v u))
    (hS : S (ι f) (ι u) = ι (br u)) (hI : I (ι u) = ι (i u)) (hT : T (ι f) = ι f₁)
    (hO : ∀ w, O (ι w) = ι (o w)) (h₁ : ∀ w, Φ₁ (ι f₁) (ι w) = ι (g₁ w))
    (h₂ : ∀ w, Φ₂ (ι f₁) (ι w) = ι (g₂ w)) (h₃ : ∀ w, Φ₃ (ι f₁) (ι w) = ι (g₃ w)) :
    (V - S (ι f) - O ∘L (c₁ • Φ₁ (T (ι f)) + c₂ • Φ₂ (T (ι f)) + Φ₃ (T (ι f))) ∘L I) (ι u) =
      ι (v u - br u - o (c₁ • g₁ (i u) + c₂ • g₂ (i u) + g₃ (i u))) := by
  simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply, hV, hS, hI, hT, h₁,
    h₂, h₃, ← map_smul, ← map_add, hO, ← map_sub]

/-- Such a combination after bounded operators is Lipschitz on balls, uniformly in the index. -/
theorem exists_lipschitz_combination {κ Z Z' : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Z']
    {V O I T : κ → X →L[ℝ] X} {S : X →L[ℝ] X →L[ℝ] X} {Φ : Z → X → X →L[ℝ] X}
    {Φ' : Z' → X → X →L[ℝ] X}
    (hΦ : ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ η x y, ‖η‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖Φ η x - Φ η y‖ ≤ L * ‖x - y‖)
    (hΦ' : ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ η x y, ‖η‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖Φ' η x - Φ' η y‖ ≤ L * ‖x - y‖) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, ‖O t‖ ≤ C ∧ ‖I t‖ ≤ C ∧ ‖T t‖ ≤ C) {c₁ c₂ : κ → ℝ}
    (hc : ∀ t, |c₁ t| ≤ 1 ∧ |c₂ t| ≤ 1) (η₁ : Z) (η₂ : Z') {η₃ : κ → Z} {Cη : ℝ}
    (hη : ∀ t, ‖η₃ t‖ ≤ Cη) (R : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖(V t - S x - O t ∘L (c₁ t • Φ η₁ (T t x) + c₂ t • Φ' η₂ (T t x) + Φ (η₃ t) (T t x)) ∘L I t) -
        (V t - S y - O t ∘L (c₁ t • Φ η₁ (T t y) + c₂ t • Φ' η₂ (T t y) + Φ (η₃ t) (T t y)) ∘L
          I t)‖ ≤ L * ‖x - y‖ := by
  set R' := max (max ‖η₁‖ ‖η₂‖) (max Cη (C * R))
  obtain ⟨L, hL, hLb⟩ := hΦ R'
  obtain ⟨L', hL', hLb'⟩ := hΦ' R'
  refine ⟨‖S‖ + C * (3 * (max L L' * C)) * C, by positivity, fun t x y hx hy => ?_⟩
  obtain ⟨hOt, hIt, hTt⟩ := hb t
  have hball : ∀ z : X, ‖z‖ ≤ C * R → ‖z‖ ≤ R' := fun z hz =>
    hz.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine norm_combination_sub_le (Φ₁ := fun z => Φ η₁ (T t z)) (Φ₂ := fun z => Φ' η₂ (T t z))
    (Φ₃ := fun z => Φ (η₃ t) (T t z)) hOt hIt (hc t).1 (hc t).2 ?_ ?_ ?_
  · exact norm_apply_comp_sub_le (le_max_of_le_left hL) hTt (fun p q hp hq =>
      (hLb η₁ p q ((le_max_left _ _).trans (le_max_left _ _)) (hball p hp) (hball q hq)).trans
        (mul_le_mul_of_nonneg_right (le_max_left L L') (norm_nonneg _))) hx hy
  · exact norm_apply_comp_sub_le (le_max_of_le_left hL) hTt (fun p q hp hq =>
      (hLb' η₂ p q ((le_max_right _ _).trans (le_max_left _ _)) (hball p hp) (hball q hq)).trans
        (mul_le_mul_of_nonneg_right (le_max_right L L') (norm_nonneg _))) hx hy
  · exact norm_apply_comp_sub_le (le_max_of_le_left hL) hTt (fun p q hp hq =>
      (hLb (η₃ t) p q ((hη t).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (hball p hp) (hball q hq)).trans
        (mul_le_mul_of_nonneg_right (le_max_left L L') (norm_nonneg _))) hx hy

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The lifts of a path of order zero to an order are bounded and are the path on the fields. -/
theorem IsZeroOrderPath.exists_lift_bound {A : Form M} {hA : IsConnection A}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath hA K B) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Bs : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ),
      (∀ t, ‖Bs t‖ ≤ C) ∧
      ∀ t u, Bs t ((solvableOperator_extendedHessianEnd hA).embed n u) =
        (solvableOperator_extendedHessianEnd hA).embed n (K t u) := by
  obtain ⟨Bs, hBs, hl⟩ := hK.exists_lifts
  obtain ⟨C, hC⟩ := (hBs n hn 0).exists_bound
  exact ⟨Bs n, C, hC, fun t u =>
    (solvableOperator_extendedHessianEnd hA).injective_inclusion_pow n (by
      rw [hl n hn, inclusion_pow_embed_self, inclusion_pow_embed_self, hK.apply_coe])⟩

/-- A multiplication lifts to every order from the second. -/
theorem exists_mulField_lift (Z : M → imaginaryValues →L[ℝ] imaginaryValues)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z) {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      ∀ u, T ((trivialScale e).embed n u) = (trivialScale e).embed n (mulField Z hZ u) :=
  ⟨_, SolvableOperator.scaleMap_embed
    ((isJetBounded_mulField Z hZ).isScaleBounded isConnection_trivial hn)⟩

/-- **The derivative of the gradient in an order** is a map of the parameter and the connection,
Lipschitz in both on balls. -/
theorem exists_gradientLift (P : PerturbationFamily e) {n : ℕ} (hn : 2 ≤ n) :
    ∃ Φ : P.Element → Completion (PairFields e) →
        Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ (η : P.Element) {A : Form M} (hA : IsConnection A) (u : PairFields e),
        Φ η ((trivialScale e).embed n (formField e A hA)) ((trivialScale e).embed n u) =
          (trivialScale e).embed n (gradientDerivEnd P η hA u)) ∧
      ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ η η' x y, ‖η‖ ≤ R → ‖η'‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖Φ η x - Φ η' y‖ ≤ L * (‖η - η'‖ + ‖x - y‖) := by
  obtain ⟨G, hGc, hGb, -, hGd⟩ :=
    exists_contDiff_gradientMap P (isConnection_trivial (M := M)) hn
  refine ⟨fun η x => fderiv ℝ G (η, x) ∘L ContinuousLinearMap.inr ℝ _ _,
    fun η A hA u => ?_, fun R => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [hGd η 0 (formField e A hA) u]
    have h2 : 0 + (toPair (formField e A hA)).2 = A := by rw [toPair_formField, zero_add]
    refine congrArg _ ?_
    rw [(hessianEnd_apply_congr P η hA
      (isConnection_add_snd_toPair isConnection_trivial (formField e A hA)) h2 u).2, add_eq_right]
    refine toPair_injective ?_
    rw [toPair_formField, map_zero]
    refine Prod.ext rfl (funext fun a => funext fun y => ?_)
    exact (tsum_congr fun i => zero_smul ℝ _).trans tsum_zero
  · obtain ⟨L, -, hL⟩ := exists_lipschitzOnWith_of_bound hGc hGb R
    refine ⟨L, L.2, fun η η' x y hη hη' hx hy => ?_⟩
    rw [← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans ?_)
    refine (hL.norm_sub_le (mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨hη, hx⟩))
      (mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨hη', hy⟩))).trans ?_
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    exact mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) L.2

/-- The multiplications which move the derivative of the gradient of a second frame, in an
order. -/
theorem exists_movingLifts (e e' : OrientedFrame o) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : Completion (PairFields e) →L[ℝ] Completion (PairFields e'))
      (W : Completion (PairFields e') →L[ℝ] Completion (PairFields e)),
      (∀ u, T ((trivialScale e).embed n u) = (trivialScale e').embed n
        ((frameFields e e').symm (mulField _ (contMDiff_secondInner (e := e) (e' := e')) u))) ∧
      ∀ v, W ((trivialScale e').embed n v) = (trivialScale e).embed n
        (mulField _ (contMDiff_secondOuter (e := e) (e' := e')) (frameFields e e' v)) := by
  obtain ⟨U, hU, -⟩ := exists_orderCongr e e' n
  obtain ⟨N, hN⟩ := exists_mulField_lift (e := e) _ (contMDiff_secondInner (e := e) (e' := e')) hn
  obtain ⟨O, hO⟩ := exists_mulField_lift (e := e) _ (contMDiff_secondOuter (e := e) (e' := e')) hn
  refine ⟨(U.symm : Completion (PairFields e) →L[ℝ] Completion (PairFields e')) ∘L N,
    O ∘L (U : Completion (PairFields e') →L[ℝ] Completion (PairFields e)),
    fun u => ?_, fun v => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hN, ContinuousLinearEquiv.coe_coe,
      U.symm_apply_eq, hU, LinearIsometryEquiv.apply_symm_apply]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hU, hO]

/-- The derivative of the gradient of a second frame in an order, moved to the first between
multiplications. -/
theorem exists_movedGradientLift (P' : PerturbationFamily e') {n : ℕ} (hn : 2 ≤ n) :
    ∃ Φ : P'.Element → Completion (PairFields e) →
        Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ (η : P'.Element) {b : Form M} (hb : IsConnection b)
        (hb' : IsConnection (matForm (e.transition e') b)) (u : PairFields e),
        Φ η ((trivialScale e).embed n (formField e b hb)) ((trivialScale e).embed n u) =
          (trivialScale e).embed n (mulField _ (contMDiff_secondOuter (e := e) (e' := e'))
            ((frameFields e e').toLinearEquiv.conj (gradientDerivEnd P' η hb')
              (mulField _ (contMDiff_secondInner (e := e) (e' := e')) u)))) ∧
      ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ η η' x y, ‖η‖ ≤ R → ‖η'‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖Φ η x - Φ η' y‖ ≤ L * (‖η - η'‖ + ‖x - y‖) := by
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_gradientLift P' hn
  obtain ⟨T, W, hT, hW⟩ := exists_movingLifts e e' hn
  refine ⟨fun η x => W ∘L Φ η (T x) ∘L T, fun η b hb hb' u => ?_,
    exists_lipschitz_conj hΦL T W⟩
  simp only [ContinuousLinearMap.comp_apply, hT, frameFields_symm_mulField_formField hb hb', hΦ,
    hW, LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearIsometryEquiv.toLinearEquiv_symm]

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- The smooth step is between zero and one. -/
theorem abs_smoothTransition_le (t : ℝ) :
    |Real.smoothTransition t| ≤ 1 ∧ |1 - Real.smoothTransition t| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The multiplications of the term in an order, bounded in the time. -/
theorem exists_homotopyMultipliers {n : ℕ} (hn : 2 ≤ n) :
    ∃ (V O I T : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ),
      (∀ t, ‖O t‖ ≤ C ∧ ‖I t‖ ≤ C ∧ ‖T t‖ ≤ C) ∧
      (∀ t u, V t ((trivialScale e).embed n u) = (trivialScale e).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_velocityMultiplier H) t) u)) ∧
      (∀ t u, O t ((trivialScale e).embed n u) = (trivialScale e).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_outerMultiplier H) t) u)) ∧
      (∀ t u, I t ((trivialScale e).embed n u) = (trivialScale e).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_innerMultiplier H) t) u)) ∧
      ∀ t {A : Form M} (hA : IsConnection A)
        (hA₁ : IsConnection (matForm ((H.frame t).transition e) A)),
        T t ((trivialScale e).embed n (formField e A hA)) =
          (trivialScale e).embed n (formField e _ hA₁) := by
  have hVl : ∀ t, t ≤ -1 → H.frameVelocity t = fun _ => 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.1]
  have hVr : ∀ t, 1 ≤ t → H.frameVelocity t = fun _ => 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.2]
  have hFl : ∀ t, t ≤ -1 → H.frame t = e := fun t ht => H.frame_left t (by linarith)
  obtain ⟨_, hV⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_velocityMultiplier H) (R := 1)
    (fun t ht => by funext x; simp [hVl t ht, hVl _ le_rfl])
    fun t ht => by funext x; simp [hVr t ht, hVr _ le_rfl]
  obtain ⟨_, hO⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_outerMultiplier H) (R := 1)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl])
    fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  obtain ⟨_, hI⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial
    (isSmoothFamily_innerMultiplier H) (R := 1)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl])
    fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hZ : IsSmoothFamily fun t x => componentMap 0 ((H.frame t).transition e x) :=
    isSmoothFamily_componentMap (s := fun _ _ => 0) contMDiff_const
      fun a b => contMDiff_transition_from_frame H a b
  obtain ⟨_, hT⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ (R := 1)
    (fun t ht => by rw [hFl t ht, hFl _ le_rfl])
    fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  obtain ⟨Vs, Cv, hVb, hVs⟩ := hV.exists_lift_bound hn
  obtain ⟨Os, Co, hOb, hOs⟩ := hO.exists_lift_bound hn
  obtain ⟨Is, Ci, hIb, hIs⟩ := hI.exists_lift_bound hn
  obtain ⟨Ts, Ct, hTb, hTs⟩ := hT.exists_lift_bound hn
  refine ⟨Vs, Os, Is, Ts, max Co (max Ci Ct), fun t => ⟨(hOb t).trans (le_max_left _ _),
    (hIb t).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hTb t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩, hVs, hOs, hIs,
    fun t A hA hA₁ => ?_⟩
  rw [hTs, mulField_componentMap_formField]

/-- **The term as a map of the connection.**  In an order from the second the term at a time is a
map of the connection read in that order, Lipschitz on balls with constants free of the time. -/
theorem exists_homotopyTermLift {n : ℕ} (hn : 2 ≤ n) :
    ∃ Γ : ℝ → Completion (PairFields e) →
        Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ t {A : Form M} (hA : IsConnection A) (u : PairFields e),
        Γ t ((trivialScale e).embed n (formField e A hA)) ((trivialScale e).embed n u) =
          (trivialScale e).embed n (homotopyTerm H t hA u)) ∧
      ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖Γ t x - Γ t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨V, O, I, T, C, hb, hV, hO, hI, hT⟩ := exists_homotopyMultipliers H hn
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_gradientLift P hn
  obtain ⟨Φ', hΦ', hΦL'⟩ := exists_movedGradientLift (e := e) P' hn
  replace hΦL := fun R => (hΦL R).imp fun L h => And.imp_right (fun h η x y hη hx hy =>
    (h η η x y hη hη hx hy).trans_eq (by rw [sub_self, norm_zero, zero_add])) h
  replace hΦL' := fun R => (hΦL' R).imp fun L h => And.imp_right (fun h η x y hη hx hy =>
    (h η η x y hη hη hx hy).trans_eq (by rw [sub_self, norm_zero, zero_add])) h
  obtain ⟨Cη, hCη⟩ := (isBddSmooth_coeffElement H 0).exists_bound
  set S := SolvableOperator.scaleMap₂
    (isScaleBounded₂_bracketMap (e := e) (isConnection_trivial (M := M)) hn)
  refine ⟨fun t x => V t - S x - O t ∘L ((1 - Real.smoothTransition t) • Φ π (T t x) +
    Real.smoothTransition t • Φ' π' (T t x) + Φ (coeffElement H t) (T t x)) ∘L I t,
    fun t A hA u => ?_, exists_lipschitz_combination hΦL hΦL' ((norm_nonneg _).trans (hb 0).1) hb
      (fun t => ⟨(abs_smoothTransition_le t).2, (abs_smoothTransition_le t).1⟩) π π' hCη⟩
  have hA₁ : IsConnection (matForm ((H.frame t).transition e) A) :=
    isConnection_matForm (H.frame t) e hA
  have hA₂ : IsConnection (matForm (e.transition e') (matForm ((H.frame t).transition e) A)) :=
    isConnection_matForm e e' hA₁
  refine (combination_apply _ (hV t u) (SolvableOperator.scaleMap₂_embed _ _ u) (hI t u)
    (hT t hA hA₁) (hO t) (hΦ π hA₁) (hΦ' π' hA₁ hA₂) (hΦ _ hA₁)).trans ?_
  rw [homotopyTerm_eq H t hA hA₁ rfl hA₂ rfl]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]

end FarTopology.InstantonClosed.Cylinder

end
