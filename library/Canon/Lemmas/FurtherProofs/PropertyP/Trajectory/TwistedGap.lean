/-
The gap of the Hessian on twisted forms, on a closed framed three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Linearise
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.ProjectionGap
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedMean

/-!
# The gap on twisted forms

The Hessian of a perturbed functional is bounded below off its kernel, which is finite dimensional.
If the kernel contains no twisted form, then the Hessian is bounded below on the twisted forms: the
mean over the group is a bounded projection to these forms.

## Main results

* `FurtherProofs.PropertyP.exists_gap_of_isTwisted`: the gap.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner hessian)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- Connections of the twisted bundle are connections of the trivial bundle. -/
theorem IsConnection.closed {A : Form M} (hA : IsConnection (𝓡 3) q A) :
    InstantonFloer.Closed.IsConnection A := fun i => ⟨(hA i).1, (hA i).2.1⟩

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [Fintype G]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The mean of an imaginary function is imaginary. -/
theorem re_twistedMean (hq : ∀ g, q g ≠ 0) {f : M → ℍ[ℝ]} (hf : ∀ x, (f x).re = 0) (x : M) :
    (twistedMean q f x).re = 0 := by
  have h : ∀ g, realPart (translate q g f x) = 0 := fun g => by
    rw [realPart_apply, translate, re_mul_comm, ← mul_assoc, mul_inv_cancel₀ (hq g), one_mul, hf]
  rw [← realPart_apply, twistedMean, map_smul, map_sum, Finset.sum_eq_zero fun g _ => h g,
    smul_zero]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The mean of a sum. -/
theorem twistedMean_add (f h : M → ℍ[ℝ]) :
    twistedMean q (fun x => f x + h x) = fun x => twistedMean q f x + twistedMean q h x :=
  funext fun x => by
    simp only [twistedMean, translate, mul_add, add_mul, Finset.sum_add_distrib, smul_add]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The mean of a multiple. -/
theorem twistedMean_smul (c : ℝ) (f : M → ℍ[ℝ]) :
    twistedMean q (fun x => c • f x) = fun x => c • twistedMean q f x :=
  funext fun x => by
    simp only [twistedMean, translate, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum,
      smul_comm c]

/-- The means of the components of a connection are a connection of the twisted bundle. -/
theorem isConnection_twistedMean (ht : IsTwist e.toFun q) {b : Form M}
    (hb : InstantonFloer.Closed.IsConnection b) :
    IsConnection (𝓡 3) q fun i => twistedMean q (b i) := fun i =>
  ⟨ht.contMDiff_twistedMean (hb i).1, re_twistedMean ht.ne_zero (hb i).2,
    ht.isTwisted_twistedMean _⟩

/-- The projection of the pairs to the twisted forms. -/
def formMean (ht : IsTwist e.toFun q) : PairFields e →ₗ[ℝ] PairFields e where
  toFun u := formField e _ (isConnection_twistedMean ht (isSmoothPair_toPair u).2.2).closed
  map_add' u v := toPair_injective <| by
    simp only [map_add, toPair_formField, Prod.snd_add]
    refine Prod.ext (by simp) (funext fun i => ?_)
    exact twistedMean_add _ _
  map_smul' c u := toPair_injective <| by
    simp only [map_smul, toPair_formField, Prod.smul_snd]
    refine Prod.ext (by simp) (funext fun i => ?_)
    exact twistedMean_smul _ _

/-- The pair of the projection. -/
theorem toPair_formMean (ht : IsTwist e.toFun q) (u : PairFields e) :
    toPair (formMean ht u) = (0, fun i => twistedMean q ((toPair u).2 i)) :=
  toPair_formField (isConnection_twistedMean ht (isSmoothPair_toPair u).2.2).closed

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The square mean of a form by components. -/
theorem l2Inner_self_eq {b : Form M} (hb : InstantonFloer.Closed.IsConnection b) :
    l2Inner e b b = ∑ i, meanNorm e.toFun (b i) ^ 2 := by
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  rw [integral_finsetSum _ fun a _ =>
    integrable_of_continuous e.isFrame ((hb a).1.continuous.norm.fun_pow 2)]
  exact Finset.sum_congr rfl fun a _ => (meanNorm_sq e.isFrame (hb a).1.continuous).symm

/-- The square norm of the pair of a form. -/
theorem norm_sq_formField {b : Form M} (hb : InstantonFloer.Closed.IsConnection b) :
    ‖formField e b hb‖ ^ 2 = l2Inner e b b := by
  rw [← real_inner_self_eq_norm_sq, inner_formField, toPair_formField]

/-- The projection to the twisted forms does not increase the norm. -/
theorem norm_formMean_le (ht : IsTwist e.toFun q) (u : PairFields e) :
    ‖formMean ht u‖ ≤ ‖u‖ := by
  have hu := isSmoothPair_toPair u
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  have h1 : l2Inner e (toPair u).2 (toPair u).2 ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, l2Inner]
    refine integral_mono (integrable_of_continuous e.isFrame (continuous_finsetSum _ fun a _ =>
      (hu.2.2 a).1.continuous.inner (hu.2.2 a).1.continuous)) (integrable_of_continuous e.isFrame
        ((hu.1.continuous.inner hu.1.continuous).add (continuous_finsetSum _ fun a _ =>
          (hu.2.2 a).1.continuous.inner (hu.2.2 a).1.continuous))) fun x => ?_
    exact le_add_of_nonneg_left real_inner_self_nonneg
  refine le_trans ?_ h1
  rw [formMean, LinearMap.coe_mk, AddHom.coe_mk, norm_sq_formField,
    l2Inner_self_eq (isConnection_twistedMean ht hu.2.2).closed, l2Inner_self_eq hu.2.2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ht.jetNorm_twistedMean_le e.isFrame 0 (hu.2.2 i).1) 2

variable [T2Space M] (P : PerturbationFamily e) {π : P.Element}

omit [Fintype G] in
/-- **The gap on twisted forms.**  If the kernel of the Hessian at a connection contains no twisted
form, then the Hessian is bounded below on the twisted forms. -/
theorem exists_gap_of_isTwisted [Finite G] (ht : IsTwist e.toFun q) {γ : Form M}
    (hγ : InstantonFloer.Closed.IsConnection γ)
    (hreg : ∀ b, IsConnection (𝓡 3) q b → hessian P π γ (0, b) = 0 → b = 0) :
    ∃ C > 0, ∀ b (hb : IsConnection (𝓡 3) q b),
      l2Inner e b b ≤ C * ‖hessianEnd P π hγ (formField e b hb.closed)‖ ^ 2 := by
  have := Fintype.ofFinite G
  obtain ⟨C, hC, h⟩ := (solvableOperator_hessianEnd P π
    hγ).toRegularOperator.exists_norm_le_of_projection (norm_formMean_le ht) fun u hu hpu => by
      have h1 := congrArg toPair hpu
      have h2 := isConnection_twistedMean ht (isSmoothPair_toPair u).2.2
      rw [toPair_formMean] at h1
      rw [← toPair_injective.eq_iff, toPair_hessianEnd, ← h1, map_zero] at hu
      rw [← toPair_injective.eq_iff, ← h1, hreg _ h2 hu]
      rfl
  refine ⟨C ^ 2, by positivity, fun b hb => ?_⟩
  have hpu : formMean ht (formField e b hb.closed) = formField e b hb.closed :=
    toPair_injective <| by
      rw [toPair_formMean, toPair_formField]
      exact Prod.ext rfl (funext fun i => (hb i).2.2.twistedMean_eq ht.ne_zero)
  rw [← norm_sq_formField hb.closed, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ hpu) 2

end FurtherProofs.PropertyP
