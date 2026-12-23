/-
The extended Hessian of singular connections in an orthonormal frame.
-/
import Canon.Lemmas.InstantonFloer.SmoothHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Canon.Lemmas.FurtherProofs.SingularForms.Divergence

/-!
# The extended Hessian over the complement of a link

The extended Hessian of the singular connections on the complement of a link is, on a manifold above
it, the operator with the symbol of the extended Hessian.  The difference of the Hessians of two
connections is the bracket with their difference.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.hessianBracket_readPair`: the difference of the Hessians
  of two connections.
* `FurtherProofs.InstantonKnot.IsReading.symbolOperator_readPair`,
  `FurtherProofs.InstantonKnot.IsReading.iterate_symbolOperator_readPair`: the model connection.
-/

open scoped Manifold ContDiff Quaternion Matrix
open SingularInstanton Manifold Metric Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.IsReading

/-- The bracket of a combination. -/
private theorem sum_smul_lie (r : Fin 3 → ℝ) (b : Fin 3 → ℍ[ℝ]) (q : ℍ[ℝ]) :
    ⁅∑ a, r a • b a, q⁆ = ∑ a, r a • ⁅b a, q⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]

/-- The bracket with a combination. -/
private theorem lie_smul_sum (t : ℝ) (r : Fin 3 → ℝ) (b : Fin 3 → ℍ[ℝ]) (q : ℍ[ℝ]) :
    ⁅q, t • ∑ a, r a • b a⁆ = t • ∑ a, r a • ⁅q, b a⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]

/-- The two-form which is the bracket of two one-forms, in two combinations of their components. -/
private theorem lie_sum_sub_lie_sum (r s : Fin 3 → ℝ) (b c : Fin 3 → ℍ[ℝ]) :
    ⁅∑ a, r a • b a, ∑ a, s a • c a⁆ - ⁅∑ a, s a • b a, ∑ a, r a • c a⁆ =
      ∑ d, (r (d + 1) * s (d + 2) - r (d + 2) * s (d + 1)) •
        (⁅b (d + 1), c (d + 2)⁆ - ⁅b (d + 2), c (d + 1)⁆) := by
  simp only [Fin.sum_univ_three, Ring.lie_def, add_mul, mul_add, smul_mul_smul_comm]
  simp
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N} {u : Pair}

/-- The Gram matrices are smooth. -/
theorem smoothOn_gram (h : IsReading V G A₀ R F p) (a d : Fin 3) :
    SmoothOn (fun x => G x a d) V := by
  have h1 (a d : Fin 3) : SmoothOn (fun x => ((R x)ᵀ * R x) a d) V := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun i _ => (h.smoothOn i a).mul (h.smoothOn i d)
  refine ((smoothOn_sqrt_det h1 fun x hx => ?_).2.2 a d).congr fun x hx => ?_
  · rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_pos (h.det_pos hx) (h.det_pos hx)
  · have h2 := h.mul_mul_transpose hx
    rw [mul_eq_one_comm, ← Matrix.mul_assoc] at h2
    exact congrFun₂ (Matrix.inv_eq_right_inv h2).symm a d

/-- **The difference of the Hessians of two connections.** -/
theorem hessianBracket_readPair (h : IsReading V G A₀ R F p) (b : Form) (u : Pair) (hy : p y ∈ V) :
    hessianBracket (readForm R p b y) (readPair R p u y) =
      readPair R p (extendedHessian G (A₀ + b) u - extendedHessian G A₀ u) y := by
  have hl (q r s : ℍ[ℝ]) : ⁅q + r, s⁆ = ⁅q, s⁆ + ⁅r, s⁆ := by
    rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, add_mul, mul_add, add_sub_add_comm]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · have h1 : (extendedHessian G (A₀ + b) u - extendedHessian G A₀ u).1 (p y) =
        (R (p y)).det • ∑ a, ⁅b a (p y), starOne G u.2 a (p y)⁆ := by
      show (√(G (p y)).det)⁻¹ • covDiv (A₀ + b) (starOne G u.2) (p y) -
        (√(G (p y)).det)⁻¹ • covDiv A₀ (starOne G u.2) (p y) = _
      rw [← smul_sub, h.sqrt_det hy, inv_inv, covDiv, covDiv, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => by
        rw [add_sub_add_left_eq_sub]
        exact sub_eq_of_eq_add' (hl _ _ _))
    refine Eq.trans ?_ h1.symm
    show ∑ i, ⁅readForm R p b y i, readForm R p u.2 y i⁆ = _
    simp only [h.starOne_eq _ hy, lie_smul_sum, ← Finset.smul_sum,
      smul_inv_smul₀ (h.det_pos hy).ne']
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_smul_lie _ _ _
  · let β : Form := fun a x => ⁅b (a + 1) x, u.2 (a + 2) x⁆ - ⁅b (a + 2) x, u.2 (a + 1) x⁆
    have h1 (a : Fin 3) : (extendedHessian G (A₀ + b) u - extendedHessian G A₀ u).2 a (p y) =
        starTwo G β a (p y) - ⁅b a (p y), u.1 (p y)⁆ := by
      show starTwo G (covCurl (A₀ + b) u.2) a (p y) - covDeriv (A₀ + b) u.1 a (p y) -
        (starTwo G (covCurl A₀ u.2) a (p y) - covDeriv A₀ u.1 a (p y)) = _
      have h2 : covDeriv (A₀ + b) u.1 a (p y) =
          covDeriv A₀ u.1 a (p y) + ⁅b a (p y), u.1 (p y)⁆ := by
        rw [covDeriv, covDeriv, add_assoc, ← hl]
        rfl
      have h3 (d : Fin 3) :
          covCurl (A₀ + b) u.2 d (p y) = covCurl A₀ u.2 d (p y) + β d (p y) := by
        rw [covCurl, covCurl]
        show _ + ⁅A₀ (d + 1) (p y) + b (d + 1) (p y), _⁆ -
          ⁅A₀ (d + 2) (p y) + b (d + 2) (p y), _⁆ = _ + (_ - _)
        rw [hl, hl]
        abel
      rw [h2, starTwo, starTwo, starTwo]
      simp only [h3, smul_add, Finset.sum_add_distrib]
      abel
    show ⁅readForm R p b y (i + 1), readForm R p u.2 y (i + 2)⁆ -
      ⁅readForm R p b y (i + 2), readForm R p u.2 y (i + 1)⁆ - ⁅readForm R p b y i, u.1 (p y)⁆ =
        ∑ a, R (p y) i a • (extendedHessian G (A₀ + b) u - extendedHessian G A₀ u).2 a (p y)
    simp only [h1, smul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ (sum_smul_lie _ _ _)
    exact (lie_sum_sub_lie_sum _ _ _ _).trans (h.readForm_starTwo β hy i).symm

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N]

/-- **The Hessian of the model connection.** -/
theorem symbolOperator_readPair (h : IsReading V G A₀ R F p) (h1 : SmoothOn u.1 V)
    (h2 : ∀ a, SmoothOn (u.2 a) V) (hy : p y ∈ V) :
    (F.prod F.forms).symbolOperator (hessianSymbol ℍ[ℝ]) (readPair R p u) y =
      readPair R p (extendedHessian G A₀ u) y := by
  have hu : (F.prod F.forms).IsDiffAt (readPair R p u) y := MetricBundle.isDiffAt_prod.2
    ⟨(h.isSmoothAt_comp h1 hy).isDiffAt, (h.isSmoothAt_readForm h2 hy).isDiffAt⟩
  rw [MetricBundle.symbolOperator_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · exact (sum_hessianMap_fst hu).trans (h.divergence_readForm h2 hy)
  · refine (sum_hessianMap_snd hu i).trans ((congrArg₂ (· - ·) (h.extDeriv_readForm h2 hy i)
      (h.deriv_comp h1 hy i)).trans ((Finset.sum_sub_distrib _ _).symm.trans ?_))
    exact Finset.sum_congr rfl fun a _ => (smul_sub _ _ _).symm

/-- The iterates of the Hessian of the model connection. -/
private theorem iterate_symbolOperator_of_subset (h : IsReading V G A₀ R F p)
    (hV : V ⊆ sphere 0 1) (hA : ∀ a, SmoothOn (A₀ a) V) (h1 : SmoothOn u.1 V)
    (h2 : ∀ a, SmoothOn (u.2 a) V) (l : ℕ) (hy : p y ∈ V) :
    ((F.prod F.forms).symbolOperator (hessianSymbol ℍ[ℝ]))^[l] (readPair R p u) y =
      readPair R p ((extendedHessian G A₀)^[l] u) y := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih =>
    obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
    have h3 : (F.prod F.forms).symbolOperator (hessianSymbol ℍ[ℝ]) (readPair R p u) =ᶠ[𝓝 y]
        readPair R p (extendedHessian G A₀ u) := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using
        h.symbolOperator_readPair h1 h2 (hT z hz).1
    have h4 := smoothOn_extendedHessian hV h.isOpen h.smoothOn_gram (fun x hx => Real.sqrt_pos.1
      ((inv_pos.2 (h.det_pos hx)).trans_eq (h.sqrt_det hx).symm)) hA h1 h2
    exact (MetricBundle.iterate_symbolOperator_congr h3 l).eq_of_nhds.trans (ih h4.1 h4.2)

/-- **The iterates of the Hessian of the model connection.** -/
theorem iterate_symbolOperator_readPair (h : IsReading V G A₀ R F p)
    (hA : ∀ a, SmoothOn (A₀ a) V) (h1 : SmoothOn u.1 V) (h2 : ∀ a, SmoothOn (u.2 a) V) (l : ℕ)
    (hy : p y ∈ V) : ((F.prod F.forms).symbolOperator (hessianSymbol ℍ[ℝ]))^[l] (readPair R p u) y =
      readPair R p ((extendedHessian G A₀)^[l] u) y := by
  have hn (y : N) : p y ∈ sphere 0 1 := mem_sphere_zero_iff_norm.2 (h.norm_eq_one y)
  have hm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℍ[ℝ] → W} (hf : SmoothOn f V) :
      SmoothOn f (V ∩ sphere 0 1) := hf.mono fun x hx => hx.1
  have ho : {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V ∩ sphere 0 1} = {x | ‖x‖⁻¹ • x ∈ V} ∩ {0}ᶜ := by
    refine Set.ext fun x => and_congr_right fun _ => ⟨fun hx h0 => ?_, fun hx => ?_⟩
    · simp [Set.mem_singleton_iff.1 h0] at hx
    · exact mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hx)
  exact iterate_symbolOperator_of_subset (V := V ∩ sphere 0 1)
    { h with
      isOpen := ho ▸ h.isOpen.inter isOpen_compl_singleton
      smoothOn := fun i a => hm (h.smoothOn i a)
      mul_mul_transpose := fun hx => h.mul_mul_transpose hx.1
      det_pos := fun hx => h.det_pos hx.1
      mfderiv_frame := fun i hy => h.mfderiv_frame i hy.1
      exists_gauge := fun hy => let ⟨k, hk, hT⟩ := h.exists_gauge hy.1
        ⟨k, hk, fun z hz => ⟨⟨(hT z hz).1, hn z⟩, (hT z hz).2⟩⟩ }
    Set.inter_subset_right (fun a => hm (hA a)) (hm h1) (fun a => hm (h2 a)) l ⟨hy, hn y⟩

end FurtherProofs.InstantonKnot.IsReading
