/-
Operators of Dirac type for the metrics which are given by matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Homotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# Operators of Dirac type for other metrics

A metric which is given by matrices in the frames of the manifold may be the first one off a compact
set.  Then the bundles for the two metrics are isomorphic in the sense of `MetricBundle.IsChange`.
If the matrices are positive, the straight line of metrics shows that an operator of Dirac type has
the same index for both.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.gradientMap m y`: the change of the covariant
  derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isChange_gradientMap`: the isomorphism of the bundles.
* `FurtherProofs.InstantonKnot.MetricBundle.isFredholm_index_eq_of_posDef`: the index.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Uniformly converging fields of linear maps give converging operators. -/
private theorem continuous_fieldMulL {X S V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {A : S → X → V →L[ℝ] W} (hA : ∀ s, MemLp (A s) ∞ μ)
    (h : ∀ s, ∀ ε > 0, ∀ᶠ t in 𝓝 s, ∀ x, ‖A t x - A s x‖ ≤ ε) :
    Continuous fun s => fieldMulL μ (A s) (hA s) := by
  refine continuous_iff_continuousAt.2 fun s => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h s (ε / 2) (half_pos hε)] with t ht
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v =>
    Lp.norm_le_mul_norm_of_ae_le_mul ?_).trans_lt (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (fieldMulL μ (A t) (hA t) v) (fieldMulL μ (A s) (hA s) v),
    coeFn_fieldMulL (hA t) v, coeFn_fieldMulL (hA s) v] with x h1 h2 h3
  rw [sub_apply, h1, Pi.sub_apply, h2, h3, ← sub_apply]
  exact (A t x - A s x).le_of_opNorm_le (ht x) _

namespace MetricBundle

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- The change of the covariant derivatives by the matrix `m`, if `y` is the one of the values. -/
def gradientMap (m : Matrix (Fin n) (Fin n) ℝ) (y : V →L[ℝ] V') :
    (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V' :=
  ∑ i, ∑ j, m i j • ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V').symm ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin n => V') i ∘L y ∘L
      PiLp.proj 2 (fun _ : Fin n => V) j)

theorem gradientMap_apply (m : Matrix (Fin n) (Fin n) ℝ) (y : V →L[ℝ] V')
    (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) : gradientMap m y a i = ∑ j, m i j • y (a j) := by
  simp [gradientMap, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]

theorem continuous_gradientMap {y : Matrix (Fin n) (Fin n) ℝ → V →L[ℝ] V'}
    (hy : Continuous y) : Continuous fun m => gradientMap m (y m) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply_apply i j).smul (continuous_const.clm_comp
      (continuous_const.clm_comp (hy.clm_comp continuous_const)))

private theorem norm_gradientMap_le {m : Matrix (Fin n) (Fin n) ℝ} {y : V →L[ℝ] V'} {C B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, |m i j| ≤ C) (hy : ‖y‖ ≤ B) :
    ‖gradientMap m y‖ ≤ √n * (n * (|C| * B)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [mul_assoc]
  refine norm_le_of_forall (by positivity) fun i => ?_
  rw [gradientMap_apply]
  refine (norm_sum_le_of_le (n := fun _ => |C| * (B * ‖a‖)) _ fun j _ => ?_).trans_eq
    (by simp; ring : ∑ _j : Fin n, |C| * (B * ‖a‖) = n * (|C| * B) * ‖a‖)
  rw [norm_smul]
  exact mul_le_mul ((h i j).trans (le_abs_self C)) ((y.le_of_opNorm_le hy _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le a j) hB)) (norm_nonneg _) (abs_nonneg C)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {T : MetricFrame I M n} {K : Set M} [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

/-- **Bundles for another metric** which is the same off a compact set are isomorphic. -/
theorem isChange_gradientMap {G : T.Stretch} {F : MetricBundle T V}
    {F' : MetricBundle (T.stretch G) V'} {Y : M → V →L[ℝ] V'} {Z : M → V' →L[ℝ] V}
    (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1)
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x))
    (hZ : ∀ u, F'.IsSmooth u → F.IsSmooth fun x => Z x (u x)) (hZY : ∀ x p, Z x (Y x p) = p)
    (hYZ : ∀ x p, Y x (Z x p) = p) (hYm : StronglyMeasurable Y) {B : ℝ} (hYB : ∀ x ∈ K, ‖Y x‖ ≤ B)
    (hZB : ∀ x ∈ K, ‖Z x‖ ≤ B) (h : ∀ x ∉ K, (∀ p, ‖Y x p‖ = ‖p‖) ∧ ∀ u, F.IsSmooth u → ∀ i,
      F'.deriv i (fun y => Y y (u y)) x = Y x (F.deriv i u x)) :
    IsChange F F' Y Z (fun x => gradientMap (G.toFun x) (Y x)) K := by
  obtain ⟨C, hC, hC1, hC2⟩ := G.exists_volume_le hK hG
  have h1 (x) (hx : x ∉ K) (u) (hu : F.IsSmooth u) :
      ‖F'.gradient (fun y => Y y (u y)) x‖ = ‖F.gradient u x‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· ^ 2) ((congrArg norm ((h x hx).2 u hu i)).trans ((h x hx).1 _))
  have h2 (x) (hx : x ∉ K) : ‖Y x‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun p => by rw [(h x hx).1, one_mul]
  have h3 (i : Fin n) (x : M) :
      T.frame i x = ∑ l, G.inv.toFun x i l • (T.stretch G).frame l x := by
    have h1 := sum_mul_smul (G.toFun x)⁻¹ (G.toFun x) (fun j => T.frame j x) i
    rw [Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit] at h1
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h1
    exact h1
  obtain ⟨D, hD⟩ := G.exists_abs_le hK
  refine ⟨?_, ?_, hZY, hYZ, ?_, ?_, ?_⟩
  · exact exists_isJetField (S := G.toFun) (fun _ _ => rfl) G.stronglyMeasurable_apply
      (fun _ => G.exists_abs_le) hY hC hC1 hK hYB fun x hx => ⟨h2 x hx, h1 x hx⟩
  · refine exists_isJetField (S := G.inv.toFun) h3 G.inv.stronglyMeasurable_apply
      (fun _ => G.inv.exists_abs_le) hZ hC hC2 hK hZB fun x hx => ⟨?_, fun u hu => ?_⟩
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        rw [← (h x hx).1, hYZ, one_mul]
    · have h4 := h1 x hx _ (hZ u hu)
      simp only [hYZ] at h4
      exact h4.symm
  · exact Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _
      fun j _ => (G.stronglyMeasurable_apply i j).smul ((continuous_const.clm_comp
        (continuous_const.clm_comp (continuous_id.clm_comp
          continuous_const))).comp_stronglyMeasurable hYm)
  · have h4 : ∀ x i j, |G.toFun x i j| ≤ max |D| 1 := fun x i j => by
      by_cases hx : x ∈ K
      · exact ((hD x hx i j).trans (le_abs_self D)).trans (le_max_left _ _)
      · rw [hG x hx, Matrix.one_apply]
        split_ifs <;> simp
    have h5 (x) : ‖Y x‖ ≤ max B 1 := by
      by_cases hx : x ∈ K
      · exact (hYB x hx).trans (le_max_left _ _)
      · exact (h2 x hx).trans (le_max_right _ _)
    exact ⟨(√n * (n * (|max |D| 1| * max B 1))).toNNReal, fun x => (norm_gradientMap_le
      (by positivity) (h4 x) (h5 x)).trans (Real.le_coe_toNNReal _)⟩
  · obtain ⟨R, hR, ⟨C', hC'⟩, hR0, hd⟩ := exists_deriv_field_of_isCompact (F := F) (F' := F')
      (S := G.toFun) (fun _ _ => rfl) G.stronglyMeasurable_apply (fun _ => G.exists_abs_le) hY hK
      fun x hx u hu i => by
        rw [(h x hx).2 u hu i, hG x hx]
        simp [Matrix.one_apply]
    let Q (x : M) : V →L[ℝ] PiLp 2 fun _ : Fin n => V' :=
      ∑ i, (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V').symm ∘L
        ContinuousLinearMap.single ℝ (fun _ : Fin n => V') i ∘L R i x
    have hQ (x v i) : Q x v i = R i x v := by
      simp [Q, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
    refine ⟨Q, Finset.stronglyMeasurable_fun_sum _ fun i _ => (continuous_const.clm_comp
      (continuous_const.clm_comp continuous_id)).comp_stronglyMeasurable (hR i),
      ⟨(√n * |C'|).toNNReal, fun x => (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun v => ?_).trans (Real.le_coe_toNNReal _)⟩, fun x hx => ContinuousLinearMap.ext
          fun v => PiLp.ext fun i => ?_, fun u x hu => PiLp.ext fun i => ?_⟩
    · rw [mul_assoc]
      refine norm_le_of_forall (by positivity) fun i => ?_
      rw [hQ]
      exact (R i x).le_of_opNorm_le ((hC' x i).trans (le_abs_self _)) v
    · rw [hQ, hR0 x hx]
      rfl
    · rw [PiLp.add_apply, hQ, gradientMap_apply]
      exact hd x u (hu.isDiffAt x) i

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : ∀ G : T.Stretch, MetricBundle (T.stretch G) V'}
  {F'' : ∀ G : T.Stretch, MetricBundle (T.stretch G) W} {γ : Fin n → V' →L[ℝ] W}
  {y : Matrix (Fin n) (Fin n) ℝ → V →L[ℝ] V'} {Z : T.Stretch → M → V' →L[ℝ] V}

/-- **The index does not depend on the metric**, if it changes only on a compact set and is given by
positive matrices. -/
theorem isFredholm_index_eq_of_posDef (hy : Continuous y) (h : ∀ G : T.Stretch,
      (∀ x ∉ K, G.toFun x = 1) → IsChange F (F' G) (fun x => y (G.toFun x)) (Z G)
        (fun x => gradientMap (G.toFun x) (y (G.toFun x))) K)
    (hF : ∀ G, IsParallelSymbol (F' G) (F'' G) γ) (hγ : IsDiracSymbol γ) (hK : IsCompact K)
    {G : T.Stretch} (hG : ∀ x, (G.toFun x).PosDef) (hG1 : ∀ x ∉ K, G.toFun x = 1)
    (hA : MemLp (fun x => symbolMap γ ∘L gradientMap (G.toFun x) (y (G.toFun x))) ∞ T.volume)
    (hA₁ : MemLp (fun _ => symbolMap γ ∘L gradientMap 1 (y 1)) ∞ T.volume)
    {b : F.jets →L[ℝ] Lp W 2 T.volume} (hb : F.IsLowerTerm b)
    (hf : IsFredholm (fieldMulL T.volume _ hA₁ ∘L F.jetGradient + b)) :
    IsFredholm (fieldMulL T.volume _ hA ∘L F.jetGradient + b) ∧
      (fieldMulL T.volume _ hA ∘L F.jetGradient + b).toLinearMap.index =
        (fieldMulL T.volume _ hA₁ ∘L F.jetGradient + b).toLinearMap.index := by
  let L : Icc (0 : ℝ) 1 → T.Stretch := MetricFrame.Stretch.line 1 G (fun _ => .one) hG
  let a (m : Matrix (Fin n) (Fin n) ℝ) := symbolMap γ ∘L gradientMap m (y m)
  have ha : Continuous a := continuous_const.clm_comp (continuous_gradientMap hy)
  have hL (s : Icc (0 : ℝ) 1) (x : M) :
      (L s).toFun x = (1 - s : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (s : ℝ) • G.toFun x := rfl
  have h1 (s : Icc (0 : ℝ) 1) (x) (hx : x ∉ K) : (L s).toFun x = 1 := by
    rw [hL, hG1 x hx, ← add_smul, sub_add_cancel, one_smul]
  have hA' (s : Icc (0 : ℝ) 1) : MemLp (fun x => a ((L s).toFun x)) ∞ T.volume := by
    obtain ⟨C, hC⟩ := (h (L s) (h1 s)).exists_norm_le
    have h2 : StronglyMeasurable fun x => a ((L s).toFun x) :=
      ((ContinuousLinearMap.compL ℝ _ _ _ (symbolMap γ)).continuous.comp_stronglyMeasurable
        (h (L s) (h1 s)).stronglyMeasurable)
    refine memLp_top_of_bound (f := fun x => a ((L s).toFun x)) h2.aestronglyMeasurable
      (‖symbolMap γ‖ * C) (ae_of_all _ fun x => ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
  have hc : Continuous fun s => fieldMulL T.volume _ (hA' s) := by
    refine continuous_fieldMulL hA' fun s ε hε => ?_
    obtain ⟨D, hD⟩ := G.exists_abs_le hK
    have h2 : IsCompact {m : Matrix (Fin n) (Fin n) ℝ | ∀ i ∈ univ, ∀ j ∈ univ,
        m i j ∈ Icc (-D) D} :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    let l (t : Icc (0 : ℝ) 1) (m : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
      (1 - t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (t : ℝ) • m
    have hl : Continuous fun p : Icc (0 : ℝ) 1 × Matrix (Fin n) (Fin n) ℝ => l p.1 p.2 := by
      fun_prop
    have h3 : Continuous fun p : Icc (0 : ℝ) 1 × Matrix (Fin n) (Fin n) ℝ =>
        dist (a (l p.1 p.2)) (a (l s p.2)) := Continuous.dist (ha.comp hl)
      (ha.comp (hl.comp ((continuous_const (y := s)).prodMk continuous_snd)))
    obtain ⟨v, hv, h4⟩ := h2.mem_uniformity_of_prod (s := univ)
      (f := fun t m => dist (a (l t m)) (a (l s m))) h3.continuousOn (mem_univ s)
      (Metric.dist_mem_uniformity hε)
    rw [nhdsWithin_univ] at hv
    filter_upwards [hv] with t ht x
    by_cases hx : x ∈ K
    · have h5 : dist (dist (a (l t (G.toFun x))) (a (l s (G.toFun x))))
          (dist (a (l s (G.toFun x))) (a (l s (G.toFun x)))) < ε :=
        h4 t ht (G.toFun x) fun i _ j _ => abs_le.1 (hD x hx i j)
      rw [dist_self, dist_zero_right, Real.norm_of_nonneg dist_nonneg] at h5
      exact (dist_eq_norm _ _).symm.trans_le h5.le
    · rw [h1 t x hx, h1 s x hx, sub_self, norm_zero]
      exact hε.le
  have key := isFredholm_index_eq_of_isChange (s₀ := (0 : Icc (0 : ℝ) 1))
    (fun s => h (L s) (h1 s)) hK (fun s => hF (L s)) hγ hA' (fun _ _ _ => rfl) hc
      (fun s x hx => congrArg a ((h1 s x hx).trans (h1 0 x hx).symm)) hb
  have e {A A' : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (h : A = A') (hA : MemLp A ∞ T.volume)
      (hA' : MemLp A' ∞ T.volume) : fieldMulL T.volume A hA = fieldMulL T.volume A' hA' := by
    subst h
    rfl
  rw [e (funext fun x => congrArg a (by simp [hL])) (hA' 0) hA₁] at key
  have h7 := key hf 1
  rwa [e (funext fun x => congrArg a (by simp [hL])) (hA' 1) hA] at h7

end MetricBundle

end FurtherProofs.InstantonKnot
