/-
Operators of Dirac type for the metrics which are given by matrices over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Homotopy
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces

/-!
# Operators of Dirac type for other metrics over orbifolds

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isChange_gradientMap`: the isomorphism of the bundles.
* `FurtherProofs.Orbifold.MetricBundle.isFredholm_index_eq_of_isStraight`: the index.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (symbolMap)

/-- Uniformly converging fields of linear maps give converging operators. -/
private theorem continuous_fieldMulL {U S V W : Type*} [MeasurableSpace U] {μ : Measure U}
    [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {A : S → U → V →L[ℝ] W} (hA : ∀ s, MemLp (A s) ∞ μ)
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

open InstantonKnot.MetricBundle (continuous_gradientMap gradientMap gradientMap_apply
  norm_le_of_forall)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {V' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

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
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X n} {K : Set X}
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

omit [T2Space X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- **Bundles for another metric** which is the same off a compact set are isomorphic by a field of
linear maps which acts on the sections of class `L²_1` and respects the covariant derivatives up to
a term of order zero. -/
theorem isChange_gradientMap {G : T.Stretch} {F : MetricBundle T V}
    {F' : MetricBundle (T.stretch G) V'} {Y : X → V →L[ℝ] V'} {Z : X → V' →L[ℝ] V} {C C' : ℝ≥0}
    (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) (hY : IsJetField F F' Y C)
    (hZ : IsJetField F' F Z C') (hZY : ∀ x p, Z x (Y x p) = p) (hYZ : ∀ x p, Y x (Z x p) = p)
    (hYm : StronglyMeasurable Y) (h : ∃ R : Fin n → X → V →L[ℝ] V',
      (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
        ∀ x u, F.IsDiffAt u x → ∀ i, F'.deriv i (fun y => Y y (u y)) x =
          ∑ l, G.toFun x i l • Y x (F.deriv l u x) + R i x (u x)) :
    IsChange F F' Y Z (fun x => gradientMap (G.toFun x) (Y x)) K := by
  obtain ⟨D, hD⟩ := G.exists_abs_le hK
  refine ⟨⟨C, hY⟩, ⟨C', hZ⟩, hZY, hYZ, ?_, ?_, ?_⟩
  · exact Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _
      fun j _ => (G.stronglyMeasurable_apply i j).smul ((continuous_const.clm_comp
        (continuous_const.clm_comp (continuous_id.clm_comp
          continuous_const))).comp_stronglyMeasurable hYm)
  · have h1 : ∀ x i j, |G.toFun x i j| ≤ max |D| 1 := fun x i j => by
      by_cases hx : x ∈ K
      · exact ((hD x hx i j).trans (le_abs_self D)).trans (le_max_left _ _)
      · rw [hG x hx, Matrix.one_apply]
        split_ifs <;> simp
    exact ⟨(√n * (n * (|max |D| 1| * C))).toNNReal, fun x => (norm_gradientMap_le
      C.2 (h1 x) (hY.norm_le x)).trans (Real.le_coe_toNNReal _)⟩
  · obtain ⟨R, hR, ⟨B, hB⟩, hR0, hd⟩ := h
    let Q (x : X) : V →L[ℝ] PiLp 2 fun _ : Fin n => V' :=
      ∑ i, (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V').symm ∘L
        ContinuousLinearMap.single ℝ (fun _ : Fin n => V') i ∘L R i x
    have hQ (x v i) : Q x v i = R i x v := by
      simp [Q, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
    refine ⟨Q, Finset.stronglyMeasurable_fun_sum _ fun i _ => (continuous_const.clm_comp
      (continuous_const.clm_comp continuous_id)).comp_stronglyMeasurable (hR i),
      ⟨(√n * |B|).toNNReal, fun x => (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun v => ?_).trans (Real.le_coe_toNNReal _)⟩, fun x hx => ContinuousLinearMap.ext
          fun v => PiLp.ext fun i => ?_, fun u x hu => PiLp.ext fun i => ?_⟩
    · rw [mul_assoc]
      refine norm_le_of_forall (by positivity) fun i => ?_
      rw [hQ]
      exact (R i x).le_of_opNorm_le ((hB x i).trans (le_abs_self _)) v
    · rw [hQ, hR0 x hx]
      rfl
    · rw [PiLp.add_apply, hQ, gradientMap_apply]
      exact hd x u (hu.isDiffAt x) i

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : ∀ G : T.Stretch, MetricBundle (T.stretch G) V'}
  {F'' : ∀ G : T.Stretch, MetricBundle (T.stretch G) W} {γ : Fin n → V' →L[ℝ] W}
  {y : Matrix (Fin n) (Fin n) ℝ → V →L[ℝ] V'} {Z : T.Stretch → X → V' →L[ℝ] V}

/-- **The index does not depend on the metric**, if it changes only on a compact set and is joined
to the given one by a straight line. -/
theorem isFredholm_index_eq_of_isStraight (hy : Continuous y) (h : ∀ G : T.Stretch,
      (∀ x ∉ K, G.toFun x = 1) → IsChange F (F' G) (fun x => y (G.toFun x)) (Z G)
        (fun x => gradientMap (G.toFun x) (y (G.toFun x))) K)
    (hF : ∀ G, IsParallelSymbol (F' G) (F'' G) γ) (hγ : IsDiracSymbol γ) (hK : IsCompact K)
    {G : T.Stretch} (hG : ∀ x, IsStraight (G.toFun x)) (hG1 : ∀ x ∉ K, G.toFun x = 1)
    (hA : MemLp (fun x => symbolMap γ ∘L gradientMap (G.toFun x) (y (G.toFun x))) ∞ T.volume)
    (hA₁ : MemLp (fun _ => symbolMap γ ∘L gradientMap 1 (y 1)) ∞ T.volume)
    {b : F.jets →L[ℝ] Lp W 2 T.volume} (hb : F.IsLowerTerm b)
    (hf : IsFredholm (fieldMulL T.volume _ hA₁ ∘L F.jetGradient + b)) :
    IsFredholm (fieldMulL T.volume _ hA ∘L F.jetGradient + b) ∧
      (fieldMulL T.volume _ hA ∘L F.jetGradient + b).toLinearMap.index =
        (fieldMulL T.volume _ hA₁ ∘L F.jetGradient + b).toLinearMap.index := by
  let L (c : Icc (0 : ℝ) 1) : T.Stretch := .line 1 G c fun x => hG x c c.2
  let a (m : Matrix (Fin n) (Fin n) ℝ) := symbolMap γ ∘L gradientMap m (y m)
  have ha : Continuous a := continuous_const.clm_comp (continuous_gradientMap hy)
  have hL (s : Icc (0 : ℝ) 1) (x : X) :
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
  have e {A A' : X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (h : A = A') (hA : MemLp A ∞ T.volume)
      (hA' : MemLp A' ∞ T.volume) : fieldMulL T.volume A hA = fieldMulL T.volume A' hA' := by
    subst h
    rfl
  rw [e (funext fun x => congrArg a (by simp [hL])) (hA' 0) hA₁] at key
  have h7 := key hf 1
  rwa [e (funext fun x => congrArg a (by simp [hL])) (hA' 1) hA] at h7

end MetricBundle

end FurtherProofs.Orbifold
