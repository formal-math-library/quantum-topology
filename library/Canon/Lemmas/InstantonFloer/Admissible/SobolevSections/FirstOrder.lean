/-
Operators of first order on the weighted Sobolev spaces over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ClosedNorm
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Completeness

/-!
# Operators of first order on the weighted Sobolev spaces

An operator on the smooth sections over the cylinder with compact support that is bounded for the
norms of `exp (-ε t) L²₁` and `exp (-ε t) L²` extends to these spaces: each section of the first one
has one image.  Differential operators of first order with bounded coefficients are bounded.  Their
extensions act as usual on all smooth sections in `exp (-ε t) L²₁`.

## Main definition and results

* `InstantonFloer.Admissible.isImage_iff_extend_eq`: the extension gives the only image.
* `InstantonFloer.Admissible.IsFirstOrder`: differential operators with bounded coefficients.
* `InstantonFloer.Admissible.IsFirstOrder.extend_mk`: their values on smooth sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ}

section Bounded

variable [T2Space M] {K : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A)
  {D : (ℝ → FramePair A) → ℝ → FramePair A} (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
  (hs : ∀ φ ∈ testSections P, ∀ ψ ∈ testSections P, D (φ - ψ) = D φ - D ψ) {c : ENNReal}
  (hc : c ≠ ⊤) (hb : ∀ φ ∈ testSections P, totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ)

include hK hD hs hc hb

/-- The image is unique. -/
theorem IsImage.unique {u w w' : SectionClass A} (h : IsImage P ε D u w)
    (h' : IsImage P ε D u w') : w = w' := by
  obtain ⟨v, x, φ, hv, rfl, hφ, h1, h2⟩ := h
  obtain ⟨v', x', φ', hv', rfl, hφ', h1', h2'⟩ := h'
  have hψ (n : ℕ) : φ n - φ' n ∈ testSections P := (testSubmodule P).sub_mem (hφ n) (hφ' n)
  have hDψ (n : ℕ) : D (φ n) - D (φ' n) ∈ testSections P :=
    (testSubmodule P).sub_mem (hD _ (hφ n)) (hD _ (hφ' n))
  have h3 : TendsToIn ε 1 (fun n => φ n - φ' n) 0 := by
    have h4 := h1.sub h1' hφ hφ'
    refine ⟨fun i => ?_, h4.2⟩
    filter_upwards [h4.1 i, (Submodule.Quotient.eq _).1 (hv.trans hv'.symm) i] with p hp hp'
    rwa [hp'] at hp
  have h4 : Tendsto (fun n => totalNormSq K ε 1 (φ n - φ' n)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := K.1)]
    exact tendsto_finsetSum _ fun i hi => h3.tendsto_normSq_zero hψ (hK.1 i hi).1 (hK.1 i hi).2
  have h5 : Tendsto (fun n => totalNormSq K ε 0 (D (φ n) - D (φ' n))) atTop (𝓝 0) := by
    have h6 := ENNReal.Tendsto.const_mul h4 (.inr hc)
    rw [mul_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le)
      fun n => ?_
    rw [← hs _ (hφ n) _ (hφ' n)]
    exact hb _ (hψ n)
  refine (Submodule.Quotient.eq _).2 fun i => (h2.sub h2' (fun n => hD _ (hφ n))
    fun n => hD _ (hφ' n)).ae_eq_zero hDψ i fun C hC hCi => ?_
  obtain ⟨K', hK', h6⟩ := exists_normSq_le_totalNormSq ⟨K, hK⟩ hC hCi
  obtain ⟨c', hc', h7⟩ := exists_totalNormSq_le P hK' hK ε 0
  have h8 := ENNReal.Tendsto.const_mul h5 (.inr hc')
  rw [mul_zero] at h8
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h8 (fun _ => zero_le)
    fun n => (h6 ε 0 _).trans (h7 _ (hDψ n))

/-- **The extension** of an operator of first order gives the only image. -/
theorem isImage_iff_extend_eq {u w : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) :
    IsImage P ε D u w ↔ extend P ε D u = w := by
  obtain ⟨w₀, -, h⟩ := exists_isImage hK hD hs hc hb hu
  have h1 : ∃! w, IsImage P ε D u w := ⟨w₀, h, fun w hw => hw.unique hK hD hs hc hb h⟩
  rw [extend, dif_pos h1]
  exact ⟨fun hw => h1.unique h1.choose_spec.1 hw, fun hw => hw ▸ h1.choose_spec.1⟩

end Bounded

/-- The operator `D` is given in the charts by the coefficients `a` of the first derivatives and `b`
of the values, which are bounded on the compact parts of the charts, for all times. -/
structure IsFirstOrder (P : BifoldBundle A) (D : (ℝ → FramePair A) → ℝ → FramePair A)
    (a : A.Index → ℝ × Coord 3 →
      (ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)) →L[ℝ] End3 × (Fin 3 → End3))
    (b : A.Index → ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3)) : Prop where
  mem_testSections : ∀ φ ∈ testSections P, D φ ∈ testSections P
  valueAt_eq : ∀ φ ∈ testSections P, ∀ i, ∀ p : ℝ × Coord 3, p.2 ∈ A.domain i →
    valueAt (D φ) i p = a i p (fderiv ℝ (valueAt φ i) p) + b i p (valueAt φ i p)
  exists_bound : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ c : ℝ, ∀ p ∈ univ ×ˢ C,
    ‖a i p‖ ≤ c ∧ ‖b i p‖ ≤ c

namespace IsFirstOrder

variable {D : (ℝ → FramePair A) → ℝ → FramePair A} {a : A.Index → ℝ × Coord 3 →
    (ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)) →L[ℝ] End3 × (Fin 3 → End3)}
  {b : A.Index → ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3)}
  (h : IsFirstOrder P D a b)

include h

theorem map_sub {φ ψ : ℝ → FramePair A} (hφ : φ ∈ testSections P) (hψ : ψ ∈ testSections P) :
    D (φ - ψ) = D φ - D ψ := by
  have h1 := h.mem_testSections _ ((testSubmodule P).sub_mem hφ hψ)
  have h2 := (testSubmodule P).sub_mem (h.mem_testSections _ hφ) (h.mem_testSections _ hψ)
  suffices h3 : ∀ i p, valueAt (D (φ - ψ)) i p = valueAt (D φ - D ψ) i p by
    funext t
    exact Prod.ext (funext fun i => funext fun x => congrArg Prod.fst (h3 i (t, x)))
      (funext fun i => funext fun x => congrArg Prod.snd (h3 i (t, x)))
  intro i p
  by_cases hp : p.2 ∈ A.domain i
  · have ho := (isOpen_univ.prod (A.isOpen_domain i) (X := ℝ)).mem_nhds
      (⟨trivial, hp⟩ : p ∈ (univ : Set ℝ) ×ˢ A.domain i)
    have hd {u : ℝ → FramePair A} (hu : u ∈ testSections P) : DifferentiableAt ℝ (valueAt u i) p :=
      ((hu.2.1 i).contDiffAt ho).differentiableAt (by simp)
    have h3 : fderiv ℝ (valueAt (φ - ψ) i) p =
        fderiv ℝ (valueAt φ i) p - fderiv ℝ (valueAt ψ i) p := fderiv_sub (hd hφ) (hd hψ)
    have h4 : valueAt (φ - ψ) i p = valueAt φ i p - valueAt ψ i p := rfl
    have h5 : valueAt (D φ - D ψ) i p = valueAt (D φ) i p - valueAt (D ψ) i p := rfl
    rw [h5, h.valueAt_eq _ ((testSubmodule P).sub_mem hφ hψ) i p hp, h.valueAt_eq _ hφ i p hp,
      h.valueAt_eq _ hψ i p hp, h3, h4, _root_.map_sub, _root_.map_sub]
    abel
  · have h3 {u : ℝ → FramePair A} (hu : u ∈ testSections P) : valueAt u i p = 0 :=
      Prod.ext ((hu.1 p.1).1.2.1 i p.2 hp) ((hu.1 p.1).2.2.1 i p.2 hp)
    exact (h3 h1).trans (h3 h2).symm

/-- The operator is bounded. -/
theorem exists_totalNormSq_le {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) (ε : ℝ) : ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ φ ∈ testSections P,
      totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ := by
  choose! c hc using fun i (hi : i ∈ K.1) => h.exists_bound i (K.2 i) (hK.1 i hi).1 (hK.1 i hi).2
  have key (i : A.Index) (hi : i ∈ K.1) : ∀ φ ∈ testSections P, normSq ε 0 i (K.2 i) (D φ) ≤
      ENNReal.ofReal (2 * (1 + |ε|) ^ 2 * c i ^ 2) * normSq ε 1 i (K.2 i) φ := by
    intro φ hφ
    obtain ⟨hC, hCi⟩ := hK.1 i hi
    have ho := isOpen_univ.prod (A.isOpen_domain i) (X := ℝ)
    have hS : MeasurableSet ((univ : Set ℝ) ×ˢ K.2 i) := MeasurableSet.univ.prod hC.measurableSet
    let e (q : ℝ × Coord 3) : ℝ := Real.exp (ε * q.1)
    have he : ContDiff ℝ ∞ e := (contDiff_const.mul contDiff_fst).exp
    let f (q : ℝ × Coord 3) := e q • valueAt φ i q
    have h1 (p : ℝ × Coord 3) (hp : p ∈ (univ : Set ℝ) ×ˢ K.2 i) : ‖e p • valueAt (D φ) i p‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * (1 + |ε|) ^ 2 * c i ^ 2) * (‖f p‖ₑ ^ 2 + ‖fderiv ℝ f p‖ₑ ^ 2) := by
      have hpi : p.2 ∈ A.domain i := hCi hp.2
      have hd : DifferentiableAt ℝ (valueAt φ i) p :=
        ((hφ.2.1 i).contDiffAt (ho.mem_nhds ⟨trivial, hpi⟩)).differentiableAt (by simp)
      have h2 : fderiv ℝ f p = e p • fderiv ℝ (valueAt φ i) p +
          (fderiv ℝ e p).smulRight (valueAt φ i p) :=
        fderiv_fun_smul (he.differentiable (by simp) p) hd
      have h3 : fderiv ℝ e p = (e p * ε) • ContinuousLinearMap.fst ℝ ℝ (Coord 3) := by
        have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Coord 3) (p := p)).const_mul ε).exp
        rw [smul_smul] at h
        exact h.fderiv
      have h4 : e p • valueAt (D φ) i p = a i p (fderiv ℝ f p -
          ε • (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (f p)) + b i p (f p) := by
        have h5 : (fderiv ℝ e p).smulRight (valueAt φ i p) =
            ε • (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (f p) := by
          refine ContinuousLinearMap.ext fun v => ?_
          simp only [h3, f, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul]
          ring_nf
        rw [h.valueAt_eq φ hφ i p hpi, h2, h5, add_sub_cancel_right, smul_add,
          ← map_smul, ← map_smul]
      have h5 : ‖e p • valueAt (D φ) i p‖ ≤ (1 + |ε|) * c i * (‖f p‖ + ‖fderiv ℝ f p‖) := by
        obtain ⟨ha, hb⟩ := hc i hi p hp
        have hc0 : 0 ≤ c i := (norm_nonneg _).trans ha
        have h6 : ‖ε • (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (f p)‖ ≤ |ε| * ‖f p‖ := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
            (ContinuousLinearMap.norm_fst_le ℝ ℝ (Coord 3))) (abs_nonneg ε)
        rw [h4]
        refine (norm_add_le_of_le ((a i p).le_of_opNorm_le_of_le ha
          (norm_sub_le_of_le le_rfl h6)) ((b i p).le_of_opNorm_le hb (f p))).trans ?_
        nlinarith [mul_nonneg hc0 (norm_nonneg (fderiv ℝ f p)), abs_nonneg ε,
          mul_nonneg (mul_nonneg (abs_nonneg ε) hc0) (norm_nonneg (fderiv ℝ f p))]
      have h6 : ‖e p • valueAt (D φ) i p‖ ^ 2 ≤
          2 * (1 + |ε|) ^ 2 * c i ^ 2 * (‖f p‖ ^ 2 + ‖fderiv ℝ f p‖ ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
        nlinarith [mul_nonneg (sq_nonneg ((1 + |ε|) * c i)) (sq_nonneg (‖f p‖ - ‖fderiv ℝ f p‖))]
      have h7 {F : Type} [NormedAddCommGroup F] (x : F) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [h7, h7, h7, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h6
    have h2 : normSq ε 1 i (K.2 i) φ =
        ∫⁻ p in univ ×ˢ K.2 i, (‖f p‖ₑ ^ 2 + ‖fderiv ℝ f p‖ₑ ^ 2) := by
      have h3 := aemeasurable_derivs (ε := ε) (hφ.2.1 i) hC hCi 0
      simp only [enorm_iteratedFDeriv_zero] at h3
      rw [lintegral_add_left' h3]
      simp only [normSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        enorm_iteratedFDeriv_zero, enorm_iteratedFDeriv_one]
      rfl
    rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [normSq, zero_add, Finset.sum_range_one, enorm_iteratedFDeriv_zero]
    exact setLIntegral_mono' hS h1
  refine ⟨∑ i ∈ K.1, ENNReal.ofReal (2 * (1 + |ε|) ^ 2 * c i ^ 2), by simp, fun φ hφ => ?_⟩
  rw [totalNormSq, totalNormSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => (key i hi φ hφ).trans (mul_le_mul' le_rfl ?_)
  exact Finset.single_le_sum (f := fun i => normSq ε 1 i (K.2 i) φ) (fun _ _ => zero_le) hi

variable [T2Space M] [CompactSpace M]

/-- The extension gives the only image. -/
theorem isImage_iff {u w : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) :
    IsImage P ε D u w ↔ extend P ε D u = w := by
  obtain ⟨K, hK⟩ := (compactCovers_nonempty_iff A).2 inferInstance
  obtain ⟨c, hc, hb⟩ := h.exists_totalNormSq_le hK ε
  exact isImage_iff_extend_eq hK h.mem_testSections (fun _ hφ _ hψ => h.map_sub hφ hψ) hc hb hu

/-- It is square integrable. -/
theorem extend_mem {u : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) :
    extend P ε D u ∈ sobolevSpace P ε 0 := by
  obtain ⟨v, v', φ, -, hv', hφ, -, h2⟩ := (h.isImage_iff hu).2 rfl
  exact ⟨v', _, hv', fun n => h.mem_testSections _ (hφ n), h2⟩

/-- **Smooth sections** go to their values under the operator. -/
theorem extend_mk {v v' : ℝ → FramePair A}
    (hv : (Submodule.Quotient.mk v : SectionClass A) ∈ sobolevSpace P ε 1)
    (hvs : ∀ i, ContDiffOn ℝ 1 (valueAt v i) (univ ×ˢ A.domain i))
    (hv' : ∀ i (p : ℝ × Coord 3), (p.2 ∈ A.domain i →
      valueAt v' i p = a i p (fderiv ℝ (valueAt v i) p) + b i p (valueAt v i p)) ∧
        (p.2 ∉ A.domain i → valueAt v' i p = 0)) :
    extend P ε D (Submodule.Quotient.mk v) = Submodule.Quotient.mk v' := by
  obtain ⟨x, x', φ, hx, hx', hφ, h1, h2⟩ := (h.isImage_iff hv).2 rfl
  rw [← hx']
  have h3 : TendsToIn ε 1 φ v := by
    refine ⟨fun i => ?_, h1.2⟩
    filter_upwards [h1.1 i, (Submodule.Quotient.eq _).1 hx i] with p hp hp'
    rwa [show valueAt x i p = valueAt v i p from sub_eq_zero.1 hp'] at hp
  refine (Submodule.Quotient.eq _).2 fun i => ?_
  suffices h4 : ∀ᵐ p : ℝ × Coord 3, p.2 ∈ A.domain i → valueAt x' i p = valueAt v' i p by
    filter_upwards [h4, h2.1 i] with p h4 h5
    refine sub_eq_zero.2 (by_cases h4 fun hp => (tendsto_nhds_unique h5
      (tendsto_const_nhds.congr fun n => ?_)).trans ((hv' i p).2 hp).symm)
    have h6 := (h.mem_testSections _ (hφ n)).1 p.1
    exact (Prod.ext (h6.1.2.1 i p.2 hp) (h6.2.2.1 i p.2 hp)).symm
  refine measure_null_of_locally_null _ fun p hp => ?_
  have hpi : p.2 ∈ A.domain i := by_contra fun h => hp fun h' => (h h').elim
  obtain ⟨U, hU, hpU, ns, hns, h4⟩ := h3.exists_tendsto_fderiv hφ (hvs i) hpi
  refine ⟨_, inter_mem_nhdsWithin _ (hU.mem_nhds hpU), measure_mono_null (fun q hq => ?_)
    (ae_iff.1 (((ae_restrict_iff' hU.measurableSet).1 h4).and ((h2.1 i).and (h3.1 i))))⟩
  rintro ⟨h5, h6, h7⟩
  refine hq.1 fun hqi => tendsto_nhds_unique (h6.comp hns.tendsto_atTop) ?_
  rw [(hv' i q).1 hqi]
  refine ((((a i q).continuous.tendsto _).comp (h5 hq.2)).add
    (((b i q).continuous.tendsto _).comp (h7.comp hns.tendsto_atTop))).congr fun n => ?_
  exact (h.valueAt_eq _ (hφ (ns n)) i q hqi).symm

end IsFirstOrder

end InstantonFloer.Admissible
