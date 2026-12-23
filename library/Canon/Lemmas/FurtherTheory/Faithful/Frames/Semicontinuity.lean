/-
The dimension of the space of holomorphic sections for a family of complex structures.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.DbarBound

/-!
# The dimension of the space of holomorphic sections

Let `J t` be a continuous family of complex structures on a closed manifold, compatible with the
curvature of a circle bundle. By the spectral gap of the `∂̄`-Laplacians the holomorphic sections
for `J t₀` are approximated by those for the `J t`, so that the dimension of the space of
holomorphic sections does not drop near `t₀`.

## Main results

* `FurtherTheory.Faithful.IsHamiltonianFrame.eventually_finrank_le`
-/

open Manifold Module Set Filter MeasureTheory QuantumRep.SUn Disproofs
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {m n l : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The dimension of spaces that approximate the holomorphic sections is not smaller. -/
theorem PositiveLine.eventually_finrank_le {L : PositiveLine m l M P} (ν : L.Density) {k : ℕ}
    {T : Type*} {F : Filter T} {V : T → Submodule ℂ (P → ℂ)} (hfin : ∀ t, FiniteDimensional ℂ (V t))
    (hV : ∀ t, V t ≤ L.smoothSections k)
    (h : ∀ s ∈ L.holomorphicSections k, ∀ ε > 0, ∀ᶠ t in F, ∃ f ∈ V t,
      (∫ x, L.inner (s - f) (s - f) x ∂ν.measure).re < ε) :
    ∀ᶠ t in F, finrank ℂ (L.holomorphicSections k) ≤ finrank ℂ (V t) := by
  let _ : NormedAddCommGroup (L.smoothSections k) := (innerCore k ν).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (L.smoothSections k) := .ofCore (innerCore k ν).toCore
  have hn : ∀ f : L.smoothSections k, ‖f‖ ^ 2 = (∫ p, L.inner f.1 f.1 p ∂ν.measure).re :=
      fun f => by
    have h1 : Inner.inner ℂ f f = ∫ p, L.inner f.1 f.1 p ∂ν.measure := rfl
    rw [← h1, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have := finiteDimensional_holomorphicSections (k := k) L
  let b := finBasis ℂ (L.holomorphicSections k)
  let s : Fin (finrank ℂ (L.holomorphicSections k)) → L.smoothSections k := fun i =>
    ⟨(b i).1, (b i).2.1⟩
  have hs : LinearIndependent ℂ s := by
    refine LinearIndependent.of_comp (L.smoothSections k).subtype ?_
    exact b.linearIndependent.map' (L.holomorphicSections k).subtype (Submodule.ker_subtype _)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hs.eventually
  filter_upwards [eventually_all.2 fun i => h (s i).1 (b i).2 ((δ / 2) ^ 2) (by positivity)]
    with t ht
  choose f hf hfs using ht
  have h1 := hδ (y := fun i => ⟨f i, hV t (hf i)⟩) (by
    refine (dist_pi_lt_iff hδ0).2 fun i => ?_
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (half_lt_self hδ0)
    rw [hn]
    exact (hfs i).le)
  have h2 : LinearIndependent ℂ fun i => (⟨f i, hf i⟩ : V t) :=
    LinearIndependent.of_comp (V t).subtype
      (h1.map' (L.smoothSections k).subtype (Submodule.ker_subtype _))
  have := hfin t
  simpa using h2.fintype_card_le_finrank

variable [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P]
  [T2Space P] [CompactSpace P] {ι : Type*} [Fintype ι] {r : ℝ → P → P} {π : P → M}
  {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L : T → PositiveLine m l M P}

/-- **The dimension of the space of holomorphic sections** of a power of the line bundle does not
drop near any value of the parameter. -/
theorem IsHamiltonianFrame.eventually_finrank_le (hF : IsHamiltonianFrame π θ Ω H X Y W)
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    (hΩ : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Y i x) (Y j x))
    (hJl : ∀ t x, IsLinearMap ℝ (J t x))
    (hJ : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
      fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J q.1 q.2 (Y i q.2)))
    (hJΩ : ∀ t x v w, Ω x (J t x v) (J t x w) = Ω x v w) {t₀ : T}
    (hpos : ∀ x v, v ≠ 0 → 0 < Ω x v (J t₀ x v)) (hL : ∀ t, (L t).IsLineOf r π θ (J t))
    (hlevi : ∀ t x, levi ((L t).weight x) ((L t).chart x x) =
      kahlerMatrix (𝓡 m) (fun y v w => Ω y v w) ((L t).chart x).symm ((L t).chart x x))
    (ν : ∀ t, (L t).Density) {k : ℕ} {c : ℝ} (hc0 : 0 < c)
    (hgap : ∀ t x, ∀ z ∈ ((L t).chart x).target, (((k - c : ℝ) : ℂ) • levi ((L t).weight x) z -
      levi ((ν t).log x) z).PosSemidef) {A : NNReal}
    (hν : ∀ᶠ t in 𝓝 t₀, (ν t₀).measure ≤ A • (ν t).measure ∧
      (ν t).measure ≤ A • (ν t₀).measure) :
    ∀ᶠ t in 𝓝 t₀, finrank ℂ ((L t₀).holomorphicSections k) ≤
      finrank ℂ ((L t).holomorphicSections k) := by
  refine PositiveLine.eventually_finrank_le (ν t₀)
    (fun t => PositiveLine.finiteDimensional_holomorphicSections k (L t))
    (fun t s hs => ((hL t₀).mem_smoothSections_iff hc).2
      (((hL t).mem_smoothSections_iff hc).1 hs.1))
    fun s hs ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := hF.exists_sum_sq_le (fun i j => (hΩ i j).continuous) hJl
    (fun i j => (hJ i j).continuous) hpos
  have hss := ((hL t₀).mem_smoothSections_iff hc).1 hs.1
  obtain ⟨R, -, hR⟩ := hF.exists_verticalField hc hn
  let G : T → P → ℝ := fun t p =>
    ∑ i, ‖∑ j, dbarCoeff Ω Y (J t) i j (π p) * fieldDeriv (W j) s p‖ ^ 2
  have hG0 : ∀ p, G t₀ p = 0 := fun p => by
    have h1 := ((hF.isComplexLinearOver_iff hc hn hnd (hJl t₀) (hR p).1 (hR p).2 k s).1
      (((hL t₀).mem_holomorphicSections_iff hc).1 hs |>.2 p)).2
    simp only [G, h1]
    simp
  have hG : Continuous fun q : T × P => G q.1 q.2 := by
    refine continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ => ?_).norm.pow 2
    exact ((hF.contMDiff_dbarCoeff hΩ hJ i j).continuous.comp (continuous_fst.prodMk
      (hc.contMDiff_proj.continuous.comp continuous_snd))).mul
        ((contMDiff_fieldDeriv hss.1 (hF.contMDiff_lift j)).continuous.comp continuous_snd)
  have hsmall : ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ p, G t p < δ := fun δ hδ => by
    have h1 : ∀ p ∈ (univ : Set P), ∀ᶠ q : T × P in 𝓝 (t₀, p), G q.1 q.2 < δ := fun p _ =>
      hG.continuousAt.eventually_lt continuousAt_const ((hG0 p).trans_lt hδ)
    exact (isCompact_univ.eventually_forall_of_forall_eventually h1).mono
      fun t ht p => ht p (mem_univ p)
  have hproj : ∀ t, (L t).proj = (L t₀).proj := fun t => (hL t).proj_eq.trans (hL t₀).proj_eq.symm
  set K := (ν t₀).measure.real univ with hK
  have hK0 : 0 ≤ K := measureReal_nonneg
  have hB0 : 0 ≤ A * C * A * K := by positivity
  have hδ0 : 0 < c * ε / (A * C * A * K + 1) := by positivity
  filter_upwards [hν, hC, hsmall _ hδ0] with t hνt hCt hGt
  have hst : s ∈ (L t).smoothSections k := ((hL t).mem_smoothSections_iff hc).2 hss
  obtain ⟨f, hf, hfs⟩ := PositiveLine.exists_mul_integral_inner_le (ν t) hst hc0.le (hgap t)
  refine ⟨f, hf, ?_⟩
  have hd : ∀ x, ((L t).dbarInner k s s x).re ≤ C * (c * ε / (A * C * A * K + 1)) := fun x => by
    obtain ⟨p, rfl⟩ := (L t).surjective_proj x
    refine ((hL t).re_dbarInner_le hc hF hnd (hJl t) (hJΩ t) (hlevi t _) hC0 (hCt _) hst
      (p := p) (congrFun (hL t).proj_eq p).symm).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [(hL t).proj_eq]
    exact (hGt p).le
  have hdi : (∫ x, (L t).dbarInner k s s x ∂(ν t).measure).re ≤
      C * (c * ε / (A * C * A * K + 1)) * (A * K) := by
    have hdint : Integrable ((L t).dbarInner k s s) (ν t).measure :=
      (((L t).isField_grad k hst).continuous_fieldInner hst).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : (ν t).measure.real univ ≤ A * K := by
      have h2 := ENNReal.toReal_mono (by finiteness) (hνt.2 univ)
      rwa [Measure.smul_apply, ENNReal.toReal_smul] at h2
    calc (∫ x, (L t).dbarInner k s s x ∂(ν t).measure).re =
          ∫ x, ((L t).dbarInner k s s x).re ∂(ν t).measure := (integral_re hdint).symm
      _ ≤ ∫ _, C * (c * ε / (A * C * A * K + 1)) ∂(ν t).measure :=
          integral_mono hdint.re (integrable_const _) hd
      _ = C * (c * ε / (A * C * A * K + 1)) * (ν t).measure.real univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by gcongr
  have hin : (∫ x, (L t₀).inner (s - f) (s - f) x ∂(ν t₀).measure).re ≤
      A * (∫ x, (L t).inner (s - f) (s - f) x ∂(ν t).measure).re := by
    have hlift : (L t₀).lift = (L t).lift := by
      have h1 : ∀ {φ ψ : P → M} (hφ : φ.Surjective) (hψ : ψ.Surjective), φ = ψ →
          Function.surjInv hφ = Function.surjInv hψ := by
        rintro φ _ hφ hψ rfl
        rfl
      exact h1 _ _ (hproj t).symm
    have hint := (PositiveLine.integrable_inner k (ν t) (sub_mem hst hf.1) (sub_mem hst hf.1)).re
    simp only [PositiveLine.inner_self, integral_complex_ofReal, Complex.ofReal_re, hlift] at hint ⊢
    refine (integral_mono_measure hνt.1 (ae_of_all _ fun x => sq_nonneg _) ?_).trans_eq ?_
    · exact hint.smul_measure_nnreal
    · rw [integral_smul_nnreal_measure]
      rfl
  have h1 : (∫ x, (L t).inner (s - f) (s - f) x ∂(ν t).measure).re ≤
      C * (ε / (A * C * A * K + 1)) * (A * K) := by
    refine le_of_mul_le_mul_left ((hfs.trans hdi).trans_eq ?_) hc0
    ring
  calc _ ≤ _ := hin
    _ ≤ A * (C * (ε / (A * C * A * K + 1)) * (A * K)) := by gcongr
    _ = ε * (A * C * A * K) / (A * C * A * K + 1) := by ring
    _ < ε := by
      rw [div_lt_iff₀ (by positivity)]
      linarith

end FurtherTheory.Faithful

end
