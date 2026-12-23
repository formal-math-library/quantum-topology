/-
The weighted Sobolev spaces over the cylinder on a closed 3-manifold are Banach spaces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ClosedNorm
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Completeness
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.IntegralForms
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The weighted Sobolev spaces are Banach spaces

The smooth sections over the cylinder with compact support are, with their derivatives, square
integrable functions over the parts of a finite cover of the manifold.  The closures of these spaces
of functions are Banach spaces, whose elements are the sections in `exp (-ε t) L²` and
`exp (-ε t) L²₁`.

## Main result

* `InstantonFloer.Admissible.exists_isCompletion`: the Banach spaces.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter MeasureTheory Function
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

/-- The square integral of a function is the square of its norm in `L²`. -/
private theorem eLpNorm_two_sq {α F : Type*} [NormedAddCommGroup F] {_ : MeasurableSpace α}
    {μ : Measure α} (f : α → F) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := f) (μ := μ) two_ne_zero

section Maps

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The derivatives of order `j`** of smooth functions, over a part of their domain where they are
square integrable. -/
private theorem exists_derivative {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure X} {S U : Set X} (hS : MeasurableSet S)
    (hU : IsOpen U) (hSU : S ⊆ U) {f : V →ₗ[ℝ] X → F} (hf : ∀ v, ContDiffOn ℝ ∞ (f v) U) (j : ℕ)
    (h : ∀ v, ∫⁻ p in S, ‖iteratedFDeriv ℝ j (f v) p‖ₑ ^ 2 ∂μ < ⊤) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G)
      (T : V →ₗ[ℝ] G), ∀ v, ‖T v‖ₑ ^ 2 = ∫⁻ p in S, ‖iteratedFDeriv ℝ j (f v) p‖ₑ ^ 2 ∂μ := by
  have hm (v : V) : MemLp (iteratedFDeriv ℝ j (f v)) 2 (μ.restrict S) := by
    refine ⟨((ContinuousOn.continuousOn_iteratedFDeriv (hf v) hU (k := j)
      (by exact_mod_cast le_top)).mono hSU).aestronglyMeasurable hS, ?_⟩
    exact (ENNReal.pow_lt_top_iff.1 ((eLpNorm_two_sq _).trans_lt (h v))).resolve_right two_ne_zero
  have hd (v : V) {p : X} (hp : p ∈ S) : ContDiffAt ℝ j (f v) p :=
    ((hf v).contDiffAt (hU.mem_nhds (hSU hp))).of_le (by exact_mod_cast le_top)
  refine ⟨Lp (X [×j]→L[ℝ] F) 2 (μ.restrict S), inferInstance, inferInstance, inferInstance,
    { toFun := fun v => (hm v).toLp, map_add' := fun v w => ?_, map_smul' := fun c v => ?_ },
    fun v => ?_⟩
  · refine (MemLp.toLp_congr _ ((hm v).add (hm w)) ((ae_restrict_iff' hS).2
      (.of_forall fun p hp => ?_))).trans (MemLp.toLp_add (hm v) (hm w))
    rw [map_add]
    exact iteratedFDeriv_add_apply (hd v hp) (hd w hp)
  · refine (MemLp.toLp_congr _ ((hm v).const_smul c) ((ae_restrict_iff' hS).2
      (.of_forall fun p hp => ?_))).trans (MemLp.toLp_const_smul c (hm v))
    rw [map_smul]
    exact iteratedFDeriv_const_smul_apply (hd v hp)
  · exact (congrArg (· ^ 2) (Lp.enorm_toLp (hm v))).trans (eLpNorm_two_sq _)

/-- Finitely many linear maps to Banach spaces give one with dense range. -/
private theorem exists_denseRange_of_maps {ι : Type} [Fintype ι] {F : ι → Type}
    [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)] [∀ a, CompleteSpace (F a)]
    (T : ∀ a, V →ₗ[ℝ] F a) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (J : V →ₗ[ℝ] E), DenseRange J ∧ ∀ v, ‖J v‖ₑ ^ 2 = ∑ a, ‖T a v‖ₑ ^ 2 := by
  let J : V →ₗ[ℝ] PiLp 2 F := (WithLp.linearEquiv 2 ℝ (∀ a, F a)).symm.toLinearMap ∘ₗ LinearMap.pi T
  refine ⟨(LinearMap.range J).topologicalClosure, inferInstance, inferInstance, inferInstance,
    J.codRestrict _ fun v => subset_closure ⟨v, rfl⟩, Subtype.dense_iff.2 ?_, fun v => ?_⟩
  · rw [← range_comp]
    exact subset_rfl
  · have h := congrArg ENNReal.ofReal (PiLp.norm_sq_eq_of_L2 F (J v))
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm] at h
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl

end Maps

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The smooth sections with compact support** are dense in a Banach space with the norm of a
cover. -/
private theorem exists_denseRange {S : Set M} {A : BifoldAtlas 3 I M S} (P : BifoldBundle A)
    {K : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A) (ε : ℝ) (k : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (J : testSubmodule P →ₗ[ℝ] E), DenseRange J ∧ ∀ φ, ‖J φ‖ₑ ^ 2 = totalNormSq K ε k φ := by
  let f (i : A.Index) : testSubmodule P →ₗ[ℝ] ℝ × Coord 3 → End3 × (Fin 3 → End3) :=
    { toFun := fun φ q => Real.exp (ε * q.1) • valueAt φ i q
      map_add' := fun φ ψ => funext fun q => smul_add _ (valueAt φ i q) (valueAt ψ i q)
      map_smul' := fun c φ => funext fun q => smul_comm _ c (valueAt φ i q) }
  choose F h₁ h₂ h₃ T hT using fun a : K.1 × Fin (k + 1) => exists_derivative (f := f a.1)
    (MeasurableSet.univ.prod (hK.1 a.1 a.1.2).1.measurableSet)
    (isOpen_univ.prod (A.isOpen_domain a.1)) (prod_mono_right (hK.1 a.1 a.1.2).2)
    (fun φ => contDiffOn_weighted (φ.2.2.1 a.1)) a.2
    fun φ => lintegral_iteratedFDeriv_lt_top φ.2 ε (hK.1 a.1 a.1.2).1 (hK.1 a.1 a.1.2).2 a.2
  obtain ⟨E, hE, hE', hE'', J, hJ, h⟩ := exists_denseRange_of_maps T
  refine ⟨E, hE, hE', hE'', J, hJ, fun φ => (h φ).trans ((Fintype.sum_prod_type _).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_coe_sort K.1 fun i => normSq ε k i (K.2 i) φ)))⟩
  rw [normSq, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => hT (i, j) φ

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} {ε : ℝ}

/-- The norm without derivatives is closed. -/
private theorem tendsto_totalNormSq_zero {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) {φ : ℕ → testSubmodule P}
    (h : TendsToIn ε 0 (fun n => (φ n : ℝ → FramePair A)) 0) :
    Tendsto (fun n => totalNormSq K ε 0 (φ n)) atTop (𝓝 0) := by
  rw [← Finset.sum_const_zero (M := ENNReal) (s := K.1)]
  refine tendsto_finsetSum K.1 fun i hi => ?_
  obtain ⟨hC, hCi⟩ := hK.1 i hi
  refine ENNReal.tendsto_atTop_zero.2 fun δ hδ => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 ((h.tendsto_normSq hC hCi).eventually_le_const hδ)
  refine ⟨a, fun n hn => ?_⟩
  have h1 : normSq ε 0 i (K.2 i) (φ n) ≤
      liminf (fun m => normSq ε 0 i (K.2 i) ((φ n : ℝ → FramePair A) - φ m)) atTop := by
    simp only [normSq, zero_add, Finset.sum_range_one]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun m =>
      aemeasurable_derivs ((φ n - φ m).2.2.1 i) hC hCi 0)
    filter_upwards [ae_restrict_of_ae (h.1 i)] with p hp
    simp only [enorm_iteratedFDeriv_zero]
    have h2 := ENNReal.Tendsto.pow (n := 2)
      ((hp.const_sub (valueAt (φ n) i p)).const_smul (Real.exp (ε * p.1))).enorm
    rw [show valueAt (0 : ℝ → FramePair A) i p = 0 from rfl, sub_zero] at h2
    exact h2.liminf_eq.ge
  refine h1.trans ((liminf_le_liminf (v := fun _ => δ) ?_).trans_eq (liminf_const δ))
  filter_upwards [eventually_ge_atTop b] with m hm using hab (n, m) ⟨hn, hm⟩

variable [T2Space M]

/-- **Banach spaces with the norm of a cover** in which the smooth sections are dense consist of
sections if the norm is closed. -/
private theorem exists_isCompletion_of_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : testSubmodule P →ₗ[ℝ] E} {K : Finset A.Index × (A.Index → Set (Coord 3))} {k : ℕ}
    (hK : K ∈ compactCovers A) (hJ : DenseRange J) (hn : ∀ φ, ‖J φ‖ₑ ^ 2 = totalNormSq K ε k φ)
    (hcl : ∀ φ : ℕ → testSubmodule P, TendsToIn ε k (fun n => (φ n : ℝ → FramePair A)) 0 →
      Tendsto (fun n => totalNormSq K ε k (φ n)) atTop (𝓝 0)) :
    ∃ c : E →ₗ[ℝ] SectionClass A, IsCompletion P ε k c J := by
  have hC {φ : ℕ → testSubmodule P} {y : E} (hy : Tendsto (fun n => J (φ n)) atTop (𝓝 y)) :
      Tendsto (fun n : ℕ × ℕ => totalNormSq K ε k ((φ n.1 : ℝ → FramePair A) - φ n.2)) atTop
        (𝓝 0) := by
    refine (tendsto_enorm_sub_sq hy).congr fun n => ?_
    rw [← map_sub]
    exact hn (φ n.1 - φ n.2)
  have hb (i : A.Index) (C : Set (Coord 3)) (h : IsCompact C) (hCi : C ⊆ A.domain i) :
      ∃ B : ℝ≥0, ∀ φ : testSubmodule P, normSq ε k i C φ ≤ B * ‖J φ‖ₑ ^ 2 := by
    obtain ⟨K', hK', h1⟩ := exists_normSq_le_totalNormSq ⟨K, hK⟩ h hCi
    obtain ⟨c, hc, h2⟩ := exists_totalNormSq_le P hK' hK ε k
    refine ⟨c.toNNReal, fun φ => ?_⟩
    rw [ENNReal.coe_toNNReal hc, hn]
    exact (h1 _ _ _).trans (h2 φ φ.2)
  -- the limits of sequences which converge in the Banach space and almost everywhere
  let G : Submodule ℝ (E × SectionClass A) :=
    { carrier := {z | ∃ (v : ℝ → FramePair A) (φ : ℕ → testSubmodule P),
        Submodule.Quotient.mk v = z.2 ∧ Tendsto (fun n => J (φ n)) atTop (𝓝 z.1) ∧
          ∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt v i p))}
      zero_mem' := ⟨0, fun _ => 0, rfl, by simp, fun i => .of_forall fun p => tendsto_const_nhds⟩
      add_mem' := by
        rintro _ _ ⟨v, φ, h1, h2, h3⟩ ⟨v', φ', h1', h2', h3'⟩
        refine ⟨v + v', φ + φ', congrArg₂ (· + ·) h1 h1', ?_, fun i => ?_⟩
        · simpa using h2.add h2'
        · filter_upwards [h3 i, h3' i] with p h h' using h.add h'
      smul_mem' := by
        rintro a _ ⟨v, φ, h1, h2, h3⟩
        refine ⟨a • v, a • φ, congrArg (a • ·) h1, ?_, fun i => ?_⟩
        · simpa using h2.const_smul a
        · filter_upwards [h3 i] with p h using h.const_smul a }
  have hlim {y : E} {φ : ℕ → testSubmodule P} (hy : Tendsto (fun n => J (φ n)) atTop (𝓝 y)) :
      ∃ (ns : ℕ → ℕ) (v : ℝ → FramePair A), StrictMono ns ∧ (y, Submodule.Quotient.mk v) ∈ G ∧
        ∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ (ns n) : ℝ → FramePair A) i p) atTop
          (𝓝 (valueAt v i p)) := by
    obtain ⟨ns, v, hns, h⟩ := exists_tendsToIn_of_cauchy hK (fun n => (φ n).2) (hC hy)
    exact ⟨ns, v, hns, ⟨v, fun n => φ (ns n), rfl, hy.comp hns.tendsto_atTop, h.1⟩, h.1⟩
  have h0 {w : SectionClass A} (hw : ((0 : E), w) ∈ G) : w = 0 := by
    obtain ⟨v, φ, rfl, h2, h3⟩ := hw
    have h4 : TendsToIn ε k (fun n => (φ n : ℝ → FramePair A)) v :=
      (tendsToIn_iff_of_mem hK fun n => (φ n).2).2 ⟨h3, hC h2⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 fun i =>
      h4.ae_eq_zero (fun n => (φ n).2) i fun C h hCi => ?_
    obtain ⟨B, hB⟩ := hb i C h hCi
    have h5 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) h2.enorm)
      (Or.inr (ENNReal.coe_ne_top (r := B)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h5)
      (fun _ => zero_le) fun n => hB (φ n)
  have hG : Bijective (Prod.fst ∘ G.subtype) := by
    refine ⟨fun z z' h => ?_, fun y => ?_⟩
    · have h1 : z.1 - z'.1 = (0, z.1.2 - z'.1.2) := Prod.ext (sub_eq_zero.2 h) rfl
      exact Subtype.ext (Prod.ext h (sub_eq_zero.1 (h0 (h1 ▸ G.sub_mem z.2 z'.2))))
    · obtain ⟨z, hz, hzy⟩ := mem_closure_iff_seq_limit.1 (hJ y)
      choose φ hφ using hz
      obtain ⟨-, v, -, hv, -⟩ := hlim (φ := φ) (by simpa only [hφ] using hzy)
      exact ⟨⟨_, hv⟩, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.exists_eq_graph hG
  have hc' {y : E} {w : SectionClass A} (h : (y, w) ∈ G) : w = c y := by
    rwa [hc, LinearMap.mem_graph_iff] at h
  refine ⟨c, (injective_iff_map_eq_zero c).2 fun y hy => ?_, hJ, hb,
    ⟨K.1, K.2, 1, hK.1, fun φ => by rw [hn, ENNReal.coe_one, one_mul]; rfl⟩, fun {φ y} hy => ?_⟩
  · obtain ⟨v, φ, h1, h2, h3⟩ : (y, (0 : SectionClass A)) ∈ G := by
      rw [hc, LinearMap.mem_graph_iff]
      exact hy.symm
    have h4 : TendsToIn ε k (fun n => (φ n : ℝ → FramePair A)) 0 := by
      refine (tendsToIn_iff_of_mem hK fun n => (φ n).2).2 ⟨fun i => ?_, hC h2⟩
      filter_upwards [h3 i, (Submodule.Quotient.mk_eq_zero _).1 h1 i] with p h h'
      rwa [h'] at h
    have h5 : Tendsto (fun n => ‖J (φ n)‖ₑ ^ 2) atTop (𝓝 0) := by simpa only [hn] using hcl φ h4
    simpa using tendsto_nhds_unique (ENNReal.Tendsto.pow (n := 2) h2.enorm) h5
  · obtain ⟨ns, v, hns, hv, h⟩ := hlim hy
    refine ⟨ns, hns, fun w => ?_⟩
    rw [← hc' hv]
    refine ⟨fun h1 i => ?_, fun h1 => (Submodule.Quotient.eq _).2 fun i => ?_⟩
    · filter_upwards [h i, (Submodule.Quotient.eq _).1 h1 i] with p h h'
      rwa [show valueAt w i p = valueAt v i p from sub_eq_zero.1 h']
    · filter_upwards [h i, h1 i] with p h h'
      exact sub_eq_zero.2 (tendsto_nhds_unique h' h)

/-- **The weighted Sobolev spaces are Banach spaces**: the sections over the cylinder on a closed
3-manifold of class `exp (-ε t) L²` and of class `exp (-ε t) L²₁` are Banach spaces `E` and `W`, in
which the smooth sections with compact support are dense, with norms that are equivalent to those in
the charts. -/
theorem exists_isCompletion [CompactSpace M] (P : BifoldBundle A) (ε : ℝ) :
    ∃ (W E : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (c : E →ₗ[ℝ] SectionClass A) (J : testSubmodule P →ₗ[ℝ] E) (ν : W →L[ℝ] E)
      (J' : testSubmodule P →ₗ[ℝ] W),
        IsCompletion P ε 0 c J ∧ IsCompletion P ε 1 (c ∘ₗ ν.toLinearMap) J' := by
  obtain ⟨K, hK⟩ := (compactCovers_nonempty_iff A).2 inferInstance
  obtain ⟨E, _, _, _, J, hJ, hn⟩ := exists_denseRange P hK ε 0
  obtain ⟨W, _, _, _, J', hJ', hn'⟩ := exists_denseRange P hK ε 1
  obtain ⟨c, hc⟩ := exists_isCompletion_of_closed hK hJ hn fun φ h => tendsto_totalNormSq_zero hK h
  obtain ⟨c', hc'⟩ := exists_isCompletion_of_closed hK hJ' hn' fun φ h => by
    rw [← Finset.sum_const_zero (s := K.1)]
    exact tendsto_finsetSum K.1 fun i hi =>
      h.tendsto_normSq_zero (fun n => (φ n).2) (hK.1 i hi).1 (hK.1 i hi).2
  have hb : ∃ C, ∀ φ, ‖J φ‖ ≤ C * ‖J' φ‖ := by
    refine ⟨1, fun φ => ?_⟩
    rw [one_mul, ← enorm_le_iff_norm_le, ← ENNReal.pow_le_pow_left_iff two_ne_zero, hn, hn']
    exact Finset.sum_le_sum fun i _ => normSq_mono zero_le_one
  let ν := J.extendOfNorm J'
  have hν (φ : testSubmodule P) : ν (J' φ) = J φ := LinearMap.extendOfNorm_eq hJ' hb φ
  have h : c ∘ₗ ν.toLinearMap = c' := LinearMap.ext fun y => by
    obtain ⟨φ, h1, h2⟩ := hc'.exists_seq y
    have h3 : Tendsto (fun n => J (φ n)) atTop (𝓝 (ν y)) :=
      ((ν.continuous.tendsto y).comp h1).congr fun n => hν (φ n)
    obtain ⟨ns, hns, h4⟩ := hc.exists_subseq h3
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (c' y)
    rw [← hv]
    exact ((h4 v).2 fun i => (h2 v hv i).mono fun p hp => hp.comp hns.tendsto_atTop).symm
  exact ⟨W, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, c, J, ν, J', hc, h ▸ hc'⟩

end InstantonFloer.Admissible
