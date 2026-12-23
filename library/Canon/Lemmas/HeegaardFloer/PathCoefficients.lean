/-
The coefficients in a chart of families of endomorphisms of the tangent spaces of a manifold.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-!
# The coefficients of a family of endomorphisms of the tangent spaces

A family `J` of endomorphisms of the tangent spaces of a manifold, depending on a parameter `s`,
has in the chart at `x₀` the coefficients `(s, y) ↦ dφ ∘ J_s ∘ dφ⁻¹`.  They are smooth when
`(s, v) ↦ J_s v` is a smooth map into the tangent bundle; they are linear in `J` and carry
composites to composites.  Two facts of analysis go with them: the derivatives of
`F + t A + t² B` tend to those of `F` uniformly on compact sets when `t` tends to `0`; and when
the derivatives of `F_i` tend to those of `F` uniformly on compact sets and `s_i` tends to `s₀`,
the same holds for the slices at the parameters `s_i`.

## Main results

* `HeegaardFloer.PathCoefficients.contDiffOn_coefficients`: the coefficients of a smooth family
  are smooth.
* `HeegaardFloer.PathCoefficients.tendstoUniformlyOn_add_smul`,
  `HeegaardFloer.PathCoefficients.tendstoUniformlyOn_slice`: the two facts of analysis.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer
namespace PathCoefficients

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The coefficients in the chart at `x₀` of the family `J` of endomorphisms of the tangent
spaces: at `(s, y)` the endomorphism of the model space that corresponds to `J_s` at the point
with coordinates `y` under the derivative of the chart. -/
noncomputable def coefficients
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : X) :
    ℝ × E → E →L[ℝ] E := fun p =>
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)).comp
    ((J p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2))

/-- Composition on both sides is linear in the middle map. -/
theorem clm_comp_add_smul (L M a b : E →L[ℝ] E) (t : ℝ) :
    L.comp ((a + t • b).comp M) = L.comp (a.comp M) + t • L.comp (b.comp M) := by
  ext v
  simp

/-- The coefficients are linear in the family. -/
theorem coefficients_add_smul
    (J A : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (t : ℝ) (x₀ : X) :
    coefficients (fun s x => J s x + t • A s x) x₀ =
      coefficients J x₀ + t • coefficients A x₀ := by
  funext p
  exact clm_comp_add_smul (E := E) _ _ _ _ t

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- In the coordinates of the chart at a point, the coefficients at this point are the
endomorphism itself. -/
theorem coefficients_self
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (s : ℝ) (x : X) :
    coefficients J x (s, extChartAt 𝓘(ℝ, E) x x) = J s x := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  have hid : ∀ v : E, (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x) (achart E x) x v = v :=
    fun v => (tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x) x hx v
  have h1 : ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x v = v := fun v => by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
    exact hid v
  have h2 : ∀ v : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) v = v :=
    fun v => by
    have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hx
    rw [TangentBundle.symmL_trivializationAt_eq_core hx, modelWithCornersSelf_coe, Set.range_id,
      mfderivWithin_univ] at h
    exact (ContinuousLinearMap.ext_iff.1 h.symm v).trans (hid v)
  have hs : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x :=
    (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)
  refine ContinuousLinearMap.ext fun v => ?_
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x)
      ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x))
      (J s ((extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) v)) = J s x v
  rw [h2, hs]
  exact h1 _

/-- The coefficients of a composite are the composites of the coefficients. -/
theorem coefficients_comp
    (A B : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : X) {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    coefficients (fun s x => (A s x).comp (B s x)) x₀ p =
      (coefficients A x₀ p).comp (coefficients B x₀ p) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hp
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
      ((extChartAt 𝓘(ℝ, E) x₀).symm p.2) (A p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2) w))
    (ContinuousLinearMap.ext_iff.1 h (B p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2 v))).symm

/-- The coefficients of a family for which `(s, v) ↦ J_s v` is a smooth map from `[0, 1] × TX`
to the tangent bundle are smooth on `[0, 1]` times the chart. -/
theorem contDiffOn_coefficients [FiniteDimensional ℝ E]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) (x₀ : X) :
    ContDiffOn ℝ ∞ (coefficients J x₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  rw [contDiffOn_clm_apply]
  intro v
  rw [← contMDiffOn_iff_contDiffOn]
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀ with he
  set T := (extChartAt 𝓘(ℝ, E) x₀).target with hT
  have hsym : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
      (fun p : ℝ × E => (extChartAt 𝓘(ℝ, E) x₀).symm p.2) (Set.Icc (0 : ℝ) 1 ×ˢ T) :=
    (contMDiffOn_extChartAt_symm x₀).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × E => ((extChartAt 𝓘(ℝ, E) x₀).symm p.2, v)) (Set.Icc (0 : ℝ) 1 ×ˢ T) :=
    hsym.prodMk contMDiffOn_const
  have hsrc : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ T,
      (extChartAt 𝓘(ℝ, E) x₀).symm p.2 ∈ (chartAt E x₀).source := fun p hp => by
    have := (extChartAt 𝓘(ℝ, E) x₀).map_target hp.2
    rwa [extChartAt_source] at this
  have hvec : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E).tangent ∞
      (fun p : ℝ × E => e.toOpenPartialHomeomorph.symm ((extChartAt 𝓘(ℝ, E) x₀).symm p.2, v))
      (Set.Icc (0 : ℝ) 1 ×ˢ T) :=
    (Bundle.Trivialization.contMDiffOn_symm e).comp hpair fun p hp => by
      rw [Set.mem_preimage, e.mem_target]
      exact hsrc p hp
  have hJv := hJ.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk hvec) fun p hp =>
    ⟨hp.1, Set.mem_univ _⟩
  have hout : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × E => e
        (⟨(e.toOpenPartialHomeomorph.symm ((extChartAt 𝓘(ℝ, E) x₀).symm p.2, v)).1,
          J p.1 _ (e.toOpenPartialHomeomorph.symm ((extChartAt 𝓘(ℝ, E) x₀).symm p.2, v)).2⟩ :
          TangentBundle 𝓘(ℝ, E) X))
      (Set.Icc (0 : ℝ) 1 ×ˢ T) :=
    (Bundle.Trivialization.contMDiffOn e).comp hJv fun p hp => by
      rw [Set.mem_preimage, e.mem_source]
      show (e.toOpenPartialHomeomorph.symm ((extChartAt 𝓘(ℝ, E) x₀).symm p.2, v)).1 ∈ e.baseSet
      rw [e.proj_symm_apply' (hsrc p hp)]
      exact hsrc p hp
  refine (contMDiff_snd.comp_contMDiffOn hout).congr fun p hp => ?_
  have hy := hsrc p hp
  have hy' : (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm p.2) = p.2 :=
    (extChartAt 𝓘(ℝ, E) x₀).right_inv hp.2
  have hs : e.toOpenPartialHomeomorph.symm ((extChartAt 𝓘(ℝ, E) x₀).symm p.2, v) =
      (⟨(extChartAt 𝓘(ℝ, E) x₀).symm p.2,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2 v⟩ :
        TangentBundle 𝓘(ℝ, E) X) := by
    rw [← e.mk_symm hy v, ← e.symmL_apply (R := ℝ) hy, TangentBundle.symmL_trivializationAt hy,
      hy', modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    rfl
  simp only [Function.comp_apply]
  rw [hs, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  rfl

end Manifold

section Analysis

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The derivatives of order `k` of `F + t A + t² B` tend to those of `F`, uniformly on compact
sets, when `t` tends to `0`. -/
theorem tendstoUniformlyOn_add_smul {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Filter.Tendsto t l (𝓝 0)) {s K : Set E} (hs : UniqueDiffOn ℝ s) {F A B : E → G} {k : ℕ}
    (hF : ContDiffOn ℝ k F s) (hA : ContDiffOn ℝ k A s) (hB : ContDiffOn ℝ k B s)
    (hK : IsCompact K) (hKs : K ⊆ s) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ k (F + t i • A + t i ^ 2 • B) s)
      (iteratedFDerivWithin ℝ k F s) l K := by
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn
    ((hA.continuousOn_iteratedFDerivWithin le_rfl hs).mono hKs)
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
    ((hB.continuousOn_iteratedFDerivWithin le_rfl hs).mono hKs)
  have hzero : Filter.Tendsto (fun i => |t i| * |a| + t i ^ 2 * |b|) l (𝓝 0) := by
    have h := ((ht.abs).mul_const |a|).add ((ht.pow 2).mul_const |b|)
    simpa using h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hzero (Iio_mem_nhds hε)] with i hi y hy
  have hys := hKs hy
  have hA' := hA.contDiffWithinAt hys
  have hB' := hB.contDiffWithinAt hys
  have hF' : ContDiffWithinAt ℝ k (F + t i • A) s y :=
    (hF.contDiffWithinAt hys).add (hA'.const_smul (t i))
  have hA'' : ContDiffWithinAt ℝ k (t i • A) s y := hA'.const_smul (t i)
  have hB'' : ContDiffWithinAt ℝ k (t i ^ 2 • B) s y := hB'.const_smul (t i ^ 2)
  rw [iteratedFDerivWithin_add_apply hF' hB'' hs hys,
    iteratedFDerivWithin_add_apply (hF.contDiffWithinAt hys) hA'' hs hys,
    iteratedFDerivWithin_const_smul_apply hA' hs hys,
    iteratedFDerivWithin_const_smul_apply hB' hs hys, add_assoc, dist_self_add_right]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hi
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((ha y hy).trans (le_abs_self a)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((hb y hy).trans (le_abs_self b)) (sq_nonneg _))

/-- The map `(t, y) ↦ (0, y)` of `ℝ × E`. -/
noncomputable def sliceLinear : ℝ × E →L[ℝ] ℝ × E :=
  (ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)

/-- The derivatives of the slice `(t, y) ↦ f (s, y)` at a parameter `s` of `[0, 1]` are those of
`f` at `(s, y)`, composed with the projection `(t, y) ↦ (0, y)`. -/
theorem iteratedFDerivWithin_slice {f : ℝ × E → G} {T : Set E} (hT : IsOpen T)
    (hf : ContDiffOn ℝ ∞ f (Set.Icc (0 : ℝ) 1 ×ˢ T)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    {p : ℝ × E} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ T) :
    iteratedFDerivWithin ℝ k (fun q : ℝ × E => f (s, q.2)) (Set.Icc (0 : ℝ) 1 ×ˢ T) p =
      (iteratedFDerivWithin ℝ k f (Set.Icc (0 : ℝ) 1 ×ˢ T) (s, p.2)).compContinuousLinearMap
        fun _ => sliceLinear := by
  let A : ℝ × E →ᴬ[ℝ] ℝ × E := (sliceLinear (E := E)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ℝ × E) (s, (0 : E))
  have hA : ∀ q : ℝ × E, A q = (s, q.2) := fun q => by simp [A, sliceLinear]
  have hAl : A.contLinear = sliceLinear := by simp [A]
  have hu := (uniqueDiffOn_Icc zero_lt_one).prod hT.uniqueDiffOn
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ T ⊆ A ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ T) := fun q hq => by
    rw [Set.mem_preimage, hA]
    exact ⟨hs, hq.2⟩
  have h := (((hf.of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)).ftaylorSeriesWithin
    hu).comp_continuousAffineMap A).mono hsub
  have h2 := (h.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hu hp).symm
  simp only [Function.comp_def, hA, hAl] at h2
  exact h2

/-- When the derivatives of order `k` of smooth functions `F_i` tend to those of `F₀` uniformly
on the compact subsets of `[0, 1] × T` and the parameters `s_i` tend to `s₀` in `[0, 1]`, the
derivatives of the slices `F_i (s_i, ·)` tend to those of `F₀ (s₀, ·)` in the same way. -/
theorem tendstoUniformlyOn_slice {ι : Type*} {l : Filter ι} {T : Set E} (hT : IsOpen T)
    {F : ι → ℝ × E → G} {F₀ : ℝ × E → G} {s : ι → ℝ} {s₀ : ℝ} {k : ℕ}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (Set.Icc (0 : ℝ) 1 ×ˢ T))
    (hF₀ : ContDiffOn ℝ ∞ F₀ (Set.Icc (0 : ℝ) 1 ×ˢ T))
    (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hsl : ∀ᶠ i in l, s i ∈ Set.Icc (0 : ℝ) 1)
    (hs : Filter.Tendsto s l (𝓝 s₀)) {K : Set (ℝ × E)} (hK : IsCompact K)
    (hKs : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ T)
    (h : ∀ L : Set (ℝ × E), IsCompact L → L ⊆ Set.Icc (0 : ℝ) 1 ×ˢ T →
      TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (F i) (Set.Icc (0 : ℝ) 1 ×ˢ T))
        (iteratedFDerivWithin ℝ k F₀ (Set.Icc (0 : ℝ) 1 ×ˢ T)) l L) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ k (fun q : ℝ × E => F i (s i, q.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ T))
      (iteratedFDerivWithin ℝ k (fun q : ℝ × E => F₀ (s₀, q.2)) (Set.Icc (0 : ℝ) 1 ×ˢ T)) l K := by
  set L := Set.Icc (0 : ℝ) 1 ×ˢ (Prod.snd '' K) with hLdef
  have hL : IsCompact L := isCompact_Icc.prod (hK.image continuous_snd)
  have hLs : L ⊆ Set.Icc (0 : ℝ) 1 ×ˢ T := by
    rintro ⟨r, y⟩ ⟨hr, q, hq, rfl⟩
    exact ⟨hr, (hKs hq).2⟩
  set D := iteratedFDerivWithin ℝ k F₀ (Set.Icc (0 : ℝ) 1 ×ˢ T) with hD
  have hc : ContinuousOn D L :=
    (hF₀.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      ((uniqueDiffOn_Icc zero_lt_one).prod hT.uniqueDiffOn)).mono hLs
  set C : ℝ := ∏ _i : Fin k, ‖(sliceLinear : ℝ × E →L[ℝ] ℝ × E)‖ with hC
  have hC0 : 0 ≤ C := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨δ, hδ0, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hL.uniformContinuousOn_of_continuous hc) _ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h L hL hLs) _ hδ, hsl,
    Metric.tendsto_nhds.1 hs δ hδ0] with i hi hsi hdi p hp
  have hmem : ∀ r ∈ Set.Icc (0 : ℝ) 1, (r, p.2) ∈ L := fun r hr => ⟨hr, p, hp, rfl⟩
  rw [iteratedFDerivWithin_slice hT hF₀ hs₀ k (hKs hp),
    iteratedFDerivWithin_slice hT (hF i) hsi k (hKs hp), dist_eq_norm]
  have hlin : (D (s₀, p.2)).compContinuousLinearMap (fun _ => sliceLinear) -
      (iteratedFDerivWithin ℝ k (F i) (Set.Icc (0 : ℝ) 1 ×ˢ T) (s i, p.2)).compContinuousLinearMap
        (fun _ => sliceLinear) =
      (D (s₀, p.2) - iteratedFDerivWithin ℝ k (F i) (Set.Icc (0 : ℝ) 1 ×ˢ T)
        (s i, p.2)).compContinuousLinearMap (fun _ => sliceLinear) := by
    ext v
    rfl
  rw [hlin]
  refine lt_of_le_of_lt (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
  have h1 : dist (s₀, p.2) (s i, p.2) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hdi
  have h2 := hu _ (hmem s₀ hs₀) _ (hmem (s i) hsi) h1
  have h3 := hi _ (hmem (s i) hsi)
  have h4 : ‖D (s₀, p.2) - iteratedFDerivWithin ℝ k (F i) (Set.Icc (0 : ℝ) 1 ×ˢ T) (s i, p.2)‖ <
      ε / (C + 1) := by
    rw [← dist_eq_norm]
    calc dist (D (s₀, p.2)) (iteratedFDerivWithin ℝ k (F i) (Set.Icc (0 : ℝ) 1 ×ˢ T) (s i, p.2))
        ≤ dist (D (s₀, p.2)) (D (s i, p.2)) + _ := dist_triangle _ (D (s i, p.2)) _
      _ < ε / (2 * (C + 1)) + ε / (2 * (C + 1)) := add_lt_add h2 h3
      _ = ε / (C + 1) := by field_simp; ring
  calc ‖D (s₀, p.2) - iteratedFDerivWithin ℝ k (F i) (Set.Icc (0 : ℝ) 1 ×ˢ T) (s i, p.2)‖ * C
      ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right h4.le hC0
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

end Analysis

end PathCoefficients
end HeegaardFloer
