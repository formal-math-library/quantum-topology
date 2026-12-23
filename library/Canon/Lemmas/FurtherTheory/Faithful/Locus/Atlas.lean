/-
The smooth structure of the irreducible locus of the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Basic
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Chart
import Canon.Lemmas.LowDimensionalTopology.Boman.Theorem
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The smooth structure of the irreducible locus

The charts given by slices make the irreducible locus a smooth manifold, whose smooth functions are
those that are smooth along smooth curves of representations.  By Boman's theorem every atlas with
these smooth functions has the same smooth maps.  So for every such atlas the class of a smooth
family of representations is smooth, and there are smooth local sections.

## Main results

* `FurtherTheory.Faithful.exists_isModuliAtlas`: the atlas exists.
* `FurtherTheory.Faithful.IsModuliAtlas.contMDiffAt_toModuli`: the classes of a smooth family.
* `FurtherTheory.Faithful.IsModuliAtlas.exists_section`: smooth local sections.
* `FurtherTheory.Faithful.exists_conjugator`: families with the same classes are conjugate.
-/

open Filter Topology Matrix FlatConnection Set QuantumRep.SUn
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A map to a Euclidean space is smooth when its coordinates are. -/
theorem contMDiffAt_euclideanSpace {ι : Type*} [Fintype ι] {f : M → EuclideanSpace ℝ ι} {p : M}
    (h : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (fun q => f q i) p) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ f p :=
  (EuclideanSpace.equiv ι ℝ).symm.contDiff.contMDiff.contMDiffAt.comp p (contMDiffAt_pi_space.2 h)

/-- The matrices of a smooth family of representations are smooth. -/
theorem IsSmoothFamilyAt.contMDiffAt_values {F : M → IrreducibleRep g n d} {p : M}
    (hF : IsSmoothFamilyAt I F p) :
    ContMDiffAt I 𝓘(ℝ, Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) ∞
      (fun q => values (tuple (F q))) p := by
  refine contMDiffAt_pi_space.2 fun x => ?_
  have h : (fun q => values (tuple (F q)) x) = fun q => ∑ i, ∑ j,
      (F q).holonomy (FreeGroup.of x) i j • Matrix.single i j (1 : ℂ) := funext fun q => by
    rw [values_tuple]
    refine (matrix_eq_sum_single ((F q).holonomy (FreeGroup.of x))).trans ?_
    simp [Matrix.smul_single]
  rw [h]
  exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
    ((LinearMap.toSpanSingleton ℂ _ (Matrix.single i j (1 : ℂ))).restrictScalars
      ℝ).toContinuousLinearMap.contMDiff.contMDiffAt.comp p (hF x i j)

/-- A smooth family of representations is continuous. -/
theorem IsSmoothFamilyAt.continuousAt {F : M → IrreducibleRep g n d} {p : M}
    (hF : IsSmoothFamilyAt I F p) : ContinuousAt F p :=
  isInducing_tuple.tendsto_nhds_iff.2 (isInducing_values.tendsto_nhds_iff.2
    hF.contMDiffAt_values.continuousAt.tendsto)

/-- A family of representations is smooth when its matrices are. -/
theorem isSmoothFamilyAt_of_values {F : M → IrreducibleRep g n d} {p : M}
    (h : ∀ x, ContMDiffAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (fun q => (tuple (F q) x).1) p) :
    IsSmoothFamilyAt I F p := fun x i j => by
  simp only [← values_tuple]
  exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contMDiff.contMDiffAt.comp p (h x)

namespace ModuliChart

variable (c : ModuliChart g n d)

/-- The family of a chart is smooth. -/
theorem isSmoothFamilyAt {y : EuclideanSpace ℝ (Fin (moduliDim g n))} (hy : y ∈ c.target) :
    IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) c.family y :=
  isSmoothFamilyAt_of_values fun x => (c.contDiffAt_family y hy x).contMDiffAt

/-- The coordinates of the classes of a smooth family of representations are smooth. -/
theorem contMDiffAt_comp {F : M → IrreducibleRep g n d} {p : M} (hF : IsSmoothFamilyAt I F p)
    (hp : (F p).toModuli ∈ c.source) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) ∞
      (fun q => c.toOpenPartialHomeomorph (F q).toModuli) p := by
  obtain ⟨κ, k, hκ, -, h⟩ := c.exists_coord (F p) hp
  exact (hκ.contMDiffAt.comp p hF.contMDiffAt_values).congr_of_eventuallyEq
    ((hF.continuousAt.eventually h).mono fun q hq => hq.1.symm)

/-- A function that is smooth along smooth curves of representations is smooth in the chart. -/
theorem contDiffOn_comp_symm {f : irreducibleModuli g n d → ℝ}
    (hf : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      ContDiff ℝ ∞ fun t => f (γ t).toModuli) :
    ContDiffOn ℝ ∞ (fun y => f (c.toOpenPartialHomeomorph.symm y)) c.target := by
  refine LowDimensionalTopology.Boman.contDiffOn_of_curves c.open_target fun y hy hyt => ?_
  have h := hf (fun t => c.family (y t)) (isSmoothRepCurve_iff.2 fun t =>
    (c.isSmoothFamilyAt (hyt t)).comp hy.contMDiff.contMDiffAt)
  simp only [c.toModuli_family _ (hyt _)] at h
  exact h

/-- The change between two charts is smooth. -/
theorem contDiffAt_transition (c' : ModuliChart g n d)
    {y : EuclideanSpace ℝ (Fin (moduliDim g n))} (hy : y ∈ c.target)
    (hy' : c.toOpenPartialHomeomorph.symm y ∈ c'.source) :
    ContDiffAt ℝ ∞ (fun z => c'.toOpenPartialHomeomorph (c.toOpenPartialHomeomorph.symm z)) y := by
  have h := c'.contMDiffAt_comp (c.isSmoothFamilyAt hy) (by rwa [c.toModuli_family y hy])
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  exact congrArg c'.toOpenPartialHomeomorph (c.toModuli_family z hz).symm

end ModuliChart

/-- **The atlas of the irreducible locus**: a function is smooth exactly when it is smooth along
smooth curves of representations. -/
theorem exists_isModuliAtlas (hg : 0 < g) (n : ℕ) (d : ZMod n) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d),
      IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d) ∧ IsModuliAtlas g n d := by
  choose ρ hρ using (isOpenQuotientMap_toModuli (g := g) (n := n) (d := d)).surjective
  choose c hc _ using fun m => exists_chart hg (ρ m)
  simp only [hρ] at hc
  let A : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d) :=
    { atlas := range fun m => (c m).toOpenPartialHomeomorph
      chartAt := fun m => (c m).toOpenPartialHomeomorph
      mem_chart_source := hc
      chart_mem_atlas := fun m => mem_range_self m }
  refine ⟨A, isManifold_of_contDiffOn _ _ _ ?_, fun f => ⟨fun hf γ hγ => ?_, fun hf m => ?_⟩⟩
  · rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩ y hy
    exact ((c m).contDiffAt_transition (c m') hy.1.1 hy.1.2).contDiffWithinAt
  · have h (t : ℝ) : ContMDiffAt 𝓘(ℝ) (𝓡 (moduliDim g n)) ∞ (fun t => (γ t).toModuli) t :=
      contMDiffAt_iff_target.2 ⟨isOpenQuotientMap_toModuli.continuous.continuousAt.comp
        (isSmoothRepCurve_iff.1 hγ t).continuousAt,
        (c _).contMDiffAt_comp (isSmoothRepCurve_iff.1 hγ t) (hc _)⟩
    exact contDiff_iff_contDiffAt.2 fun t => (hf.contMDiffAt.comp t (h t)).contDiffAt
  · exact contMDiffAt_iff_source.2 (((c m).contDiffOn_comp_symm hf).contDiffAt
      ((c m).open_target.mem_nhds ((c m).map_source (hc m)))).contMDiffAt.contMDiffWithinAt

namespace IsModuliAtlas

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- The coordinates of a chart are smooth for every atlas of the moduli space. -/
theorem contMDiffAt_chart (hA : IsModuliAtlas g n d) (c : ModuliChart g n d)
    {m : irreducibleModuli g n d} (hm : m ∈ c.source) :
    ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) ∞
      c.toOpenPartialHomeomorph m := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  refine contMDiffAt_euclideanSpace fun i => ?_
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 c.open_target _ (c.map_source hm)
  let χ : ContDiffBump (c.toOpenPartialHomeomorph m) := ⟨R / 3, R / 2, by positivity, by linarith⟩
  have hsub : Metric.closedBall (c.toOpenPartialHomeomorph m) (R / 2) ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let f : irreducibleModuli g n d → ℝ := c.source.indicator fun x =>
    χ (c.toOpenPartialHomeomorph x) * c.toOpenPartialHomeomorph x i
  have hf : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f := by
    refine (hA f).2 fun γ hγ => contDiff_iff_contDiffAt.2 fun t => ?_
    have hc : ContinuousAt (fun t => (γ t).toModuli) t :=
      isOpenQuotientMap_toModuli.continuous.continuousAt.comp
        (isSmoothRepCurve_iff.1 hγ t).continuousAt
    by_cases ht : (γ t).toModuli ∈ c.source
    · have h1 := (c.contMDiffAt_comp (isSmoothRepCurve_iff.1 hγ t) ht).contDiffAt
      refine ((χ.contDiffAt.comp t h1).mul (contDiffAt_euclidean.1 h1 i)).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually (c.open_source.mem_nhds ht)] with s hs
      exact indicator_of_mem hs _
    · have hK : IsClosed (c.toOpenPartialHomeomorph.symm ''
          Metric.closedBall (c.toOpenPartialHomeomorph m) (R / 2)) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (c.continuousOn_symm.mono hsub)).isClosed
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually (hK.isOpen_compl.mem_nhds fun ⟨y, hy, h⟩ =>
        ht (Eq.subst (motive := (· ∈ c.source)) h (c.map_target (hsub hy))))] with s hs
      by_cases hs' : (γ s).toModuli ∈ c.source
      · refine (indicator_of_mem hs' _).trans ?_
        rw [χ.zero_of_le_dist, zero_mul]
        by_contra h
        exact hs ⟨_, (not_le.1 h).le, c.left_inv hs'⟩
      · exact indicator_of_notMem hs' _
  refine hf.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hm, (c.continuousAt hm).eventually χ.eventuallyEq_one]
    with x hx hx1
  simp [f, hx, hx1]

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- The inverse of a chart is smooth for every atlas of the moduli space. -/
theorem contMDiffAt_chart_symm (hA : IsModuliAtlas g n d) (c : ModuliChart g n d)
    {y : EuclideanSpace ℝ (Fin (moduliDim g n))} (hy : y ∈ c.target) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) (𝓡 (moduliDim g n)) ∞
      c.toOpenPartialHomeomorph.symm y := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  refine contMDiffAt_iff_target.2 ⟨c.continuousAt_symm hy, contMDiffAt_euclideanSpace fun i => ?_⟩
  set m := c.toOpenPartialHomeomorph.symm y
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction (𝓡 (moduliDim g n)) m) := inferInstance
  have h1 : ContMDiffOn (𝓡 (moduliDim g n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) ∞
    (extChartAt (𝓡 (moduliDim g n)) m) (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) m).source :=
    contMDiffOn_extChartAt
  have hs : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ fun x =>
      f x • (extChartAt (𝓡 (moduliDim g n)) m x : EuclideanSpace ℝ (Fin (moduliDim g n))) i :=
    f.contMDiff_smul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp_contMDiffOn h1)
  refine ((c.contDiffOn_comp_symm ((hA _).1 hs)).contDiffAt
    (c.open_target.mem_nhds hy)).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(c.continuousAt_symm hy).eventually f.eventuallyEq_one] with z hz
  simp [hz]

/-- **The classes of a smooth family of representations are smooth.** -/
theorem contMDiffAt_toModuli (hA : IsModuliAtlas g n d) (hg : 0 < g) {F : M → IrreducibleRep g n d}
    {p : M} (hF : IsSmoothFamilyAt I F p) :
    ContMDiffAt I (𝓡 (moduliDim g n)) ∞ (fun q => (F q).toModuli) p := by
  obtain ⟨c, hc, -⟩ := exists_chart hg (F p)
  refine ((hA.contMDiffAt_chart_symm c (c.map_source hc)).comp p
    (c.contMDiffAt_comp hF hc)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpenQuotientMap_toModuli.continuous.continuousAt.comp hF.continuousAt).eventually
    (c.open_source.mem_nhds hc)] with q hq
  exact (c.left_inv hq).symm

omit [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] in
/-- **Smooth local sections** of the projection to the irreducible locus exist through every
representation. -/
theorem exists_section (hA : IsModuliAtlas g n d) (hg : 0 < g) (ρ : IrreducibleRep g n d) :
    ∃ (U : Set (irreducibleModuli g n d)) (σ : irreducibleModuli g n d → IrreducibleRep g n d),
      IsOpen U ∧ ρ.toModuli ∈ U ∧ σ ρ.toModuli = ρ ∧
      ∀ m ∈ U, (σ m).toModuli = m ∧ IsSmoothFamilyAt (𝓡 (moduliDim g n)) σ m := by
  obtain ⟨c, hc, hρ⟩ := exists_chart hg ρ
  exact ⟨c.source, fun m => c.family (c.toOpenPartialHomeomorph m), c.open_source, hc, hρ,
    fun m hm => ⟨(c.toModuli_family _ (c.map_source hm)).trans (c.left_inv hm),
      (c.isSmoothFamilyAt (c.map_source hm)).comp (hA.contMDiffAt_chart c hm)⟩⟩

end IsModuliAtlas

/-- **Smooth families with the same classes are conjugate** by a smooth family of matrices. -/
theorem exists_conjugator (hg : 0 < g) {F F' : M → IrreducibleRep g n d} {p : M}
    (hF : IsSmoothFamilyAt I F p) (hF' : IsSmoothFamilyAt I F' p)
    (h : ∀ᶠ q in 𝓝 p, (F q).toModuli = (F' q).toModuli) :
    ∃ k : M → specialUnitaryGroup (Fin n) ℂ,
      (∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => (k q).1 i j) p) ∧
      ∀ᶠ q in 𝓝 p, ∀ w, (F' q).holonomy w = (k q).1 * (F q).holonomy w * star (k q).1 := by
  obtain ⟨c, hc, -⟩ := exists_chart hg (F p)
  obtain ⟨κ, k, -, hk, h1⟩ := c.exists_coord (F p) hc
  obtain ⟨κ', k', -, hk', h1'⟩ := c.exists_coord (F' p) (h.self_of_nhds ▸ hc)
  have h2 := hk.contMDiffAt.comp p hF.contMDiffAt_values
  have h2' := hk'.contMDiffAt.comp p hF'.contMDiffAt_values
  refine ⟨fun q => k' (values (tuple (F' q))) * (k (values (tuple (F q))))⁻¹, fun i j => ?_, ?_⟩
  · have h3 : ContDiff ℝ ∞ fun A : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ =>
        (A.1 * star A.2) i j :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp (contDiff_fst.mul
        ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.comp contDiff_snd))
    exact h3.contMDiff.contMDiffAt.comp p (h2'.prodMk_space h2)
  · filter_upwards [h, hF.continuousAt.eventually h1, hF'.continuousAt.eventually h1']
      with q h3 h4 h5 w
    have h6 : ∀ {A B : specialUnitaryGroup (Fin n) ℂ} {a b b' : Tuple g n}, conjTuple A a = b →
        conjTuple B a = b' → conjTuple (B * A⁻¹) b = b' := by
      rintro A B a _ _ rfl rfl
      rw [← conjTuple_mul, inv_mul_cancel_right]
    rw [← h3] at h5
    replace h6 := h6 h4.2 h5.2
    have h7 := congrArg Subtype.val (lift_conjTuple (k' (values (tuple (F' q))) *
      (k (values (tuple (F q))))⁻¹) (tuple (F q)) w)
    rw [h6] at h7
    exact h7

end FurtherTheory.Faithful
