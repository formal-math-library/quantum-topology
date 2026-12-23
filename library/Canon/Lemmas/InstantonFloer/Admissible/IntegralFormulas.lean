/-
Integrals over one-dimensional moduli spaces of trajectories.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.InstantonFloer.Admissible.TangentVectors

/-!
# Integrals over one-dimensional moduli spaces

The moduli space of the trajectories of index one consists of the translates in time of countably
many of them.  So the integral of a one-form over it is the sum of its integrals along these
trajectories, each with its sign.

## Main result

* `InstantonFloer.Admissible.OrientationData.isModuliIntegral_one`
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} {d : OrientationData a}
  {x y : a.CriticalClass}

/-- Translates of trajectories are trajectories. -/
theorem comp_add_mem_trajectories {k : ℤ} {B : ℝ → FrameOneForm a.atlas}
    (hB : B ∈ d.trajectories x y k) (c : ℝ) : (fun t => B (t + c)) ∈ d.trajectories x y k := by
  obtain ⟨τ, β, hβ, h, hk⟩ := hB
  exact ⟨τ, β, hβ, GaugeAnalysis.isFlowLine_comp_add (d.rep x).isConnection hβ.1 h c,
    GaugeAnalysis.hasIndex_comp_add _ _ _ hk c⟩

/-- The translates of a trajectory of index one parametrise a piece of the moduli space. -/
theorem isParametrisation_translates {B : ℝ → FrameOneForm a.atlas} (hB : B ∈ d.trajectories x y 1)
    (hi : Function.Injective fun c : ℝ => fun t => B (t + c)) {σ : ℤ}
    (hσ : ∀ c, d.IsTrajectorySign x y (fun t => B (t + c)) σ) :
    d.IsParametrisation x y (k := 1) univ (fun s t => B (t + s 0))
      (fun s _ => velocity fun t => B (t + s 0)) fun _ => σ := by
  have hB' := hB
  obtain ⟨τ, β, -, hf, -⟩ := hB'
  refine isParametrisation_iff.2 ⟨isOpen_univ, fun s _ s' _ h => ?_, fun i μ => ?_, fun s _ =>
    ⟨comp_add_mem_trajectories hB _, (hσ _).2, fun j => ⟨fun _ => 0, fun t => ?_, fun i => ?_,
      fun t i r hr => ⟨?_, fun μ => ?_⟩⟩⟩⟩
  · refine PiLp.ext fun j => ?_
    rw [Subsingleton.elim j 0]
    exact hi h
  · exact (hf.2.1 i μ).comp (f := fun q : EuclideanSpace ℝ (Fin 1) × ℝ × Coord 3 =>
      (q.2.1 + q.1 0, q.2.2)) (by fun_prop) fun q hq => ⟨mem_univ _, hq.2.2⟩
  · exact (GaugeAnalysis.pairForms (d.rep x).bundle).zero_mem.1
  · exact contDiffOn_const
  · simp [velocity]
  · have h1 : DifferentiableAt ℝ (fun t => B t i r μ) (t + s 0) :=
      (((hf.2.1 i μ).contDiffAt ((isOpen_univ.prod (a.atlas.isOpen_domain i)).mem_nhds
        (mk_mem_prod (mem_univ _) hr))).comp (t + s 0)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have h2 := (h1.hasDerivAt.hasFDerivAt.comp s ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 1)).hasFDerivAt.const_add t)).fderiv
    have h3 : fderiv ℝ (fun s' : EuclideanSpace ℝ (Fin 1) => B (t + s' 0) i r μ) s
        (EuclideanSpace.single j 1) = deriv (fun t => B t i r μ) (t + s 0) :=
      (congrArg (fun L : _ →L[ℝ] End3 => L (EuclideanSpace.single j 1)) h2).trans
        (by simp [Subsingleton.elim j 0])
    rw [h3]
    simp only [velocity, deriv_comp_add_const (fun t => B t i r μ)]
    simp [covDeriv, pderiv]

/-- **The integral over a moduli space of dimension zero** is the sum of the values at its points,
with their signs. -/
theorem isModuliIntegral_zero {ι : Type*} [Countable ι] {B : ι → ℝ → FrameOneForm a.atlas}
    {σ : ι → ℤ} (hB : Function.Injective B) (hr : range B = d.trajectories x y 0)
    (hσ : ∀ i, d.IsFrameSign x y (B i) (fun _ : Fin 0 => 0) (σ i)) {Ω : TrajectoryForm a.atlas 0}
    (hs : Summable fun i => |Ω (B i) ![]|) :
    d.IsModuliIntegral x y Ω (∑' i, σ i * Ω (B i) ![]) := by
  classical
  have := Encodable.ofCountable ι
  let e (n : ℕ) : Option ι := Encodable.decode₂ ι n
  let K (n : ℕ) : Set (EuclideanSpace ℝ (Fin 0)) := {_s | (e n).isSome}
  have hK (n : ℕ) : e n = none ∧ K n = ∅ ∨ ∃ i, e n = some i ∧ K n = univ := by
    rcases h : e n with _ | i
    · exact Or.inl ⟨rfl, by simp [K, h]⟩
    · exact Or.inr ⟨i, rfl, by simp [K, h]⟩
  have hm (i : ι) : B i ∈ d.trajectories x y 0 := hr ▸ mem_range_self i
  have hv (v : Fin 0 → FramePairPath a.atlas) : v = ![] := Subsingleton.elim _ _
  refine ⟨K, K, fun n _ => (e n).elim 0 B, fun _ _ _ => 0, fun n _ => (e n).elim 0 σ, fun n => ?_,
    fun C hC => ?_, fun n => ?_, ?_, ?_⟩
  · obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
    · simp [h', IsParametrisation]
    · simp only [h', h]
      obtain ⟨τ, β, -, hf, -⟩ := hm i
      exact ⟨⟨isOpen_univ, fun s _ s' _ _ => Subsingleton.elim s s', fun j μ =>
        (hf.2.1 j μ).comp contDiff_snd.contDiffOn fun q hq => ⟨mem_univ _, hq.2.2⟩,
        fun s _ => ⟨hm i, hσ i, fun j => j.elim0⟩⟩, subset_univ _, .univ⟩
  · obtain ⟨i, rfl⟩ : C ∈ range B := hr.ge hC
    refine ⟨(Encodable.encode i, 0), ⟨by simp [K, e], by simp [e]⟩, ?_⟩
    rintro ⟨n, s⟩ ⟨hs, h⟩
    obtain ⟨h1, h1'⟩ | ⟨j, h1, h1'⟩ := hK n
    · simp [h1'] at hs
    · obtain rfl := hB (by simpa [h1] using h)
      exact Prod.ext (Encodable.mem_decode₂.1 h1).symm (Subsingleton.elim _ _)
  · obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
    · simp [h']
    · simp only [h', integrableOn_univ, volume_euclideanSpace_eq_dirac]
      exact integrable_const _
  · have h1 (i : ι) : |(σ i : ℝ)| = 1 := by
      obtain h | h := Int.isUnit_iff.1 (hσ i).choose_spec.2.1 <;> simp [h]
    refine (((Encodable.encode_injective (α := ι)).summable_iff (f := fun n => (e n).elim 0
      fun i => |Ω (B i) ![]|) fun n hn => ?_).1 ?_).congr fun n => ?_
    · rw [← Encodable.decode₂_ne_none_iff, not_not] at hn
      simp [e, hn]
    · simpa [Function.comp_def, e, Encodable.encodek₂] using hs
    · obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
      · simp [h, h']
      · simp [h, h', hv, abs_mul, h1, volume_euclideanSpace_eq_dirac]
  · have h1 : ∀ n, (∫ s in K n, ((e n).elim 0 σ : ℤ) * (Ω ((e n).elim 0 B) fun _ => 0)) =
          (e n).elim 0 fun i => σ i * Ω (B i) ![] := fun n => by
      obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
      · simp [h, h']
      · simp [h, h', hv, volume_euclideanSpace_eq_dirac]
    refine Eq.trans ?_ (tsum_congr h1).symm
    refine Eq.trans ?_ ((Encodable.encode_injective (α := ι)).tsum_eq (f := fun n => (e n).elim 0
      fun i => σ i * Ω (B i) ![]) fun n hn => ?_)
    · simp [e]
    · rw [← Encodable.decode₂_ne_none_iff]
      intro h
      simp [e, h] at hn

/-- The coordinate of the line. -/
private def coordinate : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

private theorem coordinate_apply (s : EuclideanSpace ℝ (Fin 1)) : coordinate s = s 0 := by
  have h := (OrthonormalBasis.singleton (Fin 1) ℝ).sum_repr_symm s
  show (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm s = s 0
  simpa using h.symm

private theorem integrable_coordinate_iff {f : ℝ → ℝ} :
    Integrable (fun s : EuclideanSpace ℝ (Fin 1) => f (s 0)) ↔ Integrable f := by
  simp only [← coordinate_apply]
  exact coordinate.measurePreserving.integrable_comp_emb
    coordinate.toHomeomorph.toMeasurableEquiv.measurableEmbedding

private theorem integral_coordinate (f : ℝ → ℝ) :
    ∫ s : EuclideanSpace ℝ (Fin 1), f (s 0) = ∫ c, f c := by
  simp only [← coordinate_apply]
  exact coordinate.measurePreserving.integral_comp
    coordinate.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

/-- **The integral over a one-dimensional moduli space** is the sum of the integrals along the
trajectories, with their signs. -/
theorem isModuliIntegral_one {ι : Type*} [Countable ι] {B : ι → ℝ → FrameOneForm a.atlas}
    {σ : ι → ℤ} (hB : ∀ i, B i ∈ d.trajectories x y 1)
    (hσ : ∀ i c, d.IsTrajectorySign x y (fun t => B i (t + c)) (σ i))
    (hu : ∀ C ∈ d.trajectories x y 1, ∃! p : ι × ℝ, (fun t => B p.1 (t + p.2)) = C)
    {Ω : TrajectoryForm a.atlas 1} (hi : ∀ i, Integrable fun c =>
      Ω (fun t => B i (t + c)) fun _ => velocity fun t => B i (t + c))
    (hs : Summable fun i => ∫ c, |Ω (fun t => B i (t + c)) fun _ =>
      velocity fun t => B i (t + c)|) :
    d.IsModuliIntegral x y Ω (∑' i, σ i * ∫ c, Ω (fun t => B i (t + c)) fun _ =>
      velocity fun t => B i (t + c)) := by
  classical
  have := Encodable.ofCountable ι
  have hinj (i : ι) : Function.Injective fun c : ℝ => fun t => B i (t + c) := fun c c' h =>
    congrArg Prod.snd ((hu _ (comp_add_mem_trajectories (hB i) c')).unique (y₁ := (i, c))
      (y₂ := (i, c')) h rfl)
  let g (i : ι) (c : ℝ) : ℝ := Ω (fun t => B i (t + c)) fun _ => velocity fun t => B i (t + c)
  let e (n : ℕ) : Option ι := Encodable.decode₂ ι n
  let K (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) := {_s | (e n).isSome}
  have hK (n : ℕ) : e n = none ∧ K n = ∅ ∨ ∃ i, e n = some i ∧ K n = univ := by
    rcases h : e n with _ | i
    · exact Or.inl ⟨rfl, by simp [K, h]⟩
    · exact Or.inr ⟨i, rfl, by simp [K, h]⟩
  have hg (i : ι) (s : EuclideanSpace ℝ (Fin 1)) :
      (Ω (fun t => B i (t + s 0)) fun _ => velocity fun t => B i (t + s 0)) = g i (s 0) := rfl
  refine ⟨K, K, fun n s => (e n).elim 0 fun i t => B i (t + s 0),
    fun n s _ => (e n).elim 0 fun i => velocity fun t => B i (t + s 0),
    fun n _ => (e n).elim 0 σ, fun n => ?_, fun C hC => ?_, fun n => ?_, ?_, ?_⟩
  · obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
    · simp [h', IsParametrisation]
    · simp only [h', h]
      exact ⟨isParametrisation_translates (hB i) (hinj i) (hσ i), subset_univ _, .univ⟩
  · obtain ⟨⟨i, c⟩, hc, hc'⟩ := hu C hC
    refine ⟨(Encodable.encode i, EuclideanSpace.single 0 c), ⟨?_, ?_⟩, ?_⟩
    · simp [K, e]
    · simpa [e, Encodable.encodek₂] using hc
    · rintro ⟨n, s⟩ ⟨hs, h⟩
      obtain ⟨h1, h1'⟩ | ⟨j, h1, h1'⟩ := hK n
      · simp [h1'] at hs
      · have h2 := hc' (j, s 0) (by simpa [h1] using h)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
        refine Prod.ext (Encodable.mem_decode₂.1 h1).symm (PiLp.ext fun l => ?_)
        simp [Subsingleton.elim l 0]
  · obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
    · simp [h']
    · simp only [h, h', Option.elim_some, hg, integrableOn_univ]
      exact (integrable_coordinate_iff.2 (hi i)).const_mul _
  · have h1 (i : ι) : |(σ i : ℝ)| = 1 := by
      obtain h | h := Int.isUnit_iff.1 (hσ i 0).2.choose_spec.2.1 <;> simp [h]
    refine (((Encodable.encode_injective (α := ι)).summable_iff (f := fun n => (e n).elim 0
      fun i => ∫ c, |g i c|) fun n hn => ?_).1 ?_).congr fun n => ?_
    · rw [← Encodable.decode₂_ne_none_iff, not_not] at hn
      simp [e, hn]
    · simpa [Function.comp_def, e, Encodable.encodek₂] using hs
    · obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
      · simp [h, h']
      · simp only [h, h', Option.elim_some, hg, setIntegral_univ, abs_mul, h1, one_mul]
        exact (integral_coordinate fun c => |g i c|).symm
  · have h1 : ∀ n, (∫ s in K n, ((e n).elim 0 σ : ℤ) * (Ω ((e n).elim 0 fun i t => B i (t + s 0))
        fun _ => (e n).elim 0 fun i => velocity fun t => B i (t + s 0))) =
          (e n).elim 0 fun i => σ i * ∫ c, g i c := fun n => by
      obtain ⟨h, h'⟩ | ⟨i, h, h'⟩ := hK n
      · simp [h, h']
      · simp only [h, h', Option.elim_some, hg, setIntegral_univ, integral_const_mul]
        rw [integral_coordinate (g i)]
    refine Eq.trans ?_ (tsum_congr h1).symm
    refine Eq.trans ?_ ((Encodable.encode_injective (α := ι)).tsum_eq (f := fun n => (e n).elim 0
      fun i => σ i * ∫ c, g i c) fun n hn => ?_)
    · simp [e, g]
    · rw [← Encodable.decode₂_ne_none_iff]
      intro h
      simp [e, h] at hn

end InstantonFloer.Admissible.OrientationData
