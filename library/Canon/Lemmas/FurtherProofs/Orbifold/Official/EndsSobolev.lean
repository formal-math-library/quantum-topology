/-
Sobolev completions of the forms over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetNorms
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Sobolev completions over bifolds with cylindrical ends

Over a bifold of dimension four with cylindrical ends the smooth forms with compact support have
completions in the norms of class `L²_k` with a weight, taken over compact sets in the charts and
over half cylinders.  The linearised equation with gauge fixing is a Fredholm operator from the
one-forms of class `L²_1` to the right sides of class `L²`, for each small exponential weight.

## Main definitions

* `InstantonWeb.IsFormCompletion`: the completions.
* `InstantonWeb.compactForms`: forms with compact support.
* `InstantonWeb.IsSobolevOperator`: the extension of an equation to the completions.
* `FurtherProofs.Orbifold.Official.BifoldEnds.IsNormSet`: the sets in the charts.

## Main results

* `InstantonWeb.IsSobolevOperator.exists_equiv`: two extensions of one equation.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isSobolevOperator`: the linearised
  equation is a Fredholm operator.
-/

open scoped Manifold ContDiff ENNReal Topology
open Filter Set MeasureTheory InstantonWeb GaugeAnalysis FurtherProofs.Orbifold.Official

noncomputable section

universe u

namespace InstantonWeb

variable {ι Z G E E' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E]
  [NormedAddCommGroup E'] {𝒮 : ι → Set (Coord 4) → Prop} {f : Z → ι → Coord 4 → G} {k : ℕ}

/-- The map `J` has a dense range, and its values tend to zero exactly if the components `f` in the
charts tend to zero in square mean over each set of `𝒮`, with their derivatives up to the order `k`:
so `E` is the completion in the norm of class `L²_k`. -/
structure IsFormCompletion (𝒮 : ι → Set (Coord 4) → Prop) (f : Z → ι → Coord 4 → G) (k : ℕ)
    (J : Z → E) : Prop where
  denseRange : DenseRange J
  tendsto_iff (u : ℕ → Z) : Tendsto (fun n => J (u n)) atTop (𝓝 0) ↔ ∀ i C, 𝒮 i C → ∀ j ≤ k,
    Tendsto (fun n => eLpNorm (iteratedFDeriv ℝ j (f (u n) i)) 2 (volume.restrict C)) atTop (𝓝 0)

variable [AddCommGroup Z] [Module ℝ Z] [NormedSpace ℝ E] [NormedSpace ℝ E']

/-- A linear map which tends to zero where another one does is bounded by a multiple of it. -/
private theorem exists_norm_le {J : Z →ₗ[ℝ] E} {J' : Z →ₗ[ℝ] E'}
    (h : ∀ u : ℕ → Z, Tendsto (fun n => J (u n)) atTop (𝓝 0) →
      Tendsto (fun n => J' (u n)) atTop (𝓝 0)) : ∃ r : ℝ, ∀ u, ‖J' u‖ ≤ r * ‖J u‖ := by
  by_contra! H
  choose u hu using fun n : ℕ => H (n + 1)
  have h0 (n : ℕ) : 0 < ‖J' (u n)‖ := (by positivity : (0 : ℝ) ≤ _).trans_lt (hu n)
  have h1 : Tendsto (fun n => J (‖J' (u n)‖⁻¹ • u n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (h0 n), mul_one_div,
      le_div_iff₀' (by positivity)]
    exact (hu n).le
  have h2 := (h _ h1).norm
  have h3 (n : ℕ) : ‖J' (‖J' (u n)‖⁻¹ • u n)‖ = 1 := by
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 n).ne']
  simp only [h3, norm_zero] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

variable [CompleteSpace E] [CompleteSpace E']

/-- Two completions are isomorphic. -/
private theorem IsFormCompletion.exists_equiv {J : Z →ₗ[ℝ] E} {J' : Z →ₗ[ℝ] E'}
    (h : IsFormCompletion 𝒮 f k J) (h' : IsFormCompletion 𝒮 f k J') :
    ∃ e : E ≃L[ℝ] E', ∀ u, e (J u) = J' u :=
  ⟨(LinearEquiv.refl ℝ Z).extend J J' h.denseRange
    (exists_norm_le fun u hu => (h'.tendsto_iff u).2 ((h.tendsto_iff u).1 hu)) h'.denseRange
    (exists_norm_le fun u hu => (h.tendsto_iff u).2 ((h'.tendsto_iff u).1 hu)),
    LinearEquiv.extend_eq (LinearEquiv.refl ℝ _) _ _ _ _ _ _⟩

variable {B H W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}

/-- Forms which vanish outside a compact set, given by their components in the charts. -/
def compactForms (A : BifoldAtlas 4 I W R) (G : Type*) [AddCommGroup G] [Module ℝ G] :
    Submodule ℝ (A.Index → Coord 4 → G) where
  carrier := {u | ∃ K, IsCompact K ∧ ∀ i, ∀ z ∈ A.domain i, A.chart i z ∉ K → u i z = 0}
  add_mem' := by
    rintro u u' ⟨K, hK, hu⟩ ⟨K', hK', hu'⟩
    exact ⟨K ∪ K', hK.union hK', fun i z hz h => by
      rw [Pi.add_apply, Pi.add_apply, hu i z hz (mt .inl h), hu' i z hz (mt .inr h), add_zero]⟩
  zero_mem' := ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c u ⟨K, hK, hu⟩
    exact ⟨K, hK, fun i z hz h => by rw [Pi.smul_apply, Pi.smul_apply, hu i z hz h, smul_zero]⟩

variable {A : BifoldAtlas 4 I W R}

/-- Pairs of forms which vanish outside a compact set. -/
private theorem mem_compactForms_prod {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G']
    [Module ℝ G'] {y : (A.Index → Coord 4 → G) × (A.Index → Coord 4 → G')} :
    y ∈ (compactForms A G).prod (compactForms A G') ↔
      (fun i z => (y.1 i z, y.2 i z)) ∈ compactForms A (G × G') := by
  refine ⟨fun ⟨⟨K, hK, h⟩, K', hK', h'⟩ => ⟨K ∪ K', hK.union hK', fun i z hz hx =>
    Prod.ext (h i z hz (mt .inl hx)) (h' i z hz (mt .inr hx))⟩, fun ⟨K, hK, h⟩ =>
      ⟨⟨K, hK, fun i z hz hx => congrArg Prod.fst (h i z hz hx)⟩,
        ⟨K, hK, fun i z hz hx => congrArg Prod.snd (h i z hz hx)⟩⟩⟩

variable {g : BifoldMetric A} {P : BifoldBundle A} {𝒮 : A.Index → Set (Coord 4) → Prop} {w : W → ℝ}
  {S : FrameOneForm A → FrameZeroForm A × FrameTwoForm A → Prop} {F F' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The operator `D` extends the equation `S` between the one-forms with compact support and the
pairs of a function and a self-dual two-form with compact support to their completions in the norms
of class `L²_(k + 1)` and `L²_k` with the weight `w`. -/
def IsSobolevOperator (k : ℕ) (g : BifoldMetric A) (P : BifoldBundle A)
    (𝒮 : A.Index → Set (Coord 4) → Prop) (w : W → ℝ)
    (S : FrameOneForm A → FrameZeroForm A × FrameTwoForm A → Prop) (D : E →L[ℝ] F) : Prop :=
  ∃ (J : ↥(oneForms P ⊓ compactForms A _) →ₗ[ℝ] E)
    (J' : ↥(selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _)) →ₗ[ℝ] F),
    IsFormCompletion 𝒮 (fun u i z => w (A.chart i z) • u.1 i z) (k + 1) J ∧
    IsFormCompletion 𝒮 (fun y i z => w (A.chart i z) • (y.1.1 i z, y.1.2 i z)) k J' ∧
    ∀ u y, S u.1 y.1 → D (J u) = J' y

/-- **Two extensions of one equation** are the same up to isomorphisms of the completions. -/
theorem IsSobolevOperator.exists_equiv [CompleteSpace F] [CompleteSpace F'] {D : E →L[ℝ] F}
    {L : E' →L[ℝ] F'} (hD : IsSobolevOperator k g P 𝒮 w S D)
    (hL : IsSobolevOperator k g P 𝒮 w S L)
    (h : ∀ u ∈ oneForms P ⊓ compactForms A _,
      ∃ y ∈ selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _), S u y) :
    ∃ (e : E ≃L[ℝ] E') (f : F' ≃L[ℝ] F), (f : F' →L[ℝ] F) ∘L L ∘L (e : E →L[ℝ] E') = D := by
  obtain ⟨K, K', hK, hK', h1⟩ := hD
  obtain ⟨J, J', hJ, hJ', h2⟩ := hL
  obtain ⟨e, he⟩ := IsFormCompletion.exists_equiv (Z := ↥(oneForms P ⊓ compactForms A _)) hK hJ
  obtain ⟨f, hf⟩ := IsFormCompletion.exists_equiv
    (Z := ↥(selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _))) hJ' hK'
  refine ⟨e, f, ContinuousLinearMap.ext fun x => hK.denseRange.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_⟩
  obtain ⟨y, hy, huy⟩ := h u u.2
  exact ((congrArg f ((congrArg L (he u)).trans (h2 u ⟨y, hy⟩ huy))).trans (hf _)).trans
    (h1 u ⟨y, hy⟩ huy).symm

end InstantonWeb

namespace FurtherProofs.Orbifold

/-- Squares tend to zero exactly if the numbers do. -/
theorem tendsto_sq_iff {τ : Type*} {l : Filter τ} {x : τ → ℝ≥0∞} :
    Tendsto (fun n => x n ^ 2) l (𝓝 0) ↔ Tendsto x l (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => by simpa using ENNReal.Tendsto.pow h (n := 2)⟩
  have h1 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h
  simp only [Function.comp_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h1
  norm_num at h1
  exact h1

/-- The sum of the squares of the norms of the derivatives. -/
theorem tendsto_sum_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {τ : Type*}
    {l : Filter τ} {C : Set (Coord 4)} {k : ℕ} {w : τ → Coord 4 → G} :
    Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), ∫⁻ z in C, ‖iteratedFDeriv ℝ j (w n) z‖ₑ ^ 2) l
      (𝓝 0) ↔ ∀ j ≤ k, Tendsto (fun n =>
        eLpNorm (iteratedFDeriv ℝ j (w n)) 2 (volume.restrict C)) l (𝓝 0) := by
  have h1 (j : ℕ) (n : τ) : ∫⁻ z in C, ‖iteratedFDeriv ℝ j (w n) z‖ₑ ^ 2 =
      eLpNorm (iteratedFDeriv ℝ j (w n)) 2 (volume.restrict C) ^ 2 :=
    (PropertyP.eLpNorm_pow_eq_lintegral _ _ 2).symm
  simp only [h1]
  refine ⟨fun h j hj => tendsto_sq_iff.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun _ => zero_le) fun n => Finset.single_le_sum
      (f := fun j => eLpNorm (iteratedFDeriv ℝ j (w n)) 2 (volume.restrict C) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_range_succ_iff.2 hj)), fun h => ?_⟩
  simpa using tendsto_finsetSum (Finset.range (k + 1)) fun j hj =>
    tendsto_sq_iff.2 (h j (Finset.mem_range_succ_iff.1 hj))

/-- The components of a section at a point and its value there. -/
theorem MetricBundle.IsReadAt.exists_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
    {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {F : MetricBundle T V} {s : ι → X → V}
    {c : E → X} {a : ι → E → G} {z : E} (h : F.IsReadAt s c a z) :
    ∃ (L : V →L[ℝ] G) (L' : G →L[ℝ] V), ∀ u, a u z = L (s u (c z)) ∧ s u (c z) = L' (a u z) := by
  obtain ⟨φ, L, L', -, -, -, -, h⟩ := h
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  let e := F.cover.turn (T.cover.index (OrbifoldSpace.lift (c z))) (φ z)
  have h3 (u : ι) : F.cover.read (T.cover.index (OrbifoldSpace.lift (c z)))
      (s u ∘ OrbifoldSpace.proj) (φ z) = e (s u (c z)) := congrArg (fun x => e (s u x)) h1
  simp only [h3] at h2
  exact ⟨L z ∘L (e : V →L[ℝ] V), (e.symm : V →L[ℝ] V) ∘L L' z, fun u => ⟨(h2 u).1,
    (e.symm_apply_apply _).symm.trans (congrArg e.symm (h2 u).2)⟩⟩

/-- The norm in square mean and the integral of the square. -/
private theorem tendsto_toReal_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {τ : Type*}
    {l : Filter τ} {f : τ → X → ℝ≥0∞} (h : ∀ n, eLpNorm (f n) 2 μ ≠ ⊤) :
    Tendsto (fun n => (eLpNorm (f n) 2 μ).toReal) l (𝓝 0) ↔
      Tendsto (fun n => ∫⁻ x, f n x ^ 2 ∂μ) l (𝓝 0) := by
  refine (ENNReal.tendsto_toReal_iff h ENNReal.zero_ne_top).trans (tendsto_sq_iff.symm.trans
    (iff_of_eq (congrArg (Tendsto · l (𝓝 0)) (funext fun n => ?_))))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

namespace Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- The sets in the charts over which norms are taken: compact sets, and half cylinders over compact
sets in the charts of the slices. -/
def IsNormSet (D : BifoldEnds g P N ε ρ) (r : ℝ) (i : A.Index) (C : Set (Coord 4)) : Prop :=
  IsCompact C ∧ C ⊆ A.domain i ∨ ∃ e j K, IsCompact K ∧ K ⊆ (N e).atlas.domain j ∧
    D.index e j = i ∧ {z | ρ e + r ≤ ε e * z 0 ∧ spacePart z ∈ K} = C

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S S' : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ) {B : FrameOneForm A}
  {v v' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
  {v₁ v₁' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
  {φ ψ : κ → ℝ → ℝ} {r : ℝ} [MeasurableSpace W] [BorelSpace W] [Finite κ]

/-- The norms of a family over the orbifold and over the charts. -/
theorem IsFamily.tendsto_iff_isNormSet {m : D.Model ho hA S δ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {F : MetricBundle m.frame V}
    {s : ι → Bifold A → V} {a : A.Index → ι → Coord 4 → G} (h : m.IsFamily F s a) (hδ : 0 ≤ δ)
    (k : ℕ) (hr : 0 < r) {τ : Type*} {l : Filter τ} {u : τ → ι} :
    Tendsto (fun n => ∫⁻ x, F.orderSize k (s (u n)) x ^ 2 ∂m.frame.volume) l (𝓝 0) ↔
      ∀ i C, D.IsNormSet r i C → ∀ j ≤ k, Tendsto (fun n =>
        eLpNorm (iteratedFDeriv ℝ j (a i (u n))) 2 (volume.restrict C)) l (𝓝 0) := by
  rw [h.tendsto_iff hδ k (r := fun e => ρ e + r) fun e => by linarith]
  simp only [tendsto_sum_iff]
  refine ⟨?_, fun h => ⟨fun i C hCi hC => h i C (.inl ⟨hC, hCi⟩),
    fun e i C hCi hC => h _ _ (.inr ⟨e, i, C, hC, hCi, rfl, rfl⟩)⟩⟩
  rintro ⟨h1, h2⟩ i C (⟨hC, hCi⟩ | ⟨e, j, K, hK, hKj, rfl, rfl⟩)
  exacts [h1 i C hCi hC, h2 e j K hKj hK]

omit [MeasurableSpace W] [BorelSpace W] [Finite κ] in
/-- The support of a section and of its components. -/
theorem IsFamily.hasCompactSupport_iff {m : D.Model ho hA S δ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {F : MetricBundle m.frame V}
    {s : ι → Bifold A → V} {a : A.Index → ι → Coord 4 → G} (h : m.IsFamily F s a) {u : ι} :
    HasCompactSupport (s u) ↔ (fun i => a i u) ∈ compactForms A G := by
  refine ⟨fun hu => ⟨tsupport (s u), hu, fun i z hz hK => ?_⟩, fun ⟨K, hK, hu⟩ =>
    HasCompactSupport.intro (K := K) hK fun x hx => ?_⟩
  · obtain ⟨L, L', h1⟩ := (h.isReadAt hz).exists_apply
    exact (h1 u).1.trans ((congrArg L (image_eq_zero_of_notMem_tsupport hK)).trans (map_zero _))
  · obtain ⟨i, z, hz, rfl⟩ := A.exists_chart x
    obtain ⟨L, L', h1⟩ := (h.isReadAt hz).exists_apply
    exact (h1 u).2.trans ((congrArg L' (hu i z hz hx)).trans (map_zero _))

omit [MeasurableSpace W] [BorelSpace W] [Finite κ] in
/-- The components of a product with a function. -/
private theorem IsFamily.apply_eq_smul {m : D.Model ho hA S δ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {F : MetricBundle m.frame V}
    {s : ι → Bifold A → V} {a : A.Index → ι → Coord 4 → G} (h : m.IsFamily F s a) {u u' : ι}
    {χ : W → ℝ} (hu : s u' = fun x => χ x • s u x) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) : a i u' z = χ (A.chart i z) • a i u z := by
  obtain ⟨L, L', h1⟩ := (h.isReadAt hz).exists_apply
  rw [(h1 u').1, (h1 u).1, hu, map_smul]

variable {Q : Family m.bundle Unit}
  {α : ∀ e, FrameOneForm (N e).atlas} {r' : ℝ} (hδ : 0 ≤ δ)
  (hS : ∀ e, (N e).IsTermOf (S e) (v e)) (hS' : ∀ e, (N e).IsTermOf (S' e) (v' e))
  (hS₁ : ∀ e, (N e).IsDerivOf (S e) (v₁ e)) (hS₁' : ∀ e, (N e).IsDerivOf (S' e) (v₁' e))
  (hφ : ∀ e, ContDiff ℝ ∞ (φ e)) (hψ : ∀ e, ContDiff ℝ ∞ (ψ e))
  (h0 : ∀ e t, ε e * t ≤ ρ e + δ → φ e t = 0 ∧ ψ e t = 0)
  (h1 : ∀ e t, ρ e + δ + r' ≤ ε e * t → φ e t = 1 ∧ ψ e t = 0) (hQ : Q.metric () = 1)
  (hQS : m.IsTermOf (Q.term ()) fun e t C => φ e t • v e C + ψ e t • v' e C)
  (hreg : ∀ e, (S e).IsRegular) (hB : P.IsConnection B)
  (hα : ∀ e, (N e).bundle.IsConnection (α e))
  (hc : ∀ e, (S e).IsCritical (toForm (N e).metric (N e).convex_domain (α e - (N e).form)))
  (hr : 0 < r) (h : D.TendsTo B α r)
include hδ hS hS' hS₁ hS₁' hφ hψ h0 h1 hQ hQS hreg hB hα hc hr h

/-- **The linearised equation between Sobolev completions** over a bifold with cylindrical ends is a
Fredholm operator, in each order and with each small weight.  It has the index of the equation on
the forms which decay, and is onto exactly if the equation is. -/
theorem exists_isSobolevOperator :
    (∀ u ∈ oneForms P ⊓ compactForms A _,
      ∃ y ∈ selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _),
        D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B u y) ∧
    ∃ r₀ > 0, ∀ χ : W → ℝ, m.ends.IsExponent r₀ χ → ∀ k,
      ∃ (X Y : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
        (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y) (L : X →L[ℝ] Y),
        IsSobolevOperator k g P (D.IsNormSet r) (fun x => Real.exp (χ x))
          (D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B) L ∧
        L.IsFredholm ∧
        (∀ d, D.HasIndex (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B r d ↔
          L.toLinearMap.index = d) ∧
        ((∀ y ∈ D.obstructions r, ∃ w ∈ D.variations r,
          D.SolvesLinearized (fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c) B w y) ↔
            Function.Surjective L) := by
  obtain ⟨-, h2, r₀, hr₀, h3⟩ := m.exists_isLinearization hδ hS hS' hS₁ hS₁' hφ hψ h0 h1 hQ hQS
    hreg hB hα hc hr h
  have hf := m.isFamily_read hδ
  have hf' := m.isFamily_readValue hδ
  refine ⟨fun u hu => ?_, r₀, hr₀, fun χ hχ k => ?_⟩
  · obtain ⟨y, hy, h4⟩ := h2 u hu.1 ((hf.hasCompactSupport_iff (u := ⟨u, hu.1⟩)).2 hu.2)
    exact ⟨y, ⟨y.2, mem_compactForms_prod.2 (hf'.hasCompactSupport_iff.1 hy)⟩, h4⟩
  obtain ⟨X, Y, _, _, _, _, _, _, J, J', L, ⟨hJ, hJk⟩, ⟨hJ', hJk'⟩, hF, hi, hs, hL⟩ := h3 χ hχ k
  have he : IsSmoothFunction 𝓘(ℝ, Coord 4) fun x : Bifold A => Real.exp (χ x) :=
    Real.contDiff_exp.comp_contMDiff hχ.isSmoothFunction
  have he' : IsSmoothFunction 𝓘(ℝ, Coord 4) fun x : Bifold A => Real.exp (-χ x) :=
    (Real.contDiff_exp.comp contDiff_neg).comp_contMDiff hχ.isSmoothFunction
  let e : (Bifold A → PropertyP.FormSpace) →ₗ[ℝ] Bifold A → PropertyP.FormSpace :=
    LinearMap.pi fun x => Real.exp (χ x) • LinearMap.proj x
  let K : ↥(oneForms P ⊓ compactForms A _) →ₗ[ℝ] m.ends.decayingForms :=
    (e ∘ₗ m.readMap).restrict fun u hu => by
      have h4 := (m.isConnection_read hu.1).smul he
      have h5 := (hf.hasCompactSupport_iff (u := ⟨u, hu.1⟩)).2 hu.2
      exact ⟨h4, exists_orderSize_le_exp_of_hasCompactSupport m.ends h4.1
        (h5.smul_left (f := fun x => Real.exp (χ x)))⟩
  let K' : ↥(selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _)) →ₗ[ℝ]
      m.ends.decayingValues := (e ∘ₗ m.readValueMap).restrict fun y hy => by
    have h4 := (m.isSmooth_readValue ⟨y, hy.1⟩).smul he
    have h5 := (hf'.hasCompactSupport_iff (u := ⟨y, hy.1⟩)).2 (mem_compactForms_prod.1 hy.2)
    exact ⟨h4, fun x k => (congrArg (Real.exp (χ x) * ·) (m.re_readValue y x k)).trans
      (mul_zero _), exists_orderSize_le_exp_of_hasCompactSupport m.ends h4
        (h5.smul_left (f := fun x => Real.exp (χ x)))⟩
  have h6 (x : Bifold A) (v : PropertyP.FormSpace) :
      Real.exp (χ x) • Real.exp (-χ x) • v = v := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hK (w : m.ends.decayingForms) (hw : HasCompactSupport w.1) : ∃ u, K u = w := by
    obtain ⟨b, hb, h7⟩ := m.exists_read_eq (w.2.1.smul he')
    have h8 := (hf.hasCompactSupport_iff (u := ⟨b, hb⟩)).1 ((congrArg HasCompactSupport h7).mpr
      (hw.smul_left (f := fun x => Real.exp (-χ x))))
    exact ⟨⟨b, hb, h8⟩, Subtype.ext (funext fun x =>
      (congrArg (Real.exp (χ x) • ·) (congrFun h7 x)).trans (h6 x _))⟩
  have hK' (w : m.ends.decayingValues) (hw : HasCompactSupport w.1) : ∃ y, K' y = w := by
    obtain ⟨y, h7⟩ := m.exists_readValue_eq (w.2.1.smul he') fun x k =>
      (congrArg (Real.exp (-χ x) * ·) (w.2.2.1 x k)).trans (mul_zero _)
    have h8 := hf'.hasCompactSupport_iff.1 ((congrArg HasCompactSupport h7).mpr
      (hw.smul_left (f := fun x => Real.exp (-χ x))))
    exact ⟨⟨y, y.2, mem_compactForms_prod.2 h8⟩, Subtype.ext (funext fun x =>
      (congrArg (Real.exp (χ x) • ·) (congrFun h7 x)).trans (h6 x _))⟩
  refine ⟨X, Y, _, _, ‹_›, _, _, ‹_›, L, ⟨J ∘ₗ K, J' ∘ₗ K', ⟨?_, fun u => ?_⟩, ⟨?_, fun y => ?_⟩,
    fun u y huy => hL u u.2.1 y y.2.1 huy _ _ rfl rfl⟩, hF, hi, hs⟩
  · refine dense_closure.1 (hJ.mono (range_subset_iff.2 fun w => ?_))
    obtain ⟨w', h7, -, h8⟩ := QuaternionBundle.Ends.exists_tendsto_forms w
    refine mem_closure_of_tendsto (f := fun n => J (w' n)) (b := atTop)
      (tendsto_iff_norm_sub_tendsto_zero.2 ?_) (.of_forall fun n => ?_)
    · simpa only [← map_sub, hJk] using h8 (k + 1)
    · obtain ⟨u, hu⟩ := hK (w' n) (h7 n)
      exact ⟨u, congrArg J hu⟩
  · have h7 (u : ↥(oneForms P ⊓ compactForms A _)) : ∃ u' : oneForms P, m.read u' = (K u).1 ∧
        ∀ i, u'.1 i = fun z => Real.exp (χ (A.chart i z)) • u.1 i z := by
      obtain ⟨b, hb, h8⟩ := m.exists_read_eq (K u).2.1
      refine ⟨⟨b, hb⟩, h8, fun i => funext fun z => ?_⟩
      by_cases hz : z ∈ A.domain i
      · exact hf.apply_eq_smul (u := ⟨u, u.2.1⟩) (u' := ⟨b, hb⟩) (χ := fun x => Real.exp (χ x)) h8
          hz
      · exact (hb.2.1 i z hz).trans ((congrArg (_ • ·) (u.2.1.2.1 i z hz)).trans
          (smul_zero (M := ℝ) (A := Fin 4 → End3) _)).symm
    choose c hc hc' using h7
    refine (tendsto_zero_iff_norm_tendsto_zero.trans (iff_of_eq (congrArg (Tendsto · atTop (𝓝 0))
      (funext fun n => hJk (K (u n)))))).trans ((tendsto_toReal_iff fun n =>
        eLpNorm_orderSize_ne_top m.ends (k + 1) (K (u n)).2.2).trans ?_)
    simp only [← hc, ← hc']
    exact hf.tendsto_iff_isNormSet hδ (k + 1) hr (u := fun n => c (u n))
  · refine dense_closure.1 (hJ'.mono (range_subset_iff.2 fun w => ?_))
    obtain ⟨w', h7, -, h8⟩ := QuaternionBundle.Ends.exists_tendsto_values w
    refine mem_closure_of_tendsto (f := fun n => J' (w' n)) (b := atTop)
      (tendsto_iff_norm_sub_tendsto_zero.2 ?_) (.of_forall fun n => ?_)
    · simpa only [← map_sub, hJk'] using h8 k
    · obtain ⟨y, hy⟩ := hK' (w' n) (h7 n)
      exact ⟨y, congrArg J' hy⟩
  · have h7 (y : ↥(selfDualPairs g P ⊓ (compactForms A _).prod (compactForms A _))) :
        ∃ y' : selfDualPairs g P, m.readValue y' = (K' y).1 ∧ ∀ i, (fun z => (y'.1.1 i z,
          y'.1.2 i z)) = fun z => Real.exp (χ (A.chart i z)) • (y.1.1 i z, y.1.2 i z) := by
      obtain ⟨b, h8⟩ := m.exists_readValue_eq (K' y).2.1 (K' y).2.2.1
      refine ⟨b, h8, fun i => funext fun z => ?_⟩
      by_cases hz : z ∈ A.domain i
      · exact hf'.apply_eq_smul (u := ⟨y, y.2.1⟩) (u' := b) (χ := fun x => Real.exp (χ x)) h8 hz
      · have h9 (v : selfDualPairs g P) : (v.1.1 i z, v.1.2 i z) = 0 :=
          Prod.ext (v.2.1.2.1 i z hz) (v.2.2.1.2.1 i z hz)
        exact (h9 b).trans ((congrArg (_ • ·) (h9 ⟨y, y.2.1⟩)).trans
          (smul_zero (M := ℝ) (A := End3 × (Fin 4 → Fin 4 → End3)) _)).symm
    choose c hc hc' using h7
    refine (tendsto_zero_iff_norm_tendsto_zero.trans (iff_of_eq (congrArg (Tendsto · atTop (𝓝 0))
      (funext fun n => hJk' (K' (y n)))))).trans ((tendsto_toReal_iff fun n =>
        eLpNorm_orderSize_ne_top m.ends k (K' (y n)).2.2.2).trans ?_)
    simp only [← hc, ← hc']
    exact hf'.tendsto_iff_isNormSet hδ k hr (u := fun n => c (y n))

end Model

end Official.BifoldEnds

end FurtherProofs.Orbifold
