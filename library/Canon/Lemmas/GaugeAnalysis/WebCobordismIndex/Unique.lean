/-
The index of a triple on a cobordism is unique.
-/
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Linear
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths

/-!
# Uniqueness of the index on a cobordism

The variations are closed under linear combinations, so at a triple with limits the right hand
sides that the linearised equation reaches form a subspace.  Two complements of it among the
obstructions, and two bases of the kernel, have the same numbers of elements.

## Main results

* `GaugeAnalysis.WebCobordismIndex.add_smul_mem_variations`: the variations are closed under linear
  combinations.
* `GaugeAnalysis.WebCobordismIndex.hasIndex_unique`: a triple has at most one index.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebCobordismIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
  {S U w S' U' w' : Set M} {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'}
  {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'}
  {π₁ : Perturbation A₃' U' w'} {U₄ w₄ : Set (ℝ × M)}

/-- Unique coefficients modulo a subspace on a set containing zero give unique coefficients on
its span. -/
theorem existsUnique_sum_sub_mem_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Submodule ℝ V) {O : Set V} (h0 : (0 : V) ∈ O) {m : ℕ} (z : Fin m → V)
    (hz : ∀ j, z j ∈ O) (h : ∀ y ∈ O, ∃! c : Fin m → ℝ, y - ∑ j, c j • z j ∈ p)
    (y : Submodule.span ℝ O) :
    ∃! c : Fin m → ℝ, y - ∑ j, c j • (⟨z j, Submodule.subset_span (hz j)⟩ : Submodule.span ℝ O) ∈
      p.comap (Submodule.span ℝ O).subtype := by
  suffices ∃! c : Fin m → ℝ, y.1 - ∑ j, c j • z j ∈ p by simpa [Submodule.mem_comap] using this
  obtain ⟨c₀, -, hu⟩ := h 0 h0
  have hinj : ∀ c : Fin m → ℝ, ∑ j, c j • z j ∈ p → c = 0 := fun c hc =>
    (hu c (by simpa using hc)).trans (hu 0 (by simp)).symm
  obtain ⟨c, hc⟩ : ∃ c : Fin m → ℝ, y.1 - ∑ j, c j • z j ∈ p := by
    refine Submodule.span_induction (p := fun v _ => ∃ c : Fin m → ℝ, v - ∑ j, c j • z j ∈ p)
      (fun v hv => (h v hv).exists) ⟨0, by simp⟩ ?_ ?_ y.2
    · rintro v v' - - ⟨c, hc⟩ ⟨c', hc'⟩
      refine ⟨c + c', ?_⟩
      simpa [add_smul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem hc hc'
    · rintro a v - ⟨c, hc⟩
      refine ⟨a • c, ?_⟩
      simpa [Finset.smul_sum, smul_sub, mul_smul] using p.smul_mem a hc
  refine ⟨c, hc, fun c' hc' => sub_eq_zero.1 (hinj _ ?_)⟩
  simpa [sub_smul, Finset.sum_sub_distrib] using sub_mem hc hc'

/-- Two independent families, each in the span of the other, have the same length. -/
theorem card_eq_of_mem_span {V : Type*} [AddCommGroup V] [Module ℝ V] {k k' : ℕ}
    {u : Fin k → V} {u' : Fin k' → V} (hu : LinearIndependent ℝ u) (hu' : LinearIndependent ℝ u')
    (h : ∀ j, u j ∈ Submodule.span ℝ (range u')) (h' : ∀ j, u' j ∈ Submodule.span ℝ (range u)) :
    k = k' := by
  have hs : Submodule.span ℝ (range u) = Submodule.span ℝ (range u') :=
    le_antisymm (Submodule.span_le.2 (range_subset_iff.2 h))
      (Submodule.span_le.2 (range_subset_iff.2 h'))
  have := congrArg (fun S : Submodule ℝ V => finrank ℝ S) hs
  simpa [finrank_span_eq_card hu, finrank_span_eq_card hu'] using this

/-- Two families in a set containing zero that have unique coefficients on it modulo a subspace
have the same length. -/
theorem card_eq_of_existsUnique_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Submodule ℝ V) {O : Set V} (h0 : (0 : V) ∈ O) {m m' : ℕ} (z : Fin m → V)
    (z' : Fin m' → V) (hz : ∀ j, z j ∈ O) (hz' : ∀ j, z' j ∈ O)
    (h : ∀ y ∈ O, ∃! c : Fin m → ℝ, y - ∑ j, c j • z j ∈ p)
    (h' : ∀ y ∈ O, ∃! c : Fin m' → ℝ, y - ∑ j, c j • z' j ∈ p) : m = m' :=
  card_eq_of_existsUnique_sum_sub_mem (p.comap (Submodule.span ℝ O).subtype) _ _
    (existsUnique_sum_sub_mem_span p h0 z hz h) (existsUnique_sum_sub_mem_span p h0 z' hz' h')

/-- A linear combination of two exponentially small smooth paths is exponentially small. -/
theorem isExpSmall_add_smul {O T : Set ℝ} {u u' : ℝ → FramePair A₃} (hO : IsOpen O) (hT : T ⊆ O)
    (hs : GaugeAnalysis.WebProductCylinder.IsSmoothPath O u)
    (hs' : GaugeAnalysis.WebProductCylinder.IsSmoothPath O u') (hu : IsExpSmall T u)
    (hu' : IsExpSmall T u') (a : ℝ) : IsExpSmall T (u + a • u') := by
  obtain ⟨δ, hδ, he⟩ := hu
  obtain ⟨δ', hδ', he'⟩ := hu'
  refine ⟨min δ δ', lt_min hδ hδ', fun i C hC hCD k => ?_⟩
  obtain ⟨c, hc⟩ := he i C hC hCD k
  obtain ⟨c', hc'⟩ := he' i C hC hCD k
  refine ⟨|c| + |a| * |c'|, fun t ht x hx => ?_⟩
  have key : ∀ f f' : ℝ × Coord 3 → End3, ContDiffOn ℝ ∞ f (O ×ˢ A₃.domain i) →
      ContDiffOn ℝ ∞ f' (O ×ˢ A₃.domain i) →
      ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (-δ * |t|) →
      ‖iteratedFDeriv ℝ k f' (t, x)‖ ≤ c' * Real.exp (-δ' * |t|) →
      ‖iteratedFDeriv ℝ k (f + a • f') (t, x)‖ ≤
        (|c| + |a| * |c'|) * Real.exp (-min δ δ' * |t|) := by
    intro f f' hf hf' h h'
    have ho : (O ×ˢ A₃.domain i) ∈ 𝓝 (t, x) :=
      (hO.prod (A₃.isOpen_domain i)).mem_nhds ⟨hT ht, hCD hx⟩
    have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    have hd : ContDiffAt ℝ k f (t, x) := (hf.contDiffAt ho).of_le hk
    have hd' : ContDiffAt ℝ k f' (t, x) := (hf'.contDiffAt ho).of_le hk
    have hadd : iteratedFDeriv ℝ k (f + a • f') (t, x) =
        iteratedFDeriv ℝ k f (t, x) + a • iteratedFDeriv ℝ k f' (t, x) := by
      rw [← iteratedFDeriv_const_smul_apply hd']
      exact iteratedFDeriv_add_apply hd (hd'.const_smul a)
    rw [hadd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have e1 : c * Real.exp (-δ * |t|) ≤ |c| * Real.exp (-min δ δ' * |t|) :=
      mul_le_mul (le_abs_self c) (Real.exp_le_exp.2 (by
        nlinarith [min_le_left δ δ', abs_nonneg t])) (Real.exp_pos _).le (abs_nonneg c)
    have e2 : c' * Real.exp (-δ' * |t|) ≤ |c'| * Real.exp (-min δ δ' * |t|) :=
      mul_le_mul (le_abs_self c') (Real.exp_le_exp.2 (by
        nlinarith [min_le_right δ δ', abs_nonneg t])) (Real.exp_pos _).le (abs_nonneg c')
    have := mul_le_mul_of_nonneg_left (h'.trans e2) (abs_nonneg a)
    nlinarith [h.trans e1]
  exact ⟨key _ _ (hs i).1 (hs' i).1 (hc t ht x hx).1 (hc' t ht x hx).1,
    fun μ => key _ _ ((hs i).2 μ) ((hs' i).2 μ) ((hc t ht x hx).2 μ) ((hc' t ht x hx).2 μ)⟩

/-- The path of a 1-form on an end is smooth. -/
theorem isSmoothPath_oneFormPath {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ}
    (e : ProductEnd g g₃ T) {P : BifoldBundle A} {u : FrameOneForm A} (hu : P.IsOneForm u) :
    GaugeAnalysis.WebProductCylinder.IsSmoothPath T (e.oneFormPath u) := fun i =>
  ⟨(hu.1 (e.index i) 0).comp contDiff_joinTime.contDiffOn
      fun _ hp => mem_domain_joinTime e hp.1 hp.2,
    fun μ => (hu.1 (e.index i) μ.succ).comp contDiff_joinTime.contDiffOn
      fun _ hp => mem_domain_joinTime e hp.1 hp.2⟩

variable (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄) {T : X.Triple}

/-- The variations are closed under linear combinations. -/
theorem add_smul_mem_variations {u u' : FrameOneForm X.atlas} (hu : u ∈ X.variations T)
    (hu' : u' ∈ X.variations T) (a : ℝ) : u + a • u' ∈ X.variations T :=
  ⟨isOneForm_add hu.1 (isOneForm_smul a hu'.1),
    isExpSmall_add_smul (O := Iio 0) isOpen_Iio
      (fun _ ht => lt_of_le_of_lt (mem_Iic.1 ht) (by norm_num))
      (isSmoothPath_oneFormPath X.left hu.1) (isSmoothPath_oneFormPath X.left hu'.1)
      hu.2.1 hu'.2.1 a,
    isExpSmall_add_smul (O := Ioi 1) isOpen_Ioi
      (fun _ ht => lt_of_lt_of_le (by norm_num) (mem_Ici.1 ht))
      (isSmoothPath_oneFormPath X.right hu.1) (isSmoothPath_oneFormPath X.right hu'.1)
      hu.2.2 hu'.2.2 a⟩

/-- Zero is a variation. -/
theorem zero_mem_variations : (0 : FrameOneForm X.atlas) ∈ X.variations T :=
  ⟨isOneForm_zero, ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => by
      simp [ProductEnd.oneFormPath, ProductEnd.slice]⟩⟩,
    ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => by
      simp [ProductEnd.oneFormPath, ProductEnd.slice]⟩⟩⟩

/-- Zero is an obstruction. -/
theorem zero_mem_obstructions : (0 : FrameZeroForm X.atlas × FrameTwoForm X.atlas) ∈
    X.obstructions T :=
  ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp [star_zero_end3],
      fun _ _ _ _ _ _ _ _ => by simp⟩,
    ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp [star_zero_end3],
      fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [smul_zero_end]⟩,
    fun i z _ μ ν => by simp [selfDualPart, starFour, smul_zero_end],
    ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => by simp [ProductEnd.formPath]⟩⟩,
    ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => by simp [ProductEnd.formPath]⟩⟩⟩

/-- The curl of zero is zero. -/
theorem covCurl_zero {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] {S'' : Set M'} {A' : BifoldAtlas n I' M' S''} (B : FrameOneForm A') :
    covCurl B (0 : FrameOneForm A') = 0 := by
  funext i x μ ν
  simp [covCurl, pderiv]

variable [IsManifold I ∞ M] [T2Space M]

-- forms are families of endomorphisms: their module instances are found slowly
set_option synthInstance.maxHeartbeats 400000 in
/-- The zero variation solves the homogeneous equation at a triple with limits. -/
theorem solvesLinearized_zero (hT : X.HasLimits T) : X.SolvesLinearized T 0 0 := by
  refine ⟨fun i z _ => ?_, fun i z _ _ μ ν => ?_, fun i t ht x hx μ => ?_, fun i t ht x hx μ => ?_⟩
  · have hr : ∀ ν, raised X.metric (0 : FrameOneForm X.atlas) i ν = fun _ => (0 : End3) := fun ν =>
      funext fun y => by simp [raised, smul_zero_end]
    simp [covAdjoint, hr, pderiv]
  · simp [selfDualPart, starFour, covCurl_zero, smul_zero_end]
  · have h0 := termDeriv_add_smul X.leftPerturbation g₀ π₀ T.2.1.spin (-t - X.leftCollar)
      (isConnection_slice X.left T.1 hT.2.2.1.1 isOpen_Iio ht) isOneForm_zero isOneForm_zero 1 hx μ
    simp only [add_zero, one_smul, left_eq_add] at h0
    have hs : X.left.slice (0 : FrameOneForm X.atlas) t = 0 := rfl
    simp [hs, covCurl_zero, starTwo, h0, smul_zero_end]
  · have h0 := termDeriv_add_smul X.rightPerturbation g₁ π₁ T.2.2.spin (t - 1 - X.rightCollar)
      (isConnection_slice X.right T.1 hT.2.2.2.1 isOpen_Ioi ht) isOneForm_zero isOneForm_zero 1 hx μ
    simp only [add_zero, one_smul, left_eq_add] at h0
    have hs : X.right.slice (0 : FrameOneForm X.atlas) t = 0 := rfl
    simp [hs, covCurl_zero, starTwo, h0, smul_zero_end]

/-- The right hand sides that the linearised equation reaches at a triple with limits. -/
def image (hT : X.HasLimits T) : Submodule ℝ (FrameZeroForm X.atlas × FrameTwoForm X.atlas) where
  carrier := {y | ∃ r ∈ X.variations T, X.SolvesLinearized T r y}
  zero_mem' := ⟨0, zero_mem_variations X, solvesLinearized_zero X hT⟩
  add_mem' := by
    rintro y y' ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    refine ⟨r + (1 : ℝ) • r', add_smul_mem_variations X hr hr' 1, ?_⟩
    have := solvesLinearized_add_smul X hT hr.1 hr'.1 1 h h'
    rwa [one_smul ℝ y'] at this
  smul_mem' := by
    rintro a y ⟨r, hr, h⟩
    refine ⟨0 + a • r, add_smul_mem_variations X (zero_mem_variations X) hr a, ?_⟩
    have := solvesLinearized_add_smul X hT isOneForm_zero hr.1 a (solvesLinearized_zero X hT) h
    rwa [zero_add (a • y)] at this

set_option synthInstance.maxHeartbeats 400000 in
-- forms are families of endomorphisms: their module instances are found slowly
/-- **The index is unique**: a triple on a cobordism of smooth bifolds has at most one index. -/
theorem hasIndex_unique {d d' : ℤ} (h : X.HasIndex T d) (h' : X.HasIndex T d') : d = d' := by
  obtain ⟨hT, k, m, u, z, hd, hli, hker, hspan, hz, hex⟩ := h
  obtain ⟨-, k', m', u', z', hd', hli', hker', hspan', hz', hex'⟩ := h'
  have hk : k = k' := card_eq_of_mem_span hli hli' (fun j => hspan' _ (hker j).1 (hker j).2)
    fun j => hspan _ (hker' j).1 (hker' j).2
  have hm : m = m' :=
    card_eq_of_existsUnique_span (image X hT) (zero_mem_obstructions X) z z' hz hz' hex hex'
  omega

end GaugeAnalysis.WebCobordismIndex

end
