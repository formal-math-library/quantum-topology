/-
The index and regularity of paths of connections on a marked bifold under translations of time,
and uniqueness of the index.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FormPairs

/-!
# Translations of time and uniqueness of the index

The translations of time act on the decaying sections over the cylinder and commute with the
linearised operator, so index and regularity are invariant.  Where the linearised operator is
linear on decaying sections its index is unique.

## Main results

* `GaugeAnalysis.hasIndex_comp_add_iff`, `GaugeAnalysis.isRegular_comp_add_iff`: index and regularity.
* `GaugeAnalysis.hasIndex_unique`: the index is unique for a linear operator.
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The derivatives of a translate in time are the translated derivatives. -/
theorem iteratedFDeriv_time_shift (f : ℝ × Coord 3 → End3) (s : ℝ) (k : ℕ) (t : ℝ) (x : Coord 3) :
    iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => f (p.1 + s, p.2)) (t, x) =
      iteratedFDeriv ℝ k f (t + s, x) := by
  have h : (fun p : ℝ × Coord 3 => f (p.1 + s, p.2)) = fun p => f (p + (s, 0)) := by
    funext p
    simp [Prod.add_def]
  rw [h, iteratedFDeriv_comp_add_right]
  simp

/-- The exponential of a translated time is within a constant factor of that of the time. -/
theorem exp_abs_add_le {δ : ℝ} (hδ : 0 ≤ δ) (s t : ℝ) :
    Real.exp (-δ * |t + s|) ≤ Real.exp (δ * |s|) * Real.exp (-δ * |t|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have : |t| ≤ |t + s| + |s| := by simpa using abs_add_le (t + s) (-s)
  nlinarith

variable {u : ℝ → FramePair A}

/-- A translate of a path is exponentially small on the translated times. -/
theorem isExpSmall_pair_comp_add {T T' : Set ℝ} (s : ℝ) (h : IsExpSmall T u)
    (hT : ∀ t ∈ T', t + s ∈ T) : IsExpSmall T' fun t => u (t + s) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun i C hC hCD k => ?_⟩
  obtain ⟨c, hc⟩ := h i C hC hCD k
  refine ⟨|c| * Real.exp (δ * |s|), fun t ht x hx => ?_⟩
  have hle : c * Real.exp (-δ * |t + s|) ≤
      |c| * Real.exp (δ * |s|) * Real.exp (-δ * |t|) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (exp_abs_add_le hδ.le s t) (abs_nonneg c))
  refine ⟨?_, fun μ => ?_⟩
  · rw [iteratedFDeriv_time_shift (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) s k t x]
    exact ((hc (t + s) (hT t ht) x hx).1).trans hle
  · rw [iteratedFDeriv_time_shift (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) s k t x]
    exact ((hc (t + s) (hT t ht) x hx).2 μ).trans hle

variable (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle A}
  (L : SpinLift P (U \ (S ∪ w))) {B : ℝ → FrameOneForm A}

/-- A translate of a decaying section is a decaying section. -/
theorem comp_add_mem_cylinderSections {v : ℝ → FramePair A} (hv : v ∈ cylinderSections P) (s : ℝ) :
    (fun t => v (t + s)) ∈ cylinderSections P := by
  obtain ⟨h₁, h₂, h₃⟩ := hv
  refine ⟨fun t => h₁ (t + s), fun i => ?_, isExpSmall_pair_comp_add s h₃ fun t _ => mem_univ _⟩
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (p.1 + s, p.2)) (univ ×ˢ A.domain i) :=
    (contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd
  have hmap : MapsTo (fun p : ℝ × Coord 3 => (p.1 + s, p.2)) (univ ×ˢ A.domain i)
      (univ ×ˢ A.domain i) := fun p hp => ⟨mem_univ _, hp.2⟩
  exact ⟨(h₂ i).1.comp hm hmap, fun μ => ((h₂ i).2 μ).comp hm hmap⟩

/-- The linearised operator commutes with translations of time. -/
theorem linearizedOperator_comp_add (B : ℝ → FrameOneForm A) (v : ℝ → FramePair A) (s : ℝ) :
    linearizedOperator g π L (fun t => B (t + s)) (fun t => v (t + s)) =
      fun t => linearizedOperator g π L B v (t + s) := by
  funext t
  simp only [linearizedOperator]
  refine congrArg (· + _) (Prod.ext ?_ ?_)
  · funext i x
    exact deriv_comp_add_const (fun r => (v r).1 i x) s t
  · funext i x μ
    exact deriv_comp_add_const (fun r => (v r).2 i x μ) s t

variable (A) in
/-- Translation of paths of pairs, as a linear equivalence. -/
def pathTranslation (s : ℝ) : (ℝ → FramePair A) ≃ₗ[ℝ] (ℝ → FramePair A) :=
  LinearEquiv.funCongrLeft ℝ (FramePair A) (Equiv.addRight s)

/-- A translated path at a time is the path at the translated time. -/
theorem pathTranslation_apply (s : ℝ) (v : ℝ → FramePair A) :
    pathTranslation A s v = fun t => v (t + s) := rfl

/-- A translate keeps the index. -/
theorem hasIndex_comp_add {d : ℤ} (h : HasIndex g π L B d) (s : ℝ) :
    HasIndex g π L (fun t => B (t + s)) d := by
  obtain ⟨k, m, v, z, hd, hli, hker, hspan, hz, hex⟩ := h
  have hback : ∀ u : ℝ → FramePair A, linearizedOperator g π L B (fun t => u (t + -s)) =
      fun t => linearizedOperator g π L (fun r => B (r + s)) u (t + -s) := fun u => by
    have := linearizedOperator_comp_add g π L (fun r => B (r + s)) u (-s)
    simpa using this
  refine ⟨k, m, fun j t => v j (t + s), fun j t => z j (t + s), hd,
    hli.map' (pathTranslation A s).toLinearMap (pathTranslation A s).ker, fun j => ?_,
    fun u hu hu0 => ?_, fun j => comp_add_mem_cylinderSections (hz j) s, fun y hy => ?_⟩
  · refine ⟨comp_add_mem_cylinderSections (hker j).1 s, ?_⟩
    rw [linearizedOperator_comp_add]
    exact fun t => (hker j).2 (t + s)
  · have h0 : AgreeOnCharts (linearizedOperator g π L B fun t => u (t + -s)) 0 := by
      rw [hback]
      exact fun t => hu0 (t + -s)
    have h1 := Submodule.mem_map_of_mem (f := (pathTranslation A s).toLinearMap)
      (hspan _ (comp_add_mem_cylinderSections hu (-s)) h0)
    rw [Submodule.map_span, ← range_comp] at h1
    simpa [pathTranslation_apply, Function.comp_def] using h1
  · obtain ⟨c, ⟨u, hu, hcu⟩, huniq⟩ := hex _ (comp_add_mem_cylinderSections hy (-s))
    refine ⟨c, ⟨fun t => u (t + s), comp_add_mem_cylinderSections hu s, ?_⟩,
      fun c' ⟨u', hu', hcu'⟩ => huniq c' ⟨fun t => u' (t + -s),
        comp_add_mem_cylinderSections hu' (-s), ?_⟩⟩
    · rw [linearizedOperator_comp_add]
      intro t
      simpa [Finset.sum_apply] using hcu (t + s)
    · rw [hback]
      intro t
      simpa [Finset.sum_apply] using hcu' (t + -s)

/-- **Translation invariance of the index.** -/
theorem hasIndex_comp_add_iff {d : ℤ} (s : ℝ) :
    HasIndex g π L (fun t => B (t + s)) d ↔ HasIndex g π L B d :=
  ⟨fun h => by simpa using hasIndex_comp_add g π L h (-s), fun h => hasIndex_comp_add g π L h s⟩

/-- A translate of a regular trajectory is regular. -/
theorem isRegular_comp_add (h : IsRegular g π L B) (s : ℝ) :
    IsRegular g π L fun t => B (t + s) := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := h _ (comp_add_mem_cylinderSections hv (-s))
  refine ⟨fun t => u (t + s), comp_add_mem_cylinderSections hu s, ?_⟩
  rw [linearizedOperator_comp_add]
  intro t
  simpa using huv (t + s)

/-- **Translation invariance of regularity.** -/
theorem isRegular_comp_add_iff (s : ℝ) :
    IsRegular g π L (fun t => B (t + s)) ↔ IsRegular g π L B :=
  ⟨fun h => by simpa using isRegular_comp_add g π L h (-s), fun h => isRegular_comp_add g π L h s⟩

variable (P) in
/-- Decaying sections are closed under linear combinations. -/
theorem add_smul_mem_cylinderSections {v v' : ℝ → FramePair A} (hv : v ∈ cylinderSections P)
    (hv' : v' ∈ cylinderSections P) (a : ℝ) : v + a • v' ∈ cylinderSections P := by
  obtain ⟨hz, hs, δ, hδ, he⟩ := hv
  obtain ⟨hz', hs', δ', hδ', he'⟩ := hv'
  refine ⟨fun t => (pairForms P).add_mem (hz t) ((pairForms P).smul_mem a (hz' t)), fun i =>
    ⟨(hs i).1.add ((hs' i).1.const_smul a), fun μ => ((hs i).2 μ).add (((hs' i).2 μ).const_smul a)⟩,
    ?_⟩
  refine ⟨min δ δ', lt_min hδ hδ', fun i C hC hCD k => ?_⟩
  obtain ⟨c, hc⟩ := he i C hC hCD k
  obtain ⟨c', hc'⟩ := he' i C hC hCD k
  refine ⟨|c| + |a| * |c'|, fun t _ x hx => ?_⟩
  have key : ∀ f f' : ℝ × Coord 3 → End3, ContDiffOn ℝ ∞ f (univ ×ˢ A.domain i) →
      ContDiffOn ℝ ∞ f' (univ ×ˢ A.domain i) →
      ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (-δ * |t|) →
      ‖iteratedFDeriv ℝ k f' (t, x)‖ ≤ c' * Real.exp (-δ' * |t|) →
      ‖iteratedFDeriv ℝ k (f + a • f') (t, x)‖ ≤
        (|c| + |a| * |c'|) * Real.exp (-min δ δ' * |t|) := by
    intro f f' hf hf' h h'
    have ho : (univ ×ˢ A.domain i) ∈ nhds (t, x) :=
      (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hCD hx⟩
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
  exact ⟨key _ _ (hs i).1 (hs' i).1 (hc t (mem_univ _) x hx).1 (hc' t (mem_univ _) x hx).1,
    fun μ => key _ _ ((hs i).2 μ) ((hs' i).2 μ) ((hc t (mem_univ _) x hx).2 μ)
      ((hc' t (mem_univ _) x hx).2 μ)⟩

/-- Equality of two paths of pairs on the charts, as membership in a subspace. -/
def chartKernel (A : BifoldAtlas 3 I M S) : Submodule ℝ (ℝ → FramePair A) where
  carrier := {v | AgreeOnCharts v 0}
  zero_mem' _ _ _ _ := ⟨rfl, rfl⟩
  add_mem' {v v'} hv hv' t i x hx := by simp [hv t i x hx, hv' t i x hx]
  smul_mem' a v hv t i x hx := by simp [hv t i x hx]

/-- Two paths agree on the charts when their difference vanishes there. -/
theorem agreeOnCharts_iff_sub {v v' : ℝ → FramePair A} :
    AgreeOnCharts v v' ↔ v - v' ∈ chartKernel A := by
  refine ⟨fun h t i x hx => ?_, fun h t i x hx => ?_⟩
  · simp [h t i x hx]
  · have h1 := h t i x hx
    simpa [sub_eq_zero] using h1

variable (P) in
/-- The zero path is a decaying section. -/
theorem zero_mem_cylinderSections : (0 : ℝ → FramePair A) ∈ cylinderSections P :=
  ⟨fun _ => (pairForms P).zero_mem, fun _ => ⟨contDiffOn_const, fun _ => contDiffOn_const⟩,
    1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩⟩

variable (P) in
/-- The decaying sections over the cylinder, as a subspace of the paths of pairs. -/
def decayingSections : Submodule ℝ (ℝ → FramePair A) where
  carrier := cylinderSections P
  zero_mem' := zero_mem_cylinderSections P
  add_mem' {a b} ha hb := by
    convert add_smul_mem_cylinderSections P ha hb 1 using 1
    exact (congrArg (a + ·) (one_smul ℝ b)).symm
  smul_mem' c a ha := by
    convert add_smul_mem_cylinderSections P (zero_mem_cylinderSections P) ha c using 1
    exact (zero_add (c • a)).symm

set_option synthInstance.maxHeartbeats 400000 in
-- paths of pairs of families of endomorphisms: the module instances are found slowly
/-- The decaying sections that the linearised operator reaches. -/
def decayingImage (B : ℝ → FrameOneForm A)
    (hlin : ∀ v ∈ cylinderSections P, ∀ v' ∈ cylinderSections P, ∀ a : ℝ,
      AgreeOnCharts (linearizedOperator g π L B (v + a • v'))
        (linearizedOperator g π L B v + a • linearizedOperator g π L B v')) :
    Submodule ℝ (decayingSections P) where
  carrier := {y | ∃ u ∈ cylinderSections P, AgreeOnCharts (linearizedOperator g π L B u) y.1}
  zero_mem' := by
    refine ⟨0, (zero_mem_cylinderSections P), agreeOnCharts_iff_sub.2 ?_⟩
    have h2 := agreeOnCharts_iff_sub.1 (hlin 0 (zero_mem_cylinderSections P) 0 (zero_mem_cylinderSections P) 1)
    simpa using h2
  add_mem' := by
    rintro y y' ⟨u, hu, huy⟩ ⟨u', hu', huy'⟩
    refine ⟨u + (1 : ℝ) • u', add_smul_mem_cylinderSections P hu hu' 1,
      agreeOnCharts_iff_sub.2 ?_⟩
    have h1 := agreeOnCharts_iff_sub.1 (hlin u hu u' hu' 1)
    convert add_mem h1 (add_mem (agreeOnCharts_iff_sub.1 huy)
      (agreeOnCharts_iff_sub.1 huy')) using 1
    simp only [Submodule.coe_add, one_smul]
    abel
  smul_mem' := by
    rintro a y ⟨u, hu, huy⟩
    refine ⟨0 + a • u, add_smul_mem_cylinderSections P (zero_mem_cylinderSections P) hu a,
      agreeOnCharts_iff_sub.2 ?_⟩
    have h2 : linearizedOperator g π L B 0 ∈ chartKernel A := by
      have h3 := agreeOnCharts_iff_sub.1 (hlin 0 (zero_mem_cylinderSections P) 0 (zero_mem_cylinderSections P) 1)
      simpa using h3
    convert add_mem (agreeOnCharts_iff_sub.1 (hlin 0 (zero_mem_cylinderSections P) u hu a))
      (add_mem h2 ((chartKernel A).smul_mem a (agreeOnCharts_iff_sub.1 huy))) using 1
    simp only [Submodule.coe_smul, smul_sub]
    abel

/-- Two families that each span a complement of a subspace, in the sense that every vector has
unique coefficients modulo the subspace, have the same length. -/
theorem card_eq_of_existsUnique_sum_sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Submodule ℝ V) {n n' : ℕ} (e : Fin n → V) (e' : Fin n' → V)
    (h : ∀ y, ∃! c : Fin n → ℝ, y - ∑ j, c j • e j ∈ p)
    (h' : ∀ y, ∃! c : Fin n' → ℝ, y - ∑ j, c j • e' j ∈ p) : n = n' := by
  have hrank : ∀ (n : ℕ) (e : Fin n → V), (∀ y, ∃! c : Fin n → ℝ, y - ∑ j, c j • e j ∈ p) →
      finrank ℝ (V ⧸ p) = n := fun n e h => by
    let f : (Fin n → ℝ) →ₗ[ℝ] V ⧸ p := p.mkQ.comp (Fintype.linearCombination ℝ e)
    have hf : Function.Bijective f := by
      refine ⟨?_, fun q => ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro c hc
        have hc' : ∑ j, c j • e j ∈ p := by
          have := (Submodule.Quotient.mk_eq_zero p).1 hc
          simpa [Fintype.linearCombination_apply] using this
        obtain ⟨c₀, -, huniq⟩ := h (∑ j, c j • e j)
        exact (huniq c (by simp)).trans (huniq 0 (by simpa using hc')).symm
      · obtain ⟨y, rfl⟩ := p.mkQ_surjective q
        obtain ⟨c, hc, -⟩ := h y
        exact ⟨c, ((Submodule.Quotient.eq p).2
          (by simpa [Fintype.linearCombination_apply] using hc)).symm⟩
    rw [← (LinearEquiv.ofBijective f hf).finrank_eq]
    simp
  exact (hrank n e h).symm.trans (hrank n' e' h')

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
-- paths of pairs of families of endomorphisms: the module instances are found slowly
/-- **The index is unique** where the linearised operator is linear on decaying sections. -/
theorem hasIndex_unique {d d' : ℤ}
    (hlin : ∀ v ∈ cylinderSections P, ∀ v' ∈ cylinderSections P, ∀ a : ℝ,
      AgreeOnCharts (linearizedOperator g π L B (v + a • v'))
        (linearizedOperator g π L B v + a • linearizedOperator g π L B v'))
    (h : HasIndex g π L B d) (h' : HasIndex g π L B d') : d = d' := by
  obtain ⟨k, m, v, z, hd, hli, hker, hspan, hz, hex⟩ := h
  obtain ⟨k', m', v', z', hd', hli', hker', hspan', hz', hex'⟩ := h'
  have hk : k = k' := by
    have hs : Submodule.span ℝ (range v) = Submodule.span ℝ (range v') :=
      le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j =>
          hspan' _ (hker j).1 (hker j).2))
        (Submodule.span_le.2 (range_subset_iff.2 fun j => hspan _ (hker' j).1 (hker' j).2))
    have := congrArg (fun S : Submodule ℝ (ℝ → FramePair A) => finrank ℝ S) hs
    simpa [finrank_span_eq_card hli, finrank_span_eq_card hli'] using this
  have hiff : ∀ (n : ℕ) (e : Fin n → ℝ → FramePair A) (he : ∀ j, e j ∈ cylinderSections P),
      (∀ y ∈ cylinderSections P, ∃! c : Fin n → ℝ, ∃ u ∈ cylinderSections P,
        AgreeOnCharts (linearizedOperator g π L B u + ∑ j, c j • e j) y) →
      ∀ y : decayingSections P, ∃! c : Fin n → ℝ,
        y - ∑ j, c j • (⟨e j, he j⟩ : decayingSections P) ∈ decayingImage g π L B hlin :=
    fun n e he hu y => by
      refine (existsUnique_congr fun c => ?_).1 (hu y.1 y.2)
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rw [agreeOnCharts_iff_sub, agreeOnCharts_iff_sub, Submodule.coe_sub, Submodule.coe_sum]
      simp [sub_sub_eq_add_sub]
  have hm : m = m' := card_eq_of_existsUnique_sum_sub_mem (V := decayingSections P)
    (decayingImage g π L B hlin) _ _ (hiff m z hz hex)
    (hiff m' z' hz' hex')
  omega

end GaugeAnalysis
