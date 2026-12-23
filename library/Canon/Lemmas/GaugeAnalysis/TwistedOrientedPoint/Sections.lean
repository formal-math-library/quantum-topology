/-
The sections of the orienting operators of twisted instanton complexes under changes of frames.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.LinearAlgebra.Trace

/-!
# Sections of the orienting operators

The sections on which the operator of a critical point is framed form a subspace, and an
isomorphism of bundles carries those of one bundle onto those of the other: conjugation by smooth
rotations keeps the bounds on all derivatives up to constants on each compact set of each chart.
The point evaluations that test continuity are carried into one another.

## Main results

* `GaugeAnalysis.TwistedOrientation.exists_submodule_orientingSections`: they form a subspace.
* `GaugeAnalysis.TwistedOrientation.conjugateBy_mem`: isomorphisms of bundles carry them.
* `GaugeAnalysis.TwistedOrientation.pointEvaluation_conjugateBy`: evaluations are carried.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb FarTopology.Excision GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

/-- A multiple of the zero endomorphism is zero. -/
theorem smul_zero_end (c : ℝ) : c • (0 : End3) = 0 :=
  ContinuousLinearMap.ext fun _ => smul_zero c

/-- A conjugate of a skew endomorphism is skew. -/
theorem star_conj_of_skew {T a : End3} (h : star a = -a) :
    star (T * a * star T) = -(T * a * star T) := by
  rw [star_mul, star_mul, star_star, h]
  exact ContinuousLinearMap.ext fun v => T.map_neg _

/-- Conjugation commutes with linear combinations. -/
theorem sum_smul_conj {ι : Type*} [Fintype ι] (T S : End3) (c : ι → ℝ) (b : ι → End3) :
    ∑ ν, c ν • (T * b ν * S) = T * (∑ ν, c ν • b ν) * S := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_end3, smul_mul_end3]

/-- A product of three smooth families of endomorphisms is smooth. -/
theorem contDiffOn_mul_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X}
    {T F S : X → End3} (hT : ContDiffOn ℝ ∞ T D) (hF : ContDiffOn ℝ ∞ F D)
    (hS : ContDiffOn ℝ ∞ S D) : ContDiffOn ℝ ∞ (fun x => T x * F x * S x) D :=
  (hT.clm_comp hF).clm_comp hS

section Bounds

variable {d : ℕ}

/-- The bound `e` on all derivatives, on each compact set of the open set `D` and the times in
`T`, of a path of functions on `D`. -/
def HasBounds (D : Set (Coord d)) (T : Set ℝ) (e : ℝ → ℝ) (F : ℝ × Coord d → End3) : Prop :=
  ∀ C : Set (Coord d), IsCompact C → C ⊆ D → ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
    ∀ t ∈ T, ∀ x ∈ C, ‖iteratedFDeriv ℝ k F (t, x)‖ ≤ c * e t

variable {D : Set (Coord d)} {T : Set ℝ} {e : ℝ → ℝ} {F G : ℝ × Coord d → End3}

/-- Bounds add. -/
theorem HasBounds.add (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ D))
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ D)) (h : HasBounds D T e F) (h' : HasBounds D T e G) :
    HasBounds D T e (fun p => F p + G p) := by
  intro C hC hCD k
  obtain ⟨c, hc0, hc⟩ := h C hC hCD k
  obtain ⟨c', hc0', hc'⟩ := h' C hC hCD k
  refine ⟨c + c', add_nonneg hc0 hc0', fun t ht x hx => ?_⟩
  have hO : univ ×ˢ D ∈ nhds (t, x) := (isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hCD hx⟩
  rw [show (fun p => F p + G p) = F + G from rfl,
    iteratedFDeriv_add_apply ((hF.contDiffAt hO).of_le (by exact_mod_cast le_top))
      ((hG.contDiffAt hO).of_le (by exact_mod_cast le_top)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc t ht x hx) (hc' t ht x hx))

/-- Bounds are kept by multiples. -/
theorem HasBounds.smul (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ D)) (a : ℝ)
    (h : HasBounds D T e F) : HasBounds D T e (fun p => a • F p) := by
  intro C hC hCD k
  obtain ⟨c, hc0, hc⟩ := h C hC hCD k
  refine ⟨|a| * c, mul_nonneg (abs_nonneg _) hc0, fun t ht x hx => ?_⟩
  have hO : univ ×ˢ D ∈ nhds (t, x) := (isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hCD hx⟩
  rw [iteratedFDeriv_const_smul_apply' ((hF.contDiffAt hO).of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc t ht x hx) (abs_nonneg _)

/-- A path that vanishes has every bound. -/
theorem hasBounds_zero : HasBounds D T e (fun _ => 0) := fun C _ _ k =>
  ⟨0, le_rfl, fun t _ x _ => by simp⟩

/-- A larger exponential is a weaker bound. -/
theorem HasBounds.mono {e' : ℝ → ℝ} (he : ∀ t ∈ T, e t ≤ e' t) (h : HasBounds D T e F) :
    HasBounds D T e' F := fun C hC hCD k => by
  obtain ⟨c, hc0, hc⟩ := h C hC hCD k
  exact ⟨c, hc0, fun t ht x hx =>
    (hc t ht x hx).trans (mul_le_mul_of_nonneg_left (he t ht) hc0)⟩

/-- A function of the point alone has derivatives bounded on compact sets, for all times. -/
theorem exists_bound_snd (hD : IsOpen D) {h : Coord d → End3} (hh : ContDiffOn ℝ ∞ h D)
    {C : Set (Coord d)} (hC : IsCompact C) (hCD : C ⊆ D) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord d => h p.2) (t, x)‖ ≤ c := by
  have hg : ContDiffOn ℝ ∞ (fun p : ℝ × Coord d => h p.2) (univ ×ˢ D) :=
    hh.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hO : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hD
  have hc : ContinuousOn (iteratedFDeriv ℝ k fun p : ℝ × Coord d => h p.2) (univ ×ˢ D) :=
    (hg.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hO.uniqueDiffOn).congr
      fun p hp => (iteratedFDerivWithin_of_isOpen k hO hp).symm
  obtain ⟨c, hc'⟩ := (isCompact_singleton.prod hC).exists_bound_of_continuousOn
    (hc.mono (prod_mono (subset_univ ({0} : Set ℝ)) hCD))
  refine ⟨max c 0, le_max_right _ _, fun t x hx => ?_⟩
  have e : (fun p : ℝ × Coord d => h (p + (t, (0 : Coord d))).2) = fun p => h p.2 :=
    funext fun p => by simp
  have e' := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun p : ℝ × Coord d => h p.2) k
    (t, (0 : Coord d))
  simp only [e] at e'
  have e'' : iteratedFDeriv ℝ k (fun p : ℝ × Coord d => h p.2) (t, x) =
      iteratedFDeriv ℝ k (fun p : ℝ × Coord d => h p.2) (0, x) := by
    simpa using (e' (0, x)).symm
  rw [e'']
  exact (hc' (0, x) ⟨rfl, hx⟩).trans (le_max_left _ _)

/-- Bounds are kept when multiplied on either side by a smooth function of the point. -/
theorem HasBounds.mul (hD : IsOpen D) {h h' : Coord d → End3} (hh : ContDiffOn ℝ ∞ h D)
    (hh' : ContDiffOn ℝ ∞ h' D) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ D)) (he : ∀ t ∈ T, 0 ≤ e t)
    (hb : HasBounds D T e F) : HasBounds D T e (fun p => h p.2 * F p * h' p.2) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hD
  have h1 : ∀ {g : Coord d → End3}, ContDiffOn ℝ ∞ g D →
      ContDiffOn ℝ ∞ (fun p : ℝ × Coord d => g p.2) (univ ×ˢ D) := fun {g} hg =>
    hg.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hl : HasBounds D T e (fun p => h p.2 * F p) := by
    intro C hC hCD k
    choose a ha0 ha using fun i => exists_bound_snd hD hh hC hCD i
    choose b hb0 hb' using fun i => hb C hC hCD i
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a i * b (k - i),
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha0 i)) (hb0 _),
      fun t ht x hx => ?_⟩
    have hp : (t, x) ∈ (univ : Set ℝ) ×ˢ D := ⟨mem_univ _, hCD hx⟩
    rw [← iteratedFDerivWithin_of_isOpen k hO hp]
    refine (norm_iteratedFDerivWithin_mul_le (h1 hh) hF hO.uniqueDiffOn hp
      (by exact_mod_cast le_top)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [iteratedFDerivWithin_of_isOpen _ hO hp, iteratedFDerivWithin_of_isOpen _ hO hp,
      mul_assoc _ (a i), mul_assoc _ (a i * b (k - i)), mul_assoc (k.choose i : ℝ), mul_assoc (a i)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i t x hx) (hb' _ t ht x hx) (norm_nonneg _)
      (ha0 i)) (Nat.cast_nonneg _)
  intro C hC hCD k
  choose a ha0 ha using fun i => exists_bound_snd hD hh' hC hCD i
  choose b hb0 hb' using fun i => hl C hC hCD i
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * b i * a (k - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb0 i)) (ha0 _),
    fun t ht x hx => ?_⟩
  have hp : (t, x) ∈ (univ : Set ℝ) ×ˢ D := ⟨mem_univ _, hCD hx⟩
  rw [← iteratedFDerivWithin_of_isOpen k hO hp]
  refine (norm_iteratedFDerivWithin_mul_le ((h1 hh).mul hF) (h1 hh') hO.uniqueDiffOn hp
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen _ hO hp, iteratedFDerivWithin_of_isOpen _ hO hp]
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p => h p.2 * F p) (t, x)‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun p : ℝ × Coord d => h' p.2) (t, x)‖
      ≤ (k.choose i : ℝ) * (b i * e t) * a (k - i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hb' i t ht x hx) (Nat.cast_nonneg _))
          (ha _ t x hx) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hb0 i) (he t ht)))
    _ = (k.choose i : ℝ) * b i * a (k - i) * e t := by ring

end Bounds

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {P Q : BifoldBundle A}

/-- A path of pairs has the bound `e` on the times in `T` when each of its components has. -/
def HasPairBounds (T : Set ℝ) (e : ℝ → ℝ) (u : PairPaths A) : Prop :=
  ∀ i, HasBounds (A.domain i) T e (fun p => (u p.1).1 i p.2) ∧
    ∀ μ, HasBounds (A.domain i) T e fun p => (u p.1).2 i p.2 μ

/-- Bounds of pairs in the form of `InstantonWeb.IsExpSmall`. -/
theorem hasPairBounds_iff {T : Set ℝ} {e : ℝ → ℝ} (he : ∀ t ∈ T, 0 ≤ e t) {u : PairPaths A} :
    HasPairBounds T e u ↔ ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A.domain i → ∀ k : ℕ,
      ∃ c : ℝ, ∀ t ∈ T, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤ c * e t ∧
          ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
            c * e t := by
  constructor
  · intro h i C hC hCD k
    obtain ⟨c, -, hc⟩ := (h i).1 C hC hCD k
    choose c' _ hc' using fun μ => (h i).2 μ C hC hCD k
    refine ⟨max c (Finset.univ.sup' Finset.univ_nonempty c'), fun t ht x hx => ⟨?_, fun μ => ?_⟩⟩
    · exact (hc t ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (he t ht))
    · exact (hc' μ t ht x hx).trans (mul_le_mul_of_nonneg_right
        ((Finset.le_sup' c' (Finset.mem_univ μ)).trans (le_max_right _ _)) (he t ht))
  · intro h i
    refine ⟨fun C hC hCD k => ?_, fun μ C hC hCD k => ?_⟩ <;> obtain ⟨c, hc⟩ := h i C hC hCD k <;>
      refine ⟨max c 0, le_max_right _ _, fun t ht x hx => ?_⟩
    · exact (hc t ht x hx).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (he t ht))
    · exact ((hc t ht x hx).2 μ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (he t ht))

/-- The orienting sections, read with the bounds on pairs. -/
theorem mem_orientingSections_iff {u : PairPaths A} :
    u ∈ orientingSections P ↔ (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
        ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i)) ∧
      (∃ δ > 0, HasPairBounds (Ici 0) (fun t => Real.exp (-δ * |t|)) u) ∧
      ∀ η > 0, HasPairBounds (Iic 0) (fun t => Real.exp (η * |t|)) u := by
  simp only [orientingSections, mem_ofPred_eq, IsExpSmall, HasSubexponentialGrowth,
    hasPairBounds_iff fun t _ => (Real.exp_pos _).le]

/-- Sections of the bundle add. -/
theorem isZeroForm_add {a b : FrameZeroForm A} (ha : P.IsZeroForm a) (hb : P.IsZeroForm b) :
    P.IsZeroForm (a + b) := by
  refine ⟨fun i => (ha.1 i).add (hb.1 i), fun i x hx => ?_, fun i x => ?_,
    fun i j U ψ hl r hr hf => ?_⟩
  · simp [ha.2.1 i x hx, hb.2.1 i x hx]
  · simp only [Pi.add_apply, star_add_end3, ha.2.2.1, hb.2.2.1, neg_add]
  · simp only [Pi.add_apply, add_mul, mul_add, ha.2.2.2 i j U ψ hl r hr hf,
      hb.2.2.2 i j U ψ hl r hr hf]

/-- One-forms of the bundle add. -/
theorem isOneForm_add {a b : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b) :
    P.IsOneForm (a + b) := by
  refine ⟨fun i μ => (ha.1 i μ).add (hb.1 i μ), fun i x hx => ?_, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · simp [ha.2.1 i x hx, hb.2.1 i x hx]
  · simp only [Pi.add_apply, star_add_end3, ha.2.2.1, hb.2.2.1, neg_add]
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, add_mul, mul_add,
      ha.2.2.2 i j U ψ hl r hr hf μ, hb.2.2.2 i j U ψ hl r hr hf μ]

/-- Multiples of sections of the bundle are sections. -/
theorem isZeroForm_smul (c : ℝ) {a : FrameZeroForm A} (ha : P.IsZeroForm a) :
    P.IsZeroForm (c • a) := by
  refine ⟨fun i => (ha.1 i).const_smul c, fun i x hx => ?_, fun i x => ?_,
    fun i j U ψ hl r hr hf => ?_⟩
  · simp [ha.2.1 i x hx, smul_zero_end]
  · simp only [Pi.smul_apply, star_smul_end3, ha.2.2.1, smul_neg]
  · simp only [Pi.smul_apply, smul_mul_end3, mul_smul_end3, ha.2.2.2 i j U ψ hl r hr hf]

/-- Multiples of one-forms of the bundle are one-forms. -/
theorem isOneForm_smul (c : ℝ) {a : FrameOneForm A} (ha : P.IsOneForm a) :
    P.IsOneForm (c • a) := by
  refine ⟨fun i μ => (ha.1 i μ).const_smul c, fun i x hx => ?_, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · exact funext fun μ => by simp [ha.2.1 i x hx, smul_zero_end]
  · simp only [Pi.smul_apply, star_smul_end3, ha.2.2.1, smul_neg]
  · simp only [Pi.smul_apply, smul_comm (_ : ℝ) c, ← Finset.smul_sum, smul_mul_end3, mul_smul_end3,
      ha.2.2.2 i j U ψ hl r hr hf μ]

variable (P) in
/-- The orienting sections form a subspace of the paths of pairs. -/
theorem exists_submodule_orientingSections :
    ∃ E : Submodule ℝ (PairPaths A), (E : Set (PairPaths A)) = orientingSections P := by
  refine ⟨{ carrier := orientingSections P, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, rfl⟩
  · intro u v hu hv
    rw [mem_orientingSections_iff] at hu hv ⊢
    obtain ⟨hu1, hu2, ⟨δ, hδ, hu3⟩, hu4⟩ := hu
    obtain ⟨hv1, hv2, ⟨δ', hδ', hv3⟩, hv4⟩ := hv
    refine ⟨fun t => ⟨isZeroForm_add (hu1 t).1 (hv1 t).1, isOneForm_add (hu1 t).2 (hv1 t).2⟩,
      fun i => ⟨(hu2 i).1.add (hv2 i).1, fun μ => ((hu2 i).2 μ).add ((hv2 i).2 μ)⟩,
      ⟨min δ δ', lt_min hδ hδ', fun i => ?_⟩, fun η hη i => ?_⟩
    · have hle : ∀ d ≥ min δ δ', ∀ t ∈ Ici (0 : ℝ),
          Real.exp (-d * |t|) ≤ Real.exp (-(min δ δ') * |t|) := fun d hd t _ =>
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hd) (abs_nonneg t))
      exact ⟨(((hu3 i).1).mono (hle _ (min_le_left _ _))).add (A.isOpen_domain i) (hu2 i).1
          (hv2 i).1 ((hv3 i).1.mono (hle _ (min_le_right _ _))),
        fun μ => (((hu3 i).2 μ).mono (hle _ (min_le_left _ _))).add (A.isOpen_domain i)
          ((hu2 i).2 μ) ((hv2 i).2 μ) (((hv3 i).2 μ).mono (hle _ (min_le_right _ _)))⟩
    · exact ⟨(hu4 η hη i).1.add (A.isOpen_domain i) (hu2 i).1 (hv2 i).1 (hv4 η hη i).1,
        fun μ => ((hu4 η hη i).2 μ).add (A.isOpen_domain i) ((hu2 i).2 μ) ((hv2 i).2 μ)
          ((hv4 η hη i).2 μ)⟩
  · rw [mem_orientingSections_iff]
    refine ⟨fun t => ⟨⟨fun i => contDiffOn_const, fun _ _ _ => rfl, fun i x => ?_, ?_⟩,
      ⟨fun i μ => contDiffOn_const, fun _ _ _ => rfl, fun i x μ => ?_, ?_⟩⟩,
      fun i => ⟨contDiffOn_const, fun _ => contDiffOn_const⟩,
      ⟨1, one_pos, fun i => ⟨hasBounds_zero, fun _ => hasBounds_zero⟩⟩,
      fun η _ i => ⟨hasBounds_zero, fun _ => hasBounds_zero⟩⟩
    · exact (star_zero End3).trans neg_zero.symm
    · intro i j U ψ _ r _ _
      simp
    · exact (star_zero End3).trans neg_zero.symm
    · intro i j U ψ _ r _ _ μ
      simp
  · intro c u hu
    rw [mem_orientingSections_iff] at hu ⊢
    obtain ⟨hu1, hu2, ⟨δ, hδ, hu3⟩, hu4⟩ := hu
    exact ⟨fun t => ⟨isZeroForm_smul c (hu1 t).1, isOneForm_smul c (hu1 t).2⟩,
      fun i => ⟨(hu2 i).1.const_smul c, fun μ => ((hu2 i).2 μ).const_smul c⟩,
      ⟨δ, hδ, fun i => ⟨(hu3 i).1.smul (A.isOpen_domain i) (hu2 i).1 c,
        fun μ => ((hu3 i).2 μ).smul (A.isOpen_domain i) ((hu2 i).2 μ) c⟩⟩,
      fun η hη i => ⟨(hu4 η hη i).1.smul (A.isOpen_domain i) (hu2 i).1 c,
        fun μ => ((hu4 η hη i).2 μ).smul (A.isOpen_domain i) ((hu2 i).2 μ) c⟩⟩

/-- Conjugation by the rotations of an isomorphism of bundles carries the components of a time
slice to components of forms of the second bundle. -/
theorem isForms_conjugateBy {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {u : PairPaths A}
    {t : ℝ} (h0 : P.IsZeroForm (u t).1) (h1 : P.IsOneForm (u t).2) :
    Q.IsZeroForm (conjugateBy τ u t).1 ∧ Q.IsOneForm (conjugateBy τ u t).2 := by
  obtain ⟨hs, hr, hc⟩ := hτ
  have hs' : ∀ i, ContDiffOn ℝ ∞ (fun x => star (τ i x)) (A.domain i) := fun i =>
    contDiff_star.comp_contDiffOn (hs i)
  have hlaw : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r →
      τ j (ψ r) * P.transition i j r (ψ r) = Q.transition i j r (ψ r) * τ i r ∧
        star (τ j (ψ r)) * Q.transition i j r (ψ r) = P.transition i j r (ψ r) * star (τ i r) := by
    intro i j U ψ hl r hrU hf
    have hir : A.IsRegularPoint i r := ⟨hl.2.1 hrU, hf⟩
    have hjr : A.IsRegularPoint j (ψ r) := ⟨hl.2.2.1 hrU, not_not.1 fun hn =>
      (A.chart_mem_iff i r hir.1).1 (hl.2.2.2.2 r hrU ▸
        (A.chart_mem_iff j (ψ r) (hl.2.2.1 hrU)).2 hn) hf⟩
    have e := hc i j r (ψ r) hir hjr (hl.2.2.2.2 r hrU).symm
    refine ⟨e.symm, ?_⟩
    calc star (τ j (ψ r)) * Q.transition i j r (ψ r)
        = star (τ j (ψ r)) * (Q.transition i j r (ψ r) * τ i r) * star (τ i r) := by
          simp only [mul_assoc, mul_star_of_isRotation (hr i r hir.1), mul_one]
      _ = P.transition i j r (ψ r) * star (τ i r) := by
          rw [e, ← mul_assoc, (hr j _ hjr.1).1, one_mul]
  refine ⟨⟨fun i => contDiffOn_mul_mul (hs i) (h0.1 i) (hs' i),
      fun i x hx => by simp [conjugateBy, h0.2.1 i x hx],
      fun i x => star_conj_of_skew (h0.2.2.1 i x), fun i j U ψ hl r hrU hf => ?_⟩,
    ⟨fun i μ => contDiffOn_mul_mul (hs i) (h1.1 i μ) (hs' i),
      fun i x hx => funext fun μ => by simp [conjugateBy, h1.2.1 i x hx],
      fun i x μ => star_conj_of_skew (h1.2.2.1 i x μ), fun i j U ψ hl r hrU hf μ => ?_⟩⟩
  · obtain ⟨e1, e2⟩ := hlaw i j U ψ hl r hrU hf
    show τ j (ψ r) * (u t).1 j (ψ r) * star (τ j (ψ r)) * Q.transition i j r (ψ r) =
      Q.transition i j r (ψ r) * (τ i r * (u t).1 i r * star (τ i r))
    rw [mul_assoc _ (star (τ j (ψ r))), e2, ← mul_assoc, mul_assoc (τ j (ψ r)),
      h0.2.2.2 i j U ψ hl r hrU hf, ← mul_assoc, e1]
    simp only [mul_assoc]
  · obtain ⟨e1, e2⟩ := hlaw i j U ψ hl r hrU hf
    show (∑ ν, jacobian ψ r ν μ • (τ j (ψ r) * (u t).2 j (ψ r) ν * star (τ j (ψ r)))) *
        Q.transition i j r (ψ r) =
      Q.transition i j r (ψ r) * (τ i r * (u t).2 i r μ * star (τ i r))
    rw [sum_smul_conj, mul_assoc _ (star (τ j (ψ r))), e2, ← mul_assoc, mul_assoc (τ j (ψ r)),
      h1.2.2.2 i j U ψ hl r hrU hf μ, ← mul_assoc, e1]
    simp only [mul_assoc]

/-- Conjugation of one component by rotations that depend only on the point keeps smoothness and
bounds. -/
theorem bounds_conj {d : ℕ} {D : Set (Coord d)} (hD : IsOpen D) {T : Coord d → End3}
    (hT : ContDiffOn ℝ ∞ T D) {F : ℝ × Coord d → End3} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ D)) :
    ContDiffOn ℝ ∞ (fun p => T p.2 * F p * star (T p.2)) (univ ×ˢ D) ∧
      ∀ (J : Set ℝ) (c : ℝ), HasBounds D J (fun t => Real.exp (c * |t|)) F →
        HasBounds D J (fun t => Real.exp (c * |t|)) fun p => T p.2 * F p * star (T p.2) :=
  by
  have hT' : ContDiffOn ℝ ∞ (fun x => star (T x)) D := contDiff_star.comp_contDiffOn hT
  have hsnd : ∀ {f : Coord d → End3}, ContDiffOn ℝ ∞ f D →
      ContDiffOn ℝ ∞ (fun p : ℝ × Coord d => f p.2) (univ ×ˢ D) := fun {f} hf =>
    hf.comp contDiff_snd.contDiffOn fun _ hp => hp.2
  refine ⟨?_, fun J c h => ?_⟩
  · exact contDiffOn_mul_mul (T := fun p : ℝ × Coord d => T p.2) (S := fun p => star (T p.2))
      (hsnd hT) hF (hsnd hT')
  · exact HasBounds.mul (h := T) (h' := fun x => star (T x)) hD hT hT' hF
      (fun _ _ => (Real.exp_pos _).le) h

/-- An isomorphism of bundles carries the orienting sections of the first to those of the
second. -/
theorem conjugateBy_mem {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {u : PairPaths A}
    (hu : u ∈ orientingSections P) : conjugateBy τ u ∈ orientingSections Q := by
  rw [mem_orientingSections_iff] at hu ⊢
  obtain ⟨hu1, hu2, ⟨δ, hδ, hu3⟩, hu4⟩ := hu
  have h0 := fun i => bounds_conj (A.isOpen_domain i) (hτ.1 i) (hu2 i).1
  have h1 := fun i μ => bounds_conj (A.isOpen_domain i) (hτ.1 i) ((hu2 i).2 μ)
  exact ⟨fun t => isForms_conjugateBy hτ (hu1 t).1 (hu1 t).2,
    fun i => ⟨(h0 i).1, fun μ => (h1 i μ).1⟩,
    ⟨δ, hδ, fun i => ⟨(h0 i).2 _ _ (hu3 i).1, fun μ => (h1 i μ).2 _ _ ((hu3 i).2 μ)⟩⟩,
    fun η hη i => ⟨(h0 i).2 _ _ (hu4 η hη i).1, fun μ => (h1 i μ).2 _ _ ((hu4 η hη i).2 μ)⟩⟩

/-- The inner product of the fibre is invariant under conjugation by a rotation, moved to the
other argument. -/
theorem innerEnd_conj (T a b : End3) :
    innerEnd (T * a * star T) b = innerEnd a (star T * b * T) := by
  have key : ∀ a b : End3, innerEnd a b =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (star a * b).toLinearMap / 2 := fun a b => by
    rw [innerEnd, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.trace]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply]
    have e : (star a * b).toLinearMap (EuclideanSpace.single k 1) =
        ContinuousLinearMap.adjoint a (b (EuclideanSpace.single k 1)) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; rfl
    rw [e, EuclideanSpace.basisFun_repr, ← ContinuousLinearMap.adjoint_inner_right,
      EuclideanSpace.inner_single_left]
    simp
  rw [key, key, star_mul, star_mul, star_star]
  congr 1
  show LinearMap.trace ℝ _ ((T.toLinearMap * ((star a).toLinearMap * (star T).toLinearMap)) *
      b.toLinearMap) =
    LinearMap.trace ℝ _ ((star a).toLinearMap * ((star T).toLinearMap * b.toLinearMap *
      T.toLinearMap))
  rw [mul_assoc, LinearMap.trace_mul_comm]
  simp only [mul_assoc]

/-- An evaluation at a point of a chart, read on the conjugated path, is an evaluation there. -/
theorem pointEvaluation_conjugateBy (τ : FrameZeroForm A) {q : PairPaths A → ℝ}
    (hq : q ∈ pointEvaluations A) : (fun u => q (conjugateBy τ u)) ∈ pointEvaluations A := by
  obtain ⟨t, i, x, a, b, hx, rfl⟩ := hq
  exact ⟨t, i, x, star (τ i x) * a * τ i x, fun μ => star (τ i x) * b μ * τ i x, hx,
    funext fun u => by simp only [conjugateBy, innerEnd_conj]⟩

/-- The negative of an evaluation is an evaluation. -/
theorem neg_mem_pointEvaluations {q : PairPaths A → ℝ} (hq : q ∈ pointEvaluations A) :
    (fun u => -q u) ∈ pointEvaluations A := by
  obtain ⟨t, i, x, a, b, hx, rfl⟩ := hq
  refine ⟨t, i, x, -a, -b, hx, funext fun u => ?_⟩
  simp [innerEnd, Finset.sum_neg_distrib, neg_div, add_comm]

end GaugeAnalysis.TwistedOrientation

end
