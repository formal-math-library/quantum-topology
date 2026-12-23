/-
The Sobolev norms of functions on a cylinder under shifts of the time, and over unions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm

/-!
# Shifts of the time and unions

The norms of functions on the cylinder `ℝ × Y` do not change when the time is shifted.  The norm
over a union is at most the sum of the norms, so over a compact set it is enough to bound the norms
near each point.

## Main results

* `FurtherProofs.MonopoleKnot.sobolevSize_union_le`: the norm over a union.
* `FurtherProofs.MonopoleKnot.exists_sobolevSize_le_of_nhds`,
  `FurtherProofs.MonopoleKnot.tendsto_sobolevSize_of_nhds`: norms over compact sets.
* `FurtherProofs.MonopoleKnot.sobolevSize_comp_add`: the norm after a shift of the time.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Union

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norm over the empty set. -/
theorem sobolevSize_empty (k : ℕ) (f : M → V) : sobolevSize e ∅ k f = 0 := by
  induction k generalizing f with
  | zero => simp [sobolevSize_zero]
  | succ k ih => simp [sobolevSize_succ, ih]

/-- The norm over a union is at most the sum of the norms. -/
theorem sobolevSize_union_le (K L : Set M) (k : ℕ) (f : M → V) :
    sobolevSize e (K ∪ L) k f ≤ sobolevSize e K k f + sobolevSize e L k f := by
  induction k generalizing f with
  | zero =>
    refine (eLpNorm_mono_measure f (Measure.restrict_union_le K L)).trans ?_
    simp only [sobolevSize_zero, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top, lintegral_add_measure]
    exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
  | succ k ih =>
    refine (add_le_add (ih f) (Finset.sum_le_sum fun i _ => ih (frameDeriv e i f))).trans_eq ?_
    rw [Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

/-- Functions whose norms are bounded near each point of a compact set have bounded norms. -/
theorem exists_sobolevSize_le_of_nhds {κ : Type*} {K : Set M} (hK : IsCompact K) {k : ℕ}
    {f : κ → M → V} (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ n, sobolevSize e U k (f n) ≤ C) :
    ∃ C : ℝ≥0, ∀ n, sobolevSize e K k (f n) ≤ C := by
  refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ n, sobolevSize e S k (f n) ≤ C) ?_ ?_ ?_ ?_
  · exact ⟨0, fun n => by simp [sobolevSize_empty]⟩
  · exact fun S T hST ⟨C, hC⟩ => ⟨C, fun n => (sobolevSize_mono hST).trans (hC n)⟩
  · exact fun S T ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D, fun n =>
      (sobolevSize_union_le S T k (f n)).trans ((add_le_add (hC n) (hD n)).trans_eq (by simp))⟩
  · exact fun x hx => (h x hx).imp fun U hU => ⟨mem_nhdsWithin_of_mem_nhds hU.1, hU.2⟩

/-- Functions whose norms tend to zero near each point of a compact set have norms which tend to
zero. -/
theorem tendsto_sobolevSize_of_nhds {κ : Type*} {l : Filter κ} {K : Set M} (hK : IsCompact K)
    {k : ℕ} {f : κ → M → V}
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, Tendsto (fun n => sobolevSize e U k (f n)) l (𝓝 0)) :
    Tendsto (fun n => sobolevSize e K k (f n)) l (𝓝 0) := by
  refine hK.induction_on (p := fun S => Tendsto (fun n => sobolevSize e S k (f n)) l (𝓝 0))
    ?_ ?_ ?_ ?_
  · simpa only [sobolevSize_empty] using tendsto_const_nhds
  · exact fun S T hST hT => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
      (fun _ => zero_le) fun n => sobolevSize_mono hST
  · exact fun S T hS hT => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hS.add hT) (fun _ => zero_le) fun n => sobolevSize_union_le S T k (f n)
  · exact fun x hx => (h x hx).imp fun U hU => ⟨mem_nhdsWithin_of_mem_nhds hU.1, hU.2⟩

end Union

section Shift

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The shift of the time is smooth. -/
theorem contMDiff_comp_add (s : ℝ) {f : ℝ × Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f (p.1 + s, p.2) :=
  hf.comp (((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The derivatives along the frame of the cylinder commute with shifts of the time. -/
theorem frameDeriv_comp_add (s : ℝ) {f : ℝ × Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) (i : Fin 4) (p : ℝ × Y) :
    frameDeriv (cylinderFrame e) i (fun p : ℝ × Y => f (p.1 + s, p.2)) p =
      frameDeriv (cylinderFrame e) i f (p.1 + s, p.2) := by
  have h1 := (contMDiff_comp_add s hf).mdifferentiableAt (x := p) (by simp)
  have h2 := hf.mdifferentiableAt (x := (p.1 + s, p.2)) (by simp)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [PropertyP.frameDeriv_cylinderFrame_zero h1, PropertyP.frameDeriv_cylinderFrame_zero h2]
    exact deriv_comp_add_const (fun r => f (r, p.2)) s p.1
  · rw [PropertyP.frameDeriv_cylinderFrame_succ h1, PropertyP.frameDeriv_cylinderFrame_succ h2]

/-- **The norms do not change** when the time is shifted. -/
theorem sobolevSize_comp_add [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (s : ℝ) {K : Set (ℝ × Y)} (hK : MeasurableSet K) (k : ℕ)
    {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) :
    sobolevSize (cylinderFrame e) ((fun p : ℝ × Y => (p.1 + s, p.2)) ⁻¹' K) k
      (fun p => f (p.1 + s, p.2)) = sobolevSize (cylinderFrame e) K k f := by
  have := isLocallyFiniteMeasure_frameVolume he
  induction k generalizing f with
  | zero =>
    have h : MeasurePreserving (fun p : ℝ × Y => (p.1 + s, p.2)) (frameVolume (cylinderFrame e))
        (frameVolume (cylinderFrame e)) := by
      rw [frameVolume_cylinderFrame he]
      exact (measurePreserving_add_right volume s).prod (MeasurePreserving.id _)
    exact eLpNorm_comp_measurePreserving hf.continuous.aestronglyMeasurable (h.restrict_preimage hK)
  | succ k ih =>
    simp only [sobolevSize_succ, ih hf]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [← ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (isLocalFrameOn_cylinderFrame he) i) hf)]
    exact congrArg _ (funext fun p => frameDeriv_comp_add s hf i p)

end Shift

end FurtherProofs.MonopoleKnot
