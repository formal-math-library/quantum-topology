/-
Closed subspaces of twisted functions in the Lebesgue and Sobolev spaces of a framed manifold.
-/
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Spaces of twisted functions

A group `G` acts on `M` and, by linear maps `r g`, on `W`.  The classes of functions which have a
representative `f` with values in a closed subspace `W₀` and `f (g x) = r g (f x)` for all `x` form
a closed subspace of every Lebesgue space, for any measure on `M`.  The jets of class `L²_1` whose
values and derivatives are of this kind form a closed subspace of the Sobolev space of a framed
manifold.  For a measure which the countable group preserves it is enough that the conditions hold
almost everywhere.

## Main definitions

* `FurtherProofs.PropertyP.IsCarried r W₀ f`: the condition on functions.
* `FurtherProofs.PropertyP.twistedLp r W₀ p μ`: the subspace of the Lebesgue space.
* `FurtherProofs.PropertyP.twistedJets r V₀ he`: the subspace of the Sobolev space.
* `FurtherProofs.PropertyP.TwistedLp r W₀ p μ`, `FurtherProofs.PropertyP.TwistedJets r V₀ he`:
  both as normed spaces of their own, for operators between them.

## Main results

* `FurtherProofs.PropertyP.isClosed_twistedLp`, `FurtherProofs.PropertyP.isClosed_twistedJets`:
  they are closed.
* `FurtherProofs.PropertyP.mem_twistedLp_iff`: the conditions almost everywhere.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {M G W : Type*} [Group G] [MulAction G M] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The function has values in `W₀` and the group acts on its values by `r`. -/
structure IsCarried (r : G → W →L[ℝ] W) (W₀ : Submodule ℝ W) (f : M → W) : Prop where
  mem (x : M) : f x ∈ W₀
  smul (g : G) (x : M) : f (g • x) = r g (f x)

section Lp

variable {r : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} [MeasurableSpace M] {p : ℝ≥0∞} {μ : Measure M}

variable (r W₀ p μ) in
/-- **Twisted functions in a Lebesgue space**: the classes with a representative with values in
`W₀` which the group carries along by `r`. -/
def twistedLp : Submodule ℝ (Lp W p μ) where
  carrier := {f | ∃ f' : M → W, f =ᵐ[μ] f' ∧ IsCarried r W₀ f'}
  add_mem' := by
    rintro f h ⟨f', hf, hf'⟩ ⟨h', hh, hh'⟩
    exact ⟨fun x => f' x + h' x, (Lp.coeFn_add f h).trans (hf.add hh),
      fun x => W₀.add_mem (hf'.mem x) (hh'.mem x),
      fun g x => by rw [hf'.smul, hh'.smul, map_add]⟩
  zero_mem' := ⟨0, Lp.coeFn_zero W p μ, fun _ => W₀.zero_mem, fun g _ => (map_zero (r g)).symm⟩
  smul_mem' := by
    rintro c f ⟨f', hf, hf'⟩
    exact ⟨fun x => c • f' x, (Lp.coeFn_smul c f).trans (hf.const_smul c),
      fun x => W₀.smul_mem c (hf'.mem x), fun g x => by rw [hf'.smul, map_smul]⟩

omit [MeasurableSpace M] in
/-- The limit of a sequence of carried functions where they converge, zero elsewhere, is
carried. -/
private theorem isCarried_limit {f : ℕ → M → W} (hf : ∀ n, IsCarried r W₀ (f n))
    (hW : IsClosed (W₀ : Set W)) :
    ∃ f' : M → W, IsCarried r W₀ f' ∧
      ∀ x y, Tendsto (fun n => f n x) atTop (𝓝 y) → f' x = y := by
  classical
  set f' : M → W := fun x =>
    if h : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) then h.choose else 0 with hf'
  have key : ∀ x y, Tendsto (fun n => f n x) atTop (𝓝 y) → f' x = y := fun x y h => by
    have hex : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) := ⟨y, h⟩
    rw [hf']
    simp only [dif_pos hex]
    exact tendsto_nhds_unique hex.choose_spec h
  have hstep : ∀ (g : G) x y, Tendsto (fun n => f n x) atTop (𝓝 y) →
      Tendsto (fun n => f n (g • x)) atTop (𝓝 (r g y)) := fun g x y h => by
    simp only [(hf _).smul]
    exact ((r g).continuous.tendsto y).comp h
  refine ⟨f', ⟨fun x => ?_, fun g x => ?_⟩, key⟩
  · by_cases h : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y)
    · obtain ⟨y, hy⟩ := h
      rw [key x y hy]
      exact hW.mem_of_tendsto hy (Eventually.of_forall fun n => (hf n).mem x)
    · rw [hf']
      simp only [dif_neg h]
      exact W₀.zero_mem
  · by_cases h : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y)
    · obtain ⟨y, hy⟩ := h
      rw [key x y hy, key _ _ (hstep g x y hy)]
    · have h' : ¬∃ y, Tendsto (fun n => f n (g • x)) atTop (𝓝 y) := fun ⟨y, hy⟩ =>
        h ⟨r g⁻¹ y, by simpa using hstep g⁻¹ (g • x) y hy⟩
      rw [hf']
      simp only [dif_neg h, dif_neg h', map_zero]

/-- **The twisted functions form a closed subspace.** -/
theorem isClosed_twistedLp [Fact (1 ≤ p)] (hW : IsClosed (W₀ : Set W)) :
    IsClosed (twistedLp r W₀ p μ : Set (Lp W p μ)) := by
  refine IsSeqClosed.isClosed fun f f₀ hf hlim => ?_
  choose f' hff' hf' using hf
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  obtain ⟨h, hh, hlim'⟩ := isCarried_limit (fun n => hf' (φ n)) hW
  refine ⟨h, ?_, hh⟩
  filter_upwards [hφ, ae_all_iff.2 hff'] with x hx hx'
  exact (hlim' x _ (by simpa only [hx'] using hx)).symm

/-- For a measure which the countable group preserves, up to null sets, the conditions need only
hold almost everywhere. -/
theorem mem_twistedLp_iff [Countable G]
    (hμ : ∀ g : G, Measure.QuasiMeasurePreserving (fun x : M => g • x) μ μ) {f : Lp W p μ} :
    f ∈ twistedLp r W₀ p μ ↔
      (∀ᵐ x ∂μ, f x ∈ W₀) ∧ ∀ g : G, ∀ᵐ x ∂μ, f (g • x) = r g (f x) := by
  classical
  refine ⟨fun ⟨f', hff', hf'⟩ => ⟨?_, fun g => ?_⟩, fun ⟨h0, h1⟩ => ?_⟩
  · filter_upwards [hff'] with x hx
    rw [hx]
    exact hf'.mem x
  · filter_upwards [hff', (hμ g).ae_eq_comp hff'] with x hx hx'
    rw [Function.comp_apply, Function.comp_apply] at hx'
    rw [hx, hx', hf'.smul]
  -- the points all whose translates are good
  set S : Set M := {x | ∀ h : G, f (h • x) ∈ W₀ ∧ ∀ g : G, f (g • h • x) = r g (f (h • x))}
  have hS : ∀ᵐ x ∂μ, x ∈ S := by
    refine ae_all_iff.2 fun h => ?_
    have hh : ∀ᵐ x ∂μ, f x ∈ W₀ ∧ ∀ g : G, f (g • x) = r g (f x) := h0.and (ae_all_iff.2 h1)
    exact (hμ h).ae hh
  have hSg : ∀ (g : G) x, g • x ∈ S ↔ x ∈ S := fun g x => by
    refine ⟨fun hx h => ?_, fun hx h => ?_⟩
    · have := hx (h * g⁻¹)
      rwa [smul_smul, inv_mul_cancel_right] at this
    · have := hx (h * g)
      rwa [← smul_smul] at this
  refine ⟨S.indicator f, ?_, fun x => ?_, fun g x => ?_⟩
  · filter_upwards [hS] with x hx
    rw [indicator_of_mem hx]
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      simpa using (hx 1).1
    · rw [indicator_of_notMem hx]
      exact W₀.zero_mem
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem ((hSg g x).2 hx)]
      simpa using (hx 1).2 g
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hSg g x).1 hx), map_zero]

variable (r W₀ p μ) in
/-- The twisted functions in a Lebesgue space as a normed space. -/
def TwistedLp : Type _ := ↥(twistedLp r W₀ p μ)

instance [Fact (1 ≤ p)] : NormedAddCommGroup (TwistedLp r W₀ p μ) :=
  inferInstanceAs (NormedAddCommGroup ↥(twistedLp r W₀ p μ))

instance [Fact (1 ≤ p)] : NormedSpace ℝ (TwistedLp r W₀ p μ) :=
  inferInstanceAs (NormedSpace ℝ ↥(twistedLp r W₀ p μ))

instance [Fact (1 ≤ p)] [FiniteDimensional ℝ W] : CompleteSpace (TwistedLp r W₀ p μ) :=
  have := FiniteDimensional.complete ℝ W
  (isClosed_twistedLp (Submodule.closed_of_finiteDimensional W₀)).completeSpace_coe

end Lp

section Jets

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The action on values and derivatives. -/
def jetAction (r : G → V →L[ℝ] V) (g : G) : V × (ι → V) →L[ℝ] V × (ι → V) :=
  (r g).prodMap (ContinuousLinearMap.pi fun i => (r g).comp (ContinuousLinearMap.proj i))

omit [Group G] in
@[simp] theorem jetAction_apply (r : G → V →L[ℝ] V) (g : G) (v : V × (ι → V)) :
    jetAction r g v = (r g v.1, fun i => r g (v.2 i)) := rfl

/-- The jets with all components in a subspace. -/
def jetSubspace (ι : Type*) (V₀ : Submodule ℝ V) : Submodule ℝ (V × (ι → V)) :=
  V₀.prod (Submodule.pi univ fun _ => V₀)

theorem mem_jetSubspace {V₀ : Submodule ℝ V} {v : V × (ι → V)} :
    v ∈ jetSubspace ι V₀ ↔ v.1 ∈ V₀ ∧ ∀ i, v.2 i ∈ V₀ := by
  simp [jetSubspace, Submodule.mem_prod, Submodule.mem_pi]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι] [CompleteSpace V]
  {e : ι → (x : M) → TangentSpace I x} {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}

variable (r V₀) in
/-- **Twisted functions of class `L²_1`**: the jets whose values and derivatives lie in `V₀` and
are carried along by `r`. -/
def twistedJets (he : IsLocalFrameOn I E ∞ e univ) : Submodule ℝ (frameSobolevJets V he) :=
  (twistedLp (jetAction r) (jetSubspace ι V₀) 2 (frameVolume e)).comap
    (frameSobolevJets V he).subtype

instance (he : IsLocalFrameOn I E ∞ e univ) : NormedAddCommGroup ↥(twistedJets r V₀ he) :=
  Submodule.normedAddCommGroup _

instance (he : IsLocalFrameOn I E ∞ e univ) : NormedSpace ℝ ↥(twistedJets r V₀ he) :=
  Submodule.normedSpace _

theorem isClosed_twistedJets (he : IsLocalFrameOn I E ∞ e univ) (hV : IsClosed (V₀ : Set V)) :
    IsClosed (twistedJets r V₀ he : Set (frameSobolevJets V he)) := by
  refine (isClosed_twistedLp ?_).preimage continuous_subtype_val
  have h : (jetSubspace ι V₀ : Set (V × (ι → V))) =
      (fun v => v.1) ⁻¹' V₀ ∩ ⋂ i, (fun v => v.2 i) ⁻¹' V₀ := by
    ext v
    simp [mem_jetSubspace]
  rw [h]
  exact (hV.preimage continuous_fst).inter
    (isClosed_iInter fun i => hV.preimage ((continuous_apply i).comp continuous_snd))

variable (r V₀) in
/-- The twisted functions of class `L²_1` as a normed space. -/
def TwistedJets (he : IsLocalFrameOn I E ∞ e univ) : Type _ := ↥(twistedJets r V₀ he)

instance (he : IsLocalFrameOn I E ∞ e univ) : NormedAddCommGroup (TwistedJets r V₀ he) :=
  inferInstanceAs (NormedAddCommGroup ↥(twistedJets r V₀ he))

instance (he : IsLocalFrameOn I E ∞ e univ) : NormedSpace ℝ (TwistedJets r V₀ he) :=
  inferInstanceAs (NormedSpace ℝ ↥(twistedJets r V₀ he))

end Jets

section Complete

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι] [T2Space M] [SigmaCompactSpace M]
  {e : ι → (x : M) → TangentSpace I x} {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}

instance (he : IsLocalFrameOn I E ∞ e univ) : CompleteSpace (TwistedJets r V₀ he) :=
  have := completeSpace_frameSobolevJets (V := V) he
  (isClosed_twistedJets he (Submodule.closed_of_finiteDimensional V₀)).completeSpace_coe

end Complete

end FurtherProofs.PropertyP
