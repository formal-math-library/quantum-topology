/-
Lower bounds of dimensions for ends in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed

/-!
# Dimensions for ends in another order

The ends of a four-orbifold are listed in another way.  The lower bounds of the dimensions of
solutions stay the same, also for solutions which break.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.hasDimensionsAlong`: lower bounds of
  dimensions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.isComplete`: complete families.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.isAlmostComplete`: almost complete
  families.
-/

open Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type*} [Finite κ]
  [Finite κ'] {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ}

namespace IsReindexed

variable (h : W'.IsReindexed W e)
include h

/-- **Lower bounds of indices** do not depend on the order of the ends. -/
theorem hasIndicesFrom {ι : Type*} {l : Filter ι} {P : ι → Family F Unit} {m : ℝ}
    (hP : HasIndicesFrom l (fun _ => W) P m) : HasIndicesFrom l (fun _ => W') P m := by
  refine h.elim (motive := fun W' => HasIndicesFrom l (fun _ => W') P m) ?_
  have h1 (t : κ → ℝ) : (W.comp e).before (fun k => t (e k)) = W.before t :=
    congrArg _ (e.surjective.iUnion_comp fun k => (W.endAt k).map '' {p | t k < ε k * p.1})
  have h2 (A : M → FormSpace) (t : κ → ℝ) :
      (W.comp e).chargeBefore A (fun k => t (e k)) = W.chargeBefore A t :=
    congrArg (fun U => (Real.pi ^ 2)⁻¹ * ∫ x in U, F.chargeDensity A x ∂T.volume) (h1 t)
  obtain ⟨C, hC, h3⟩ := hP.exists_energy_le
  refine ⟨⟨C, hC, h3.mono fun i h3 A hA t ht h0 => ?_⟩, .of_forall fun δ => ⟨_, fun _ => le_rfl⟩,
    fun {A t u} hA hq c hc δ hδ => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ s : κ → ℝ, t = fun k => s (e k) := ⟨t ∘ e.symm, by simp⟩
    rw [h1] at h0 ⊢
    rw [h2]
    exact h3 A hA t (e.surjective.forall.2 ht) h0
  · obtain ⟨t, rfl⟩ : ∃ s : κ → ι → ℝ, t = fun k => s (e k) := ⟨t ∘ e.symm, by simp⟩
    obtain ⟨u, rfl⟩ : ∃ v : ∀ k, (N k).CriticalClass, u = fun k => v (e k) :=
      ⟨e.piCongrLeft (fun k => (N k).CriticalClass) u, funext fun k =>
        (e.piCongrLeft_apply_apply (fun k => (N k).CriticalClass) u k).symm⟩
    have h4 (i : ι) := h2 (A i) (t · i)
    simp only [h4] at hq ⊢
    refine hP.le ⟨e.surjective.forall.2 hA.tendsto, hA.isConnection, fun r => ?_,
      e.surjective.forall.2 hA.isCalmAt⟩ hq (c := fun i x => c i fun k => x (e k))
        (fun i x B R D hB hb hD hx => hc i hB hb hD fun k => hx (e k)) δ hδ
    exact (hA.equation_eq_zero r).mono fun i h5 x hx => h5 x ((h1 fun k => t k i + r).superset hx)

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- **Lower bounds of dimensions** do not depend on the order of the ends. -/
theorem hasDimensionsAlong {ℱ : Filter Λ} {n : ℤ} (hP : P.HasDimensionsAlong W ℱ n) :
    P.HasDimensionsAlong W' ℱ n :=
  fun _ l _ hz => h.hasIndicesFrom (hP l hz)

/-- **Complete families** for one order of the ends are complete for each order. -/
theorem isComplete (hP : P.IsComplete W) : P.IsComplete W' :=
  ⟨fun x => h.withLimits_eq (h.heq_limits x) ▸ hP.isRegularTo (h.limits x),
    h.hasDimensionsAlong hP.hasDimensionsAlong⟩

/-- **Almost complete families** for one order of the ends are almost complete for each order. -/
theorem isAlmostComplete (hP : P.IsAlmostComplete W) : P.IsAlmostComplete W' :=
  ⟨fun x => h.withLimits_eq (h.heq_limits x) ▸ hP.isRegularTo (h.limits x),
    h.hasDimensionsAlong hP.hasDimensionsAlong⟩

end IsReindexed

end FurtherProofs.Orbifold.QuaternionBundle.Ends
