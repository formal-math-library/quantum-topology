/-
Limits of the gradients of slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceMean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.RoughTerms

/-!
# Limits of the gradients of slice terms

If connections on a closed three-manifold converge in `L²`, so do the gradients of a slice term at
them.  The limit has as many derivatives as the limit of the connections.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.eLpNorm_toFun_sub_le`: the gradient varies in `L²` at
  most as much as the connection.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_convergesInMean`: the limit.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)

/-- The gradient varies in `L²` at most as much as the connection. -/
theorem eLpNorm_toFun_sub_le {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) (hB : F.IsConnection B) :
    eLpNorm (S.toFun A - S.toFun B) 2 T.volume ≤
      S.majorant.bound * eLpNorm (A - B) 2 T.volume := by
  have hs : F.IsConnection (A - B) := hA.sub hB
  refine le_trans (eLpNorm_mono_enorm fun x => ?_) ((S.majorant.eLpNorm_le
    (f := fun y => ‖(A - B) y‖ₑ) hs.1.stronglyMeasurable.enorm one_le_two).trans_eq
      (by rw [eLpNorm_enorm]))
  have h1 := enorm_toFun_add_sub_le (S := S) hB hs x
  rwa [add_sub_cancel] at h1

/-- **Limits of the gradients** at connections which converge in `L²`. -/
theorem exists_convergesInMean [I.Boundaryless] [T2Space N] [CompactSpace N] [Nonempty N]
    {A : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : ∀ n, F.IsConnection (A n))
    {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : ConvergesInMean 2 T.volume A a) :
    ∃ k, ConvergesInMean 2 T.volume (fun n => S.toFun (A n)) k ∧ ∀ m,
      F.cylinder.forms.MemLoc m (fun p : ℝ × N => headForm 3 ℍ[ℝ] (a p.2)) →
        F.cylinder.values.MemLoc m fun p : ℝ × N => headForm 3 ℍ[ℝ] (k p.2) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hE : finrank ℝ (ℝ × E) = 4 := by
    have h1 : finrank ℝ E = 3 := (finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt
      (T.mem_source_index (Classical.arbitrary N)))).trans (Fintype.card_fin 3)
    rw [finrank_prod, finrank_self, h1]
  have hm (n : ℕ) : MemLp (S.toFun (A n)) 2 T.volume := by
    have h1 := (S.isConnection (hA n)).1.memLp_restrict 2 (isCompact_univ (X := N))
    rwa [Measure.restrict_univ] at h1
  obtain ⟨k, hk, hk'⟩ := PropertyP.exists_tendsto_of_cauchy (w := fun n => S.toFun (A n))
    (μ := T.volume) hm (by
      have h1 := ENNReal.Tendsto.const_mul (a := S.majorant.bound)
        ((h.2.2.comp tendsto_fst).add (h.2.2.comp tendsto_snd)) (Or.inr ENNReal.coe_ne_top)
      rw [prod_atTop_atTop_eq, add_zero, mul_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun p => (S.eLpNorm_toFun_sub_le (hA _) (hA _)).trans (mul_le_mul' le_rfl ?_)
      have h3 (n : ℕ) := ((h.1 n).sub h.2.1).1
      rw [← sub_sub_sub_cancel_right (A p.1) (A p.2) a]
      exact eLpNorm_sub_le (h3 _) (h3 _) one_le_two)
  have hk : ConvergesInMean 2 T.volume (fun n => S.toFun (A n)) k := ⟨hm, hk, hk'⟩
  refine ⟨k, hk, fun m => ?_⟩
  set L := (headForm 3 ℍ[ℝ]).toContinuousLinearMap
  have h1 : ConvergesInMean 2 T.volume (fun n x => headForm 3 ℍ[ℝ] (A n x))
      fun x => headForm 3 ℍ[ℝ] (a x) := h.clm L
  have h2 : ConvergesInMean 2 T.volume (fun n x => headForm 3 ℍ[ℝ] (S.toFun (A n) x))
      fun x => headForm 3 ℍ[ℝ] (k x) := hk.clm L
  have h3 : (S.perturbation (fun _ => 1) contDiff_const fun m => ⟨1, fun t => by
      rw [iteratedDeriv_const]
      split_ifs <;> simp⟩).IsTerm (fun p : ℝ × N => headForm 3 ℍ[ℝ] (a p.2))
        fun p : ℝ × N => headForm 3 ℍ[ℝ] (k p.2) := by
    refine ⟨fun n p => headForm 3 ℍ[ℝ] (A n p.2), fun n => (hA n).path.isConnection_pathForm,
      convergesLocally_comp_snd T h1, ?_⟩
    refine fun K hK => (convergesLocally_comp_snd T h2 K hK).congr
      (fun n => ae_of_all _ fun p => ?_) (ae_eq_refl _)
    rw [perturbation_toFun, one_smul]
    rfl
  exact h3.memLoc hE

end FurtherProofs.InstantonKnot.SliceTerm
