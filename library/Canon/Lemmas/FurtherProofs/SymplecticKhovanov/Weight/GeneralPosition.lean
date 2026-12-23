/-
General position on a submanifold.
-/
import Canon.Lemmas.Skein.TwoCores.Generic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Motions

/-!
# General position on a submanifold

## Main results

* `SymplecticKhovanov.exists_motion_disjoint`: a compact set of dimension one in a submanifold of
  dimension `d` is moved off a closed set of dimension less than `d - 1`.
-/

open Set Filter Function Module Topology HigherBord
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V G S W : Set E} {d k : ℕ} {ι κ : Type*} [Countable ι] [Countable κ]

/-- Translations in a chart. -/
theorem exists_translation {x : E} (C : GraphChart d V x) {O : Set E} (hO : O ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, IsClosed U ∧ ∃ τ τ' : EuclideanSpace ℝ (Fin d) → E → E,
      (∀ᶠ v in 𝓝 0, IsMotion V O (τ v) (τ' v)) ∧ Continuous (fun z : _ × E => τ z.1 z.2) ∧
        (∀ y, τ 0 y = y) ∧ (∀ v, ∀ y ∈ U ∩ V, C.proj (τ v y - y) = v) ∧
          ∀ y ∈ U ∩ V, τ (C.proj (y - x)) x = y := by
  obtain ⟨b, hb⟩ := exists_chartBump C hO
  have h1 := eventually_isMotion C (w := fun z : EuclideanSpace ℝ (Fin d) × _ => z.1) hb
    contDiff_fst fun u => rfl
  choose! τ' hτ' using fun (v : EuclideanSpace ℝ (Fin d))
    (hv : ∃ h', IsMotion V O (chartMove C b fun _ => v) h') => hv
  refine ⟨Metric.closedBall x b.rIn, Metric.closedBall_mem_nhds x b.rIn_pos,
    Metric.isClosed_closedBall, fun v => chartMove C b fun _ => v, τ',
    h1.mono fun v hv => hτ' v hv, ?_, fun y => ?_, fun v y hy => ?_, fun y hy => ?_⟩
  · have h2 : Continuous fun z : EuclideanSpace ℝ (Fin d) × E => b z.2 :=
      b.continuous.comp continuous_snd
    have h3 := C.contDiff_param.continuous
    have h4 : Continuous fun z : EuclideanSpace ℝ (Fin d) × E => C.proj (z.2 - x) :=
      C.proj.continuous.comp (continuous_snd.sub continuous_const)
    exact continuous_snd.add ((h3.comp (h4.add (h2.smul continuous_fst))).sub (h3.comp h4))
  · change chartMove C b (fun _ => 0) y = y
    rw [chartMove, smul_zero, add_zero, sub_self, add_zero]
  · have h2 := hb y (Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le hy.1)
    obtain ⟨h3, h4⟩ := C.param_proj hy.2 h2.2.1
    have h5 : chartMove C b (fun _ => v) y = C.param (C.proj (y - x) + v) := by
      conv_lhs => rw [← h4]
      rw [chartMove_param, h4, b.one_of_mem_closedBall hy.1, one_smul]
    change C.proj (chartMove C b (fun _ => v) y - y) = v
    rw [h5, ← sub_sub_sub_cancel_right _ y x, map_sub, C.proj_param, add_sub_cancel_left]
  · have h2 := hb y (Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le hy.1)
    change chartMove C b (fun _ => C.proj (y - x)) x = y
    have h3 : chartMove C b (fun _ => C.proj (y - x)) (C.param 0) = C.param (C.proj (y - x)) := by
      rw [chartMove_param, C.param_zero, b.one_of_mem_closedBall
        (Metric.mem_closedBall_self b.rIn_pos.le), one_smul, zero_add]
    rw [C.param_zero] at h3
    exact h3.trans (C.param_proj hy.2 h2.2.1).2

/-- **General position.** A compact set on countably many curves is moved off a closed set on
countably many discs of dimension less than `d - 1`. -/
theorem exists_motion_disjoint (hV : IsSubmanifold d V) (hGV : G ⊆ V) (hG : IsCompact G)
    (hW : IsOpen W) (hGW : G ⊆ W) {γ : ι → ℝ → E} (hγ : ∀ j, ContDiff ℝ 1 (γ j))
    (hGγ : G ⊆ ⋃ j, range (γ j)) (hS : IsClosed S) {σ : κ → EuclideanSpace ℝ (Fin k) → E}
    (hσ : ∀ j, ContDiff ℝ 1 (σ j)) (hSσ : S ∩ V ⊆ ⋃ j, range (σ j)) (hk : k + 1 < d) :
    ∃ h h', IsMotion V univ h h' ∧ MapsTo h G (W \ S) := by
  let p : Set E → Prop := fun A => ∀ h₀ h₀', IsMotion V univ h₀ h₀' → MapsTo h₀ G W → ∀ C ⊆ G,
    IsCompact C → MapsTo h₀ C Sᶜ → ∃ h₁ h₁', IsMotion V univ h₁ h₁' ∧ MapsTo h₁ G W ∧
      MapsTo h₁ (C ∪ closure A ∩ G) Sᶜ
  suffices hp : p G by
    obtain ⟨h, h', hh, h1, h2⟩ := hp id id (isMotion_id.mono (empty_subset _)) hGW ∅
      (empty_subset G) isCompact_empty (mapsTo_empty _ _)
    exact ⟨h, h', hh, fun y hy => ⟨h1 hy, h2 (.inr ⟨subset_closure hy, hy⟩)⟩⟩
  refine hG.induction_on (p := p) ?_ ?_ ?_ ?_
  · exact fun h₀ h₀' hh hW C _ _ hC => ⟨h₀, h₀', hh, hW, by simpa using hC⟩
  · intro A B hAB hB h₀ h₀' hh hW C hCG hCc hC
    obtain ⟨h₁, h₁', h1, h2, h3⟩ := hB h₀ h₀' hh hW C hCG hCc hC
    exact ⟨h₁, h₁', h1, h2, h3.mono_left (by gcongr)⟩
  · intro A B hA hB h₀ h₀' hh hW C hCG hCc hC
    obtain ⟨h₁, h₁', h1, h2, h3⟩ := hA h₀ h₀' hh hW C hCG hCc hC
    obtain ⟨h₂, h₂', h4, h5, h6⟩ := hB h₁ h₁' h1 h2 (C ∪ closure A ∩ G)
      (union_subset hCG inter_subset_right) (hCc.union (hG.inter_left isClosed_closure)) h3
    refine ⟨h₂, h₂', h4, h5, h6.mono_left ?_⟩
    rw [closure_union, union_inter_distrib_right, union_assoc]
  · intro x hx
    obtain ⟨C⟩ := hV.exists_graphChart (hGV hx)
    obtain ⟨U, hU, hUc, τ, τ', hτ, hτc, hτ0, hτU, -⟩ := exists_translation C univ_mem
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, fun h₀ h₀' hh hW' L hLG hLc hL => ?_⟩
    have h1 : ∀ {A B : Set E}, IsCompact A → IsOpen B → MapsTo h₀ A B →
        ∀ᶠ v in 𝓝 0, ∀ y ∈ A, h₀ (τ v y) ∈ B := fun hA hB hAB => by
      refine hA.eventually_forall_of_forall_eventually fun y hy => ?_
      refine (hh.contDiff.continuous.comp hτc).continuousAt.preimage_mem_nhds (hB.mem_nhds ?_)
      change h₀ (τ 0 y) ∈ _
      rw [hτ0]
      exact hAB hy
    have h2 := Skein.dense_compl_iUnion_image_of_contDiffOn (P := ℝ × EuclideanSpace ℝ (Fin k))
      (F := EuclideanSpace ℝ (Fin d)) (ι := ι × κ)
      (f := fun j z => C.proj (h₀' (σ j.2 z.2) - γ j.1 z.1)) (D := fun _ => univ)
      (fun _ => isOpen_univ) (fun j => (C.proj.contDiff.comp
        (((hh.contDiff_inv.of_le (by simp)).comp ((hσ j.2).comp contDiff_snd)).sub
          ((hγ j.1).comp contDiff_fst))).contDiffOn)
      (by simpa [add_comm] using hk)
    obtain ⟨v, hv, ⟨hv1, hv2⟩, hv3⟩ := h2.inter_nhds_nonempty (x := 0)
      ((hτ.and (h1 hG hW hW')).and (h1 hLc hS.isOpen_compl hL))
    refine ⟨h₀ ∘ τ v, τ' v ∘ h₀', (hh.comp hv1).mono (subset_univ _), hv2, ?_⟩
    rintro y (hy | ⟨hyU, hyG⟩) hyS
    · exact hv3 y hy hyS
    · rw [hUc.closure_eq] at hyU
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 (hSσ ⟨hyS, hh.mapsTo (hv1.mapsTo (hGV hyG))⟩)
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hGγ hyG)
      refine hv (mem_iUnion.2 ⟨(i, j), (s, z), mem_univ _, ?_⟩)
      change C.proj (h₀' (σ j z) - γ i s) = v
      rw [hz, hs, comp_apply, hh.leftInverse]
      exact hτU v y ⟨hyU, hGV hyG⟩

end SymplecticKhovanov
