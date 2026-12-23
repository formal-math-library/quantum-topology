/-
Spaces of solutions with charts, and generic parameters.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ParameterOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Generic parameters for solutions with charts

The solutions of an equation with a gauge group form a space without a linear structure.  Near each
solution the others are, up to equivalence, the small zeros of a smooth map between Banach spaces.
For generic parameters all solutions are regular at which the equation together with the parameters
is regular.

## Main definitions

* `FurtherProofs.InstantonKnot.IsOntoOver L V`: the linear map `L` is onto if the parameters vary
  in `V`.
* `FurtherProofs.InstantonKnot.HasCharts k π L`: a space of solutions with charts of class
  `C^(k + 1)`.

## Main results

* `FurtherProofs.InstantonKnot.HasCharts.eventually_isOntoOver`: regular solutions form an open
  set.
* `FurtherProofs.InstantonKnot.HasCharts.exists_isGδ`: generic parameters.
* `FurtherProofs.InstantonKnot.HasCharts.exists_small`: small regular parameters.
* `FurtherProofs.InstantonKnot.exists_finset_subset`: finitely many terms.
-/

open Set Filter Function Module
open scoped ContDiff Topology

namespace FurtherProofs.InstantonKnot

variable {S P X Y W : Type*} [TopologicalSpace S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The linear map `L` is onto if the parameters vary in `V`. -/
def IsOntoOver (L : P × X →L[ℝ] Y) (V : Submodule ℝ P) : Prop := ∀ y, ∃ p ∈ V, ∃ x, L (p, x) = y

theorem isOntoOver_top {L : P × X →L[ℝ] Y} : IsOntoOver L ⊤ ↔ Surjective L :=
  ⟨fun h y => let ⟨p, _, x, hx⟩ := h y; ⟨(p, x), hx⟩,
    fun h y => let ⟨x, hx⟩ := h y; ⟨x.1, trivial, x.2, hx⟩⟩

/-- Finitely many parameters suffice. -/
theorem IsOntoOver.exists_finiteDimensional {L : P × X →L[ℝ] Y} {V : Submodule ℝ P}
    (hV : IsOntoOver L V) (hL : (L ∘L .inr ℝ P X).IsFredholm) :
    ∃ V' ≤ V, FiniteDimensional ℝ V' ∧ IsOntoOver L V' := by
  set R := (L ∘L .inr ℝ P X).range
  have : FiniteDimensional ℝ (Y ⧸ R) := hL.finite_coker
  let φ : V →ₗ[ℝ] Y ⧸ R := R.mkQ ∘ₗ L.toLinearMap ∘ₗ LinearMap.inl ℝ P X ∘ₗ V.subtype
  have h1 (p : V) (y : Y) (h : φ p = R.mkQ y) : ∃ x, L (p, x) = y := by
    obtain ⟨x, hx⟩ := (Submodule.Quotient.eq R).1 h
    refine ⟨-x, ?_⟩
    have h2 : L ((p : P), -x) = L (p, 0) - L (0, x) := by rw [← map_sub]; simp
    rw [h2]
    exact (congrArg (L (p, 0) - ·) hx).trans (sub_sub_cancel _ _)
  have h2 : Surjective φ := fun y => by
    obtain ⟨y, rfl⟩ := R.mkQ_surjective y
    obtain ⟨p, hp, x, hx⟩ := hV y
    refine ⟨⟨p, hp⟩, (Submodule.Quotient.eq R).2 ⟨-x, ?_⟩⟩
    have h3 : L (0, -x) = L (p, 0) - L (p, x) := by rw [← map_sub]; simp
    exact h3.trans (by rw [hx]; rfl)
  obtain ⟨σ, hσ⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h2)
  refine ⟨σ.range.map V.subtype, Submodule.map_subtype_le _ _, inferInstance, fun y => ?_⟩
  obtain ⟨x, hx⟩ := h1 (σ (R.mkQ y)) y (LinearMap.congr_fun hσ _)
  exact ⟨_, ⟨_, ⟨_, rfl⟩, rfl⟩, x, hx⟩

/-- **A space of solutions with charts of class `C^(k + 1)`.**  The solution `s` has the parameter
`π s` and the linearised equation `L s`, which is Fredholm for fixed parameters.  Near `s` the
solutions are, up to equivalence, small zeros of a map with the derivative `L s`, and a solution is
regular if the map is regular at the zero. -/
structure HasCharts (k : ℕ) (π : S → P) (L : S → P × X →L[ℝ] Y) : Prop where
  continuous : Continuous π
  isFredholm (s : S) : (L s ∘L .inr ℝ P X).IsFredholm
  exists_chart (s : S) : ∃ F : P × X → Y, ContDiffAt ℝ (k + 1) F (π s, 0) ∧ F (π s, 0) = 0 ∧
    fderiv ℝ F (π s, 0) = L s ∧ ∀ N ∈ 𝓝 (0 : X), ∀ᶠ s' in 𝓝 s, ∃ x ∈ N, F (π s', x) = 0 ∧
      ∀ V, IsOntoOver (fderiv ℝ F (π s', x)) V → IsOntoOver (L s') V

namespace HasCharts

variable [CompleteSpace X] [CompleteSpace Y] {k : ℕ} {π : S → P} {L : S → P × X →L[ℝ] Y}
  (h : HasCharts k π L)
include h

/-- **Regular solutions form an open set.** -/
theorem eventually_isOntoOver {s : S} {V : Submodule ℝ P} (hs : IsOntoOver (L s) V) :
    ∀ᶠ s' in 𝓝 s, IsOntoOver (L s') V := by
  obtain ⟨V', hV', _, hs⟩ := hs.exists_finiteDimensional (h.isFredholm s)
  obtain ⟨F, hF, -, hFL, hnear⟩ := h.exists_chart s
  set ι : V' × X →L[ℝ] P × X := V'.subtypeL.prodMap (.id ℝ X)
  have : CompleteSpace V' := FiniteDimensional.complete ℝ V'
  have h1 : Surjective (L s ∘L ι) := fun y =>
    let ⟨p, hp, x, hx⟩ := hs y
    ⟨(⟨p, hp⟩, x), hx⟩
  have h2 := PropertyP.eventually_surjective_of_isFredholm h1 (h.isFredholm s)
  have h3 : ContinuousAt (fun z => fderiv ℝ F z ∘L ι) (π s, 0) :=
    ((hF.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  rw [← hFL] at h2
  have h4 := h3.eventually h2
  rw [nhds_prod_eq] at h4
  obtain ⟨N₁, hN₁, N₂, hN₂, h5⟩ := mem_prod_iff.1 h4
  filter_upwards [h.continuous.continuousAt.preimage_mem_nhds hN₁, hnear N₂ hN₂] with s' hs' hx
  obtain ⟨x, hx, -, hx'⟩ := hx
  refine hx' V fun y => ?_
  obtain ⟨⟨p, v⟩, hp⟩ := h5 (mk_mem_prod hs' hx) y
  exact ⟨p, hV' p.2, v, hp⟩

variable [SecondCountableTopology S] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {q : P →L[ℝ] W} (hq : q.HasRightInverse) [FiniteDimensional ℝ q.ker]
include hq

/-- **Generic parameters.**  For a dense `G_δ` of values of `q`, each solution at which the equation
together with all parameters is regular is regular with the parameters in the kernel of `q`. -/
theorem exists_isGδ : ∃ G : Set W, IsGδ G ∧ Dense G ∧ ∀ s, q (π s) ∈ G → Surjective (L s) →
    (L s ∘L .inr ℝ P X).toLinearMap.index + finrank ℝ q.ker ≤ k → IsOntoOver (L s) q.ker := by
  have : CompleteSpace q.ker := FiniteDimensional.complete ℝ _
  set σ := hq.rightInverse
  have hσ (w : W) : q (σ w) = w := hq.rightInverse_rightInverse w
  set a : q.ker × X →L[ℝ] P × X := q.ker.subtypeL.prodMap (.id ℝ X)
  set C : Set S := {s | Surjective (L s) ∧
    (L s ∘L .inr ℝ P X).toLinearMap.index + finrank ℝ q.ker ≤ k ∧ ¬ IsOntoOver (L s) q.ker}
  suffices h' : ∀ s ∈ C, ∃ (U : Set ((q.ker × X) × W)) (F : (q.ker × X) × W → Y),
      IsOpen U ∧ ContDiffOn ℝ (k + 1 : ℕ) F U ∧ (0, q (π s)) ∈ U ∧ F (0, q (π s)) = 0 ∧
      Surjective (fderiv ℝ F (0, q (π s))) ∧
      ((fderiv ℝ F (0, q (π s))).comp (.inl ℝ (q.ker × X) W)).IsFredholm ∧
      ((fderiv ℝ F (0, q (π s))).comp (.inl ℝ (q.ker × X) W)).toLinearMap.index < (k + 1 : ℕ) ∧
      ∀ N ∈ 𝓝 (0 : q.ker × X), ∀ᶠ s' in 𝓝 s, s' ∈ C → ∃ x ∈ N, F (x, q (π s')) = 0 ∧
        ¬ Surjective ((fderiv ℝ F (x, q (π s'))).comp (.inl ℝ (q.ker × X) W)) by
    obtain ⟨G, hG, hGd, hG'⟩ := PropertyP.exists_isGδ_regular_parameters (Nat.le_add_left 1 k)
      (q.continuous.comp h.continuous) h'
    exact ⟨G, hG, hGd, fun s hs hL hi => by_contra fun hn => hG' s hs ⟨hL, hi, hn⟩⟩
  rintro s ⟨hs, hi, -⟩
  obtain ⟨F, hF, hF0, hFL, hnear⟩ := h.exists_chart s
  obtain ⟨U, hU, hsU, hFU⟩ := hF.contDiffWithinAt.contDiffOn' (m := (k + 1 : ℕ)) le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at hFU
  -- the chart in terms of the values of `q` and of the other variables
  set τ : (q.ker × X) × W →L[ℝ] P × X :=
    (q.ker.subtypeL ∘L .fst ℝ _ X ∘L .fst ℝ _ W + σ ∘L .snd ℝ _ W).prod (.snd ℝ _ X ∘L .fst ℝ _ W)
  set φ : (q.ker × X) × W → P × X := fun z => τ z + (π s - σ (q (π s)), 0)
  have hφ (z) : HasFDerivAt φ τ z := τ.hasFDerivAt.add_const _
  have hφU : IsOpen (φ ⁻¹' U) := hU.preimage (τ.continuous.add continuous_const)
  have hd (z) (hz : φ z ∈ U) : fderiv ℝ (F ∘ φ) z = fderiv ℝ F (φ z) ∘L τ :=
    (((hFU.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      (hφ z)).fderiv
  have h0 : φ (0, q (π s)) = (π s, 0) := by simp [φ, τ]
  have hi' := PropertyP.isFredholm_of_comp_inr (L := L s ∘L a) (h.isFredholm s)
  have hτa : τ ∘L .inl ℝ (q.ker × X) W = a := by
    ext x <;> simp [τ, a]
  refine ⟨φ ⁻¹' U, F ∘ φ, hφU, hFU.comp (τ.contDiff.add contDiff_const).contDiffOn fun _ hz => hz,
    by rwa [mem_preimage, h0], by rwa [comp_apply, h0], ?_, ?_, ?_, fun N hN => ?_⟩
  · rw [hd _ (by rwa [h0]), h0, hFL]
    refine hs.comp fun z => ⟨((⟨z.1 - σ (q z.1), ?_⟩, z.2), q z.1), ?_⟩
    · simp [hσ]
    · simp [τ]
  · rw [hd _ (by rwa [h0]), h0, hFL, ContinuousLinearMap.comp_assoc, hτa]
    exact hi'.1
  · rw [hd _ (by rwa [h0]), h0, hFL, ContinuousLinearMap.comp_assoc, hτa, hi'.2]
    exact_mod_cast Int.lt_add_one_iff.2 hi
  · set g : S → q.ker := fun s' => ⟨π s' - π s - σ (q (π s') - q (π s)), by simp [hσ]⟩
    have hg : Continuous g := Continuous.subtype_mk ((h.continuous.sub continuous_const).sub
      (σ.continuous.comp ((q.continuous.comp h.continuous).sub continuous_const))) _
    have hgs : g s = 0 := by simp [g]
    have h1 (s' : S) (x : X) : φ ((g s', x), q (π s')) = (π s', x) := by
      refine Prod.ext ?_ (add_zero x)
      simp only [φ, τ, g, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Submodule.subtypeL_apply, Prod.fst_add, map_sub]
      abel
    rw [← Prod.mk_zero_zero, nhds_prod_eq] at hN
    obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := mem_prod_iff.1 hN
    have h2 := hU.mem_nhds hsU
    rw [nhds_prod_eq] at h2
    obtain ⟨M₁, hM₁, M₂, hM₂, hsub'⟩ := mem_prod_iff.1 h2
    filter_upwards [hg.continuousAt.preimage_mem_nhds (hgs ▸ hN₁),
      h.continuous.continuousAt.preimage_mem_nhds hM₁, hnear _ (inter_mem hN₂ hM₂)] with s' h3 h4 h5
      hs'
    obtain ⟨x, hx, hx0, hxL⟩ := h5
    refine ⟨(g s', x), hsub (mk_mem_prod h3 hx.1), by rwa [comp_apply, h1], fun h6 => hs'.2.2 ?_⟩
    rw [hd _ (by rw [h1]; exact hsub' (mk_mem_prod h4 hx.2)), h1, ContinuousLinearMap.comp_assoc,
      hτa] at h6
    refine hxL _ fun y => ?_
    obtain ⟨z, hz⟩ := h6 y
    exact ⟨z.1, z.1.2, z.2, hz⟩

/-- **Small regular parameters.**  Let the solutions in `C` which are not regular come near
solutions at which the equation together with all parameters is regular, up to an equivalence `r`,
if the values of `q` tend to zero.  Then there are arbitrarily small values of `q` for which all
solutions in `C` are regular. -/
theorem exists_small {r : S → S → Prop}
    (hr : ∀ s s', r s s' → ∀ V, IsOntoOver (L s') V → IsOntoOver (L s) V) {C : Set S}
    (hC : ∀ s ∈ C, (L s ∘L .inr ℝ P X).toLinearMap.index + finrank ℝ q.ker ≤ k)
    (hcompact : ∀ u : ℕ → S, (∀ n, u n ∈ C ∧ ¬ IsOntoOver (L (u n)) q.ker) →
      Tendsto (fun n => q (π (u n))) atTop (𝓝 0) →
        ∃ s, Surjective (L s) ∧ ∀ N ∈ 𝓝 s, ∃ᶠ n in atTop, ∃ s' ∈ N, r (u n) s')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : W, ‖w‖ < ε ∧ ∀ s ∈ C, q (π s) = w → IsOntoOver (L s) q.ker := by
  obtain ⟨G, -, hGd, hG⟩ := h.exists_isGδ hq
  by_contra! h'
  have h1 (n : ℕ) : ∃ w ∈ G, ‖w‖ < min ε (1 / (n + 1)) := by
    obtain ⟨w, hw, hwG⟩ := hGd.exists_mem_open Metric.isOpen_ball
      ⟨(0 : W), Metric.mem_ball_self (lt_min hε Nat.one_div_pos_of_nat)⟩
    exact ⟨w, hw, mem_ball_zero_iff.1 hwG⟩
  choose w hwG hw using h1
  choose u huC hu hun using fun n => h' (w n) ((hw n).trans_le (min_le_left _ _))
  obtain ⟨s, hs, hs'⟩ := hcompact u (fun n => ⟨huC n, hun n⟩) (by
    simp only [hu]
    exact squeeze_zero_norm (fun n => (hw n).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n, s', hs1, hrn⟩ := (hs' _ (h.eventually_isOntoOver (isOntoOver_top.2 hs))).exists
  exact hun n (hG _ (hu n ▸ hwG n) (isOntoOver_top.1 (hr _ _ hrn _ hs1)) (hC _ (huC n)))

end HasCharts

/-- **Finitely many terms.**  If each solution in `K` becomes regular with finitely many terms, and
if `K` is compact up to an equivalence `r`, then all of them become regular with finitely many
terms. -/
theorem exists_finset_subset [SecondCountableTopology S] {ι : Type*} {R : Finset ι → Set S}
    (hR : Monotone R) (hopen : ∀ F, IsOpen (R F)) {r : S → S → Prop}
    (hr : ∀ F s s', r s s' → s' ∈ R F → s ∈ R F) {K : Set S} (hK : K ⊆ ⋃ F, R F)
    (hcompact : ∀ u : ℕ → S, (∀ n, u n ∈ K) →
      ∃ s ∈ K, ∀ N ∈ 𝓝 s, ∃ᶠ n in atTop, ∃ s' ∈ N, r (u n) s') : ∃ F, K ⊆ R F := by
  classical
  obtain ⟨T, hT, hTR⟩ := TopologicalSpace.isOpen_iUnion_countable R hopen
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, fun s hs => ?_⟩
    have h1 := hTR.symm ▸ hK hs
    simp at h1
  obtain ⟨f, hf⟩ := hT.exists_eq_range hne
  by_contra! h
  choose u huK hu using fun n => not_subset.1 (h ((Finset.range (n + 1)).biUnion f))
  obtain ⟨s, hs, hs'⟩ := hcompact u huK
  obtain ⟨m, hm⟩ : ∃ m, s ∈ R (f m) := by
    have h1 := hTR.symm ▸ hK hs
    simpa [hf] using h1
  obtain ⟨n, ⟨s', hs1, hrn⟩, hn⟩ :=
    ((hs' _ ((hopen _).mem_nhds hm)).and_eventually (eventually_ge_atTop m)).exists
  exact hu n (hR (Finset.subset_biUnion_of_mem f (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
    (hr _ _ _ hrn hs1))

end FurtherProofs.InstantonKnot
