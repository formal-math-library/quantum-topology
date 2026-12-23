/-
Gauge transformations near the frontier of a compact set of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.MoveZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StopTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer

/-!
# Gauge transformations near the frontier of a compact set

A gauge transformation near the frontier of a compact set `C` of a cylinder `ℝ × N` need not extend
to the complement, not even as a map into the three-sphere.  But it does if its value far out is
left open at one end.  For it extends to a section with finitely many zeros in the complement; the
zeros are moved to late times, and are forgotten there when the time is stopped before they come.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_extend_compl`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
  [Nonempty N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **A gauge transformation near the frontier of a compact set** of a cylinder extends to the
complement.  It does not depend on the time far out. -/
theorem QuaternionBundle.exists_extend_compl {C O : Set (ℝ × N)} {w : ℝ × N → ℍ[ℝ]}
    (hC : IsCompact C) (hCc : IsPreconnected Cᶜ) (hO : IsOpen O) (hCO : frontier C ⊆ O)
    (hw : ∀ q ∈ O, F.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1) :
    ∃ u : ℝ × N → ℍ[ℝ], (∀ q ∈ C, u q = w q) ∧
      (∀ q ∈ O ∪ Cᶜ, F.cylinder.IsSmoothAt u q ∧ ‖u q‖ = 1) ∧
      ∃ R, ∃ g ∈ F.gaugeGroup, ∀ s y, (R ≤ s → u (s, y) = g y) ∧ (s ≤ -R → u (s, y) = 1) := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hE : finrank ℝ (ℝ × E) = 4 := by
    obtain ⟨b, -⟩ := T.exists_basis_eq_frame y₀
    have h := (finrank_eq_card_basis b).trans (Fintype.card_fin 3)
    rw [finrank_prod, finrank_self]
    exact congrArg (1 + ·) h
  -- a time after the compact set
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ q ∈ C, |q.1| < R := by
    obtain ⟨R, hR⟩ := (hC.image (continuous_fst (X := ℝ) (Y := N)).abs).bddAbove
    exact ⟨|R| + 1, by positivity, fun q hq =>
      ((hR (mem_image_of_mem _ hq)).trans (le_abs_self R)).trans_lt (lt_add_one _)⟩
  have ht : Continuous fun q : ℝ × N => |q.1| := continuous_fst.abs
  have hfC : frontier C ⊆ C := hC.isClosed.frontier_subset
  -- a section which is `w` near the frontier and `1` far out
  obtain ⟨v, hv, hvw⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.cylinder.toMetricBundle)
    (C := frontier C ∪ {q | R + 1 ≤ |q.1|}) (O := O ∩ {q | |q.1| < R} ∪ {q | R < |q.1|})
    (w := fun q => if |q.1| < R then w q else 1)
    (isClosed_frontier.union (isClosed_le continuous_const ht))
    ((hO.inter (isOpen_lt ht continuous_const)).union (isOpen_lt continuous_const ht)) (by
      rintro q (hq | hq)
      · exact .inl ⟨hCO hq, hR q (hfC hq)⟩
      · exact .inr ((lt_add_one R).trans_le hq)) (by
      rintro q (hq | hq)
      · refine (hw q hq.1).1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt ht continuous_const).mem_nhds hq.2] with p hp using if_pos hp
      · refine (isSmooth_one.isSmoothAt q).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const ht).mem_nhds hq] with p hp using
          if_neg (not_lt.2 hp.le))
  have hvf (q) (hq : q ∈ frontier C) : v =ᶠ[𝓝 q] w := by
    filter_upwards [hvw q (.inl hq), (isOpen_lt ht continuous_const).mem_nhds (hR q (hfC hq))]
      with p h1 h2 using h1.trans (if_pos h2)
  have hv1 (q : ℝ × N) (hq : R + 1 ≤ |q.1|) : v q = 1 :=
    (hvw q (.inr hq)).eq_of_nhds.trans (if_neg (by linarith))
  -- its zeros in the complement are moved to late times
  have hK : IsCompact {q ∈ Cᶜ | v q = 0} := by
    have h : {q ∈ Cᶜ | v q = 0} = {q | ‖v q‖ = 0} ∩ (interior C)ᶜ := by
      ext q
      refine ⟨fun h => ⟨norm_eq_zero.2 h.2, fun h1 => h.1 (interior_subset h1)⟩,
        fun h => ⟨fun h1 => ?_, norm_eq_zero.1 h.1⟩⟩
      have h2 : q ∈ frontier C := hC.isClosed.frontier_eq ▸ ⟨h1, h.2⟩
      exact one_ne_zero ((hw q (hCO h2)).2.symm.trans ((hvf q h2).eq_of_nhds ▸ h.1))
    refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
      (h ▸ (isClosed_eq hv.continuous_norm continuous_const).inter isOpen_interior.isClosed_compl)
      fun q hq => ⟨abs_le.1 (le_of_not_gt fun h1 => one_ne_zero ((hv1 q h1.le).symm.trans hq.2)),
        mem_univ _⟩
  obtain ⟨w₀, L, hw₀, hL, -, hLC, hwL, -, hfin⟩ := MetricBundle.exists_forall_isRegularAt hE hv
    hC.isClosed.isOpen_compl hK (fun q hq => hq.1) fun q h1 h2 h3 => h2 ⟨h1, h3⟩
  obtain ⟨w₁, L', hw₁, hL', hLC', hwL', hw0⟩ := MetricBundle.exists_isSmooth_forall_zero_mem
    (hE ▸ by norm_num) hC.isClosed.isOpen_compl hCc (W := {q | R + 2 < q.1})
    (isOpen_lt continuous_const continuous_fst)
    ⟨(R + 3, y₀), fun h => by linarith [(abs_lt.1 (hR _ h)).2], show R + 2 < R + 3 by linarith⟩
    hw₀ hfin
  set n : ℝ × N → ℍ[ℝ] := fun q => ‖w₁ q‖⁻¹ • w₁ q
  have hn (q : ℝ × N) (hq : q ∉ C) (hq' : q.1 ≤ R + 2) : F.cylinder.IsSmoothAt n q ∧ ‖n q‖ = 1 := by
    have h1 : w₁ q ≠ 0 := fun h1 => (hw0 q hq h1).out.not_ge hq'
    exact ⟨isSmoothAt_normalize (hw₁.isSmoothAt q) h1, norm_smul_inv_norm (𝕜 := ℝ) h1⟩
  have hn1 (q : ℝ × N) (hq : q ∉ L) (hq' : q ∉ L') (h : ‖v q‖ = 1) : n q = v q := by
    show ‖w₁ q‖⁻¹ • w₁ q = _
    rw [hwL' q hq', hwL q hq, h, inv_one, one_smul]
  -- the time is stopped before they come
  set ρ : ℝ → ℝ := stopTime (R + 1) 1
  have hρ (t : ℝ) (h : t ≤ R + 1) : ρ t = t := stopTime_of_le one_pos h
  have hρ' (t : ℝ) (h : R + 1 ≤ t) : R + 1 ≤ ρ t ∧ ρ t ≤ R + 2 := by
    have h := stopTime_mem one_pos h
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  have hf (q : ℝ × N) (hq : q ∉ C) :
      F.cylinder.IsSmoothAt (fun q => n (ρ q.1, q.2)) q ∧ ‖n (ρ q.1, q.2)‖ = 1 := by
    have h := hn (ρ q.1, q.2) (fun h => hq ?_) ?_
    · exact ⟨MetricBundle.IsSmoothAt.comp_time (F := F.toMetricBundle) h.1
        (contDiff_stopTime (R + 1) 1), h.2⟩
    · rcases le_total q.1 (R + 1) with h1 | h1
      · rwa [hρ _ h1] at h
      · linarith [(hρ' _ h1).1, (abs_lt.1 (hR _ h)).2]
    · rcases le_total q.1 (R + 1) with h1 | h1
      · exact (hρ _ h1).trans_le (h1.trans (by linarith))
      · exact (hρ' _ h1).2
  set u : ℝ × N → ℍ[ℝ] := fun q => if q ∈ C then w q else n (ρ q.1, q.2)
  have hu (q : ℝ × N) (hq : q ∈ frontier C) : u =ᶠ[𝓝 q] w := by
    filter_upwards [hvf q hq, hO.mem_nhds (hCO hq),
      hL.isClosed.isOpen_compl.mem_nhds fun h => hLC h (hfC hq),
      hL'.isClosed.isOpen_compl.mem_nhds fun h => hLC' h (hfC hq),
      (isOpen_lt ht continuous_const).mem_nhds (hR q (hfC hq))] with p h1 h2 h3 h4 h5
    show (if p ∈ C then w p else n (ρ p.1, p.2)) = w p
    split_ifs with h6
    · rfl
    · rw [hρ _ ((le_abs_self _).trans ((le_of_lt h5).trans (by linarith))),
        hn1 p h3 h4 (h1 ▸ (hw p h2).2), h1]
  have hg (y : N) := hn (R + 1, y) (fun h => by linarith [(abs_lt.1 (hR _ h)).2])
    (show R + 1 ≤ R + 2 by linarith)
  obtain ⟨D, hD⟩ := ((hL.union hL').image ht).bddAbove
  refine ⟨u, fun q hq => if_pos hq, fun q hq => ?_, max (D + 1) (R + 2), fun y => n (R + 1, y),
    ⟨MetricBundle.isSmooth_slice_of_isSmoothAt fun y => (hg y).1, fun y => (hg y).2⟩,
    fun s y => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · by_cases h1 : q ∈ interior C
    · have h2 := hw q (hq.resolve_right fun h => h (interior_subset h1))
      refine ⟨h2.1.congr_of_eventuallyEq ?_, (congrArg _ (if_pos (interior_subset h1))).trans h2.2⟩
      filter_upwards [isOpen_interior.mem_nhds h1] with p hp using if_pos (interior_subset hp)
    by_cases h2 : q ∈ C
    · have h3 : q ∈ frontier C := hC.isClosed.frontier_eq ▸ ⟨h2, h1⟩
      exact ⟨(hw q (hCO h3)).1.congr_of_eventuallyEq (hu q h3),
        (congrArg _ (if_pos h2)).trans (hw q (hCO h3)).2⟩
    · refine ⟨(hf q h2).1.congr_of_eventuallyEq ?_, (congrArg _ (if_neg h2)).trans (hf q h2).2⟩
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds h2] with p hp using if_neg hp
  · have h1 : R + 2 ≤ s := (le_max_right _ _).trans hs
    refine (if_neg fun h => by linarith [(abs_lt.1 (hR _ h)).2]).trans ?_
    show n (ρ s, y) = n (R + 1, y)
    rw [show ρ s = R + 1 from stopTime_of_ge one_pos (by linarith)]
  · have h1 : max (D + 1) (R + 2) ≤ |s| := (le_neg_of_le_neg hs).trans (neg_le_abs s)
    have h2 : (s, y) ∉ L ∪ L' := fun h => by
      linarith [hD (mem_image_of_mem _ h), (le_max_left _ _).trans h1]
    have h3 := hv1 (s, y) (by linarith [(le_max_right _ _).trans h1])
    refine (if_neg fun h => by linarith [hR _ h, (le_max_right _ _).trans h1]).trans ?_
    show n (ρ s, y) = 1
    rw [hρ s (by linarith [(le_max_right (D + 1) (R + 2)).trans (le_neg_of_le_neg hs)]),
      hn1 _ (fun h => h2 (.inl h)) (fun h => h2 (.inr h)) (h3 ▸ norm_one), h3]

end FurtherProofs.InstantonKnot
