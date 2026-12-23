/-
Equations that frame an operator turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedSections

/-!
# Framings of operators turned about

An operator with one end is framed by its equations.  Turned about, with translation at the neck as
added unknown, it is framed by the same equations in the coordinate `-1 / z`, if these read values
away from the origin and from the end.

## Main results

* `KnotContact.DiscProblem.HasIndex.isFramedBy_of_forall`: as many equations as the index, onto.
* `KnotContact.EndOperator.IsCap.isFramedBy_turned`: the framing.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff
open ScaledHalfPlane (openTests)

noncomputable section

namespace KnotContact

/-- As many equations as the index frame a problem if it can be solved with all their values. -/
theorem DiscProblem.HasIndex.isFramedBy_of_forall {P : DiscProblem} {n : ℕ} (h : P.HasIndex n)
    {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)} (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture)
    (hs : ∀ g ∈ openTests Vec, ∀ y : Fin n → ℝ, ∃ v ∈ P.sections, ∃ p : Fin P.unknowns → ℝ,
      P.operator v + ∑ j, p j • P.image j = g ∧ ∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) :
    P.IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isSolvedBy hX
  obtain ⟨T, -, hT, hind, hi, hsur⟩ :=
    (h₀ _ ⟨half_pos hδ₀, half_lt_self hδ₀⟩).exists_map hX h.2.1 hf
  refine (h.isFramedBy_iff_openTests hf).2 ⟨hs, hi.1 ?_⟩
  have h1 : Function.Surjective T.toLinearMap := hsur.2 hs
  rw [LinearMap.index_of_surjective h1, sub_self] at hind
  have := hT.finite_ker
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by exact_mod_cast hind))

namespace EndOperator

variable {C' : EndOperator} {r : Vec} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}

/-- **The framing** of an operator turned about, by its equations in the coordinate `-1 / z`. -/
theorem IsCap.isFramedBy_turned (h : C'.IsCap r) (hR : C'.IsStatic R) (hρ : 1 ≤ ρ)
    (hRρ : 1 ≤ ρ * R) (hΘ : C'.IsFarFrame ρ Θ) {f : Fin C'.index → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ j, ∀ z ∈ (f j).support, z ∈ upperHalf ∧ ‖z‖ ≤ R ∧ 1 ≤ ρ * ‖z‖)
    (hq : ∀ j ξ, C'.forms j ξ = (f j).sum fun z ℓ => ℓ (ξ z)) :
    (C'.turned r R ρ Θ).IsFramedBy fun j ξ => C'.forms j fun z => ξ (invert z) := by
  have hρ0 : 0 < ρ := by linarith
  have hR0 := hR.1
  have hf0 {j} {z : ℂ} (hz : z ∈ (f j).support) : z ≠ 0 := fun h0 => by
    have := (hf j z hz).2.2
    rw [h0, norm_zero, mul_zero] at this
    linarith
  -- the equations in the new coordinate
  have e1 : (fun j ξ => C'.forms j fun z => ξ (invert z)) =
      fun j (ξ : ℂ → Vec) => ((f j).mapDomain invert).sum fun z ℓ => ℓ (ξ z) := by
    funext j ξ
    rw [hq, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  rw [e1]
  refine (h.hasIndex_turned hR hρ hΘ).isFramedBy_of_forall (fun j z hz => ?_) fun g hg y => ?_
  · classical
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
    exact mem_puncturedHalf_zero.2 ⟨invert_mem_upperHalf (hf j w hw).1, invert_ne_zero (hf0 hw)⟩
  obtain ⟨hgs, K, hK, hKc, hKg⟩ := hg
  have hK0 {z : ℂ} (hz : z ∈ K) : z ∈ upperHalf ∧ z ≠ 0 := by
    have h1 : 0 < z.im := hK hz
    exact ⟨h1.le, fun h0 => h1.ne' (by rw [h0, Complex.zero_im])⟩
  have hΘi {z : ℂ} (hz : z ∈ upperHalf) := isInvertible_of_bijective (hΘ.bijective z hz)
  -- the right-hand side in the coordinate and the frame of the operator
  set G : ℂ → Vec := fun z => Θ z (pointFrame (2 * ρ) z (g z)) with hG
  have hG0 {z : ℂ} (hz : z ∉ K) : G z = 0 := by simp [hG, hKg z hz]
  have hGs : ContDiffOn ℝ ∞ G upperHalf := contDiffOn_frame_apply hΘ.contDiffOn
    (contDiffOn_frame_apply (contDiff_pointFrame (by positivity)).contDiffOn hgs.contDiffOn)
  have hF0 {z : ℂ} (hz : z ∉ invert '' K) : invertForm G z = 0 := by
    rcases eq_or_ne z 0 with rfl | h0
    · simp [invertForm]
    · refine smul_eq_zero_of_right _ (hG0 fun h => hz ⟨_, h, invert_invert h0⟩)
  have hF : invertForm G ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
    refine mem_discTargets_of_isCompact ?_ (hKc.image_of_continuousOn fun z hz =>
      (contDiffAt_invert (hK0 hz).2).continuousAt.continuousWithinAt) ?_ fun z => hF0
    · rw [puncturedHalf_elim0]
      intro z hz
      rcases eq_or_ne z 0 with rfl | h0
      · obtain ⟨N, hN⟩ := hKc.isBounded.exists_norm_le
        refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_ (by
          simp [invertForm])
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ)
          (inv_pos.2 (lt_max_of_lt_right one_pos : 0 < max N 1)))] with w hw
        refine hF0 ?_
        rintro ⟨v, hv, rfl⟩
        rw [mem_ball_zero_iff, norm_invert, inv_lt_inv₀ (norm_pos_iff.2 (hK0 hv).2)
          (by positivity)] at hw
        exact hw.not_ge ((hN v hv).trans (le_max_left _ _))
      · exact contDiffWithinAt_invertForm hGs hz h0
    · rintro _ ⟨v, hv, rfl⟩
      exact puncturedHalf_elim0 ▸ invert_mem_upperHalf (hK0 hv).1
  obtain ⟨-, -, -, -, hex⟩ := (Border.isFraming_mk_iff _ _ _).1 h.isFramed.2.2.2
  obtain ⟨⟨u, a⟩, ⟨hu, he⟩, -⟩ := hex _ hF y
  have he1 : C'.operator u = invertForm G := by simpa [Border.extend] using congrArg Prod.fst he
  have he2 (i) : C'.forms i u = y i := by
    simpa [Border.extend] using congrFun (congrArg Prod.snd he) i
  obtain ⟨-, hus, hub, -, b, hb⟩ := hu
  rw [puncturedHalf_elim0] at hus
  set n : ℂ → Vec := neckVariation r R with hn
  have hns : ContDiff ℝ ∞ n := contDiff_neckVariation hR0
  have hu' : ContDiffOn ℝ ∞ (u - b • n) upperHalf := hus.sub (hns.contDiffOn.const_smul b)
  have hC : ContDiff ℝ ∞ C'.frame := h.isFramed.1
  refine ⟨turnedSection ρ Θ (u - b • n), hΘ.turnedSection_mem hρ0 hC hu' (fun s => ?_) ?_,
    fun _ => b, funext fun z => ?_, fun i => ?_⟩
  · refine (C'.frame s).range.sub_mem (hub s fun i => i.elim0) ((C'.frame s).range.smul_mem b ?_)
    rcases le_total |s| R with h1 | h1
    · rw [hn, neckVariation_of_le hR0 (by simpa using h1)]
      exact zero_mem _
    · exact (C'.frame s).range.smul_mem _ (h.radial_mem_range hR h1)
  · refine hb.congr_of_lt (R := 2 * R) fun w hw h1 => ?_
    rw [Pi.sub_apply, Pi.smul_apply, hn, neckVariation_of_ge hR0 (exp_mem_far hw h1).2.le]
  · change (C'.turned r R ρ Θ).operator _ z + (∑ _ : Fin 1, b • invertForm (C'.operator n)) z = _
    rw [Fin.sum_univ_one, Pi.smul_apply]
    by_cases hz : z ∈ upperHalf ∧ z ≠ 0
    · have h1 : C'.operator (u - b • n) = invertForm G - b • C'.operator n := by
        rw [← he1, operator, dbarOperator_sub (puncturedHalf_elim0 ▸ hus)
          (puncturedHalf_elim0 ▸ hns.contDiffOn.const_smul b), dbarOperator_smul hns.contDiffOn]
      have h2 : invertForm (C'.operator (u - b • n)) z =
          G z - b • invertForm (C'.operator n) z := by
        rw [← invertForm_invertForm G hz.2, h1, invertForm, Pi.sub_apply, smul_sub, Pi.smul_apply,
          smul_comm]
        rfl
      have h3 : (pointFrame (2 * ρ) z).inverse ((Θ z).inverse (invertForm (C'.operator n) z)) =
          invertForm (C'.operator n) z := by
        rcases le_or_gt ‖z‖ ρ with h3 | h3
        · rw [hΘ.eq_id z hz.1 h3, pointFrame_of_le (by positivity) (by linarith)]
          simp
        · have h4 : n =ᶠ[𝓝 (invert z)] 0 := by
            have h5 : ‖invert z‖ < R := by
              rw [norm_invert, inv_lt_iff_one_lt_mul₀ (by linarith)]
              nlinarith
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h5] with w hw
            exact neckVariation_of_le hR0 (le_of_lt hw)
          rw [invertForm, operator, dbarOperator_congr h4, dbarOperator_zero]
          simp
      rw [hΘ.operator_turnedSection hρ0 hu' hz.1 hz.2, h2, map_sub, map_sub,
        ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, h3, hG,
        (hΘi hz.1).inverse_apply_self,
        (isInvertible_of_bijective (bijective_pointFrame z)).inverse_apply_self, sub_add_cancel]
    · have h1 : z ∉ puncturedHalf (C'.turned r R ρ Θ).puncture := fun h1 =>
        hz (mem_puncturedHalf_zero.1 h1)
      have h2 := ((h.hasIndex_turned hR hρ hΘ).2.1 (0 : Fin 1)).1 z h1
      rw [DiscProblem.operator, dbarOperator, if_neg h1, zero_add, hKg z fun h3 => hz (hK0 h3)]
      exact smul_eq_zero_of_right _ h2
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, ← he2, hq]
    refine Finsupp.sum_congr fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hf i z hz
    have h0 := hf0 hz
    rw [hΘ.turnedSection_of_le hρ0 (invert_mem_upperHalf h1) (invert_ne_zero h0), invert_invert h0,
      Pi.sub_apply, Pi.smul_apply, hn, neckVariation_of_le hR0 h2, smul_zero, sub_zero]
    rw [norm_invert]
    exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h0)).2 h3

end EndOperator

end KnotContact

end
