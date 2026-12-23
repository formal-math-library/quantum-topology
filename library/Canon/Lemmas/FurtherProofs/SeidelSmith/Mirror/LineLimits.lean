import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Lines
import Mathlib.Analysis.ODE.Gronwall

/-!
# The ends of transport lines

Let a smooth path of parameters leave the base of a tame family at its end.  Each point has a
transport line up to the end.  If motions of the parameter lift with linear growth also near the
end, then the lines converge.

## Main results

* `SeidelSmith.Transport.IsTameFamily.exists_isLine`
* `SeidelSmith.Transport.IsLine.exists_tendsto`
-/

open Function Set Filter Topology
open scoped ContDiff InnerProductSpace NNReal

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] {G : B × E → W} {O : Set B}
  {β : ℝ → B} {r e : ℝ}

/-- **Lines towards the end of a path exist.** -/
theorem IsTameFamily.exists_isLine [FiniteDimensional ℝ B] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ W] (h : IsTameFamily G O) (hβ : ContDiff ℝ ∞ β) (hre : r < e)
    (hO : ∀ t ∈ Ico r e, β t ∈ O) (σ : ℝ) {y : E} (hy : y ∈ level G (β r)) :
    ∃ u, u r = y ∧ IsLine G β σ u (Ico r e) := by
  have hex : ∀ t : ℝ, ∃ φ, t < e → IsEvolution G (fun p : ℝ × ℝ => β p.2) (fun _ => σ) univ
      (Icc r t) φ := fun t => by
    by_cases ht : t < e
    · obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
        (image_subset_iff.2 fun x hx => hO x ⟨hx.1, hx.2.trans_lt ht⟩) (Q := ℝ)
        (b := fun p => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ) contDiff_const (S := univ)
        (J := Icc r t) ordConnected_Icc fun q _ x hx => mem_image_of_mem β hx
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ _ _ => id, fun h => absurd h ht⟩
  choose φ hφ using hex
  -- the orbit of the point, by an evolution up to any later time
  have key : ∀ t x, t < e → x ∈ Icc r t → φ x 0 r x y = φ t 0 r x y := fun t x hte hx => by
    refine (hφ _ (hx.2.trans_lt hte)).eq_of_eqOn (hφ t hte) trivial trivial ?_ ?_ rfl
      (fun _ _ => rfl) hy
    · rw [uIcc_of_le hx.1]
    · rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc_right hx.2
  refine ⟨fun x => φ x 0 r x y, (hφ r hre).self _ _ _, fun x hx => ?_⟩
  obtain ⟨t, ht, hte⟩ := exists_between hx.2
  have h1 : IsLine G β σ (fun x => φ x 0 r x y) (Icc r t) :=
    ((hφ t hte).isLine (q := 0) trivial ⟨le_rfl, hx.1.trans ht.le⟩ hy).congr fun x hx =>
      key t x hte hx
  obtain ⟨h2, V, hV, ho⟩ := h1 x ⟨hx.1, ht.le⟩
  exact ⟨h2, V, hV.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio t, isOpen_Iio, ht,
    fun z hz => ⟨hz.2.1, hz.1.le⟩⟩), ho⟩

/-- **Lines converge where the motions of the parameter lift with linear growth.** -/
theorem IsLine.exists_tendsto [CompleteSpace E] (hG : ContDiff ℝ ∞ G)
    (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) (hβ : ContDiff ℝ ∞ β) (hre : r < e) {u : ℝ → E}
    (hu : IsLine G β 0 u (Ico r e)) {C : ℝ} (hC : ∀ s ∈ Ico r e, ∀ w, ∃ v,
      fderiv ℝ G (β s, u s) (w, v) = 0 ∧ ‖v‖ ≤ C * (1 + ‖u s‖) * ‖w‖) :
    ∃ k, Tendsto u (𝓝[<] e) (𝓝 k) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r) (b := e)).exists_bound_of_continuousOn
    (hβ.continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM r ⟨le_rfl, hre.le⟩)
  choose! h1 V hV ho using hu
  -- the velocity is the shortest lift
  have hVC : ∀ s ∈ Ico r e, ‖V s‖ ≤ |C| * M * (1 + ‖u s‖) := fun s hs => by
    obtain ⟨v, hv, hvC⟩ := hC s hs (deriv β s)
    have hdβ : HasDerivWithinAt β (deriv β s) (Ico r e) s :=
      (hβ.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
    have h2 := fderiv_velocity hG (uniqueDiffOn_Ico r e s hs) hs h1 hdβ (hV s hs)
    have h3 : slope G (β s, u s) (V s - v) = 0 := by
      rw [← fderiv_inr hG hd, show ((0, V s - v) : B × E) = (deriv β s, V s) - (deriv β s, v) by
        simp, map_sub, h2, hv, sub_zero]
    have h4 := ho s hs _ h3
    rw [zero_div, Complex.ofReal_zero, zero_smul, add_zero, inner_sub_right, sub_eq_zero] at h4
    have h5 : ‖V s‖ * ‖V s‖ ≤ ‖V s‖ * ‖v‖ := by
      rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), h4]
      exact re_inner_le_norm _ _
    have h6 : ‖V s‖ ≤ ‖v‖ := by
      rcases (norm_nonneg (V s)).eq_or_lt with h | h
      · exact h ▸ norm_nonneg v
      · exact le_of_mul_le_mul_left h5 h
    refine h6.trans (hvC.trans ?_)
    have h7 : C * (1 + ‖u s‖) * ‖deriv β s‖ ≤ |C| * (1 + ‖u s‖) * M := by
      gcongr
      · exact le_abs_self C
      · exact hM s ⟨hs.1, hs.2.le⟩
    linarith
  have hK : 0 ≤ |C| * M := by positivity
  let R := gronwallBound ‖u r‖ (|C| * M) (|C| * M) (e - r)
  have hR : ∀ s ∈ Ico r e, ‖u s‖ ≤ R := fun s hs => by
    have hsub : Icc r s ⊆ Ico r e := fun x hx => ⟨hx.1, hx.2.trans_lt hs.2⟩
    refine (norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := V) (a := r) (b := s)
      (fun x hx => (hV x (hsub hx)).continuousWithinAt.mono hsub) (fun x hx => ?_) le_rfl
      (fun x hx => ?_) s ⟨hs.1, le_rfl⟩).trans
        (gronwallBound_mono (norm_nonneg _) hK hK (sub_le_sub_right hs.2.le r))
    · have hx' := hsub ⟨hx.1, hx.2.le⟩
      exact (hV x hx').mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsGE hx'.2)
        (Ico_subset_Ico_left hx.1))
    · exact (hVC x (hsub ⟨hx.1, hx.2.le⟩)).trans (le_of_eq (by ring))
  have hL : LipschitzOnWith (|C| * M * (1 + R)).toNNReal u (Ico r e) :=
    (convex_Ico r e).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hV fun s hs => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact ((hVC s hs).trans (by gcongr; exact hR s hs)).trans (Real.le_coe_toNNReal _)
  obtain ⟨k, hk⟩ := CompleteSpace.complete ((cauchy_nhds (a := e)).mono' inferInstance
    nhdsWithin_le_nhds |>.map_of_le hL.uniformContinuousOn
      (le_principal_iff.2 (Ico_mem_nhdsLT hre)))
  exact ⟨k, hk⟩

end SeidelSmith.Transport
