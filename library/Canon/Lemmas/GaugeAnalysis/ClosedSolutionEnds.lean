/-
The ends of a solution of interpolating data are critical points.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyLimit

/-!
# The ends of a solution

Up to the time `0` the equation of interpolating data is that of the first perturbation, from the
time `1` on that of the second.  A solution converges with its first derivatives and its velocity
tends to zero, so its two ends are critical points.

## Main results

* `GaugeAnalysis.mem_criticalSet_of_isFlowLine`: the ends are critical.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {A : ℝ → Form M}

/-- A connection to which a solution converges exponentially along times with one equation is a
zero of the right-hand side of that equation. -/
theorem vectorField_eq_zero_of_limit {t₀ : ℝ} {c : ℕ → ℝ} {γ : Form M} {S : Set ℝ}
    (hA : ∀ t, IsConnection (A t)) (hγ : IsConnection γ) (hS : ∀ n, t₀ + c n ∈ S)
    (habs : Tendsto (fun n => |t₀ + c n|) atTop atTop)
    (hflow : ∀ n, formVelocity A (t₀ + c n) = matForm (H.frameVelocity t₀) (A (t₀ + c n)) +
      starCurvature (H.frame t₀) (A (t₀ + c n)) + H.gradient t₀ (A (t₀ + c n)))
    (h : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - γ)) :
    matForm (H.frameVelocity t₀) γ + starCurvature (H.frame t₀) γ + H.gradient t₀ γ = 0 := by
  have := P.compactSpace
  have hs := fun t i => (hA t i).1
  have hd := tendsto_iteratedDeriv_of_isExpSmall hs hγ (.of_forall hS) habs h
  obtain ⟨δ, hδ, hexp⟩ := id h
  have hlim : ∀ D : ℝ, Tendsto (fun n => D * Real.exp (-δ * |t₀ + c n|)) atTop (𝓝 0) := fun D => by
    simpa using (Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul D
  have := formVelocity_eq_of_limit H (A := fun n s => A (s + c n)) (L := fun _ => γ) (t := t₀)
    (l := atTop) (fun n => hA _) hγ (fun n => ?_) (fun a => ?_) (fun i a x => ?_) fun a x => ?_
  · rw [← this]
    funext a x
    exact deriv_const _ _
  · rw [← hflow]
    funext a x
    exact deriv_comp_add_const (fun s => A s a x) (c n) t₀
  · obtain ⟨D, hD⟩ := hexp 0 []
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [(hlim D).eventually_lt_const hε] with n hn x
    rw [dist_comm, dist_eq_norm]
    exact ((hD _ (hS n) x).2 a).trans_lt hn
  · exact tendsto_deriv_frame (e := e) (H.frame t₀) (fun k => hd [k] a x) i
  · obtain ⟨D, hD⟩ := hexp 1 []
    rw [show formVelocity (fun _ : ℝ => γ) t₀ a x = 0 from deriv_const _ _]
    refine squeeze_zero_norm (fun n => ?_) (hlim D)
    have hn := (hD _ (hS n) x).2 a
    rwa [show formVelocity (fun s => A (s + c n)) t₀ a x = deriv (fun s => A s a x) (t₀ + c n) from
      deriv_comp_add_const (fun s => A s a x) (c n) t₀, ← deriv_sub_const (γ a x)]

/-- **The ends of a solution are critical points**, of the first perturbation at `-∞` and of the
second at `+∞`. -/
theorem mem_criticalSet_of_isFlowLine {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    (h : H.IsFlowLine α β A) : α ∈ criticalSet P π ∧ β ∈ criticalSet P' π' := by
  have := P.compactSpace
  have hflow : ∀ t, formVelocity A t = matForm (H.frameVelocity t) (A t) +
      starCurvature (H.frame t) (A t) + H.gradient t (A t) := fun t =>
    funext fun a => funext fun x => h.2.2.1 t a x
  have hz : ∀ B : Form M, matForm (fun _ => 0) B = 0 := fun B => funext fun a => funext fun x => by
    simp [matForm]
  have hleft : ∀ t : ℝ, t ≤ 0 → H.frameVelocity t = fun _ => 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.1
  have hright : ∀ t : ℝ, 1 ≤ t → H.frameVelocity t = fun _ => 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.2
  refine ⟨⟨hα, ?_⟩, hβ, ?_⟩
  · have h0 : ∀ n : ℕ, (0 : ℝ) + -n ≤ 0 := fun n => by simp
    have := vectorField_eq_zero_of_limit H (t₀ := 0) (c := fun n => -n) h.1 hα h0
      (by simpa using tendsto_natCast_atTop_atTop) (fun n => by
        rw [hflow, hleft _ (h0 n), hleft 0 le_rfl, H.frame_left _ (h0 n), H.frame_left 0 le_rfl,
          gradient_of_nonpos H (h0 n), gradient_of_nonpos H le_rfl]) h.2.2.2.1
    rwa [hleft 0 le_rfl, H.frame_left 0 le_rfl, gradient_of_nonpos H le_rfl, hz, zero_add] at this
  · have h1 : ∀ n : ℕ, 1 ≤ (1 : ℝ) + n := fun n => by simp
    have := vectorField_eq_zero_of_limit H (t₀ := 1) (c := fun n => n) h.1 hβ
      (S := Ici 0) (fun n => zero_le_one.trans (h1 n)) (tendsto_abs_atTop_atTop.comp
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)) (fun n => by
        rw [hflow, hright _ (h1 n), hright 1 le_rfl, H.frame_right _ (h1 n), H.frame_right 1 le_rfl,
          gradient_of_one_le H (h1 n), gradient_of_one_le H le_rfl]) h.2.2.2.2
    rwa [hright 1 le_rfl, H.frame_right 1 le_rfl, gradient_of_one_le H le_rfl, hz, zero_add] at this

end GaugeAnalysis

end
