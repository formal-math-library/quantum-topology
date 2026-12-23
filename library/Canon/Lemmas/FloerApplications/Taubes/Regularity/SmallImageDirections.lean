/-
Sets of parameters whose closure has no interior points, because of stationary directions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SmallImage
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Images with a stationary direction at each point have no interior

In `Canon.Lemmas.FloerApplications.Taubes.Regularity.SmallImage` there are fewer coordinates than
directions to change the parameter. Here their numbers agree, but at each solution there is a
direction of the coordinates in which the parameter is stationary to first order. The inverse of the
coordinates is then a Lipschitz map whose derivative is singular almost everywhere.

## Main results

* `FarFloer.Taubes.hausdorffMeasure_eq_zero_of_directions`
* `FarFloer.Taubes.disjoint_interior_closure_image_of_directions`
-/

open Bornology Filter MeasureTheory Measure Metric Module Set
open scoped Topology

namespace FarFloer.Taubes

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set is null if it has coordinates whose inverse is Lipschitz and has a stationary direction at
each point. -/
theorem hausdorffMeasure_eq_zero_of_directions {s : Set E} {K e : E → E} {B C : ℝ}
    (he : ∀ x ∈ s, e x ≠ 0) (h : ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖y - x‖ ≤ C * (B * t ^ 2 + ‖K y - K x - t • e x‖)) : μH[finrank ℝ E] s = 0 := by
  have h0 (x) (hx : x ∈ s) (y) (hy : y ∈ s) : ‖y - x‖ ≤ C * ‖K y - K x‖ := by
    simpa using h x hx y hy 0 (by simp)
  have hK : InjOn K s := fun x hx y hy hxy => by
    have := h0 x hx y hy
    rw [hxy, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    exact this.symm
  obtain ⟨F, hF⟩ : ∃ F, LeftInvOn F K s := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, -⟩
    · exact ⟨id, fun x hx => hx.elim⟩
    · have : Nonempty E := ⟨x⟩
      exact ⟨_, hK.leftInvOn_invFunOn⟩
  have hL : LipschitzOnWith C.toNNReal F (K '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hF hx, hF hy, dist_eq_norm, dist_eq_norm]
    exact (h0 y hy x hx).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  let T := {a ∈ K '' s | DifferentiableWithinAt ℝ F (K '' s) a ∧ Tendsto
    (fun r => μH[finrank ℝ E] (K '' s ∩ closedBall a r) / μH[finrank ℝ E] (closedBall a r))
    (𝓝[>] 0) (𝓝 1)}
  have hT : μH[finrank ℝ E] (K '' s \ T) = 0 := by
    have h1 := hL.ae_differentiableWithinAt_of_mem (μ := μH[finrank ℝ E])
    have h2 := Besicovitch.ae_tendsto_measure_inter_div μH[finrank ℝ E] (K '' s)
    refine measure_mono_null (fun a ha => ?_) (measure_union_null (ae_iff.1 h1)
      (le_zero_iff.1 ((le_restrict_apply _ _).trans_eq (ae_iff.1 h2))))
    by_cases hd : DifferentiableWithinAt ℝ F (K '' s) a
    · exact .inr ⟨fun h => ha.2 ⟨ha.1, hd, h⟩, ha.1⟩
    · exact .inl fun h => hd (h ha.1)
  have hT' : μH[finrank ℝ E] (F '' T) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fderivWithin ℝ F (K '' s)) (fun a ha => ?_) (fun a ha => ?_)
    · exact (ha.2.1.hasFDerivWithinAt).mono fun _ h => h.1
    · obtain ⟨⟨x, hx, rfl⟩, hd, ha⟩ := ha
      let l := (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (e x)) ⊓ 𝓟 {p | K x + p.1 • p.2 ∈ K '' s}
      have hl : l.NeBot := by
        refine frequently_mem_iff_neBot.1 fun h => ?_
        obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.1 h
        obtain ⟨c, hc, hQ⟩ := nhds_basis_closedBall.eventually_iff.1 hQ
        obtain ⟨r, hr, b, hb, hbr⟩ := (hP.and <|
          eventually_nonempty_inter_smul_of_density_one _ _ _ ha (closedBall (e x) c)
            measurableSet_closedBall (measure_closedBall_pos _ _ hc).ne').exists
        rw [singleton_add] at hbr
        obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hbr
        exact h hr (hQ hv) hb
      have hl1 : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst.mono_left inf_le_left
      have hl2 : Tendsto Prod.snd l (𝓝 (e x)) := tendsto_snd.mono_left inf_le_left
      have hl3 : ∀ᶠ p in l, K x + p.1 • p.2 ∈ K '' s := mem_inf_of_right (mem_principal_self _)
      have hl0 := tendsto_nhds_of_tendsto_nhdsWithin hl1
      have h1 := hd.hasFDerivWithinAt.lim (c := fun p => p.1⁻¹) (by simpa using hl0.smul hl2) hl3
        (hl2.congr' ((hl1.eventually self_mem_nhdsWithin).mono fun p hp =>
          (inv_smul_smul₀ (ne_of_gt hp) p.2).symm))
      have h2 : Tendsto (fun p : ℝ × E => p.1⁻¹ • (F (K x + p.1 • p.2) - F (K x))) l (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun p => C * (B * p.1 + ‖p.2 - e x‖)) ?_ ?_
        · filter_upwards [hl3, hl1.eventually (Ioc_mem_nhdsGT one_pos)]
          rintro ⟨r, v⟩ ⟨y, hy, hyv⟩ ⟨hr, hr1⟩
          dsimp only at hr hr1 hyv ⊢
          rw [← hyv, hF hx, hF hy, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
            inv_mul_le_iff₀ hr]
          refine (h x hx y hy r ⟨hr.le, hr1⟩).trans_eq ?_
          rw [hyv, add_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
          ring
        · simpa using ((hl0.const_mul B).add (hl2.sub_const (e x)).norm).const_mul C
      refine LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h => he x hx ?_
      exact LinearMap.ker_eq_bot'.1 h _ (tendsto_nhds_unique h1 h2)
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hT'
    (le_zero_iff.1 (((hL.mono sdiff_subset).hausdorffMeasure_image_le (Nat.cast_nonneg _)).trans_eq
      (by rw [hT, mul_zero]))))
  rw [← image_union, union_sdiff_cancel fun _ h => h.1, ← hF hx]
  exact mem_image_of_mem _ (mem_image_of_mem _ hx)

end

/-- Over a set of parameters with `m` directions, a set of solutions with `m` coordinates lies over
parameters whose closure has no interior if at each solution the parameter is stationary in some
direction `e` of the coordinates. -/
theorem disjoint_interior_closure_image_of_directions {S P : Type*} [TopologicalSpace P] {m : ℕ}
    {f : S → P} {N : Set S} {κ e : S → EuclideanSpace ℝ (Fin m)}
    (hκ : IsBounded (κ '' N)) (he : ∀ s ∈ N, ‖e s‖ = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {R : P → P → EuclideanSpace ℝ (Fin m) → ℝ → Prop} {B C ε : ℝ} (hC : C * ε < 1)
    (h1 : ∀ s ∈ N, ∀ s' ∈ N, ∀ x a, R (f s) (f s') x a → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖x‖ ≤ C * (a + B * t ^ 2 + ‖κ s' - κ s - t • e s + A x‖))
    {U : Set P} (h2 : ∀ p ∈ U, ∃ (δ : ℝ) (γ : EuclideanSpace ℝ (Fin m) → P), 0 < δ ∧ γ 0 = p ∧
      ContinuousOn γ (ball 0 δ) ∧ ∀ x ∈ ball 0 δ, ∀ y ∈ ball 0 δ, ∀ η > 0,
        ∀ᶠ q in 𝓝 (γ x), ∀ᶠ q' in 𝓝 (γ y), R q q' (y - x) (ε * ‖y - x‖ + η)) :
    Disjoint U (interior (closure (f '' N))) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨δ, γ, hδ, rfl, hγ, h2⟩ := h2 p hp
  obtain ⟨r, hr, hrδ, F, hF⟩ := exists_ultrafilters hδ hγ hp'
  have he' : IsBounded (e '' N) := isBounded_sphere.subset (image_subset_iff.2 fun s hs => by
    simpa using he s hs : e '' N ⊆ sphere 0 1)
  choose! k hk using fun x (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r) =>
    exists_tendsto_of_isBounded hκ (hF x hx).1
  choose! u hu using fun x (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) r) =>
    exists_tendsto_of_isBounded he' (hF x hx).1
  refine (measure_ball_pos μH[finrank ℝ (EuclideanSpace ℝ (Fin m))] 0 hr).ne'
    (hausdorffMeasure_eq_zero_of_directions (K := fun x => k x + A x) (e := u) (B := B)
      (C := C / (1 - C * ε)) (fun x hx h => ?_) fun x hx y hy t ht => ?_)
  · have := tendsto_nhds_unique ((hu x hx).norm.congr' (mem_of_superset (hF x hx).1 he))
      tendsto_const_nhds
    simp [h] at this
  · refine (norm_sub_le_of_tendsto (A := A) (D := B * t ^ 2)
      ((hk x hx).add ((hu x hx).const_smul t)) (hk y hy) hC fun η hη => ?_).trans_eq ?_
    · filter_upwards [(hF x hx).1,
        (hF x hx).2.eventually (h2 x (hrδ hx) y (hrδ hy) η hη)] with s hs h
      filter_upwards [(hF y hy).1, (hF y hy).2.eventually h] with s' hs' h
      simpa only [sub_sub] using h1 s hs s' hs' _ _ h t ht
    · congr 3
      abel

end FarFloer.Taubes
