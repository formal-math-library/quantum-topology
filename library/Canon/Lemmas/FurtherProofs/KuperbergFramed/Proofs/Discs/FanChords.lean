/-
The directions of two fans over the same discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.BoundaryField
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.DirectionField
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanNormals
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanPush
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.DilatedFan

/-!
# The directions of two fans over the same discs

Two fans of a handlebody over the same discs are two charts of the same open set. A point which
moves upwards along a line of the second fan has a chord in the chart of the first one. These chords
join the upward directions of both fans by fields without zeros: near the surface and the discs the
lines are short, and a point which moves away from the surface, or from a disc, does not return on a
line of the first fan. Near the base points, where the fans may approach the discs slowly, the
moving points are pushed away from the discs.

## Main results

* `exists_fanChords`: the fields and their behaviour near the surface and the discs.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity fanInversion)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ Θ' : EuclideanSpace ℝ (Fin 3) → M}
  {E G G' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {w w' : OpenPartialHomeomorph M VecThree} {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {q : M}

/-- The upward direction of a fan in terms of its chart. -/
theorem chartVector_single (hwΘ : ∀ v, w.symm v = Θ v) (hq : q ∈ w.source) :
    chartVector E w q (EuclideanSpace.single 2 σ) = σ • fanVelocity E Θ (w q) := by
  have h1 : (EuclideanSpace.single 2 σ : VecThree) =
      σ • EuclideanSpace.single 2 1 + (0 : ℝ) • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  have h2 : ⇑w.symm = Θ := funext hwΘ
  have h3 : ∀ y, y = q → ∀ Y : VecThree, (E q).symm Y = (E y).symm Y := by
    rintro _ rfl Y
    rfl
  rw [h1, chartVector_add_smul, zero_smul, add_zero, chartVector, h2]
  exact congrArg (σ • ·) (h3 _ ((hwΘ _).symm.trans (w.left_inv hq)) _)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

/-- The distance from the surface grows upwards along a fan. -/
theorem exists_le_inner_surface_chart (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E)
    (hG : IsFraming o G) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {c : VecThree} (hχ : ContinuousAt χ c)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (c + q)) Θ)
    (hwt : w.target = {v | 0 < σ * v 2}) (hwΘ : ∀ v, w.symm v = Θ v) {p : M}
    (hp : h p = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hpc : p ≠ χ c) (hγ : ∀ j, p ≠ γ j 1) :
    ∃ m > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source →
      m * 1 * ‖chartVector E w q (EuclideanSpace.single 2 σ)‖ ≤ inner ℝ
        (gradVec E (fun p => σ * h p) q) (chartVector E w q (EuclideanSpace.single 2 σ)) := by
  obtain ⟨m, hm, hev⟩ := exists_le_inner_surface hσ hE hG hh hχ hΘ hp hreg hpc hγ
  refine ⟨m, hm, ?_⟩
  filter_upwards [hev] with q hq hqw
  have h1 := hq (w q) (hwt.subset (w.map_source hqw)) ((hwΘ _).symm.trans (w.left_inv hqw))
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [chartVector_single hwΘ hqw, gradVec_const_mul E (hh.mdifferentiableAt (by simp)),
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hσσ, one_mul, norm_smul, hσ1, one_mul,
    mul_one]
  exact h1

/-- The distance from the discs grows upwards along a fan. -/
theorem exists_le_inner_disc_chart (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E)
    (hG : IsFraming o G) {B S : Set M} {c : VecThree} (hχ : ContinuousAt χ c)
    (hΘ : IsFan G B S γ σ (fun q => χ (c + q)) Θ)
    (hwt : w.target = {v | 0 < σ * v 2}) (hwΘ : ∀ v, w.symm v = Θ v) {p : M} (hpS : p ∉ S)
    (hpc : p ≠ χ c) (hγ : ∀ j, p ≠ γ j 1) (hp : p ∉ Θ '' {v | 0 < σ * v 2}) {K : M → ℝ}
    (hK : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 K q) (hdK : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K p ≠ 0)
    (hK0 : ∀ᶠ q in 𝓝 p, K q = 0 ↔ q ∉ Θ '' {v | 0 < σ * v 2}) :
    ∃ m > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source →
      m * (2 * |K q|) * ‖chartVector E w q (EuclideanSpace.single 2 σ)‖ ≤
        inner ℝ (gradVec E (K ^ 2) q) (chartVector E w q (EuclideanSpace.single 2 σ)) := by
  obtain ⟨m, hm, hev⟩ :=
    exists_le_mul_inner_disc hσ hE hG hχ hΘ hpS hpc hγ hp hK.self_of_nhds hdK hK0
  refine ⟨m, hm, ?_⟩
  filter_upwards [hev, hK] with q hq hqK hqw
  have h1 := hq (w q) (hwt.subset (w.map_source hqw)) ((hwΘ _).symm.trans (w.left_inv hqw))
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h2 : gradVec E (K ^ 2) q = (2 * K q) • gradVec E K q := by
    rw [gradVec, IsPresentedFraming.frameGradient_sq E (hqK.mdifferentiableAt (by simp))]
    rfl
  rw [chartVector_single hwΘ hqw, h2, real_inner_smul_left, real_inner_smul_right, norm_smul, hσ1,
    one_mul]
  linarith

variable [CompactSpace M]

/-- **The upward directions of two fans over the same discs**, read in any framing `E`, are joined
by fields without zeros. These do not change where both fans are equal, they point away from the
surface and from the inner points of the discs, and near the base points they do not approach the
discs too fast. -/
theorem exists_fanChords (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E) (hG : IsFraming o G)
    (hG' : IsFraming o G') (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hΘ' : IsFan G' {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ')
    (hU : Θ' '' {v | 0 < σ * v 2} = Θ '' {v | 0 < σ * v 2})
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = range (γ j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hUe : Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j)) :
    ∃ V : unitInterval × M → VecThree,
      ContinuousOn V (univ ×ˢ (Θ '' {v | 0 < σ * v 2})) ∧
      (∀ t, ∀ q ∈ Θ '' {v | 0 < σ * v 2}, V (t, q) ≠ 0) ∧
      (∀ v, 0 < σ * v 2 → ∃ c : ℝ, 0 < c ∧ V (0, Θ v) = (c * σ) • fanVelocity E Θ v) ∧
      (∀ v, 0 < σ * v 2 → ∃ c : ℝ, 0 < c ∧ V (1, Θ' v) = (c * σ) • fanVelocity E Θ' v) ∧
      (∀ t v, 0 < σ * v 2 → 2 ≤ ‖v‖ →
        ∃ c : ℝ, 0 < c ∧ V (t, Θ v) = (c * σ) • fanVelocity E Θ v) ∧
      (∀ p, h p = 0 → p ≠ χ !₂[0, σ / 2, 0] → (∀ j, p ≠ γ j 1) → ∃ c > 0, ∀ᶠ q in 𝓝 p,
        q ∈ Θ '' {v | 0 < σ * v 2} → ∀ t,
          c * ‖V (t, q)‖ ≤ σ * inner ℝ (gradVec E h q) (V (t, q))) ∧
      (∀ j, ∀ p ∈ meridianDisc (e j), 0 < σ * h p → ∃ c > 0, ∀ᶠ q in 𝓝 p,
        q ∈ Θ '' {v | 0 < σ * v 2} → ∀ t, c * |((e j).symm q).2| * ‖V (t, q)‖ ≤
          ((e j).symm q).2 * inner ℝ (gradVec E (fun q => ((e j).symm q).2) q) (V (t, q))) ∧
      ∀ j, ∃ C, ∀ᶠ q in 𝓝 (γ j 1), q ∈ Θ '' {v | 0 < σ * v 2} → ∀ t,
        -C * ((e j).symm q).2 ^ 2 * ‖V (t, q)‖ ≤
          ((e j).symm q).2 * inner ℝ (gradVec E (fun q => ((e j).symm q).2) q) (V (t, q)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hχc := hχ.1.continuous.continuousAt (x := !₂[0, σ / 2, 0])
  obtain ⟨w, hw, hws, hwt, hwΘ⟩ := exists_fanChart hΘ
  obtain ⟨w', hw', hws', hwt', hwΘ'⟩ := exists_fanChart hΘ'
  have hs : w'.source = w.source := hws'.trans (hU.trans hws.symm)
  obtain ⟨φ, c, c', Y, hφ, hc, hY, hYb, hYU, hYh, hYd, hYp⟩ := exists_fanPush hσ hh hreg hχ hoff hΘ
    hΘ' hU he hrim hd hUe hwt hwΘ hwt' hwΘ'
  rw [← hws] at hYU hφ hUe ⊢
  have hu : (EuclideanSpace.single 2 σ : VecThree) ≠ 0 := by simpa using hσ0
  have hup : ∀ x ∈ {v : VecThree | 0 < σ * v 2}, ∀ s : ℝ, 0 ≤ s →
      x + s • EuclideanSpace.single 2 σ ∈ {v : VecThree | 0 < σ * v 2} := fun x hx s hs => by
    have h1 : σ * (x + s • EuclideanSpace.single 2 σ : VecThree) 2 = σ * x 2 + s * (σ * σ) := by
      simp
      ring
    show 0 < σ * (x + s • EuclideanSpace.single 2 σ : VecThree) 2
    rw [h1, hσσ, mul_one]
    exact add_pos_of_pos_of_nonneg hx hs
  have hH := hwt.symm ▸ hup
  have hH' := hwt'.symm ▸ hup
  generalize hu' : (EuclideanSpace.single 2 σ : VecThree) = u at *
  -- the common part of both fans
  have hnorm : ∀ v : VecThree, 0 < σ * v 2 → ∀ s : ℝ, 0 ≤ s → ‖v‖ ≤ ‖v + s • u‖ := by
    intro v hv s hs
    have h1 : inner ℝ v (s • u) = s * (σ * v 2) := by
      rw [← hu', real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    have h2 := norm_add_sq_real v (s • u)
    rw [h1] at h2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by linarith [sq_nonneg ‖s • u‖, mul_nonneg hs hv.le])
  have hfar : ∀ v : VecThree, 0 < σ * v 2 → 2 ≤ ‖v‖ → w.symm v = w'.symm v ∧
      w.symm v ∈ χ '' closedBall !₂[0, σ / 2, 0] (1 / 2) := fun v hv hv2 => by
    have h1 := hΘ.2.2.2.2.2.1 v hv.le hv2
    rw [hwΘ, hwΘ', h1, hΘ'.2.2.2.2.2.1 v hv.le hv2]
    refine ⟨rfl, mem_image_of_mem χ (mem_closedBall_iff_norm.2 ?_)⟩
    rw [add_sub_cancel_left, norm_fanInversion, one_div]
    exact inv_anti₀ two_pos hv2
  have hw0 : ∀ q ∈ w.source, 0 < σ * w q 2 := fun q hq => hwt.subset (w.map_source hq)
  have hw0' : ∀ q ∈ w.source, 0 < σ * w' q 2 := fun q hq => hwt'.subset (w'.map_source (hs ▸ hq))
  have hww : ∀ q ∈ w.source, 2 ≤ ‖w q‖ ∨ 2 ≤ ‖w' q‖ → w' q = w q := fun q hq h1 => by
    have hq' : q ∈ w'.source := hs ▸ hq
    rcases h1 with h1 | h1
    · have h2 := (hfar (w q) (hw0 q hq) h1).1
      rw [w.left_inv hq] at h2
      rw [h2, w'.right_inv (hwt'.symm.subset (hw0 q hq))]
      rw [← h2]
    · have h2 := (hfar (w' q) (hw0' q hq) h1).1
      rw [w'.left_inv hq'] at h2
      rw [← h2, w.right_inv (hwt.symm.subset (hw0' q hq))]
      rw [h2]
  -- where a line has come far there is no push
  have hlift : ∀ q ∈ w.source, ∀ s : ℝ, 0 ≤ s → 2 ≤ ‖w' q + s • u‖ →
      Y q (liftPoint w' u (s, q)) = liftPoint w' u (s, q) ∧
        w (liftPoint w' u (s, q)) = w' q + s • u := fun q hq s h0 h2 => by
    have h3 := hup _ (hw0' q hq) s h0
    obtain ⟨h4, h5⟩ := hfar _ h3 h2
    rw [h4] at h5
    refine ⟨hYb _ h5 q, ?_⟩
    show w (w'.symm (w' q + s • u)) = _
    rw [← h4, w.right_inv (hwt.symm.subset h3)]
  have hend : ∀ q ∈ w.source, 0 < inner ℝ u (w (Y q (liftPoint w' u (2, q))) - w q) :=
      fun q hq => by
    have hi : ∀ x : VecThree, inner ℝ u x = σ * x 2 := fun x => by
      rw [← hu', EuclideanSpace.inner_single_left]
      simp
    have hσ1 : ∀ x : VecThree, σ * x 2 ≤ ‖x‖ := fun x => by
      have h1 := norm_inner_le_norm (𝕜 := ℝ) u x
      have h2 : ‖u‖ = 1 := by
        rw [← hu', PiLp.norm_single]
        rcases hσ with rfl | rfl <;> norm_num
      rw [hi, h2, one_mul] at h1
      exact (le_abs_self _).trans h1
    have h1 : σ * (w' q + (2 : ℝ) • u) 2 = σ * w' q 2 + 2 := by
      rw [← hi, inner_add_right, real_inner_smul_right, hi, hi, ← hu']
      simp [hσσ]
    obtain ⟨h4, h5⟩ := hlift q hq 2 zero_le_two (by linarith [hσ1 (w' q + (2 : ℝ) • u), hw0' q hq])
    rw [h4, h5, hi, PiLp.sub_apply, mul_sub, h1]
    by_cases h6 : 2 ≤ ‖w q‖
    · rw [hww q hq (Or.inl h6)]
      linarith
    · linarith [hσ1 (w q), hw0' q hq]
  have hsrc : ∀ᶠ q in 𝓝 (χ !₂[0, σ / 2, 0]), q ∈ w.source → 2 ≤ ‖w q‖ := by
    have h1 : IsCompact (Θ '' (closedBall 0 2 ∩ {v | 0 ≤ σ * v 2})) :=
      ((isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))).image_of_continuousOn
          (hΘ.1.mono inter_subset_right)
    filter_upwards [h1.isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨v, ⟨hv1, hv2⟩, hv3⟩
      have h2 := (eq_fanInversion_of_isFan hσ hχ hΘ hv2 (q := 0) (by simp) (by simpa using hv3)).1
      linarith [mem_closedBall_zero_iff.1 hv1])] with q hq hqw
    by_contra! h2
    exact hq ⟨w q, ⟨mem_closedBall_zero_iff.2 h2.le, (hw0 q hqw).le⟩,
      (hwΘ _).symm.trans (w.left_inv hqw)⟩
  have hchord : ∀ q ∈ w.source, 2 ≤ ‖w q‖ → ∀ s : ℝ, 0 ≤ s →
      Y q (liftPoint w' u (s, q)) = liftPoint w' u (s, q) ∧
        w (liftPoint w' u (s, q)) = w q + s • u := fun q hq h2 s h0 => by
    have h3 := hww q hq (Or.inl h2)
    rw [← h3] at h2 ⊢
    exact hlift q hq s h0 (h2.trans (hnorm _ (hw0' q hq) s h0))
  -- there are no loops near the boundary
  let IsGood : M → Prop := fun p => ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ l : ℝ, 0 < l →
    ¬ Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0)
      (𝓝 (-(l • u))) ∧
    ∀ s ∈ Ioc (0 : ℝ) 2, w (Y q (liftPoint w' u (s, q))) - w q ≠ -(l • u)
  have hgood : IsGood (χ !₂[0, σ / 2, 0]) := by
    filter_upwards [hsrc] with q hq hqU l hl
    have h1 := hchord q hqU (hq hqU)
    have h2 : ∀ s : ℝ, 0 < s → s • u ≠ -(l • u) := fun s hs0 h2 => by
      have h3 : (s + l) • u = 0 := by rw [add_smul, h2, neg_add_cancel]
      exact smul_ne_zero (by positivity) hu h3
    refine ⟨fun hZ => h2 1 one_pos ?_, fun s hs0 => ?_⟩
    · refine (one_smul ℝ u).trans (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hZ)
      filter_upwards [self_mem_nhdsWithin] with s hs0
      have hs1 : 0 < s := hs0
      rw [(h1 s hs1.le).1, (h1 s hs1.le).2, add_sub_cancel_left, inv_smul_smul₀ hs1.ne']
    · rw [(h1 s hs0.1.le).1, (h1 s hs0.1.le).2, add_sub_cancel_left]
      exact h2 s hs0.1
  have hYU' : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source := fun q _ z hz => hYU z hz q
  have hbelow : ∀ p ∉ w.source, p ≠ χ !₂[0, σ / 2, 0] →
      IsShortBelow w u p ∧ IsShortBelow w' u p := by
    refine fun p hp hpc => ⟨fun O hO => ?_, fun O hO => ?_⟩
    · have h1 := eventually_below_fan hσ hχc hΘ (hws ▸ hp) hpc hO
      rw [hu'] at h1
      filter_upwards [h1] with q hq hqw r hr hrt
      rw [hwΘ]
      exact hq _ (hw0 q hqw) ((hwΘ _).symm.trans (w.left_inv hqw)) r hr (hwt.subset hrt)
    · have h1 := eventually_below_fan hσ hχc hΘ' (hws' ▸ hs ▸ hp) hpc hO
      rw [hu'] at h1
      filter_upwards [h1] with q hq hqw r hr hrt
      rw [hwΘ']
      exact hq _ (hw0' q (hs ▸ hqw)) ((hwΘ' _).symm.trans (w'.left_inv hqw)) r hr (hwt'.subset hrt)
  have key : ∀ (p : M) (K ρ : M → ℝ), p ∉ w.source → p ≠ χ !₂[0, σ / 2, 0] →
      (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 K q) → (∀ q, 0 ≤ ρ q) →
      (∀ᶠ q in 𝓝 p, q ∈ w.source → 0 < ρ q) →
      (∃ m > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source →
        m * ρ q * ‖chartVector E w q u‖ ≤ inner ℝ (gradVec E K q) (chartVector E w q u)) →
      (∃ m > 0, ∀ᶠ q in 𝓝 p, q ∈ w'.source →
        m * ρ q * ‖chartVector E w' q u‖ ≤ inner ℝ (gradVec E K q) (chartVector E w' q u)) →
      (∀ᶠ z in 𝓝 p, ∀ q, K z ≤ K (Y q z)) → IsGood p ∧
      ∃ c > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ Z,
        Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0) (𝓝 Z) →
          ∀ X ∈ segment ℝ Z u ∪ segment ℝ Z (fderiv ℝ (w ∘ w'.symm) (w' q) u),
            c * ρ q * ‖chartVector E w q X‖ ≤
              inner ℝ (gradVec E K q) (chartVector E w q X) := by
    intro p K ρ hp hpc hK hρ hρ0 hm hm' hYK
    obtain ⟨ψ, hψ, κ, D, hpush, hev⟩ := hY p
    obtain ⟨hb, hb'⟩ := hbelow p hp hpc
    rw [hs] at hm'
    refine ⟨hb.eventually_not_loop hb' hw hw' hs hH hH' hYU' hpush hev ?_ hYK,
      exists_le_inner_of_tendsto hE hw hw' hs hH' hYU' hψ hpush hev (hK.mono fun q hq _ => hq) hρ hm
        hm' hYK⟩
    obtain ⟨m, hm0, hm⟩ := hm
    obtain ⟨m', hm0', hm'⟩ := hm'
    filter_upwards [hm, hm', hK, hρ0] with q hq hq' hqK hqρ hqU
    have hqU' : q ∈ w'.source := hs ▸ hqU
    have hd := hqK.mdifferentiableAt one_ne_zero
    have h1 := norm_pos_iff.2 (chartVector_ne_zero (E := E) hw hqU hu)
    have h2 := norm_pos_iff.2 (chartVector_ne_zero (E := E) hw' hqU' hu)
    have h3 := hqρ hqU
    rw [← inner_gradVec_chartVector (E := E) hw hqU hd,
      ← inner_gradVec_chartVector (E := E) hw' hqU' hd]
    exact ⟨hqK, lt_of_lt_of_le (by positivity) (hq hqU), lt_of_lt_of_le (by positivity) (hq' hqU)⟩
  have hsub : ∀ q ∈ w.source, 0 < σ * h q := fun q hq => not_le.1 (hUe.subset hq).1.2
  have hγ0 : ∀ j, h (γ j 1) = 0 := fun j => by
    obtain ⟨x, hx, hxγ⟩ := (hrim j).symm.subset (mem_range_self 1)
    have h1 := ((he j).eq_zero_iff x ((he j).disc_subset ⟨sphere_subset_closedBall hx.1, hx.2⟩)).2
      (mem_sphere_zero_iff_norm.1 hx.1)
    rw [← hxγ]
    exact (mul_eq_zero.1 h1).resolve_left hσ0
  have hχ0 : h (χ !₂[0, σ / 2, 0]) = 0 := by
    have h1 := hχ.2.2.2 !₂[0, σ / 2, 0]
    simpa using h1
  have hsurf := fun (p : M) (hp : h p = 0) (hpc : p ≠ χ !₂[0, σ / 2, 0]) (hγ : ∀ j, p ≠ γ j 1) =>
    key p (fun q => σ * h q) (fun _ => 1) (fun hpw => by simpa [hp] using hsub p hpw) hpc
      (.of_forall fun q => (contMDiff_const.mul hh).contMDiffAt.of_le (by simp))
      (fun _ => zero_le_one) (.of_forall fun _ _ => one_pos)
      (hu' ▸ exists_le_inner_surface_chart hσ hE hG hh hχc hΘ hwt hwΘ hp (hreg p hp) hpc hγ)
      (hu' ▸ exists_le_inner_surface_chart hσ hE hG' hh hχc hΘ' hwt' hwΘ' hp (hreg p hp) hpc hγ)
      (.of_forall fun z q => by rw [hYh])
  have hdisc := fun (j : Fin g) (p : M) (hp : p ∈ meridianDisc (e j)) (hp0 : 0 < σ * h p) => by
    have hpw : p ∉ w.source := fun h1 => (hUe.subset h1).2 (mem_iUnion.2 ⟨j, hp⟩)
    have hpc : p ≠ χ !₂[0, σ / 2, 0] := fun h1 => by simp [h1, hχ0] at hp0
    have hpγ : ∀ j, p ≠ γ j 1 := fun j h1 => by simp [h1, hγ0] at hp0
    have hpe : p ∈ (e j).target := by
      obtain ⟨x, hx, rfl⟩ := hp
      exact (e j).map_source ((he j).disc_subset hx)
    have hK : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 (fun q => ((e j).symm q).2) q := by
      filter_upwards [(e j).open_target.mem_nhds hpe] with q hq
      exact (contMDiffAt_symm_snd (he j) hq).of_le (by simp)
    have hK0 : ∀ᶠ q in 𝓝 p, ((e j).symm q).2 = 0 ↔ q ∉ w.source := by
      obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hp
      obtain rfl : t = 0 := ht
      exact eventually_symm_snd_eq_zero_iff (contMDiff_const.mul hh).continuous he hd hUe j
        (((he j).pos_iff _ ((he j).disc_subset ⟨hz, rfl⟩)).1 hp0)
    exact key p ((fun q => ((e j).symm q).2) ^ 2) (fun q => 2 * |((e j).symm q).2|) hpw hpc
      (hK.mono fun q hq => hq.pow 2) (fun _ => by positivity) (hK0.mono fun q hq hqw => by
        have := mt hq.1 (not_not.2 hqw)
        positivity)
      (hu' ▸ exists_le_inner_disc_chart hσ hE hG hχc hΘ hwt hwΘ hp0.not_ge hpc hpγ (hws ▸ hpw) hK
        (mfderiv_symm_snd_ne_zero (he j) hpe) (hws ▸ hK0))
      (hu' ▸ exists_le_inner_disc_chart hσ hE hG' hχc hΘ' hwt' hwΘ' hp0.not_ge hpc hpγ
        (hws' ▸ hs ▸ hpw) hK (mfderiv_symm_snd_ne_zero (he j) hpe) (hws' ▸ hs ▸ hK0))
      (hYd j p hp)
  have hγw : ∀ j, γ j 1 ∉ w.source := fun j hj => by simpa [hγ0] using hsub _ hj
  have hγc : ∀ j, γ j 1 ≠ χ !₂[0, σ / 2, 0] := fun j h1 => by
    refine hoff !₂[0, σ / 2, 0] ?_ j 1 h1.symm
    have h2 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h3 : ‖(!₂[0, σ / 2, 0] : VecThree)‖ = 1 / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [h2]
    rw [h3]
    norm_num
  have hbase : ∀ j, IsGood (γ j 1) := fun j => by
    obtain ⟨ψ, -, κ, D, hpush, hev⟩ := hY (γ j 1)
    obtain ⟨hb, hb'⟩ := hbelow (γ j 1) (hγw j) (hγc j)
    obtain ⟨h1, h2, h3, h4⟩ := hφ j
    obtain ⟨h5, h6, h7, h8⟩ := hc j
    refine hb.eventually_not_loop_base hb' hw hw' hs hH hH' hYU' h1 h2 h3 h5 h6 h7 h8 (hYp j) hu
      hpush hev ?_
    filter_upwards [(φ j).open_source.mem_nhds h2] with q hq using (h4 q hq).2
  obtain ⟨V, hV, hV0, hVu, hVw, hVs, hVb⟩ := exists_directionField hw hw' hs hu hH' hY hYU' hend
    fun p hp => by
      show IsGood p
      by_cases hpc : p = χ !₂[0, σ / 2, 0]
      · exact hpc ▸ hgood
      rcases lt_trichotomy (σ * h p) 0 with h0 | h0 | h0
      · filter_upwards [(contMDiff_const.mul hh).continuous.continuousAt.eventually
          (gt_mem_nhds h0)] with q hq hqw using absurd (hsub q hqw) hq.not_gt
      · by_cases hpγ : ∃ j, p = γ j 1
        · obtain ⟨j, rfl⟩ := hpγ
          exact hbase j
        · exact (hsurf p ((mul_eq_zero.1 h0).resolve_left hσ0) hpc (not_exists.1 hpγ)).1
      · by_cases hpd : ∃ j, p ∈ meridianDisc (e j)
        · obtain ⟨j, hj⟩ := hpd
          exact (hdisc j p hj h0).1
        · exact (hp (hUe.symm.subset ⟨⟨h0.le, h0.not_ge⟩, by simpa using hpd⟩)).elim
  have hΘw : ∀ v, 0 < σ * v 2 → Θ v ∈ w.source ∧ w (Θ v) = v := fun v hv => by
    rw [← hwΘ]
    exact ⟨w.map_target (hwt.symm.subset hv), w.right_inv (hwt.symm.subset hv)⟩
  refine ⟨fun x => chartVector E w x.2 (V (x.1, x.2)), ?_, fun t q hq =>
    chartVector_ne_zero hw hq (hV0 t t.2 q hq), fun v hv => ⟨1, one_pos, ?_⟩,
    fun v hv => ⟨1, one_pos, ?_⟩, fun t v hv hv2 => ⟨1, one_pos, ?_⟩, fun p hp hpc hpγ => ?_,
    fun j p hp hp0 => ?_, fun j => ?_⟩
  · have h1 : ContinuousOn (fun x : unitInterval × M => V (x.1, x.2)) (univ ×ˢ w.source) :=
      hV.comp (by fun_prop) fun x hx => ⟨x.1.2, hx.2⟩
    have h2 : ∀ X, ContinuousOn (fun x : unitInterval × M => chartVector E w x.2 X)
        (univ ×ˢ w.source) := fun X x hx =>
      ((continuousAt_chartVector hE hw hx.2 X).comp continuousAt_snd).continuousWithinAt
    refine (continuousOn_finsetSum (f := fun i (x : unitInterval × M) => V (x.1, x.2) i •
      chartVector E w x.2 (EuclideanSpace.single i 1)) Finset.univ fun i _ => ?_).congr
        fun x _ => chartVector_eq_sum _
    exact ((PiLp.continuous_apply 2 _ i).comp_continuousOn h1).smul (h2 _)
  · obtain ⟨h1, h2⟩ := hΘw v hv
    show chartVector E w (Θ v) (V (0, Θ v)) = _
    rw [hVu _ h1, ← hu', chartVector_single hwΘ h1, h2, one_mul]
  · have h1 : Θ' v ∈ w'.source ∧ w' (Θ' v) = v := by
      rw [← hwΘ']
      exact ⟨w'.map_target (hwt'.symm.subset hv), w'.right_inv (hwt'.symm.subset hv)⟩
    have h2 : Θ' v ∈ w.source := hs ▸ h1.1
    show chartVector E w (Θ' v) (V (1, Θ' v)) = _
    rw [hVw _ h2, chartVector_fderiv hw hw' h2 h1.1, ← hu', chartVector_single hwΘ' h1.1, h1.2,
      one_mul]
  · obtain ⟨h1, h2⟩ := hΘw v hv
    show chartVector E w (Θ v) (V (t, Θ v)) = _
    rw [hVs _ h1 (fun s hs => hchord _ h1 (h2.symm ▸ hv2) s hs.1.le) t t.2, ← hu',
      chartVector_single hwΘ h1, h2, one_mul]
  · obtain ⟨c, hc0, hcp⟩ := (hsurf p hp hpc hpγ).2
    refine ⟨c, hc0, ?_⟩
    filter_upwards [hcp, hVb p fun h1 => by simpa [hp] using hsub p h1] with q hq hqV hqw t
    obtain ⟨Z, hZ, hZt⟩ := hqV hqw
    have h1 := hq hqw Z hZ _ (hZt t t.2)
    rwa [gradVec_const_mul E (hh.mdifferentiableAt (by simp)), real_inner_smul_left, mul_one] at h1
  · obtain ⟨c, hc0, hcp⟩ := (hdisc j p hp hp0).2
    have hpe : p ∈ (e j).target := by
      obtain ⟨x, hx, rfl⟩ := hp
      exact (e j).map_source ((he j).disc_subset hx)
    refine ⟨c, hc0, ?_⟩
    filter_upwards [hcp, hVb p fun h1 => (hUe.subset h1).2 (mem_iUnion.2 ⟨j, hp⟩),
      (e j).open_target.mem_nhds hpe] with q hq hqV hqe hqw t
    obtain ⟨Z, hZ, hZt⟩ := hqV hqw
    have h1 := hq hqw Z hZ _ (hZt t t.2)
    have h2 : gradVec E ((fun q => ((e j).symm q).2) ^ 2) q =
        (2 * ((e j).symm q).2) • gradVec E (fun q => ((e j).symm q).2) q := by
      rw [gradVec, IsPresentedFraming.frameGradient_sq E
        ((contMDiffAt_symm_snd (he j) hqe).mdifferentiableAt (by simp))]
      rfl
    rw [h2, real_inner_smul_left] at h1
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hφ j
    obtain ⟨h5, h6, h7, h8⟩ := hc j
    obtain ⟨C, hC⟩ := exists_le_inner_base hE hw hw' hs hH' hYU' h1 h2 h3 h5 h6 h7 h8 (hYp j)
    refine ⟨C, ?_⟩
    filter_upwards [hC, hVb _ (hγw j), (φ j).open_source.mem_nhds h2] with q hq hqV hqφ hqw t
    obtain ⟨Z, hZ, hZt⟩ := hqV hqw
    have h9 := hq hqw Z hZ _ (hZt t t.2)
    have h10 : (fun x => φ j x 0) =ᶠ[𝓝 q] fun x => ((e j).symm x).2 := by
      filter_upwards [(φ j).open_source.mem_nhds hqφ] with x hx using (h4 x hx).1
    have h11 : gradVec E (fun x => φ j x 0) q = gradVec E (fun x => ((e j).symm x).2) q := by
      ext i
      exact congrArg (fun L : VecThree →L[ℝ] ℝ => L (E q (EuclideanSpace.single i 1)))
        h10.mfderiv_eq
    rwa [h11, (h4 q hqφ).1] at h9

end FurtherProofs.KuperbergFramed
