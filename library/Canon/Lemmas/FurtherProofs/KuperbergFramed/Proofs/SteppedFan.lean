/-
The first vector of a framing with a fan is turned to the fans.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldOnDisc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanNumber
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slab.FanField

/-!
# The first vector is turned to the fans

The first vector of a framing nowhere points against a fan of a handlebody, cut along discs. It is
turned, while it stays as it is near the surface and near the ball around the singular point of the
combing, until it is equal to this fan away from the surface and the discs, and equal to fans which
leave the base points on the discs. It still nowhere points against the fan of the handlebody.

## Main definitions

* `FurtherProofs.KuperbergFramed.IsSteppedField F h σ γ χ Θ N V b`: the path `b` of vectors turns
  the first vector of the framing `F` in this way.

## Main results

* `FurtherProofs.KuperbergFramed.exists_tendsto_fanField`: the limits of the direction of a fan at
  the discs.
* `FurtherProofs.KuperbergFramed.exists_isSteppedField`: the path on one side of the surface.
* `FurtherProofs.KuperbergFramed.exists_isSteppedField_both`: one path for both sides.
-/

open Set Metric Filter Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ Θ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- In the coordinates of the framing `F` the vectors `b (t, p)` turn its first vector to fans on the
side `0 ≤ σ * h p`, outside `N` and `V`, and nowhere against the fan `Θ`. They stay as they are near
the surface and near the unit ball of the chart `χ`. -/
structure IsSteppedField (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (h : M → ℝ) (σ : ℝ) {g : ℕ} (γ : Fin g → Circle → M) (χ Θ : EuclideanSpace ℝ (Fin 3) → M)
    (N V : Set M) (b : unitInterval × M → VecThree) : Prop where
  /-- The path is continuous. -/
  continuous : Continuous b
  /-- There are no zeros. -/
  ne_zero : ∀ z, b z ≠ 0
  /-- The path starts at the first vector. -/
  zero : ∀ p, b (0, p) = EuclideanSpace.single 0 1
  /-- Near the surface and the ball nothing changes. -/
  rest : ∀ p, h p = 0 ∨ p ∈ χ '' closedBall 0 1 →
    ∀ᶠ q in 𝓝 p, ∀ t, b (t, q) = EuclideanSpace.single 0 1
  /-- At the end the vectors do not point against the fan of the handlebody. -/
  angle : ∀ p, 0 < σ * h p → p ∉ χ '' closedBall 0 1 → ∃ κ < 1, ∀ᶠ q in 𝓝 p, ∀ v, 0 < σ * v 2 →
    Θ v = q → σ * inner ℝ (fanVelocity F Θ v) (b (1, q)) ≤ κ * ‖fanVelocity F Θ v‖ * ‖b (1, q)‖
  /-- On the discs outside `N` they end in the fans which leave the base points. -/
  disc : ∃ d : Fin g → ℂ → M,
    (∀ j, (∀ z, ‖z‖ ≤ 1 → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (d j) z ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (d j) z)) ∧
      InjOn (d j) (closedBall 0 1) ∧ d j '' sphere 0 1 = range (γ j) ∧ d j 1 = γ j 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → d j z ∉ N → 0 < σ * h (d j z) ∧
        F (d j z) (b (1, d j z)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (d j) z (z - 1 : ℂ)) ∧
    Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, d j '' closedBall 0 1
  /-- On the rest of the side outside `V` they end in the given fan. -/
  ball : ∀ v, 0 < σ * v 2 → Θ v ∉ V → ∃ c : ℝ, 0 < c ∧ F (Θ v) (b (1, Θ v)) =
    -(σ * c) • mfderiv (𝓡 3) (𝓡 3) Θ v (EuclideanSpace.single 2 1)

variable [T2Space M]

/-- **The limits of the direction of a fan at a disc** point away from it, to both sides. -/
theorem exists_tendsto_fanField (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hγ : ∀ j z, h (γ j z) = 0) {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hU : Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j))
    {W : M → VecThree}
    (hW : ∀ v, 0 < σ * v 2 → W (Θ v) = (‖fanVelocity F Θ v‖⁻¹ * σ) • fanVelocity F Θ v)
    (j : Fin g) {z : ℂ} (hz : ‖z‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ v, Tendsto W (𝓝[discSide (Θ '' {v | 0 < σ * v 2}) (e j) ε] e j (z, 0)) (𝓝 v) ∧
      0 < ε * inner ℝ (gradVec F (fun q => ((e j).symm q).2) (e j (z, 0))) v ∧
      ∀ c : ℝ, 0 ≤ c → EuclideanSpace.single 0 1 ≠ c • v := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hW1 (q : M) (hq : q ∈ Θ '' {v | 0 < σ * v 2}) : ‖W q‖ = 1 := by
    obtain ⟨v, hv, rfl⟩ := hq
    rw [hW v hv, norm_smul, norm_mul, norm_inv, norm_norm, hσ1, mul_one,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1))]
  obtain ⟨v, hv, hvc⟩ := exists_tendsto_fan_disc hσ hF hF hh hχ hΘ he hd hU (W := W)
    (fun v hv => ⟨‖fanVelocity F Θ v‖⁻¹, inv_pos.2 (norm_pos_iff.2
      (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)), hW v hv⟩) j hz hε
  have : (𝓝[discSide (Θ '' {v | 0 < σ * v 2}) (e j) ε] e j (z, 0)).NeBot :=
    neBot_discSide he hd hU j hz hε
  have hv' : Tendsto W (𝓝[discSide (Θ '' {v | 0 < σ * v 2}) (e j) ε] e j (z, 0)) (𝓝 v) := by
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hW1 q hq.1, inv_one, one_smul]
  have hzs : (z, (0 : ℝ)) ∈ (e j).source :=
    (he j).disc_subset ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
  have hzt := (e j).map_source hzs
  have hpos : 0 < σ * h (e j (z, 0)) := ((he j).pos_iff _ hzs).2 hz
  have hz0 : h (e j (z, 0)) ≠ 0 := fun h0 => by simp [h0] at hpos
  refine ⟨v, hv', ?_, fun c hc => by simpa using hvc c hc⟩
  obtain ⟨m, hm, h1⟩ := exists_le_mul_inner_disc hσ hF hF (hχ.1.continuous.continuousAt) hΘ
    hpos.not_ge (fun h0 => hz0 (by
      rw [h0, ← sign_eq_zero_iff, hχ.2.2.2]
      simp)) (fun i h0 => hz0 (by rw [h0, hγ])) (fun hp => by
      rw [hU] at hp
      exact hp.2 (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩⟩))
    ((contMDiffAt_symm_snd (he j) hzt).of_le (by simp)) (mfderiv_symm_snd_ne_zero (he j) hzt)
    (eventually_symm_snd_eq_zero_iff (hh.continuous.const_smul σ) he hd hU j hz)
  refine hm.trans_le (ge_of_tendsto (((((continuousAt_gradVec hF
    ((contMDiffAt_symm_snd (he j) hzt).of_le (by simp))).tendsto.mono_left
      nhdsWithin_le_nhds).inner hv').const_mul ε)) ?_)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q hq hqU
  obtain ⟨⟨v, hv, rfl⟩, hq0⟩ := hqU
  have h2 := hq v hv rfl
  have h3 : 0 < ‖fanVelocity F Θ v‖ := norm_pos_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)
  have h4 : ((e j).symm (Θ v)).2 = ε * |((e j).symm (Θ v)).2| := by
    rcases hε with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]
      ring
  have h5 : 0 < |((e j).symm (Θ v)).2| := abs_pos.2 fun h => by simp [h] at hq0
  rw [hW v hv, real_inner_smul_right]
  have h6 : m * ‖fanVelocity F Θ v‖ ≤
      ε * (σ * inner ℝ (gradVec F (fun q => ((e j).symm q).2) (Θ v)) (fanVelocity F Θ v)) := by
    refine le_of_mul_le_mul_left ?_ h5
    linear_combination h2 + (σ * inner ℝ (gradVec F (fun q => ((e j).symm q).2) (Θ v))
      (fanVelocity F Θ v)) * h4
  rw [← le_div_iff₀ h3] at h6
  exact h6.trans_eq (by ring)

/-- A vector which is no non-negative multiple of a unit vector makes an angle with it. -/
theorem inner_lt_norm {w u : VecThree} (hw : ‖w‖ = 1) (hu : ∀ c : ℝ, 0 ≤ c → u ≠ c • w) :
    inner ℝ w u < ‖u‖ := by
  refine lt_of_le_of_ne (by simpa [hw] using real_inner_le_norm w u) fun h => ?_
  have h1 : inner ℝ w u = ‖w‖ * ‖u‖ := by rw [h, hw, one_mul]
  have h2 := inner_eq_norm_mul_iff_real.1 h1
  rw [hw, one_smul] at h2
  exact hu ‖u‖ (norm_nonneg u) h2.symm

/-- **The first vector of a framing with a fan is turned to the fans**: on the discs to the fans
which leave the base points, in the rest of the handlebody to the given one. It stays as it is near
the surface and the ball of the chart, and at the end it nowhere points against the fan. -/
theorem exists_isSteppedField [CompactSpace M] (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {N V : Set M} (hN : IsOpen N) (hSN : ∀ p, h p = 0 → p ∈ N) (hχN : χ '' closedBall 0 1 ⊆ N)
    (hV : IsOpen V) (hNV : N ⊆ V)
    (hdV : ∀ p, 0 < σ * h p → p ∉ Θ '' {v | 0 < σ * v 2} → p ∈ V) :
    ∃ b, IsSteppedField F h σ γ χ Θ N V b := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨e, he, hrim, hd, hA, hU⟩ := exists_fanCharts hσ hF hh hreg hχ hoff hΘ
  obtain ⟨W₀, hW₀, -, hWc₀⟩ := exists_fanField hσ hF hh hreg hχ.1.continuous.continuousAt hΘ
  let W : M → VecThree := fun p => σ • W₀ p
  have hWc : ContinuousOn W (Θ '' {v | 0 < σ * v 2}) := fun p hp =>
    ((hWc₀ p (.inl hp)).mono subset_union_left).const_smul σ
  have hW (v : VecThree) (hv : 0 < σ * v 2) :
      W (Θ v) = (‖fanVelocity F Θ v‖⁻¹ * σ) • fanVelocity F Θ v := by
    simp only [W, hW₀ v hv, smul_smul, mul_comm]
  choose R hR hRs hRe using fun j => exists_chartReading (he j) hF
  have hk : Continuous fun p => σ * h p := continuous_const.mul hh.continuous
  have hsrc (j : Fin g) (z : ℂ) (hz : ‖z‖ ≤ 1) : (z, (0 : ℝ)) ∈ (e j).source :=
    (he j).disc_subset ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have hdisc (j : Fin g) (z : ℂ) (hz : ‖z‖ ≤ 1) : e j (z, 0) ∈ meridianDisc (e j) :=
    mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have hγ0 (j : Fin g) (z : Circle) : h (γ j z) = 0 := by
    obtain ⟨p, hp, hpz⟩ := (hrim j).superset (mem_range_self z)
    have h1 := ((he j).eq_zero_iff p ((he j).disc_subset ⟨sphere_subset_closedBall hp.1, hp.2⟩)).2
      (mem_sphere_zero_iff_norm.1 hp.1)
    exact hpz ▸ (mul_eq_zero.1 h1).resolve_left hσ0
  have hu (j : Fin g) : ∃ u : Circle, e j (u, 0) = γ j 1 := by
    obtain ⟨p, hp, hp1⟩ := (hrim j).superset (mem_range_self 1)
    have h1 : p = (p.1, 0) := Prod.ext rfl hp.2
    exact ⟨⟨p.1, hp.1⟩, (congrArg (e j) h1).symm.trans hp1⟩
  choose u hu using hu
  let U : Set M := Θ '' {v | 0 < σ * v 2}
  have hUo : IsOpen U := by
    obtain ⟨w, -, hws, -⟩ := exists_fanChart hΘ
    exact (hws ▸ w.open_source : IsOpen (Θ '' {v | 0 < σ * v 2}))
  have hW1 (q : M) (hq : q ∈ U) : ‖W q‖ = 1 := by
    obtain ⟨v, hv, rfl⟩ := hq
    rw [hW v hv, norm_smul, norm_mul, norm_inv, norm_norm, hσ1, mul_one,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1))]
  have hlim (j : Fin g) (ε : ℝ) (z : ℂ) : ∃ v, ‖z‖ < 1 → ε = 1 ∨ ε = -1 →
      Tendsto W (𝓝[discSide U (e j) ε] e j (z, 0)) (𝓝 v) ∧
      0 < ε * inner ℝ (gradVec F (fun q => ((e j).symm q).2) (e j (z, 0))) v ∧
      ∀ c : ℝ, 0 ≤ c → EuclideanSpace.single 0 1 ≠ c • v := by
    by_cases hz : ‖z‖ < 1 ∧ (ε = 1 ∨ ε = -1)
    · obtain ⟨v, hv⟩ := exists_tendsto_fanField hσ hF hh hχ hΘ hγ0 he hd hU hW j hz.1 hz.2
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
  choose v hv using hlim
  -- the places where nothing changes
  let C : Set M := {p | σ * h p ≤ 0} ∪ χ '' closedBall 0 1
  have hC : IsClosed C := (isClosed_le hk continuous_const).union
    ((isCompact_closedBall 0 1).image hχ.1.continuous).isClosed
  have hCN : C ⊆ N ∪ {p | σ * h p < 0} := by
    rintro p (hp | hp)
    · rcases (show σ * h p ≤ 0 from hp).eq_or_lt with h0 | h0
      · exact .inl (hSN p ((mul_eq_zero.1 h0).resolve_left hσ0))
      · exact .inr h0
    · exact .inl (hχN hp)
  have hNo : IsOpen (N ∪ {p | σ * h p < 0}) := hN.union (isOpen_lt hk continuous_const)
  obtain ⟨O, hO, hCO, hON⟩ := normal_exists_closure_subset hC hNo hCN
  obtain ⟨μ, hμ0, hμ1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hNo.isClosed_compl (disjoint_compl_right_iff_subset.2 hON)
  have hUn (j : Fin g) : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ z, ‖z‖ < 1 → e j (z, s) ∈ U := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) 1, (z, s) ∈ (e j).source ∧
        (e j (z, s) ∈ U ↔ 0 < σ * h (e j (z, s)) ∧ ((e j).symm (e j (z, s))).2 ≠ 0) :=
      (isCompact_closedBall 0 1).eventually_forall_of_forall_eventually fun z hz => by
        have hz1 := mem_closedBall_zero_iff.1 hz
        have h2 : Tendsto (fun q : ℝ × ℂ => (q.2, q.1)) (𝓝 (0, z)) (𝓝 (z, 0)) :=
          (continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), z)
        exact h2.eventually (((e j).open_source.eventually_mem (hsrc j z hz1)).and
          (((e j).continuousAt (hsrc j z hz1)).eventually
            (eventually_mem_iff_of_mem_meridianDisc he hd hU (hdisc j z hz1))))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0 z hz
    obtain ⟨h2, h3⟩ := hs z (mem_closedBall_zero_iff.2 hz.le)
    exact h3.2 ⟨((he j).pos_iff _ h2).2 hz, by rwa [(e j).left_inv h2]⟩
  have hUd (p : M) (hp : p ∉ U) (h0 : 0 < σ * h p) : ∃ j z, ‖z‖ < 1 ∧ e j (z, 0) = p := by
    obtain ⟨j, ⟨z, x⟩, ⟨hz, hx⟩, rfl⟩ : ∃ j, p ∈ meridianDisc (e j) := by
      by_contra! h1
      exact hp (hU.superset ⟨⟨h0.le, h0.not_ge⟩, fun h2 => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h2
        exact h1 j hj⟩)
    obtain rfl : x = 0 := hx
    exact ⟨j, z, ((he j).pos_iff _ (hsrc j z (mem_closedBall_zero_iff.1 hz))).1 h0, rfl⟩
  obtain ⟨b, hb, hb0, hb1, hbC, hbU, hbd, hbμ, hbA⟩ := exists_field_turn_discs (U := U) (V := W)
    (b := fun _ => EuclideanSpace.single 0 1) (L := R) (v := v) (w := fun j z => z - u j)
    (A := {p | 0 ≤ σ * h p} ∩ Vᶜ) (fun j => (he j).disc_subset) hd hUo
    (fun j => disjoint_left.2 fun p hp hpd => (hU.subset hp).2 (mem_iUnion.2 ⟨j, hpd⟩)) hUn hR
    continuous_const (fun p => by simp) hWc (fun p hp h0 => by simpa [h0] using hW1 p hp)
    (fun p hp c hc => by
      have h1 := ne_smul_of_isFan hσ hΘ (E := F) (W := W) (fun v hv => ⟨‖fanVelocity F Θ v‖⁻¹,
        inv_pos.2 (norm_pos_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)), hW v hv⟩) hp hc
      simpa using h1)
    (fun j z hz ε hε => by
      obtain ⟨h1, h2, h3⟩ := hv j ε z hz hε
      exact ⟨h1, by rwa [hRs j _ ((e j).map_source (hsrc j z hz.le))], h3⟩)
    (fun j => by fun_prop) (fun j z hz h0 => by
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      rw [sub_eq_zero.1 h0, Circle.norm_coe] at h1
      exact h1.false) hC
    (fun j z hz => .inl (((he j).eq_zero_iff _ (hsrc j z hz.le)).2 hz).le)
    (fun p hp => (le_or_gt (σ * h p) 0).imp .inl (hUd p hp))
    μ.continuous (eventually_nhdsSet_iff_exists.2 ⟨O, hO, hCO, fun p hp => hμ0 (subset_closure hp)⟩)
    ((isClosed_le continuous_const hk).inter hV.isClosed_compl)
    (fun p hp => by
      by_contra h0
      refine hp.2 (hdV p ((show 0 ≤ σ * h p from hp.1).lt_of_ne fun h1 => hp.2 (hNV (hSN p ?_))) h0)
      exact (mul_eq_zero.1 h1.symm).resolve_left hσ0)
    (disjoint_left.2 fun p hp hpC => by
      rcases hCN hpC with h0 | h0
      · exact hp.2 (hNV h0)
      · exact (show σ * h p < 0 from h0).not_ge hp.1)
  -- the angle between the field and the fan near a point
  have hangle (p : M) (l : Filter M) (hl : l ≤ 𝓝 p) (w : VecThree) (hw : Tendsto W l (𝓝 w))
      (hw1 : ‖w‖ = 1) (hbw : ∀ c : ℝ, 0 ≤ c → b (1, p) ≠ c • w) :
      ∃ κ < 1, ∀ᶠ q in l, inner ℝ (W q) (b (1, q)) ≤ κ * ‖b (1, q)‖ := by
    have hp := norm_pos_iff.2 (hb0 (1, p))
    obtain ⟨κ, hκ, hκ1⟩ := exists_between ((div_lt_one hp).2 (inner_lt_norm hw1 hbw))
    have h1 : Tendsto (fun q => b (1, q)) l (𝓝 (b (1, p))) :=
      ((hb.comp (Continuous.prodMk_right 1)).tendsto p).mono_left hl
    refine ⟨κ, hκ1, ((((hw.inner h1).div h1.norm hp.ne').eventually (gt_mem_nhds hκ)).mono
      fun q hq => ?_)⟩
    exact ((div_lt_iff₀ (norm_pos_iff.2 (hb0 (1, q)))).1 hq).le
  have hfan (v : VecThree) (hv : 0 < σ * v 2) (κ : ℝ)
      (h1 : inner ℝ (W (Θ v)) (b (1, Θ v)) ≤ κ * ‖b (1, Θ v)‖) :
      σ * inner ℝ (fanVelocity F Θ v) (b (1, Θ v)) ≤
        κ * ‖fanVelocity F Θ v‖ * ‖b (1, Θ v)‖ := by
    have h2 : 0 < ‖fanVelocity F Θ v‖ := norm_pos_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)
    rw [hW v hv, real_inner_smul_left, mul_assoc, inv_mul_le_iff₀ h2] at h1
    exact h1.trans_eq (by ring)
  -- the discs
  have hn (j : Fin g) (z : ℂ) : ‖(u j : ℂ) * z‖ = ‖z‖ := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hde (j : Fin g) (z : ℂ) (hz : ‖z‖ ≤ 1) : (u j * z, (0 : ℝ)) ∈ (e j).source :=
    hsrc j _ ((hn j z).trans_le hz)
  have hι (j : Fin g) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => ((u j : ℂ) * z, (0 : ℝ)) :=
    ContDiff.contMDiff (by fun_prop)
  have hes (j : Fin g) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e j) (u j * z, 0) :=
    (he j).contMDiffOn.contMDiffAt ((e j).open_source.mem_nhds (hde j z hz))
  have hdd (j : Fin g) (z : ℂ) (hz : ‖z‖ ≤ 1) (w : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z : ℂ => e j (u j * z, 0)) z w =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e j) (u j * z, 0) ((u j * w, 0) : ℂ × ℝ) := by
    refine (mfderiv_comp_apply (I' := 𝓘(ℝ, ℂ × ℝ)) (g := e j)
      (f := fun z : ℂ => ((u j : ℂ) * z, (0 : ℝ))) z ((hes j z hz).mdifferentiableAt (by simp))
      ((hι j).mdifferentiable (by simp) z) w).trans ?_
    have h1 : HasFDerivAt (fun z : ℂ => ((u j : ℂ) * z, (0 : ℝ)))
        (((u j : ℂ) • ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)) z :=
      ((hasFDerivAt_id z).const_mul (u j : ℂ)).prodMk (hasFDerivAt_const 0 z)
    rw [mfderiv_eq_fderiv, h1.fderiv]
    rfl
  have hrot (j : Fin g) (s : ℝ → Prop) (z : ℂ) (hz : s ‖z‖) : ∃ z', s ‖z'‖ ∧ (u j : ℂ) * z' = z :=
    ⟨(u j : ℂ)⁻¹ * z, by rwa [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul],
      mul_inv_cancel_left₀ (Circle.coe_ne_zero _) z⟩
  refine ⟨b, hb, hb0, hb1, fun p hp => hbC p (hp.imp (fun h0 => by simp [h0]) id),
    fun p hp hpχ => ?_, ⟨fun j z => e j (u j * z, 0),
    fun j => ⟨fun z hz => ⟨(hes j z hz).comp z (hι j z), fun w w' hw => ?_⟩,
      fun z hz z' hz' h => ?_, ?_, ?_, fun z hz hzN => ?_⟩, ?_⟩, fun v hv hvV => ?_⟩
  · by_cases hpU : p ∈ U
    · obtain ⟨κ, hκ, h1⟩ := hangle p (𝓝 p) le_rfl (W p) (hWc.continuousAt (hUo.mem_nhds hpU))
        (hW1 p hpU) (hbU 1 p hpU)
      refine ⟨κ, hκ, h1.mono fun q hq v hv hvq => ?_⟩
      subst hvq
      exact hfan v hv κ hq
    · obtain ⟨j, z, hz, rfl⟩ := hUd p hpU hp
      have key (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ∃ κ < 1, ∀ᶠ q in 𝓝[discSide U (e j) ε] e j (z, 0),
          inner ℝ (W q) (b (1, q)) ≤ κ * ‖b (1, q)‖ := by
        have : (𝓝[discSide U (e j) ε] e j (z, 0)).NeBot := neBot_discSide he hd hU j hz hε
        obtain ⟨h1, -⟩ := hv j ε z hz hε
        refine hangle _ _ nhdsWithin_le_nhds _ h1 ?_ (hbd 1 j z hz ε hε)
        refine tendsto_nhds_unique h1.norm (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with q hq using (hW1 q hq.1).symm
      obtain ⟨κ₁, hκ₁, h1⟩ := key 1 (.inl rfl)
      obtain ⟨κ₂, hκ₂, h2⟩ := key (-1) (.inr rfl)
      refine ⟨max κ₁ κ₂, max_lt hκ₁ hκ₂, ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.1 h1, eventually_nhdsWithin_iff.1 h2,
        eventually_mem_iff_of_mem_meridianDisc he hd hU (hdisc j z hz.le)] with q h1 h2 h3 v hv hvq
      subst hvq
      refine hfan v hv _ ?_
      have h4 : Θ v ∈ U := ⟨v, hv, rfl⟩
      have h5 := norm_nonneg (b (1, Θ v))
      rcases (h3.1 h4).2.lt_or_gt with h6 | h6
      · exact (h2 ⟨h4, by linarith⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h5)
      · exact (h1 ⟨h4, by linarith⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h5)
  · have h1 := (hdd j z hz w).symm.trans (hw.trans (hdd j z hz w'))
    have hed : (e j).MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
      ⟨(he j).contMDiffOn.mdifferentiableOn (by simp),
        (he j).contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    exact mul_left_cancel₀ (M₀ := ℂ) (Circle.coe_ne_zero (u j))
      (congrArg Prod.fst (hed.mfderiv_injective (hde j z hz) h1))
  · exact mul_left_cancel₀ (Circle.coe_ne_zero (u j)) (congrArg Prod.fst
      ((e j).injOn (hde j z (mem_closedBall_zero_iff.1 hz))
        (hde j z' (mem_closedBall_zero_iff.1 hz')) h))
  · rw [← hrim]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(u j * z, 0), ⟨mem_sphere_zero_iff_norm.2 ((hn j z).trans
        (mem_sphere_zero_iff_norm.1 hz)), rfl⟩, rfl⟩
    · rintro _ ⟨⟨z, x⟩, ⟨hz, hx⟩, rfl⟩
      obtain ⟨z', hz', rfl⟩ := hrot j (· = 1) z (mem_sphere_zero_iff_norm.1 hz)
      obtain rfl : x = 0 := hx
      exact ⟨z', mem_sphere_zero_iff_norm.2 hz', rfl⟩
  · simpa using hu j
  · have h1 : ‖(u j : ℂ) * z‖ ≤ 1 := (hn j z).trans_le hz
    have h2 : 0 < σ * h (e j (u j * z, 0)) := by
      rcases h1.lt_or_eq with h2 | h2
      · exact ((he j).pos_iff _ (hde j z hz)).2 h2
      · have h3 := ((he j).eq_zero_iff _ (hde j z hz)).2 h2
        exact (hzN (hSN _ ((mul_eq_zero.1 h3).resolve_left hσ0))).elim
    refine ⟨h2, Eq.trans ?_ (hdd j z hz (z - 1)).symm⟩
    rw [hbμ j _ h1 (hμ1 fun h3 => h3.elim hzN fun h4 => (show _ < (0 : ℝ) from h4).not_ge h2.le),
      hRe j _ (hde j z hz), mul_sub, mul_one]
  · rw [hU]
    refine congrArg _ (iUnion_congr fun j => Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨z, x⟩, ⟨hz, hx⟩, rfl⟩
      obtain ⟨z', hz', rfl⟩ := hrot j (· ≤ 1) z (mem_closedBall_zero_iff.1 hz)
      obtain rfl : x = 0 := hx
      exact ⟨z', mem_closedBall_zero_iff.2 hz', rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hdisc j _ ((hn j z).trans_le (mem_closedBall_zero_iff.1 hz))
  · refine ⟨‖fanVelocity F Θ v‖⁻¹, inv_pos.2 (norm_pos_iff.2
      (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)), ?_⟩
    have h1 : 0 < σ * h (Θ v) := not_le.1 (hU.subset (⟨v, hv, rfl⟩ : Θ v ∈ U)).1.2
    rw [hbA _ ⟨h1.le, hvV⟩, hW v hv, ← neg_smul, map_smul, mul_comm σ]
    exact congrArg _ ((F (Θ v)).apply_symm_apply _)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The condition depends on the vectors on one side only. -/
theorem IsSteppedField.congr {N V : Set M} {b b' : unitInterval × M → VecThree}
    (hb : IsSteppedField F h σ γ χ Θ N V b) (hh : Continuous h)
    (hU : Θ '' {v | 0 < σ * v 2} ⊆ {p | 0 < σ * h p}) (hb' : Continuous b') (h0 : ∀ z, b' z ≠ 0)
    (h1 : ∀ p, b' (0, p) = EuclideanSpace.single 0 1)
    (h2 : ∀ p, h p = 0 ∨ p ∈ χ '' closedBall 0 1 →
      ∀ᶠ q in 𝓝 p, ∀ t, b' (t, q) = EuclideanSpace.single 0 1)
    (h3 : ∀ p, 0 < σ * h p → b' (1, p) = b (1, p)) : IsSteppedField F h σ γ χ Θ N V b' where
  continuous := hb'
  ne_zero := h0
  zero := h1
  rest := h2
  angle := fun p hp hpχ => by
    obtain ⟨κ, hκ, h4⟩ := hb.angle p hp hpχ
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [h4, (continuous_const.mul hh).continuousAt.eventually (lt_mem_nhds hp)]
      with q hq hq0
    rwa [h3 q hq0]
  disc := by
    obtain ⟨d, hd, hdU⟩ := hb.disc
    refine ⟨d, fun j => ?_, hdU⟩
    obtain ⟨h4, h5, h6, h7, h8⟩ := hd j
    refine ⟨h4, h5, h6, h7, fun z hz hzN => ?_⟩
    obtain ⟨h9, h10⟩ := h8 z hz hzN
    exact ⟨h9, by rwa [h3 _ h9]⟩
  ball := fun v hv hvV => by
    rw [h3 _ (hU ⟨v, hv, rfl⟩)]
    exact hb.ball v hv hvV

/-- **One path for both sides of the surface**: the paths are equal near the surface. -/
theorem exists_isSteppedField_both [CompactSpace M] {α β : Fin g → Circle → M}
    {Θ₁ Θ₂ : VecThree → M} (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ α j z ∧ χ v ≠ β j z)
    (hΘ₁ : IsFan F {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} α (-1)
      (fun q => χ (!₂[0, -1 / 2, 0] + q)) Θ₁)
    (hΘ₂ : IsFan F {p | 0 ≤ 1 * h p} {p | 1 * h p ≤ 0} β 1 (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ₂)
    {N V : Set M} (hN : IsOpen N) (hSN : ∀ p, h p = 0 → p ∈ N) (hχN : χ '' closedBall 0 1 ⊆ N)
    (hV : IsOpen V) (hNV : N ⊆ V)
    (hdV : ∀ p ∉ V, p ∈ Θ₁ '' {v | 0 < -1 * v 2} ∨ p ∈ Θ₂ '' {v | 0 < 1 * v 2}) :
    ∃ b, IsSteppedField F h (-1) α χ Θ₁ N V b ∧ IsSteppedField F h 1 β χ Θ₂ N V b := by
  have hU {σ : ℝ} {γ : Fin g → Circle → M} {e Θ : VecThree → M}
      (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ e Θ) :
      Θ '' {v | 0 < σ * v 2} ⊆ {p | 0 < σ * h p} := fun p hp => by
    obtain ⟨-, -, -, -, ⟨d, -, -, hop, -⟩, -⟩ := hΘ
    exact not_le.1 (show ¬σ * h p ≤ 0 from (hop.subset hp).1.2)
  obtain ⟨b₁, h₁⟩ := exists_isSteppedField (.inr rfl) hF hh hreg hχ
    (fun v hv j z => (hoff v hv j z).1) hΘ₁ hN hSN hχN hV hNV fun p hp hpΘ => by
      by_contra hpV
      have h1 : 0 < 1 * h p := hU hΘ₂ ((hdV p hpV).resolve_left hpΘ)
      linarith
  obtain ⟨b₂, h₂⟩ := exists_isSteppedField (.inl rfl) hF hh hreg hχ
    (fun v hv j z => (hoff v hv j z).2) hΘ₂ hN hSN hχN hV hNV fun p hp hpΘ => by
      by_contra hpV
      have h1 : 0 < -1 * h p := hU hΘ₁ ((hdV p hpV).resolve_right hpΘ)
      linarith
  classical
  let b : unitInterval × M → VecThree := fun z => if 0 ≤ h z.2 then b₂ z else b₁ z
  have hb (z : unitInterval × M) : b z = b₂ z ∨ b z = b₁ z := by
    by_cases h0 : 0 ≤ h z.2
    exacts [.inl (if_pos h0), .inr (if_neg h0)]
  have hrest (p : M) (hp : h p = 0 ∨ p ∈ χ '' closedBall 0 1) :
      ∀ᶠ q in 𝓝 p, ∀ t, b (t, q) = EuclideanSpace.single 0 1 := by
    filter_upwards [h₁.rest p hp, h₂.rest p hp] with q hq₁ hq₂ t
    exact (hb (t, q)).elim (fun h0 => h0.trans (hq₂ t)) fun h0 => h0.trans (hq₁ t)
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun ⟨t, p⟩ => by
    have hc : ContinuousAt (fun q : unitInterval × M => h q.2) (t, p) :=
      (hh.continuous.comp continuous_snd).continuousAt
    rcases lt_trichotomy (h p) 0 with h0 | h0 | h0
    · refine h₁.continuous.continuousAt.congr ?_
      filter_upwards [hc.eventually (gt_mem_nhds h0)] with q hq using (if_neg hq.not_ge).symm
    · refine (continuousAt_const (y := EuclideanSpace.single 0 1)).congr ?_
      filter_upwards [continuousAt_snd.eventually (hrest p (.inl h0))] with q hq using (hq q.1).symm
    · refine h₂.continuous.continuousAt.congr ?_
      filter_upwards [hc.eventually (lt_mem_nhds h0)] with q hq using (if_pos hq.le).symm
  have hb0 (z) : b z ≠ 0 := (hb z).elim (fun h0 => h0 ▸ h₂.ne_zero z) fun h0 => h0 ▸ h₁.ne_zero z
  have hb1 (p) : b (0, p) = EuclideanSpace.single 0 1 :=
    (hb (0, p)).elim (fun h0 => h0.trans (h₂.zero p)) fun h0 => h0.trans (h₁.zero p)
  exact ⟨b, h₁.congr hh.continuous (hU hΘ₁) hbc hb0 hb1 hrest fun p hp =>
      if_neg (show ¬0 ≤ h p by linarith),
    h₂.congr hh.continuous (hU hΘ₂) hbc hb0 hb1 hrest fun p hp =>
      if_pos (show 0 ≤ h p by linarith)⟩

end FurtherProofs.KuperbergFramed
