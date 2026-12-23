/-
The orientation transport of a path of self-adjoint operators is the parity of its spectral flow.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.Eigenvalues
import Canon.Lemmas.FurtherNotions.OrientationTransport.Uniqueness

/-!
# Orientation transport and spectral flow

Along a continuous path of self-adjoint operators with compact resolvent and one domain the
orientation transport, which is defined with the determinant lines of the operators, is `-1` to the
power of the spectral flow.

## Main results

* `FurtherNotions.OrientationTransport.isOrientationTransport_iff`: the transport is the parity of the
  spectral flow.
-/

open Module Set Filter Topology
open SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j : X →L[ℝ] 𝓗}
  {V : Submodule ℝ 𝓗} {n : ℕ} {v : Basis (Fin n) ℝ V} {F : ℝ → X →L[ℝ] 𝓗} {α β : ℝ}
  {G : ℝ → Fin n → X × V}

/-- Near each parameter the canonical value of a continuous family of frames changes its sign with
the parity of the number of eigenvalues in a window `[0, a]`. -/
theorem exists_eventually_pos (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t))
    (hV : ∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) V))
    (hG : ContinuousOn G (Icc α β)) (hGf : ∀ t ∈ Icc α β, IsFrame (F t) V (G t)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc α β) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝[Icc α β] t₀,
      (Function.Injective (F t - a • j) ∧ Function.Injective (F t - (-a) • j)) ∧
      ∀ r r', HasFrameValue j (F t₀) v (G t₀) r → HasFrameValue j (F t) v (G t) r' →
        0 < r * r' * (-1) ^ (eigenCount (toPMap j (F t₀)) (Icc 0 a) +
          eigenCount (toPMap j (F t)) (Icc 0 a)) := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  obtain ⟨b, hb⟩ := hGf t₀ ht₀
  obtain ⟨E, l, hET, hE⟩ := exists_isFrame (hV t₀ ht₀) b
  have hG₀ : G t₀ = E (F t₀) := funext fun i => by rw [hET, hb]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_eventually_nhds.2 hE)
  have hj : 0 < ε / (2 * (‖j‖ + 1)) := by positivity
  obtain ⟨a, ha, hab, hia, hia'⟩ := (hreg t₀ ht₀).exists_pos_level hj
  have haj : a * ‖j‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hab
    nlinarith [norm_nonneg j]
  refine ⟨a, ha, ?_⟩
  -- the shifted operators are near `F t₀`
  have hnear : ∀ t, dist (F t) (F t₀) < ε / 2 → ∀ δ ∈ Icc 0 a, ∀ᶠ S in 𝓝 (F t + δ • j),
      ContinuousAt E S ∧ Function.Surjective (stabilised S V) ∧ IsFrame S V (E S) := by
    intro t ht δ hδ
    refine (hball ?_).mono fun S hS => ⟨hS.1, hS.2.1, hS.2.2.1⟩
    have h1 : dist (F t + δ • j) (F t) ≤ a * ‖j‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.1]
      exact mul_le_mul_of_nonneg_right hδ.2 (norm_nonneg j)
    linarith [dist_triangle (F t + δ • j) (F t) (F t₀)]
  set σ : ℝ := (-1) ^ (n * (n + 1) / 2)
  set N : ℝ → ℕ := fun t => eigenCount (toPMap j (F t)) (Ico (-a) 0)
  set C : ℝ → ℕ := fun t => eigenCount (toPMap j (F t)) (Icc 0 a)
  -- the value in terms of the determinant
  have hval : ∀ t ∈ Icc α β, dist (F t) (F t₀) < ε / 2 → Function.Injective (F t - (-a) • j) →
      0 < (Matrix.of fun i k => l (G t k) i).det → ∀ r, HasFrameValue j (F t) v (G t) r →
        0 < r * (-1) ^ N t * (σ * frameDet v (E (F t + a • j))) := by
    intro t ht hd hi hdet r hr
    have h0 := (hball (hd.trans (by linarith))).self_of_nhds
    obtain ⟨r', hr'0, hr'⟩ :=
      h0.2.2.1.exists_hasFrameValue (hreg t ht).isSelfAdjointFredholm (hV t ht) v
    have h1 := hr.unique (hr'.change (hGf t ht) h0.2.2.2) (hV t ht)
    have h2 := hr'.pos_mul_frameDet (hreg t ht) ha.le (hnear t hd) (by
      rwa [neg_smul, sub_neg_eq_add] at hi)
    rw [h1]
    have h3 := mul_pos hdet h2
    linarith
  have hd0 : dist (F t₀) (F t₀) < ε / 2 := by
    rw [dist_self]
    linarith
  have hFt : Tendsto F (𝓝[Icc α β] t₀) (𝓝 (F t₀)) := hF t₀ ht₀
  have hone : (Matrix.of fun i k => l (G t₀ k) i) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i k
    rw [Matrix.of_apply, hG₀, hE.self_of_nhds.2.2.2, Pi.single_apply, Matrix.one_apply]
  have hdet₀ : 0 < (Matrix.of fun i k => l (G t₀ k) i).det := by
    rw [hone, Matrix.det_one]
    exact one_pos
  have hdet : ∀ᶠ t in 𝓝[Icc α β] t₀, 0 < (Matrix.of fun i k => l (G t k) i).det := by
    have h1 : Continuous fun w : Fin n → X × V => (Matrix.of fun i k => l (w k) i).det :=
      Continuous.matrix_det (continuous_matrix fun i k =>
        (continuous_apply i).comp (l.continuous.comp (continuous_apply k)))
    exact ((h1.tendsto _).comp (hG t₀ ht₀)).eventually (lt_mem_nhds hdet₀)
  have hfd : ∀ᶠ t in 𝓝[Icc α β] t₀,
      0 < frameDet v (E (F t + a • j)) * frameDet v (E (F t₀ + a • j)) := by
    obtain ⟨r, -, hr⟩ :=
      (hGf t₀ ht₀).exists_hasFrameValue (hreg t₀ ht₀).isSelfAdjointFredholm (hV t₀ ht₀) v
    have h1 : frameDet v (E (F t₀ + a • j)) ≠ 0 := fun h0 => by
      have h2 := hval t₀ ht₀ hd0 hia' hdet₀ r hr
      rw [h0, mul_zero, mul_zero] at h2
      exact lt_irrefl _ h2
    have h2 : Tendsto (fun t => frameDet v (E (F t + a • j))) (𝓝[Icc α β] t₀)
        (𝓝 (frameDet v (E (F t₀ + a • j)))) :=
      (continuous_frameDet.tendsto _).comp (((hnear t₀ hd0 a
        (right_mem_Icc.2 ha.le)).self_of_nhds.1.tendsto).comp (hFt.add_const _))
    exact (h2.mul_const _).eventually (lt_mem_nhds (mul_self_pos.2 h1))
  filter_upwards [hFt.eventually (Metric.ball_mem_nhds _ (half_pos hε)),
    (hreg t₀ ht₀).eventually_injective hFt hia, (hreg t₀ ht₀).eventually_injective hFt hia',
    (hreg t₀ ht₀).eventually_eigenCount_eq hFt (eventually_nhdsWithin_of_forall hreg) hia' hia,
    hdet, hfd, self_mem_nhdsWithin] with t h1 h2 h3 h4 h5 h6 ht
  refine ⟨⟨h2, h3⟩, fun r r' hr hr' => ?_⟩
  have h7 := mul_pos (hval t₀ ht₀ hd0 hia' hdet₀ r hr) (hval t ht h1 h3 h5 r' hr')
  have hσ : σ * σ = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h8 : (-1 : ℝ) ^ (C t₀ + C t) = (-1) ^ N t₀ * (-1) ^ N t := by
    rw [(hreg t ht).eigenCount_Icc_neg_eq_add ha.le ha.le,
      (hreg t₀ ht₀).eigenCount_Icc_neg_eq_add ha.le ha.le] at h4
    rw [← pow_add]
    refine neg_one_pow_congr ?_
    rw [Nat.even_iff, Nat.even_iff]
    change N t + C t = N t₀ + C t₀ at h4
    omega
  change 0 < r * r' * (-1) ^ (C t₀ + C t)
  rw [h8]
  refine (mul_pos_iff_of_pos_right h6).1 ?_
  linear_combination h7 + (r * r' * ((-1) ^ N t₀ * (-1) ^ N t) * (frameDet v (E (F t + a • j)) *
    frameDet v (E (F t₀ + a • j)))) * hσ

/-- The canonical values of a continuous family of frames at the ends of the interval have the same
sign exactly if the spectral flow is even. -/
theorem HasFrameValue.pos_of_isSpectralFlow (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t))
    (hV : ∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) V))
    (hG : ContinuousOn G (Icc α β)) (hGf : ∀ t ∈ Icc α β, IsFrame (F t) V (G t)) {m : ℤ}
    (hm : IsSpectralFlow (fun t => toPMap j (F t)) α β m) {r₀ r₁ : ℝ}
    (h₀ : HasFrameValue j (F α) v (G α) r₀) (h₁ : HasFrameValue j (F β) v (G β) r₁) :
    0 < r₀ * r₁ * (-1) ^ m := by
  have hαβ := hm.left_le
  have hval : ∀ t ∈ Icc α β, ∃ r, r ≠ 0 ∧ HasFrameValue j (F t) v (G t) r := fun t ht =>
    (hGf t ht).exists_hasFrameValue (hreg t ht).isSelfAdjointFredholm (hV t ht) v
  have hflow : ∀ t ∈ Icc α β, ∃ k, IsSpectralFlow (fun t => toPMap j (F t)) α t k := fun t ht => by
    have hsub : Icc α t ⊆ Icc α β := Icc_subset_Icc_right ht.2
    exact exists_isSpectralFlow ht.1 (hF.mono hsub) (fun s hs => hreg s (hsub hs)) LinearMap.id
      Function.injective_id fun _ _ μ => (Submodule.map_id _).symm
  choose! r hr0 hr using hval
  choose! k hk using hflow
  have hP : 0 < (r α * (-1) ^ k α) * (r β * (-1) ^ k β) := by
    refine isPreconnected_Icc.induction₂ (fun x y => 0 < (r x * (-1) ^ k x) * (r y * (-1) ^ k y))
      (fun t₀ ht₀ => ?_) (fun x y z hx hy hz hxy hyz => ?_) (fun x y _ _ hxy => by rwa [mul_comm])
      (left_mem_Icc.2 hαβ) (right_mem_Icc.2 hαβ)
    · obtain ⟨a, ha, hev⟩ := exists_eventually_pos (v := v) hF hreg hV hG hGf ht₀
      obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hη), self_mem_nhdsWithin]
        with t ht htI
      set C : ℝ → ℕ := fun t => eigenCount (toPMap j (F t)) (Icc 0 a)
      have h1 : 0 < r t₀ * r t * (-1) ^ (C t₀ + C t) :=
        (hsub ⟨ht, htI⟩).2 _ _ (hr t₀ ht₀) (hr t htI)
      -- the level is a gap level between the two parameters
      have hgap : ∀ x y, x ∈ Icc α β → y ∈ Icc α β → x ∈ Metric.ball t₀ η → y ∈ Metric.ball t₀ η →
          x ≤ y → k y = k x + (C y - C x) := fun x y hx hy hxη hyη hxy => by
        have h2 : Icc x y ⊆ Icc α β := Icc_subset_Icc hx.1 hy.2
        have h3 : Icc x y ⊆ Metric.ball t₀ η := (convex_ball t₀ η).ordConnected.out hxη hyη
        exact (hk y hy).unique ((hk x hx).snoc hxy (isGapLevel ha (hF.mono h2)
          (fun s hs => hreg s (h2 hs)) fun s hs => (hsub ⟨h3 hs, h2 hs⟩).1))
      have h4 : k t₀ + k t = ((C t₀ + C t : ℕ) : ℤ) + 2 * (k t₀ - C t₀) := by
        rcases le_total t₀ t with h | h
        · have := hgap t₀ t ht₀ htI (Metric.mem_ball_self hη) ht h
          push_cast
          linarith
        · have := hgap t t₀ htI ht₀ ht (Metric.mem_ball_self hη) h
          push_cast
          linarith
      have h5 : (-1 : ℝ) ^ k t₀ * (-1) ^ k t = (-1) ^ (C t₀ + C t) := by
        rw [← zpow_add₀ (by norm_num), h4, zpow_add₀ (by norm_num), zpow_natCast,
          (even_two_mul _).neg_one_zpow, mul_one]
      rw [← h5] at h1
      linarith
    · have h1 := mul_pos hxy hyz
      have h2 : 0 < (r y * (-1) ^ k y) * (r y * (-1) ^ k y) :=
        mul_self_pos.2 (mul_ne_zero (hr0 y hy) (zpow_ne_zero _ (by norm_num)))
      refine (mul_pos_iff_of_pos_right h2).1 ?_
      linarith
  have hα := left_mem_Icc.2 hαβ
  have hβ := right_mem_Icc.2 hαβ
  rw [(hk α hα).unique (IsSpectralFlow.refl _ α), (hk β hβ).unique hm, zpow_zero, mul_one,
    (hr α hα).unique h₀ (hV α hα), (hr β hβ).unique h₁ (hV β hβ)] at hP
  linarith

/-- **The orientation transport is the parity of the spectral flow**: along a continuous path of
self-adjoint operators with compact resolvent and spectral flow `m` it is `(-1)^m`. -/
theorem isOrientationTransport_iff (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t)) {m : ℤ}
    (hm : IsSpectralFlow (fun t => toPMap j (F t)) α β m) {ε : ℤ} :
    IsOrientationTransport j F hαβ ε ↔ ε = m.negOnePow := by
  have key : ∀ ε, IsOrientationTransport j F hαβ ε → ε = m.negOnePow := fun ε h => by
    obtain ⟨V, n, v, G, r, hV, hG, hr, rfl⟩ := h.exists_frame
    have hpos := HasFrameValue.pos_of_isSpectralFlow hF hreg hV hG
      (fun t ht => (hr t ht).2.imp fun b ⟨_, hb, _⟩ => hb) hm (hr α (left_mem_Icc.2 hαβ)).2
      (hr β (right_mem_Icc.2 hαβ)).2
    rcases Int.even_or_odd m with h1 | h1
    · rw [h1.neg_one_zpow, mul_one] at hpos
      rw [sign_pos hpos, Int.negOnePow_even _ h1]
      rfl
    · rw [h1.neg_one_zpow, mul_neg_one] at hpos
      rw [sign_neg (neg_pos.1 hpos), Int.negOnePow_odd _ h1]
      rfl
  refine ⟨key ε, ?_⟩
  rintro rfl
  obtain ⟨ε', hε'⟩ := exists_isOrientationTransport hαβ hF fun t ht =>
    (hreg t ht).isSelfAdjointFredholm
  rwa [← key ε' hε']

end FurtherNotions.OrientationTransport
