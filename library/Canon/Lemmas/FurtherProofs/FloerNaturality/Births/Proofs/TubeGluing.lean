/-
Maps that are local diffeomorphisms along a segment: gluing, and embedded planes.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Planes about a segment

A map of the plane to a surface that embeds the segment of the first axis, and is a local
diffeomorphism at its points, can be changed off a neighbourhood of the segment to an embedding of
the plane. Two maps that agree on the axis near a point, with the same side of it on the left, are
glued there.

## Main results

* `FurtherProofs.FloerNaturality.exists_embedded_plane`: the embedding;
* `FurtherProofs.FloerNaturality.exists_glued_plane`: the gluing.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

/-- The line is pressed into an interval by a map that is the identity on a smaller one. -/
theorem exists_squash {r R : ℝ} (hr : 0 < r) (hR : r < R) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ t, 0 < deriv σ t) ∧ (∀ t, |t| ≤ r → σ t = t) ∧ ∀ t, |σ t| < R := by
  set m := (r + R) / 2 with hm
  set f : ℝ → ℝ := fun t => R - (R - m) * Real.exp (r - t) with hf
  have hd : ∀ t, HasDerivAt f ((R - m) * Real.exp (r - t)) t := fun t => by
    have := (((hasDerivAt_id t).const_sub r).exp.const_mul (R - m)).const_sub R
    simpa using this
  obtain ⟨τ, hτ, hτd, hτr, hτm⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := r) (b := m) (by linarith) (f₀ := id) (f₁ := f) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) contDiff_id.contDiffOn (by fun_prop) (by simp)
    (fun t _ => by
      rw [(hd t).deriv]
      exact mul_pos (by linarith) (Real.exp_pos _)) fun t ht => by
      have : Real.exp (r - t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      have := mul_le_of_le_one_right (by linarith : 0 ≤ R - m) this
      show t ≤ R - _
      linarith [ht.2]
  have hmono : StrictMono τ := strictMono_of_deriv_pos hτd
  have hlt : ∀ t, τ t < R := fun t => by
    refine (hmono.monotone (le_max_left t m)).trans_lt ?_
    rw [hτm _ (le_max_right _ _)]
    have := mul_pos (by linarith : 0 < R - m) (Real.exp_pos (r - max t m))
    show R - _ < R
    linarith
  have hτd' : ∀ t, HasDerivAt τ (deriv τ t) t := fun t =>
    (hτ.differentiable (by simp) t).hasDerivAt
  refine ⟨fun t => -τ (-τ t), (hτ.comp hτ.neg).neg, fun t => ?_, fun t ht => ?_, fun t => ?_⟩
  · have := ((hτd' (-τ t)).comp t (hτd' t).neg).neg
    rw [show (fun t => -τ (-τ t)) = -(τ ∘ (-τ)) from rfl, this.deriv]
    nlinarith [mul_pos (hτd (-τ t)) (hτd t)]
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    show -τ (-τ t) = t
    rw [hτr t h2, id, hτr _ (by linarith), id, neg_neg]
  · rw [abs_lt]
    refine ⟨neg_lt_neg (hlt _), ?_⟩
    rcases le_or_gt (-τ t) r with h | h
    · show -τ (-τ t) < R
      rw [hτr _ h, id, neg_neg]
      exact hlt t
    · have := hmono h
      rw [hτr r le_rfl, id] at this
      show -τ (-τ t) < R
      linarith

/-- A map of the plane with injective differential is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_injective_fderiv {m : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (hm : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ m p) (hd : ∀ v, fderiv ℝ m q v = 0 → v = 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ m q := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hm.mono fun p hp => hp.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have hi : Injective (fderiv ℝ m q).toLinearMap := (injective_iff_map_eq_zero _).2 hd
  have hs := LinearMap.surjective_of_injective hi
  exact ⟨hi, hs⟩

/-- Changes of the two coordinates with non-zero derivatives. -/
theorem isLocalDiffeomorph_prodMap {σ τ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ)
    (hσd : ∀ t, deriv σ t ≠ 0) (hτd : ∀ t, deriv τ t ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.map σ τ) := fun q => by
  refine isLocalDiffeomorphAt_of_injective_fderiv
    (.of_forall fun p => (hσ.prodMap hτ).contDiffAt) fun v hv => ?_
  have h1 := ((hσ.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt).prodMap q
    (hτ.differentiable (by simp) q.2).hasDerivAt.hasFDerivAt
  rw [h1.fderiv] at hv
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hv
  exact Prod.ext (by simpa [hσd q.1] using h2) (by simpa [hτd q.2] using h3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- **An embedded plane.** A map that embeds a segment, and is a local diffeomorphism at its points,
agrees near the segment with an embedding of the plane into a given open set. -/
theorem exists_embedded_plane [T2Space M] {T : ℝ × ℝ → M}
    (hT : ∀ x ∈ Icc (-1 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T (x, 0))
    (hinj : InjOn (fun x => T (x, 0)) (Icc (-1) 1)) {O : Set M} (hO : IsOpen O)
    (hTO : ∀ x ∈ Icc (-1 : ℝ) 1, T (x, 0) ∈ O) :
    ∃ T' : ℝ × ℝ → M, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T' ∧ Injective T' ∧ range T' ⊆ O ∧
      ∃ δ > 0, ∀ q : ℝ × ℝ, |q.1| ≤ 1 + δ → |q.2| ≤ δ → T' q = T q := by
  set K : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ {0} with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKT : ∀ q ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T q := by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩
    exact hT x hx
  have hloc : ∀ q ∈ K, ∀ᶠ p in 𝓝 q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T p ∧ T p ∈ O := by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩
    refine Eventually.and ?_ ((hT x hx).contMDiffAt.continuousAt.eventually_mem
      (hO.mem_nhds (hTO x hx)))
    obtain ⟨Φ, hΦ, he⟩ := hT x hx
    exact eventually_of_mem (Φ.open_source.mem_nhds hΦ) fun p hp => ⟨Φ, hp, he⟩
  obtain ⟨U, hU, hUi⟩ := InjOn.exists_mem_nhdsSet (f := T) (s := K) (by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩ ⟨x', y'⟩ ⟨hx', rfl⟩ h
    exact congrArg (·, 0) (hinj hx hx' h)) hKc
    (fun q hq => (hKT q hq).contMDiffAt.continuousAt) fun q hq => by
      obtain ⟨Φ, hΦ, he⟩ := hKT q hq
      exact ⟨_, Φ.open_source.mem_nhds hΦ, he.injOn_iff.2 Φ.injOn⟩
  obtain ⟨V, hVo, hKV, hVU⟩ := mem_nhdsSet_iff_exists.1
    ((eventually_nhdsSet_iff_forall.2 hloc).and hU)
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_thickening_subset_open hVo hKV
  obtain ⟨σ, hσ, hσd, hσ1, hσ2⟩ := exists_squash (r := 1 + δ / 2) (R := 1 + δ) (by positivity)
    (by linarith)
  obtain ⟨τ, hτ, hτd, hτ1, hτ2⟩ := exists_squash (r := δ / 2) (R := δ) (by positivity)
    (by linarith)
  have hmem : ∀ q : ℝ × ℝ, (σ q.1, τ q.2) ∈ V := fun q => by
    obtain ⟨x, hx, hxd⟩ : ∃ x ∈ Icc (-1 : ℝ) 1, |σ q.1 - x| < δ := by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hσ2 q.1)
      by_cases h : σ q.1 ∈ Icc (-1 : ℝ) 1
      · exact ⟨_, h, by simpa⟩
      · rcases not_and_or.1 h with h | h
        · exact ⟨-1, by simp, abs_lt.2 ⟨by linarith, by linarith⟩⟩
        · exact ⟨1, by simp, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    exact hδV (Metric.mem_thickening_iff.2 ⟨(x, 0), ⟨hx, rfl⟩, max_lt hxd
      ((Real.dist_eq _ _).trans_lt (by simpa using hτ2 q.2))⟩)
  have hm := isLocalDiffeomorph_prodMap hσ hτ (fun t => (hσd t).ne') fun t => (hτd t).ne'
  refine ⟨T ∘ Prod.map σ τ, fun q => (hm q).comp _ _ (hVU (hmem q)).1.1, fun p q h => ?_, ?_, δ / 2,
    half_pos hδ, fun q h1 h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hUi (hVU (hmem p)).2 (hVU (hmem q)).2 h)
    exact Prod.ext ((strictMono_of_deriv_pos hσd).injective h1)
      ((strictMono_of_deriv_pos hτd).injective h2)
  · rintro - ⟨q, rfl⟩
    exact (hVU (hmem q)).1.2
  · show T (σ q.1, τ q.2) = T q
    rw [hσ1 _ h1, hτ1 _ h2]

/-- **Gluing.** Two maps of the plane that agree on the first axis near a point, and have the same
side of it on the left, are glued there. -/
theorem exists_glued_plane {T₁ T₂ : ℝ × ℝ → M} {k : ℝ × ℝ → ℝ × ℝ} {c : ℝ}
    (h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T₁ (c, 0))
    (hk : ∀ᶠ q in 𝓝 (c, 0), ContDiffAt ℝ ∞ k q) (hk0 : ∀ᶠ x in 𝓝 c, k (x, 0) = (x, 0))
    (hkd : 0 < (fderiv ℝ k (c, 0) (0, 1)).2) (h : ∀ᶠ q in 𝓝 (c, 0), T₂ q = T₁ (k q)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : ℝ × ℝ → M, (∀ q, q.1 ≤ c - ε → T q = T₁ q) ∧ (∀ q, c + ε ≤ q.1 → T q = T₂ q) ∧
      (∀ x ≤ c, T (x, 0) = T₁ (x, 0)) ∧ (∀ x, c ≤ x → T (x, 0) = T₂ (x, 0)) ∧
      ∀ x, (x < c → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T₁ (x, 0)) →
        (c < x → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T₂ (x, 0)) →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T (x, 0) := by
  have hkd' : ∀ᶠ q in 𝓝 (c, (0 : ℝ)), 0 < (fderiv ℝ k q (0, 1)).2 :=
    ((hk.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).snd.eventually (lt_mem_nhds hkd)
  have h₁' : ∀ᶠ q in 𝓝 (c, (0 : ℝ)), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T₁ q := by
    obtain ⟨Φ, hΦ, he⟩ := h₁
    exact eventually_of_mem (Φ.open_source.mem_nhds hΦ) fun p hp => ⟨Φ, hp, he⟩
  have hev : ∀ᶠ x in 𝓝 c, _ := ((Continuous.prodMk_left (0 : ℝ)).tendsto c).eventually
    ((h₁'.and hkd').and (hk.eventually_nhds.and h.eventually_nhds))
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.eventually_nhds_iff.1 (hev.and hk0.eventually_nhds)
  set η := min ε (η₀ / 2) with hη
  have hηpos : 0 < η := lt_min hε (half_pos hη₀)
  have hall : ∀ x, |x - c| ≤ η → _ := fun x hx => hη₀' (y := x) (by
    rw [Real.dist_eq]
    exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₀)))
  set χ := MonotoneInterpolation.switch (c - η / 2) (c + η / 2) with hχ
  have hχ0 : ∀ x, x ≤ c - η / 2 → χ x = 0 := fun x hx =>
    MonotoneInterpolation.switch_of_le (by linarith) hx
  have hχ1 : ∀ x, c + η / 2 ≤ x → χ x = 1 := fun x hx =>
    MonotoneInterpolation.switch_of_ge (by linarith) hx
  set m : ℝ × ℝ → ℝ × ℝ := fun q => q + χ q.1 • (k q - q) with hm
  have hm0 : ∀ x, k (x, 0) = (x, 0) → m (x, 0) = (x, 0) := fun x hx => by simp [hm, hx]
  have hleft : ∀ q : ℝ × ℝ, q.1 ≤ c - η / 2 →
      (if q.1 < c + η then T₁ (m q) else T₂ q) = T₁ q := fun q hq => by
    rw [if_pos (by linarith), hm]
    simp [hχ0 _ hq]
  refine ⟨fun q => if q.1 < c + η then T₁ (m q) else T₂ q,
    fun q hq => hleft q (by linarith [min_le_left ε (η₀ / 2)]), fun q hq => if_neg (by
      linarith [min_le_left ε (η₀ / 2)]), fun x hx => ?_, fun x hx => ?_, fun x hx1 hx2 => ?_⟩
  · rcases le_or_gt x (c - η / 2) with h1 | h1
    · exact hleft _ h1
    · obtain ⟨-, h2⟩ := hall x (abs_le.2 ⟨by linarith, by linarith⟩)
      show (if x < c + η then T₁ (m (x, 0)) else _) = _
      rw [if_pos (by linarith), hm0 x h2.self_of_nhds]
  · rcases lt_or_ge x (c + η) with h1 | h1
    · obtain ⟨⟨-, -, h3⟩, h2⟩ := hall x (abs_le.2 ⟨by linarith, by linarith⟩)
      show (if x < c + η then T₁ (m (x, 0)) else _) = _
      rw [if_pos h1, hm0 x h2.self_of_nhds, h3.self_of_nhds, h2.self_of_nhds]
    · exact if_neg h1.not_gt
  · have hfst : Tendsto Prod.fst (𝓝 (x, (0 : ℝ))) (𝓝 x) := continuous_fst.tendsto _
    rcases lt_or_ge x (c - η / 2) with h1 | h1
    · exact (hx1 (by linarith)).congr_of_eventuallyEq
        ((hfst.eventually (gt_mem_nhds h1)).mono fun q hq => hleft q hq.le)
    rcases lt_or_ge (c + η) x with h2 | h2
    · exact (hx2 (by linarith)).congr_of_eventuallyEq
        ((hfst.eventually (lt_mem_nhds h2)).mono fun q hq => if_neg hq.not_gt)
    obtain ⟨⟨⟨hT, hd⟩, hks, hT₂⟩, hkx⟩ := hall x (abs_le.2 ⟨by linarith, by linarith⟩)
    have hmx := hm0 x hkx.self_of_nhds
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := T₁ ∘ m)
      (IsLocalDiffeomorphAt.comp _ _ ?_ (by rwa [hmx])) ?_
    · have hχs : ContDiff ℝ ∞ χ := MonotoneInterpolation.contDiff_switch _ _
      refine isLocalDiffeomorphAt_of_injective_fderiv (hks.mono fun p hp => contDiffAt_id.add
        ((hχs.contDiffAt.comp p contDiffAt_fst).smul (hp.sub contDiffAt_id))) fun v hv => ?_
      have hkd := (hks.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have hχd : HasFDerivAt (fun q : ℝ × ℝ => χ q.1) _ (x, 0) :=
        HasFDerivAt.comp (g := χ) (f := Prod.fst) _ (hχs.differentiable (by simp) x).hasFDerivAt
          hasFDerivAt_fst
      have h3 : HasFDerivAt m _ (x, 0) :=
        (hasFDerivAt_id _).fun_add (hχd.fun_smul (hkd.fun_sub (hasFDerivAt_id _)))
      have h0 : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
      have h4 : fderiv ℝ k (x, 0) (1, 0) = (1, 0) :=
        (HasFDerivAt.comp_hasDerivAt (f := fun x => (x, (0 : ℝ))) x hkd h0).unique
          (h0.congr_of_eventuallyEq hkx)
      have h5 : fderiv ℝ k (x, 0) v = v.1 • (1, 0) + v.2 • fderiv ℝ k (x, 0) (0, 1) := by
        rw [← h4, ← map_smul, ← map_smul, ← map_add]
        simp
      have h6 : v + χ x • (fderiv ℝ k (x, 0) v - v) = 0 := by
        rw [h3.fderiv] at hv
        simpa [hkx.self_of_nhds] using hv
      rw [h5] at h6
      obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, mul_one, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero]
        at h7 h8
      have h9 : 0 < 1 - χ x + χ x * (fderiv ℝ k (x, 0) (0, 1)).2 := by
        rcases (MonotoneInterpolation.switch_nonneg (c - η / 2) (c + η / 2) x).eq_or_lt with h | h
        · simp [hχ, ← h]
        · have := MonotoneInterpolation.switch_le_one (c - η / 2) (c + η / 2) x
          nlinarith [mul_pos h hd]
      have h10 : v.2 = 0 := by
        refine (mul_eq_zero.1 (?_ : v.2 * _ = 0)).resolve_right h9.ne'
        linear_combination h8
      rw [h10] at h7
      exact Prod.ext (by simpa using h7) h10
    · filter_upwards [hT₂] with q hq
      show (if q.1 < c + η then T₁ (m q) else T₂ q) = T₁ (m q)
      split_ifs with h3
      · rfl
      · rw [hq, hm]
        simp [hχ1 q.1 (by linarith)]

end FurtherProofs.FloerNaturality

end
