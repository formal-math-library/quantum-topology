/-
The inverse of a faded map, and its level sets as graphs over the disc.
-/
import Canon.Lemmas.Analysis.NearlyIdentity
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Straightening

A map `G` of `ℂ × D` that is injective with bijective differential, fixes the torus, is the
identity off a collar of it and tends to the identity at the edge is onto, and keeps the two sides
of the torus.  If moreover its second coordinate is injective with bijective differential on each
slice `w = const`, then the preimage of a slice `u = p` is the graph of a smooth function.

## Main results

* `Lasagna.exists_straighten`: the inverse and the graphs.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna

/-- A self-map of a vector space with bijective differential is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_bijective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} {U : Set E} (hU : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) {x : E} (hx : x ∈ U) (hb : Bijective (fderiv ℝ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hU.mem_nhds hx] with y hy using (hf y hy).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    exact hb

/-- **Straightening.**  The inverse `S` of `G` on `ℂ × D` and the functions `z p` whose graphs are
the preimages of the slices `u = p`. -/
theorem exists_straighten {G : ℂ × ℂ → ℂ × ℂ} {δ : ℝ}
    (hoff : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → 1 / 2 ≤ |‖q.1‖ - 1| → G q = q)
    (hfix : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → G (a, b) = (a, b))
    (hinj : InjOn G {q | ‖q.2‖ < 1}) (hinj₂ : ∀ w, InjOn (fun u => (G (w, u)).2) (ball 0 1))
    (hG : ∀ w u, ‖u‖ < 1 → ContDiffAt ℝ ∞ G (w, u) ∧ Bijective (fderiv ℝ G (w, u)) ∧
      Bijective (fun v => (fderiv ℝ G (w, u) (0, v)).2) ∧ ‖G (w, u) - (w, u)‖ < δ ∧
      ‖G (w, u) - (w, u)‖ ≤ (1 - ‖u‖) / 8 ∧ ‖G (w, u) - (w, u)‖ ≤ (1 - ‖u‖) ^ 2 / 8) :
    ∃ (S : ℂ × ℂ → ℂ × ℂ) (z : ℂ → ℂ → ℂ),
      (∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖(S q).2‖ < 1 ∧ G (S q) = q ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ S q ∧
        (‖(S q).1‖ ≤ 1 ↔ ‖q.1‖ ≤ 1) ∧ (‖(S q).1‖ < 1 ↔ ‖q.1‖ < 1) ∧
        (‖q.1‖ = 1 → S q = q)) ∧
      (∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖(G q).2‖ < 1 ∧ S (G q) = q) ∧
      ∀ p : ℂ, ‖p‖ < 1 → ContDiff ℝ ∞ (z p) ∧ (∀ w, ‖w‖ = 1 → z p w = p) ∧
        (∀ w, ‖z p w‖ < 1 ∧ ‖z p w - p‖ < δ ∧ ‖z p w - p‖ < (1 - ‖p‖) ^ 2 / 4) ∧
        (fun w => S (w, p)) '' closedBall (0 : ℂ) 1 =
          (fun w => (w, z p w)) '' closedBall (0 : ℂ) 1 := by
  classical
  set U : Set (ℂ × ℂ) := {q | ‖q.2‖ < 1} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hGs : ∀ q ∈ U, ContDiffAt ℝ ∞ G q := fun q hq => (hG q.1 q.2 hq).1
  have hGd : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ G q := fun q hq =>
    isLocalDiffeomorphAt_of_bijective_fderiv hUo hGs hq (hG q.1 q.2 hq).2.1
  have hmaps : MapsTo G U U := fun q hq => by
    have h := (norm_snd_le _).trans (hG q.1 q.2 hq).2.2.2.2.1
    have h' := norm_le_norm_sub_add (G q).2 q.2
    show ‖(G q).2‖ < 1
    change ‖q.2‖ < 1 at hq
    change ‖(G q).2 - q.2‖ ≤ (1 - ‖q.2‖) / 8 at h
    linarith
  have hUc : IsPreconnected U :=
    (show U = univ ×ˢ ball (0 : ℂ) 1 by ext q; simp [U]) ▸
      (isPreconnected_univ.prod (convex_ball _ _).isPreconnected)
  have hsurj : SurjOn G U U := surjOn_of_nearly_id hUc ⟨0, by simp [U]⟩ hmaps
    (Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hUo hGd)
    (fun q hq => (hGs q hq).continuousAt.continuousWithinAt) hUo
    (φ := fun q => max 0 ((1 - ‖q.2‖) / 8)) (by fun_prop)
    (fun q hq => max_eq_left (by linarith [not_lt.1 (show ¬ ‖q.2‖ < 1 from hq)]))
    (C := 1 / 8) (fun q => max_le (by norm_num) (by linarith [norm_nonneg q.2]))
    fun q hq => (hG q.1 q.2 hq).2.2.2.2.1.trans (le_max_right _ _)
  set S : ℂ × ℂ → ℂ × ℂ := invFunOn G U with hS
  have hSG : ∀ q ∈ U, S (G q) = q := fun q hq => hinj.leftInvOn_invFunOn hq
  have hGS : ∀ q ∈ U, S q ∈ U ∧ G (S q) = q := fun q hq =>
    ⟨invFunOn_mem (hsurj hq), invFunOn_eq (hsurj hq)⟩
  -- the two sides
  have hray : ∀ (q : ℂ × ℂ) (c : ℝ → ℂ), q ∈ U → Continuous c → ∀ t₀ t₁ : ℝ,
      (∀ t ∈ uIcc t₀ t₁, ‖c t‖ ≠ 1) → ∀ t ∈ uIcc t₀ t₁, ‖(G (c t, q.2)).1‖ ≠ 1 := by
    intro q c hq _ t₀ t₁ hne t ht h1
    have h2 : ‖(G (c t, q.2)).2‖ < 1 := hmaps (show (c t, q.2) ∈ U from hq)
    have e : G ((G (c t, q.2)).1, (G (c t, q.2)).2) = G (c t, q.2) := by
      rw [hfix _ _ h1 h2]
    have h3 : (G (c t, q.2)).1 = c t := congrArg Prod.fst
      (hinj (show ((G (c t, q.2)).1, (G (c t, q.2)).2) ∈ U from h2)
        (show (c t, q.2) ∈ U from hq) e)
    rw [h3] at h1
    exact hne t ht h1
  have hin : ∀ q ∈ U, ‖q.1‖ < 1 → ‖(G q).1‖ < 1 := by
    intro q hq h1
    by_contra hge
    have hc : ContinuousOn (fun t : ℝ => ‖(G ((t : ℂ) * q.1, q.2)).1‖) (uIcc 0 1) := fun t _ =>
      (((hGs _ (show ((t : ℂ) * q.1, q.2) ∈ U from hq)).continuousAt.comp
        (f := fun t : ℝ => ((t : ℂ) * q.1, q.2)) (by fun_prop)).fst.norm).continuousWithinAt
    obtain ⟨t, ht, ht1⟩ := intermediate_value_uIcc hc (show (1 : ℝ) ∈ uIcc _ _ from by
      have h0 : G ((0 : ℂ), q.2) = (0, q.2) := hoff _ hq (by norm_num)
      simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, h0, norm_zero]
      exact Set.mem_uIcc.2 (Or.inl ⟨zero_le_one, not_lt.1 hge⟩))
    refine hray q (fun t => (t : ℂ) * q.1) hq (by fun_prop) 0 1 (fun s hs => ?_) t ht ht1
    rw [uIcc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) h1)
  have hout : ∀ q ∈ U, 1 < ‖q.1‖ → 1 < ‖(G q).1‖ := by
    intro q hq h1
    by_contra hge
    have hc : ContinuousOn (fun t : ℝ => ‖(G ((t : ℂ) * q.1, q.2)).1‖) (uIcc 1 2) := fun t _ =>
      (((hGs _ (show ((t : ℂ) * q.1, q.2) ∈ U from hq)).continuousAt.comp
        (f := fun t : ℝ => ((t : ℂ) * q.1, q.2)) (by fun_prop)).fst.norm).continuousWithinAt
    have h2n : ‖((2 : ℝ) : ℂ) * q.1‖ = 2 * ‖q.1‖ := by simp
    obtain ⟨t, ht, ht1⟩ := intermediate_value_uIcc hc (show (1 : ℝ) ∈ uIcc _ _ from by
      have h2 : G (((2 : ℝ) : ℂ) * q.1, q.2) = (((2 : ℝ) : ℂ) * q.1, q.2) := hoff _ hq (by
        rw [h2n, abs_of_nonneg (by linarith)]; linarith)
      simp only [Complex.ofReal_one, one_mul, h2, h2n]
      exact Set.mem_uIcc.2 (Or.inl ⟨not_lt.1 hge, by linarith⟩))
    refine hray q (fun t => (t : ℂ) * q.1) hq (by fun_prop) 1 2 (fun s hs => ?_) t ht ht1
    rw [uIcc_of_le one_le_two] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
    exact ne_of_gt (lt_of_lt_of_le h1 (le_mul_of_one_le_left (norm_nonneg _) hs.1))
  have heq : ∀ q ∈ U, ‖q.1‖ = 1 → S q = q := fun q hq h1 => by
    have := hSG q hq
    rwa [hfix q.1 q.2 h1 hq] at this
  have hlt : ∀ q ∈ U, ‖(S q).1‖ < 1 ↔ ‖q.1‖ < 1 := fun q hq => by
    obtain ⟨hSU, hSe⟩ := hGS q hq
    refine ⟨fun h => hSe ▸ hin _ hSU h, fun h => ?_⟩
    rcases lt_trichotomy ‖(S q).1‖ 1 with h' | h' | h'
    · exact h'
    · rw [← hSe, hfix _ _ h' hSU] at h
      exact absurd h' h.ne
    · have := hout _ hSU h'
      rw [hSe] at this
      linarith
  have hle : ∀ q ∈ U, ‖(S q).1‖ ≤ 1 ↔ ‖q.1‖ ≤ 1 := fun q hq => by
    obtain ⟨hSU, hSe⟩ := hGS q hq
    constructor
    · intro h
      rcases h.lt_or_eq with h' | h'
      · exact ((hlt q hq).1 h').le
      · rw [← hSe, hfix _ _ h' hSU]; exact h'.le
    · intro h
      rcases h.lt_or_eq with h' | h'
      · exact ((hlt q hq).2 h').le
      · rw [heq q hq h']; exact h'.le
  -- the graphs
  set Φ : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, (G q).2) with hΦ
  have hΦs : ∀ q ∈ U, ContDiffAt ℝ ∞ Φ q := fun q hq =>
    contDiffAt_fst.prodMk (contDiffAt_snd.comp q (hGs q hq))
  have hΦd : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Φ q := fun q hq => by
    refine isLocalDiffeomorphAt_of_bijective_fderiv hUo hΦs hq ?_
    have hd : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ G q))) q :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp q ((hGs q hq).differentiableAt (by simp)).hasFDerivAt)
    rw [hd.fderiv]
    have hi : Injective ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ G q))) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_snd',
          Prod.mk_eq_zero] at hv
        have hv2 := (hG q.1 q.2 hq).2.2.1.1 (a₁ := v.2) (a₂ := 0) (by
          show (fderiv ℝ G q (0, v.2)).2 = (fderiv ℝ G q (0, 0)).2
          rw [show ((0 : ℂ), v.2) = v from Prod.ext hv.1.symm rfl, hv.2, ← Prod.zero_eq_mk, map_zero]
          rfl)
        exact Prod.ext hv.1 hv2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hΦinj : InjOn Φ U := fun q hq q' hq' e => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
    obtain ⟨w, u⟩ := q
    obtain ⟨w', u'⟩ := q'
    obtain rfl : w = w' := h1
    have hu : u = u' := hinj₂ w (mem_ball_zero_iff.2 hq) (mem_ball_zero_iff.2 hq') h2
    rw [hu]
  have hΦsurj : SurjOn Φ U U := surjOn_of_nearly_id hUc ⟨0, by simp [U]⟩
    (fun q hq => hmaps hq) (Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hUo hΦd)
    (fun q hq => (hΦs q hq).continuousAt.continuousWithinAt) hUo
    (φ := fun q => max 0 ((1 - ‖q.2‖) / 8)) (by fun_prop)
    (fun q hq => max_eq_left (by linarith [not_lt.1 (show ¬ ‖q.2‖ < 1 from hq)]))
    (C := 1 / 8) (fun q => max_le (by norm_num) (by linarith [norm_nonneg q.2]))
    fun q hq => by
      refine le_trans ?_ (le_max_right _ _)
      show ‖((q.1 - q.1, (G q).2 - q.2) : ℂ × ℂ)‖ ≤ _
      rw [sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      exact (norm_snd_le _).trans (hG q.1 q.2 hq).2.2.2.2.1
  set z : ℂ → ℂ → ℂ := fun p w => (invFunOn Φ U (w, p)).2 with hz
  have hzp : ∀ p, ‖p‖ < 1 → ∀ w, invFunOn Φ U (w, p) = (w, z p w) ∧ ‖z p w‖ < 1 ∧
      (G (w, z p w)).2 = p := fun p hp w => by
    have hm : invFunOn Φ U (w, p) ∈ U := invFunOn_mem (hΦsurj (show (w, p) ∈ U from hp))
    have he : Φ (invFunOn Φ U (w, p)) = (w, p) := invFunOn_eq (hΦsurj (show (w, p) ∈ U from hp))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    have hpair : invFunOn Φ U (w, p) = (w, z p w) := Prod.ext h1 rfl
    exact ⟨hpair, hm, by rw [← hpair]; exact h2⟩
  refine ⟨S, z, fun q hq => ⟨(hGS q hq).1, (hGS q hq).2, ?_, hle q hq, hlt q hq, heq q hq⟩,
    fun q hq => ⟨hmaps hq, hSG q hq⟩, fun p hp => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj hq
    exact Manifold.isLocalDiffeomorphAt_invFunOn hUo hinj hx (hGd x hx)
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    obtain ⟨x, hx, hxe⟩ := hΦsurj (show (w, p) ∈ U from hp)
    have h1 : ContDiffAt ℝ ∞ (invFunOn Φ U) (w, p) := by
      rw [← hxe]
      exact contMDiffAt_iff_contDiffAt.1
        (Manifold.isLocalDiffeomorphAt_invFunOn hUo hΦinj hx (hΦd x hx)).contMDiffAt
    exact contDiffAt_snd.comp w (h1.comp (f := fun w : ℂ => (w, p)) w
      (contDiffAt_id.prodMk contDiffAt_const))
  · intro w hw
    obtain ⟨-, h2, h3⟩ := hzp p hp w
    rwa [hfix w _ hw h2] at h3
  · intro w
    obtain ⟨-, h2, h3⟩ := hzp p hp w
    refine ⟨h2, ?_, ?_⟩
    · have := (norm_snd_le _).trans_lt (hG w _ h2).2.2.2.1
      rw [← norm_sub_rev]
      simpa [h3] using this
    · have hd : ‖z p w - p‖ ≤ (1 - ‖z p w‖) ^ 2 / 8 := by
        have := (norm_snd_le _).trans (hG w _ h2).2.2.2.2.2
        rw [← norm_sub_rev]
        simpa [h3] using this
      have hz' : 1 - ‖z p w‖ ≤ 8 / 7 * (1 - ‖p‖) := by
        have h8 := pow_le_of_le_one (show (0 : ℝ) ≤ 1 - ‖z p w‖ by linarith)
          (by linarith [norm_nonneg (z p w)]) two_ne_zero
        have := norm_le_norm_add_norm_sub' p (z p w)
        rw [norm_sub_rev] at this
        linarith
      have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 - ‖z p w‖ by linarith) hz' 2
      nlinarith [pow_pos (sub_pos.2 hp) 2]
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hSU, hSe⟩ := hGS (w, p) hp
      refine ⟨(S (w, p)).1, mem_closedBall_zero_iff.2
        ((hle _ hp).2 (mem_closedBall_zero_iff.1 hw)), Prod.ext rfl ?_⟩
      obtain ⟨-, h2, h3⟩ := hzp p hp (S (w, p)).1
      refine hinj₂ (S (w, p)).1 (mem_ball_zero_iff.2 h2) (mem_ball_zero_iff.2 hSU) ?_
      exact h3.trans (congrArg Prod.snd hSe).symm
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨-, h2, h3⟩ := hzp p hp w
      have hGw : G (w, z p w) = ((G (w, z p w)).1, p) := Prod.ext rfl h3
      refine ⟨(G (w, z p w)).1, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff] at hw ⊢
        rcases hw.lt_or_eq with h | h
        · exact (hin _ (show (w, z p w) ∈ U from h2) h).le
        · rw [hfix w _ h h2]; exact h.le
      · show S ((G (w, z p w)).1, p) = _
        rw [← hGw]
        exact hSG _ h2

end Lasagna

end
