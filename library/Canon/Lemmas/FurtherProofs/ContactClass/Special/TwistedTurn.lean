/-
Page turns that twist along the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn

/-!
# Twisted page turns

A function of the radius that vanishes on the binding and off the tubes twists the tubes of an open
book along their cores.  These twists commute with the rotation of the tubes, so together with a
page turn they give another one, which moves the points of the pages along the binding.

## Main definitions

* `FurtherProofs.ContactClass.tubeTwist`: the twist of the tubes.

## Main results

* `FurtherProofs.ContactClass.exists_twistedPageTurn`: the page turn.
-/

open Set Function Filter Metric FarFloer.Contact
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

open Classical in
/-- The twist of the tubes by `u * f (‖w‖ ^ 2)` along the core. -/
def tubeTwist (T : Knot.Tube L) (f : ℝ → ℝ) (u : ℝ) (x : M) : M :=
  if h : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = x then
    T h.choose (h.choose_spec.choose.1 + u * f (‖h.choose_spec.choose.2‖ ^ 2),
      h.choose_spec.choose.2)
  else x

/-- The twist in the coordinates of a tube. -/
theorem tubeTwist_apply (T : Knot.Tube L) (f : ℝ → ℝ) (u : ℝ) (i : Fin n) (p : ℝ × ℂ) :
    tubeTwist T f u (T i p) = T i (p.1 + u * f (‖p.2‖ ^ 2), p.2) := by
  have h : ∃ (j : Fin n) (q : ℝ × ℂ), T j q = T i p := ⟨i, p, rfl⟩
  obtain ⟨h1, h2, k, hk⟩ := T.injective h.choose_spec.choose_spec
  replace h2 : h.choose_spec.choose.2 = p.2 := h2
  replace hk : h.choose_spec.choose.1 - p.1 = k * (2 * Real.pi) := hk
  rw [tubeTwist, dif_pos h]
  exact T.apply_eq_iff.2 ⟨h1, h2, k, by rw [h2, ← hk]; ring⟩

/-- Where the function vanishes the twist is the identity. -/
theorem tubeTwist_eq_self {T : Knot.Tube L} {f : ℝ → ℝ} {x : M}
    (h : ∀ i p, T i p = x → f (‖p.2‖ ^ 2) = 0) (u : ℝ) : tubeTwist T f u x = x := by
  by_cases hx : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = x
  · obtain ⟨i, p, rfl⟩ := hx
    rw [tubeTwist_apply, h i p rfl, mul_zero, add_zero]
  · exact dif_neg hx

/-- The twists form a one-parameter group. -/
theorem tubeTwist_add (T : Knot.Tube L) (f : ℝ → ℝ) (s t : ℝ) (x : M) :
    tubeTwist T f (s + t) x = tubeTwist T f s (tubeTwist T f t x) := by
  by_cases hx : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = x
  · obtain ⟨i, p, rfl⟩ := hx
    simp only [tubeTwist_apply]
    congr 2
    ring
  · have h : ∀ u, tubeTwist T f u x = x := fun u => dif_neg hx
    rw [h, h, h]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- The twists are smooth. -/
theorem contMDiff_tubeTwist (T : Knot.Tube L) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ}
    (hr : ∀ x, r ^ 2 ≤ x → f x = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => tubeTwist T f q.1 q.2 := by
  rintro ⟨u, x⟩
  by_cases hx : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = x
  · obtain ⟨i, p, rfl⟩ := hx
    set h := isLocalDiffeomorphAt_tube T i p
    have hU : h.localInverse.source ∈ 𝓝 (T i p) :=
      h.localInverse.open_source.mem_nhds h.localInverse_mem_source
    have hg : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : ℝ × M => h.localInverse q.2) (u, T i p) :=
      ((h.localInverse_contMDiffOn).contMDiffAt hU).comp (u, T i p) contMDiffAt_snd
    have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
        fun q : ℝ × ℝ × ℂ => (q.2.1 + q.1 * f (‖q.2.2‖ ^ 2), q.2.2) := by
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × ℝ × ℂ => f (‖q.2.2‖ ^ 2) :=
        (hf.comp (contDiff_norm_sq ℝ)).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)
      exact ((contMDiff_fst.comp contMDiff_snd).add (contMDiff_fst.mul h1)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    refine (((T.contMDiff i).comp hk).contMDiffAt.comp (u, T i p)
      (contMDiffAt_fst.prodMk hg)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.tendsto (u, T i p) hU] with q hq
    have := tubeTwist_apply T f q.1 i (h.localInverse q.2)
    rwa [h.localInverse_right_inv hq] at this
  · set C : Set M := ⋃ i, T i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall 0 |r|) with hC
    have hCc : IsClosed C := (isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous i)).isClosed
    have hxC : x ∉ C := fun h => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hx ⟨i, p, hp⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.tendsto (u, x) (hCc.isOpen_compl.mem_nhds hxC)] with q hq
    refine tubeTwist_eq_self (fun i p hp => hr _ ?_) _
    by_contra! hlt
    refine hq (mem_iUnion.2 ⟨i, (toIcoMod Real.two_pi_pos 0 p.1, p.2), ⟨?_, ?_⟩, ?_⟩)
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
      exact ⟨this.1, by simpa using this.2.le⟩
    · exact mem_closedBall_zero_iff.2 (by
        rw [← abs_norm p.2]
        exact (sq_lt_sq.1 hlt).le)
    · rw [← hp]
      exact T.apply_eq_iff.2 ⟨rfl, rfl, -toIcoDiv Real.two_pi_pos 0 p.1, by
        have := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 p.1
        rw [zsmul_eq_mul] at this
        push_cast
        linarith⟩

/-- **Twisted page turns.**  A function of the radius that is zero on the binding and near the
boundaries of the tubes gives a smooth page turn, which in the tubes is the rotation together with
the motion along the core at the speed of the function. -/
theorem exists_twistedPageTurn [CompactSpace M] {ρ : M → ℂ} {T : Knot.Tube L}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hf1 : ∀ x, 1 ≤ x → f x = 0) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      HeegaardFloer.IsContactDiagram.IsPageTurn L ρ (fun t => (H t).toHomeomorph) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
        H u (T i p) = T i (p.1 + u * f (‖p.2‖ ^ 2), (Circle.exp u : ℂ) * p.2) := by
  obtain ⟨A, hA, hAadd, ⟨-, hA0, hAfix, hAang⟩, hAT⟩ := exists_pageTurn hsm hρ
  have hA0' : ∀ x, A 0 x = x := hA0
  have hΨ := contMDiff_tubeTwist T hf (r := 1) (by simpa using hf1)
  have hΨ0 : ∀ x, tubeTwist T f 0 x = x := fun x => by
    by_cases hx : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = x
    · obtain ⟨i, p, rfl⟩ := hx
      rw [tubeTwist_apply, zero_mul, add_zero]
    · exact dif_neg hx
  -- off the closed tubes the twist is the identity
  have hoff : ∀ x ∉ T.closedTube, ∀ u, tubeTwist T f u x = x := fun x hx =>
    tubeTwist_eq_self fun i p hp => hf1 _ (by
      by_contra! h
      exact hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2
        (by nlinarith [norm_nonneg p.2])⟩, hp⟩))
  have hcomm : ∀ s t x, tubeTwist T f s (A t x) = A t (tubeTwist T f s x) := fun s t x => by
    by_cases hx : x ∈ T.closedTube
    · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      rw [mem_closedBall_zero_iff] at hp
      rw [hAT i p hp, tubeTwist_apply, tubeTwist_apply]
      refine Eq.trans ?_ (hAT i (p.1 + s * f (‖p.2‖ ^ 2), p.2) hp t).symm
      simp
    · rw [hoff x hx, hoff]
      intro h
      obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 h
      rw [mem_closedBall_zero_iff] at hp
      have h1 : x = A (-t) (T i p) := by rw [he, ← hAadd, neg_add_cancel, hA0']
      rw [hAT i p hp] at h1
      exact hx (mem_iUnion.2 ⟨i, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by simpa using hp)⟩,
        h1.symm⟩)
  have hadd : ∀ s t x, tubeTwist T f (s + t) (A (s + t) x) =
      tubeTwist T f s (A s (tubeTwist T f t (A t x))) := fun s t x => by
    rw [tubeTwist_add, hAadd, hcomm t s]
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × M => tubeTwist T f p.1 (A p.1 p.2) := hΨ.comp (contMDiff_fst.prodMk hA)
  have hid : ∀ x, tubeTwist T f 0 (A 0 x) = x := fun x => by rw [hΨ0, hA0']
  let H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t =>
    { toFun := fun x => tubeTwist T f t (A t x)
      invFun := fun x => tubeTwist T f (-t) (A (-t) x)
      left_inv := fun x => by
        have := hadd (-t) t x
        rw [neg_add_cancel, hid] at this
        exact this.symm
      right_inv := fun x => by
        have := hadd t (-t) x
        rw [add_neg_cancel, hid] at this
        exact this.symm
      contMDiff_toFun := hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsmooth.comp (contMDiff_const.prodMk contMDiff_id) }
  have hH : ∀ t x, H t x = tubeTwist T f t (A t x) := fun _ _ => rfl
  have hbind : ∀ t, ∀ q ∈ ⋃ i, range (L i), tubeTwist T f t q = q := fun t q hq => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
    have := tubeTwist_apply T f t i (s, 0)
    simpa [T.core, hf0] using this
  -- the twist keeps the pages
  have hang : ∀ t q, ρ (tubeTwist T f t q) = ρ q := fun t q => by
    by_cases hx : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = q
    · obtain ⟨i, ⟨s, w⟩, rfl⟩ := hx
      rcases eq_or_ne w 0 with rfl | hw
      · rw [hbind t _ (by rw [T.core]; exact mem_iUnion.2 ⟨i, mem_range_self _⟩)]
      · rw [tubeTwist_apply, hρ i _ w hw, hρ i _ w hw]
    · rw [show tubeTwist T f t q = q from dif_neg hx]
  refine ⟨H, hsmooth, fun s t x => hadd s t x, ⟨hsmooth.continuous, hid, fun t q hq => ?_,
    fun t q hq => ?_⟩, fun i p hp u => ?_⟩
  · have h1 : A t q = q := hAfix t q hq
    show tubeTwist T f t (A t q) = q
    rw [h1, hbind t q hq]
  · exact (hang t _).trans (hAang t q hq)
  · rw [hH, hAT i p hp, tubeTwist_apply]
    simp

end FurtherProofs.ContactClass

end
