/-
The boundary of an overtwisted disc near a page is a leg system.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.DiscPush
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegLevels
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PageCurve
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Proofs.GenericDisc

/-!
# Leg systems exist

If an open book supports an overtwisted contact structure, there is a leg system whose curve bounds
a disc with the framing of the page turn.

## Main results

* `FurtherProofs.ContactClass.exists_isLegSystem`: the leg system.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {r c : ℝ}

/-- **Closed curves in general position are leg systems.** -/
theorem IsLegFlow.exists_isLegSystem (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) {p : ℝ → P} {t : ℝ → ℝ}
    (hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ p) (ht : ContDiff ℝ ∞ t) (hper : Periodic p (2 * Real.pi))
    (hpt : Periodic t (2 * Real.pi)) (hgen : IsGenericSystem B lam C η (fun _ : Unit => φ ∘ p)
      (fun _ => t) 0 (2 * Real.pi)) (hp0 : ∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ p) u ≠ 0)
    (hS : ∀ u, j (p u) ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ π (j (p u)) = -1)
    (hinj : ∀ u v, p u = p v → t u = t v → ∃ k : ℤ, v = u + k * (2 * Real.pi)) :
    ∃ (N : ℕ) (l : ℕ → ℝ) (δ s₀ : ℝ), 0 < δ ∧ 0 ≤ s₀ ∧
      IsLegSystem π T V Φ (j ∘ p) t N l δ r s₀ ∅ ∧ ∃ i ≤ N, ∃ u, t u = l i := by
  -- the height is not constant
  obtain ⟨u₀, u₁, hu⟩ : ∃ u₀ u₁, t u₀ < t u₁ := by
    by_contra! h1
    have h2 : t = fun _ => t 0 := funext fun u => le_antisymm (h1 _ _) (h1 _ _)
    obtain ⟨u, hu⟩ := (hgen.isolated () 0 ⟨le_rfl, Real.two_pi_pos.le⟩).exists
    rw [h2] at hu
    simp at hu
  have hSS := fun u => hΦ.mem_of_notMem _ (hS u).1 (hS u).2
  obtain ⟨N, l, δ, s₀, hδ, hs₀, hlt, hl, hnear, hclear, -, hfoot⟩ := hΦ.exists_levels h hC hη
    (p := fun _ : Unit => p) (fun _ => hp) Real.two_pi_pos.le hgen (fun _ u _ => hSS u)
      (sub_pos.2 hu)
  -- reduction to one period
  have hred : ∀ u : ℝ, ∃ c, Periodic t c ∧ Periodic p c ∧ u + c ∈ Ico 0 (2 * Real.pi) := fun u =>
    ⟨_, hpt.int_mul (-⌊u / (2 * Real.pi)⌋), hper.int_mul _, by
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
      exact ⟨Int.sub_floor_div_mul_nonneg u Real.two_pi_pos,
        Int.sub_floor_div_mul_lt u Real.two_pi_pos⟩⟩
  have hd : ∀ {c : ℝ}, Periodic t c → ∀ u, deriv t (u + c) = deriv t u := fun {c} hc u =>
    (deriv_comp_add_const t c u).symm.trans (by rw [show (fun x => t (x + c)) = t from funext hc])
  have hl' : ∀ u, t u ∈ Ioo (l 0 + δ) (l N - δ) := fun u => by
    obtain ⟨c, hc, -, hu⟩ := hred u
    exact hc u ▸ hl () _ (Ico_subset_Icc_self hu)
  have hq := h.contMDiff_page.comp hp
  refine ⟨N, l, δ, s₀, hδ, hs₀, ⟨hq, fun u => congrArg j (hper u), fun u _ => hp0 u,
    fun u => ⟨hΦ.notMem_binding (hSS u), (hS u).2⟩, fun u k x hx => hΦ.lt_norm k x (hx ▸ hSS u), ht,
    hpt, fun i hi => (hlt i hi).1, hl', fun _ _ _ hu => hu.elim, fun i hi u hu => ?_,
    fun i hi u hu a b hab => ?_, fun i hi u u' s hu hu' hs hsm hq => ?_,
    fun i hi a b hab hu => ?_⟩, ?_⟩
  · obtain ⟨c, hc, -, hm⟩ := hred u
    exact hd hc u ▸ (hnear i hi () _ (Ico_subset_Icc_self hm) (by rwa [hc])).2.1
  · obtain ⟨c, hc, hcp, hm⟩ := hred u
    refine (hnear i hi () _ (Ico_subset_Icc_self hm) (by rwa [hc])).2.2 a b ?_
    have h1 : ∀ {x y : M}, x = y → (show EuclideanSpace ℝ (Fin 3) from V x) = V y := by
      rintro x _ rfl
      rfl
    rw [mfderiv_add_period (hq.mdifferentiable (by simp)) (fun u => congrArg j (hcp u)),
      h1 (congrArg j (hcp u))]
    exact hab
  · obtain ⟨c, hc, hcp, hm⟩ := hred u
    obtain ⟨c', hc', hcp', hm'⟩ := hred u'
    obtain ⟨rfl, h1⟩ := hclear i hi () () _ (Ico_subset_Icc_self hm) _ (Ico_subset_Icc_self hm') s
      (by rwa [hc]) (by rwa [hc']) hs (by rwa [hc]) (by rw [hcp, hcp']; exact hq)
    rw [hc, hc'] at h1
    exact ⟨rfl, Or.inl (hinj u u' (h.injective_page ((hΦ.zero _).symm.trans hq)) h1)⟩
  · obtain ⟨c, hc, hcp, hm⟩ := hred a
    have hb : b + c ≤ 2 * Real.pi := by
      by_contra! h1
      refine lt_irrefl (2 * Real.pi) (hnear i hi () _ ⟨Real.two_pi_pos.le, le_rfl⟩ ?_).1.2
      have h2 := hu (2 * Real.pi - c) ⟨by linarith [hm.2], by linarith⟩
      rwa [← hc, sub_add_cancel] at h2
    obtain ⟨k, E, R, hER⟩ := hfoot i hi () (a + c) (b + c) (by linarith) fun u hu' =>
      ⟨⟨by linarith [hm.1, hu'.1], by linarith [hu'.2]⟩, by
        have h1 := hu (u - c) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        rwa [← hc, sub_add_cancel] at h1⟩
    refine ⟨k, fun x => E (x + c), fun x => R (x + c), fun u hu' => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hER (u + c) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    refine ⟨h1.comp u (contDiffAt_id.add contDiffAt_const),
      h2.comp u (contDiffAt_id.add contDiffAt_const), ?_, ?_⟩
    · rw [deriv_comp_add_const, ← hd hc u]
      exact h3
    · filter_upwards [(continuous_add_const c).tendsto u h4] with x hx
      refine ⟨hx.1, hx.2.1, Eq.trans ?_ hx.2.2⟩
      rw [hcp]
      rfl
  · classical
    have hN : ∃ i, t u₀ ≤ l i := ⟨N, by linarith [(hl' u₀).2]⟩
    have h1 := Nat.find_min' hN (show t u₀ ≤ l N by linarith [(hl' u₀).2])
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 : Nat.find hN = 0 => by
      linarith [h0 ▸ Nat.find_spec hN, (hl' u₀).1]
    have h2 := not_le.1 (Nat.find_min hN (hk ▸ Nat.lt_succ_self k))
    rw [hk] at h1
    exact ⟨_, h1, mem_range_of_exists_le_of_exists_ge ht.continuous ⟨u₀, hk ▸ Nat.find_spec hN⟩
      ⟨u₁, by linarith [(hlt k h1).2]⟩⟩

variable [CompactSpace M] [Nonempty P] [T2Space Y]

/-- **Leg systems exist**: if the open book supports an overtwisted contact structure, there is a
leg system with a simple curve that has a null push along the page turn. -/
theorem exists_isLegSystem (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) {α₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα₀ : IsSupportingOpenBook o α₀ L π) (ho : IsOvertwisted α₀) :
    ∃ (q : ℝ → M) (t : ℝ → ℝ) (N : ℕ) (l : ℕ → ℝ) (δ s₀ : ℝ), 0 < δ ∧ 0 ≤ s₀ ∧
      IsLegSystem π T V Φ q t N l δ r s₀ ∅ ∧ (∃ i ≤ N, ∃ u, t u = l i) ∧ (∀ u, |t u| < 1 / 4) ∧
      (∀ u v, H (t u) (q u) = H (t v) (q v) → ∃ k : ℤ, v = u + k * (2 * Real.pi)) ∧
      HasNullPush fun p : ℝ × ℝ => H (t p.1 + p.2) (q p.1) := by
  obtain ⟨α, C, D, hα, -, hW, hD, hDW, hfin, hcrit⟩ := h.exists_isDisc hα₀ ho
    (by norm_num : (0 : ℝ) < 1 / 4)
  replace hDW := fun z (hz : ‖z‖ = 1) =>
    And.intro (hDW z hz).1 ((hDW z hz).2.trans_le (min_le_right _ _))
  obtain ⟨η, hη, hgen⟩ := exists_isGenericSystem_of_isDisc hW h.isLiouville hα hD hDW hfin hcrit
  have hγ := isLegendrianCurve_of_isDisc hD
  have hγW := fun u : ℝ => hDW (Complex.exp (u * Complex.I)) (Complex.norm_exp_ofReal_mul_I u)
  obtain ⟨ht, p, hp, hpe⟩ := h.exists_pageCurve hγ.contMDiff hγW
  let γ : ℝ → M := fun u => D (Complex.exp (u * Complex.I))
  let t : ℝ → ℝ := fun u => seamAngle (-1) (π (γ u))
  have hper : Periodic γ (2 * Real.pi) := fun u => congrArg D (by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  have hpt : Periodic t (2 * Real.pi) := fun u => congrArg (fun x => seamAngle (-1) (π x)) (hper u)
  have hHp : ∀ u, H (t u) (j (p u)) = γ u := fun u => by
    rw [(hpe u).1, ← h.turn_add, add_neg_cancel, h.turn_zero]
  have hφp : φ ∘ p = pageCoord π H j φ (-1) ∘ γ := funext fun u => (hpe u).2.1
  have hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, v = u + k * (2 * Real.pi) := fun u v huv => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (hD.2.1 (by simp) (by simp) huv.symm)
    refine ⟨k, ?_⟩
    have h1 : ((v : ℂ) - (u + k * (2 * Real.pi))) * Complex.I = 0 := by
      rw [sub_mul, hk]
      ring
    exact sub_eq_zero.1 (by exact_mod_cast (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero)
  have hp0 : ∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ p) u ≠ 0 := fun u h0 => by
    refine (mfderiv_comp_ne_zero hW h.isLiouville hα hγ (hγW u)).2 ?_
    have h1 := mfderiv_comp_apply u (h.contMDiff_page.mdifferentiable (by simp) (p u))
      (hp.mdifferentiable (by simp) u) (1 : ℝ)
    have h2 := mfderiv_comp_apply u (h.contMDiff_coord.mdifferentiable (by simp) (p u))
      (hp.mdifferentiable (by simp) u) (1 : ℝ)
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) p u (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) :=
      h.injective_mfderiv_page (p u) (h1.symm.trans ((DFunLike.congr_fun h0 _).trans
        (map_zero (mfderiv (𝓡∂ 2) (𝓡 3) j (p u))).symm))
    rw [← hφp]
    exact h2.trans ((congrArg _ h3).trans (map_zero (mfderiv (𝓡∂ 2) (𝓡 2) φ (p u))))
  obtain ⟨N, l, δ, s₀, hδ, hs₀, hsys, hlev⟩ := hΦ.exists_isLegSystem h hW.pos hη hp ht
    (fun u => h.injective_page ((hpe _).1.trans ((congrArg (fun x => H (-seamAngle (-1) (π x)) x)
      (hper u)).trans (hpe u).1.symm))) hpt (hφp ▸ hgen) hp0
    (fun u => ⟨(hpe u).2.2.2, (hpe u).2.2.1⟩)
    fun u v huv htv => hinj u v ((hHp u).symm.trans ((congrArg₂ (fun s q => H s (j q)) htv
      huv).trans (hHp v)))
  refine ⟨j ∘ p, t, N, l, δ, s₀, hδ, hs₀, hsys, hlev, fun u => (hγW u).2, fun u v huv => hinj u v
    ((hHp u).symm.trans (huv.trans (hHp v))), ?_⟩
  have h1 : (fun x : ℝ × ℝ => H (t x.1 + x.2) ((j ∘ p) x.1)) =
      fun x => H x.2 (D (Complex.exp (x.1 * Complex.I))) := funext fun x => by
    rw [add_comm, h.turn_add]
    exact congrArg (H x.2) (hHp x.1)
  rw [h1]
  exact hasNullPush_of_isDisc h.contMDiff_turn h.turn_zero hD fun z hz =>
    (h.apply_velocity_pos hW (hDW z hz)).ne'

end FurtherProofs.ContactClass
