/-
The rotations of the ring act on its fillings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingMirror
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitFilling
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CirclePart
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleUnion

/-!
# Rotations of filled rings

The rotations of the ring lift to its coverings.  They act on the covering with slits too, and all
maps between these coverings respect the actions.

## Main results

* `FurtherProofs.PropertyP.SlitFilling.exists_isCircleAction`
* `FurtherProofs.PropertyP.IsRingIsomorphism.isCircleHom`,
  `FurtherProofs.PropertyP.isCircleHom_ringMirror`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two conditions on absolute values leave finitely many numbers. -/
private theorem finite_of_norm {a : ℂ} (ha : a ≠ 0) (ρ σ : ℝ) :
    {w : ℂ | ‖w‖ = ρ ∧ ‖w ^ 2 + a‖ = σ}.Finite := by
  have h1 : {v : ℂ | ‖v‖ = ρ ^ 2 ∧ ‖v + a‖ = σ}.Finite := by
    rcases Set.subsingleton_or_nontrivial {v : ℂ | ‖v‖ = ρ ^ 2 ∧ ‖v + a‖ = σ} with h | h
    · exact h.finite
    · obtain ⟨p, hp, q, hq, hpq⟩ := h
      refine (toFinite {p, q}).subset fun v hv => ?_
      exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        Complex.finrank_real_complex (neg_ne_zero.2 ha).symm hpq
        (by simpa using hp.1) (by simpa using hq.1) (by simpa using hv.1)
        (by simpa [dist_eq_norm] using hp.2) (by simpa [dist_eq_norm] using hq.2)
        (by simpa [dist_eq_norm] using hv.2)
  refine (h1.preimage' (f := fun w : ℂ => w ^ 2) fun v _ => ?_).subset fun w hw =>
    ⟨by simp [hw.1], hw.2⟩
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq v two_pos
  exact (toFinite {u, -u}).subset fun w hw => sq_eq_sq_iff_eq_or_eq_neg.1 hw

namespace RingHole

variable {F F₀ : RingHole} {m : ℕ} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}

private theorem exp_eq (s : ℝ) : exp (2 * Real.pi * s * I) = exp ((2 * Real.pi * s : ℝ) * I) := by
  push_cast
  rfl

private theorem ringLog_rotate (s : ℝ) (q : ℂ × ℂ) :
    ringLog (exp (2 * Real.pi * s * I) * q.1, q.2) = ringLog q := by
  show Real.log ‖exp (2 * Real.pi * s * I) * q.1‖ = _
  rw [exp_eq, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  rfl

/-- The second coordinates of turned points do not move with the rotations. -/
private theorem IsHalfBraid.exists_finite (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R)
    (hF : F.IsRound) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ (s : ℝ) p,
      F.IsTurned F₀ c₀ R₀ (exp (2 * Real.pi * s * I) * q.1, q.2) p → p.2 ∈ D := by
  by_cases hbox : |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀
  · refine ⟨_, finite_of_norm (mul_ne_zero (pow_ne_zero 2 (exp_ne_zero (φ (ringLog q) * I)))
      (h.coeff_ne_zero (ringLog q))) ‖q.2‖ ‖F q‖, fun s p hp => ⟨hp.norm_snd, ?_⟩⟩
    have h1 : ringLog p = ringLog q := hp.ringLog_eq.trans (ringLog_rotate s q)
    have h2 := hp.norm_eq (by rw [ringLog_rotate]; exact hbox.1) hbox.2
    have h3 : p.1 ≠ 0 := by
      rw [hp.fst_eq]
      exact mul_ne_zero (exp_ne_zero _) hq
    rw [exp_eq, hF, h.old_eq h3 (by rw [h1]; exact hbox.1.trans_lt h.length_lt)
      (hp.norm_snd.trans_lt (hbox.2.trans_lt h.radius_lt)), h1] at h2
    exact h2
  · refine ⟨{q.2}, finite_singleton _, fun s p hp => ?_⟩
    have h1 := hp.eq_of_not (by rwa [ringLog_rotate])
    rw [h1]
    rfl

theorem isRound_ofBall (f : ℝ × ℂ → ℂ) (hf : ContDiff ℝ ∞ f) : (ofBall f hf).IsRound :=
  fun s q => by simp [ofBall, ballPoint, norm_exp_ofReal_mul_I]

/-- A map to the covering respects the rotations if it does so over the ring. -/
theorem IsRound.isCircleHom (hF : F.IsRound) {Ξ : ℝ → F.piece m → F.piece m}
    (hΞ : ∀ s, F.IsRotation m s (Ξ s)) {X : Piece (Fin 2 → ℤˣ) pairTwist} {Θ : ℝ → X → X}
    {ζ : X → ℂ} (hΘ : IsCircleAction (𝓡 4) (![(-1) ^ m, -1] : Fin 2 → ℤˣ) Θ ζ)
    {f : X → F.piece m} {U : Set X} (hf : ContinuousOn f U) (hU : ∀ s, MapsTo (Θ s) U U)
    (hfζ : ∀ x ∈ U, (F.base m (f x)).1 / ‖(F.base m (f x)).1‖ = ζ x)
    (hfs : ∀ (s : ℝ), ∀ x ∈ U, F.base m (f (Θ s x)) =
      (exp (2 * Real.pi * s * I) * (F.base m (f x)).1, (F.base m (f x)).2)) :
    IsCircleHom Θ ζ Ξ (fun x => (F.base m x).1 / ‖(F.base m x).1‖) f U :=
  (isCircleAction_of_isRotation hF hΞ).isCircleHom hΘ hf hU hfζ fun s x hx =>
    let ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 ((hΞ s (f x)).1.trans (hfs s x hx).symm)
    ⟨g, hg.symm⟩

end RingHole

theorem isRound_smoothRing : smoothRing.IsRound := fun s q => by
  simp [smoothRing, smoothHole, ringBump, norm_exp_ofReal_mul_I]

section

variable {E E' : RingHole} {m : ℕ} {Θ : ℝ → E.piece m → E.piece m} {Ξ : ℝ → E'.piece m → E'.piece m}

/-- **Isomorphisms of coverings** respect the rotations. -/
theorem IsRingIsomorphism.isCircleHom {α : E.piece m → E'.piece m}
    (hα : IsRingIsomorphism (E.base m) (E'.base m) α) (hE : E.IsRound) (hE' : E'.IsRound)
    (hΘ : ∀ s, E.IsRotation m s (Θ s)) (hΞ : ∀ s, E'.IsRotation m s (Ξ s)) :
    IsCircleHom Θ (fun x => (E.base m x).1 / ‖(E.base m x).1‖) Ξ
      (fun x => (E'.base m x).1 / ‖(E'.base m x).1‖) α univ := by
  refine hE'.isCircleHom hΞ (RingHole.isCircleAction_of_isRotation hE hΘ)
    hα.isPart.contMDiff.continuous.continuousOn (fun s => mapsTo_univ _ _)
      (fun x _ => hα.angle_eq x) fun s x _ => ?_
  rw [RingHole.exp_eq, ← Circle.coe_exp]
  exact (hα.rotation_iff x (Θ s x) _).2 ((hΘ s x).1.trans (by rw [RingHole.exp_eq, Circle.coe_exp]))

/-- **The reflection of the ring** respects the rotations. -/
theorem isCircleHom_ringMirror {Θ : ℝ → smoothRing.piece m → smoothRing.piece m}
    (hΘ : ∀ s, smoothRing.IsRotation m s (Θ s)) :
    IsCircleHom Θ (fun x => (smoothRing.base m x).1 / ‖(smoothRing.base m x).1‖) Θ
      (fun x => (smoothRing.base m x).1 / ‖(smoothRing.base m x).1‖) (ringMirror m) univ := by
  refine isRound_smoothRing.isCircleHom hΘ
    (RingHole.isCircleAction_of_isRotation isRound_smoothRing hΘ)
      contMDiff_ringMirror.continuous.continuousOn (fun s => mapsTo_univ _ _) (fun x _ => ?_)
        fun s x _ => ?_
  · rw [base_ringMirror]
    rfl
  · rw [base_ringMirror, base_ringMirror, (hΘ s x).1]
    rfl

end

namespace SlitFilling

variable {F F₀ : RingHole} {m : ℕ} (S : SlitFilling F F₀ m)

private theorem exists_action (hF : F.IsRound) (hF₀ : F₀.IsRound) {Ξ : ℝ → F₀.piece m → F₀.piece m}
    (hΞ : ∀ s, F₀.IsRotation m s (Ξ s)) : ∃ (Ψ : ℝ → S.total → S.total) (ψ : S.total → ℂ),
      IsCircleAction (𝓡 4) (![(-1) ^ m, -1] : Fin 2 → ℤˣ) Ψ ψ ∧
      S.torusEnd.IsCircleEnd Ψ ψ (1 / 2) ∧ IsCircleHom Ψ ψ Ξ
        (fun x => (F₀.base m x).1 / ‖(F₀.base m x).1‖) S.toOld (S.part : Set S.sum) := by
  obtain ⟨Θ, hΘ, hΘc⟩ := RingHole.exists_isRotation (m := m) hF
  have hlog (s x) : ringLog (F.base m (Θ s x)) = ringLog (F.base m x) := by
    rw [(hΘ s x).1, RingHole.ringLog_rotate]
  have hsnd (s x) : (F.base m (Θ s x)).2 = (F.base m x).2 := by rw [(hΘ s x).1]
  have hFΘ (s x) : F (F.base m (Θ s x)) = F (F.base m x) := by
    rw [(hΘ s x).1, RingHole.exp_eq, hF]
  have hslit (s x) : F.slit m S.r S.sign S.R₀ S.R (Θ s x) = F.slit m S.r S.sign S.R₀ S.R x := by
    simp only [RingHole.slit, RingHole.discCut, hlog, hsnd, hFΘ]
  have hT (x) (hx : x ∈ F.slitPart m S.r S.R₀) : S.turn x ∈ F.slitPart m S.r S.R₀ ∧
      F.slit m S.r S.sign S.R₀ S.R (S.turn x) = F.slit m S.r S.sign S.R₀ S.R x ∧
      (F.base m (S.turn x)).1 / ‖(F.base m (S.turn x)).1‖ = (F.base m x).1 / ‖(F.base m x).1‖ := by
    obtain ⟨h1, h2⟩ := S.isHalfBraid.slit_turn S.isSlitRadius S.isTurnOn hx
    exact ⟨h1, h2, by rw [(S.isTurnOn x hx).1]⟩
  have hV (s) (x) (hx : x ∈ F.slitPart m S.r S.R₀) : Θ s x ∈ F.slitPart m S.r S.R₀ ∧
      S.turn (Θ s x) = Θ s (S.turn x) := by
    have h1 : Θ s x ∈ F.slitPart m S.r S.R₀ := by
      simpa only [RingHole.slitPart, Set.mem_ofPred_eq, hlog, hsnd, hFΘ] using hx
    obtain ⟨h2, h3, h4⟩ := S.isTurnOn _ h1
    obtain ⟨h5, h6, h7⟩ := S.isTurnOn x hx
    obtain ⟨h8, h9, h10⟩ := hΘ s x
    obtain ⟨h11, h12, h13⟩ := hΘ s (S.turn x)
    refine ⟨h1, IsLabelling.ext (hA := F.isLabelling m) (h2.trans ?_)
      (Fin.forall_fin_two.2 ⟨h3.trans ?_, h4.trans ?_⟩)⟩
    · rw [h8]
      exact (h11.trans (by rw [h5])).symm
    · rw [h9]
      exact (h12.trans (by rw [h6, mul_neg])).symm
    · rw [h10]
      exact (h13.trans (by rw [h7])).symm
  obtain ⟨Ψ, ψ, hΨ, hl, hr⟩ := S.isSlitSum.exists_isCircleAction hΘc hslit hT hV
  have hcut (s x) : F.base m (Θ s x) ∉ F.cutPart S.c₀ S.R₀ S.r ↔
      F.base m x ∉ F.cutPart S.c₀ S.R₀ S.r := by
    simp only [RingHole.cutPart, Set.mem_ofPred_eq, hlog, hsnd, hFΘ]
  have hne (x : F.piece m) : (F.base m x).1 ≠ 0 := (RingHole.base_mem x).1.1
  have key {z : S.sum} (hz : z ∈ S.part) : ∃ q : ℂ × ℂ, q.1 ≠ 0 ∧ ψ z = q.1 / ‖q.1‖ ∧
      ∀ s, Ψ s z ∈ S.part ∧ F.IsTurned F₀ S.c₀ S.R₀ (exp (2 * Real.pi * s * I) * q.1, q.2)
        (F₀.base m (S.toOld (Ψ s z))) := by
    rcases S.isSlitSum.exists_eq z with ⟨x, hx, rfl⟩ | ⟨x, hxV, hx, rfl⟩
    · refine ⟨F.base m x, hne x, (hl x hx).2, fun s => ?_⟩
      have h1 : -F.slit m S.r S.sign S.R₀ S.R (Θ s x) ∈ slitPlane := by rwa [hslit]
      have h2 := (S.left_mem_iff _ h1).2 ((hcut s x).2 ((S.left_mem_iff x hx).1 hz))
      rw [(hl x hx).1 s, ← (hΘ s x).1]
      exact ⟨h2, S.isTurned_left _ h1 h2⟩
    · refine ⟨F.base m x, hne x, (hr x hxV hx).2, fun s => ?_⟩
      have h1 : F.slit m S.r S.sign S.R₀ S.R (Θ s x) ∈ slitPlane := by rwa [hslit]
      have h2 := (S.right_mem_iff _ (hV s x hxV).1 h1).2
        ((hcut s x).2 ((S.right_mem_iff x hxV hx).1 hz))
      rw [(hr x hxV hx).1 s, ← (hΘ s x).1]
      exact ⟨h2, S.isTurned_right _ (hV s x hxV).1 h1 h2⟩
  refine ⟨Ψ, ψ, hΨ, S.isCircleEnd Ψ Θ ψ hΘ (fun x hx => ⟨(hl x hx).1, ?_⟩)
    fun x hxV hx => ⟨(hr x hxV hx).1, ?_⟩, ?_⟩
  · rw [(hl x hx).2, mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x)))]
  · rw [(hr x hxV hx).2, mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x)))]
  · refine hF₀.isCircleHom hΞ hΨ S.isPartOn.contMDiffOn.continuousOn (fun s z hz => ?_)
      (fun z hz => ?_) fun s z hz => ?_
    · obtain ⟨q, -, -, h1⟩ := key hz
      exact (h1 s).1
    · obtain ⟨q, -, h1, h2⟩ := key hz
      have h3 := (h2 0).2.fst_eq
      simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul, hΨ.zero] at h3
      simp only [h1, h3]
    · obtain ⟨q, hq, -, h2⟩ := key hz
      obtain ⟨D, hD, hDp⟩ := S.isHalfBraid.exists_finite hF hq
      have h3 : Continuous fun s : ℝ => (F₀.base m (S.toOld (Ψ s z))).2 :=
        (RingHole.contMDiff_base.continuous.comp
          (S.isPartOn.contMDiffOn.continuousOn.comp_continuous (hΨ.contMDiff.continuous.comp
            (continuous_id.prodMk continuous_const)) fun s => (h2 s).1)).snd
      have h4 := isPreconnected_univ.constant_of_mapsTo hD.isDiscrete h3.continuousOn
        (fun s _ => hDp s _ (h2 s).2) (mem_univ s) (mem_univ 0)
      have h5 := (h2 0).2.fst_eq
      simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul, hΨ.zero] at h4 h5
      rw [h5, ← h4]
      exact Prod.ext (h2 s).2.fst_eq rfl

/-- **The rotations of the ring** act on the covering with slits. -/
theorem exists_isCircleAction {E : RingHole} {α : F₀.piece m → E.piece m}
    (hα : IsRingIsomorphism (F₀.base m) (E.base m) α) (hF : F.IsRound) (hF₀ : F₀.IsRound)
    (hE : E.IsRound) {Θ : ℝ → E.piece m → E.piece m} (hΘ : ∀ s, E.IsRotation m s (Θ s)) :
    ∃ (Ψ : ℝ → S.total → S.total) (ψ : S.total → ℂ),
      IsCircleAction (𝓡 4) (![(-1) ^ m, -1] : Fin 2 → ℤˣ) Ψ ψ ∧
      S.torusEnd.IsCircleEnd Ψ ψ (1 / 2) ∧ IsCircleHom Ψ ψ Θ
        (fun x => (E.base m x).1 / ‖(E.base m x).1‖) (α ∘ S.toOld) (S.part : Set S.sum) := by
  obtain ⟨Ξ, hΞ, -⟩ := RingHole.exists_isRotation (m := m) hF₀
  obtain ⟨Ψ, ψ, h1, h2, h3⟩ := S.exists_action hF hF₀ hΞ
  have h4 := hα.isCircleHom hF₀ hE hΞ hΘ
  exact ⟨Ψ, ψ, h1, h2, h3.mem, fun s _ hx => (congrArg α (h3.apply_eq s hx)).trans
    (h4.apply_eq s trivial), fun hx => (h4.angle_eq trivial).trans (h3.angle_eq hx)⟩

end SlitFilling

end FurtherProofs.PropertyP
