/-
Parallel frames of the critical points on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Critical
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.RingFrame

/-!
# Frames of critical points

A critical point on the product of a circle and a surface of genus two is flat.  It has parallel
frames on the two sheets which agree on the ring and on which the translations act as on twisted
functions up to three signs.

## Main definitions

* `FurtherProofs.PropertyP.IsNeckFrame`: frames on the two sheets.

## Main results

* `FurtherProofs.PropertyP.IsNeckCritical.exists_isNeckFrame`: existence.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- Quaternions which commute up to the same sign. -/
theorem mul_mul_comm_of_sign {p r a b : ℍ[ℝ]} {s : ℝ} (hs : s * s = 1) (h1 : p * r = s • (r * p))
    (h2 : b * a = s • (a * b)) (v : ℍ[ℝ]) : p * (r * v * b) * a = r * (p * v * a) * b := by
  calc p * (r * v * b) * a = p * r * v * (b * a) := by simp only [mul_assoc]
    _ = (s * s) • (r * p * v * (a * b)) := by
      rw [h1, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = r * (p * v * a) * b := by rw [hs, one_smul]; simp only [mul_assoc]

theorem mul_mul_comm_of_comm {p r a b : ℍ[ℝ]} (h1 : p * r = r * p) (h2 : b * a = a * b)
    (v : ℍ[ℝ]) : p * (r * v * b) * a = r * (p * v * a) * b :=
  mul_mul_comm_of_sign (s := 1) (one_mul 1) (by rw [h1, one_smul]) (by rw [h2, one_smul]) v

/-- A quaternion which commutes with two anticommuting ones is real. -/
theorem im_eq_zero_of_commute {T V W : ℍ[ℝ]} (hT : T * T = -1) (hV : V ≠ 0)
    (h : T * V = -(V * T)) (h1 : T * W = W * T) (h2 : V * W = W * V) : W.im = 0 := by
  have hT0 : T ≠ 0 := fun h0 => by simp [h0] at hT
  have hT1 : ‖T‖ * ‖T‖ = 1 := by rw [← norm_mul, hT, norm_neg, norm_one]
  have hsT : star T = -T := mul_left_cancel₀ hT0 (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hT1, mul_neg, hT]
    simp)
  have him : ∀ X, X * W = W * X → X * W.im = W.im * X := fun X hX => by
    have h3 := Quaternion.coe_commutes W.re X
    rw [← W.re_add_im, mul_add, add_mul, h3] at hX
    simpa using hX
  have h3 : star W.im = -W.im := Quaternion.star_eq_neg.2 W.re_im
  have h4 : star (T * W.im) = T * W.im := by
    rw [star_mul, h3, hsT, neg_mul_neg, him T h1]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, T * W.im = r := ⟨_, Quaternion.star_eq_self.1 h4⟩
  have h5 : W.im = -(r • T) := by
    have h6 : T * (T * W.im) = r • T := by rw [hr, Quaternion.mul_coe_eq_smul]
    rw [← h6, ← mul_assoc, hT, neg_one_mul, neg_neg]
  have h6 := him V h2
  rw [h5, mul_neg, neg_mul, neg_inj, mul_smul_comm, smul_mul_assoc, h, smul_neg] at h6
  have h8 : (2 : ℝ) • r • (V * T) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h6]
    exact neg_add_cancel _
  have h7 := (smul_eq_zero.1 h8).resolve_left two_ne_zero
  rw [h5, (smul_eq_zero.1 h7).resolve_right (mul_ne_zero hV hT0), zero_smul, neg_zero]

/-- A real quaternion of norm one. -/
theorem eq_one_or_of_im_eq_zero {U : ℍ[ℝ]} (hU : ‖U‖ = 1) (him : U.im = 0) :
    U = 1 ∨ U = -1 := by
  have h : U = (U.re : ℍ[ℝ]) := by
    conv_lhs => rw [← U.re_add_im, him, add_zero]
  rw [h, Quaternion.norm_coe, Real.norm_eq_abs, abs_eq zero_le_one] at hU
  rcases hU with h1 | h1
  · exact Or.inl (by rw [h, h1, Quaternion.coe_one])
  · exact Or.inr (by rw [h, h1, Quaternion.coe_neg, Quaternion.coe_one])

section Sheet

variable {q h : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]}

/-- Another frame on the sheet. -/
theorem IsGlobalFrame.mul_const (hg : IsGlobalFrame q α h g) {c : ℍ[ℝ]} (hc : ‖c‖ = 1)
    {h' : Fin 3 → ℍ[ℝ]} (hh : ∀ i, h i * c = c * h' i) :
    IsGlobalFrame q α h' fun x => g x * c := by
  have key : ∀ (i : Fin 3) (v : ℍ[ℝ]), q i * v * h i * c = q i * (v * c) * h' i := fun i v => by
    rw [mul_assoc, hh]
    simp only [mul_assoc]
  exact ⟨hg.isFrameAlong.mul_const isOpen_sheet hc, fun x hx => by rw [hg.add_time x hx, key],
    fun x hx => by rw [hg.add_one x hx, key], fun x hx => by rw [hg.add_I x hx, key]⟩

end Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {A : ι → N → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {κ : Fin 2 → ℝ → ℝ → ℝ}

/-- The functions `g` and `g'` are parallel frames of the connection `A` on the two sheets, which
agree on the ring.  The translations of the sheets act on them as on twisted functions, up to the
signs `s` in three directions. -/
structure IsNeckFrame (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (d d' : Fin 3 → G)
    (up low : ℝ × ℂ → N) (A : ι → N → ℍ[ℝ]) (s : Fin 3 → ℤˣ) (g g' : ℝ × ℂ → ℍ[ℝ]) : Prop where
  up : IsGlobalFrame (q ∘ d) (formPullback he up A)
    ![(q (d 0))⁻¹, (s 0 : ℤ) • (q (d 1))⁻¹, (s 1 : ℤ) • (q (d 2))⁻¹] g
  low : IsGlobalFrame (q ∘ d') (formPullback he low A)
    ![(q (d' 0))⁻¹, (s 2 : ℤ) • (q (d' 1))⁻¹, (q (d' 2))⁻¹] g'
  ring (t : ℝ) (z : ℂ) : z ∈ gluingRing → g (t, z) = g' (t, ringInversion z)

/-- The holonomies commute if they do so in pairs. -/
theorem forall_mul_mul_comm {p h : Fin 3 → ℍ[ℝ]}
    (h1 : ∀ v, p 0 * (p 1 * v * h 1) * h 0 = p 1 * (p 0 * v * h 0) * h 1)
    (h2 : ∀ v, p 0 * (p 2 * v * h 2) * h 0 = p 2 * (p 0 * v * h 0) * h 2)
    (h3 : ∀ v, p 1 * (p 2 * v * h 2) * h 1 = p 2 * (p 1 * v * h 1) * h 2) (i j : Fin 3) (v : ℍ[ℝ]) :
    p i * (p j * v * h j) * h i = p j * (p i * v * h i) * h j := by
  fin_cases i <;> fin_cases j
  exacts [rfl, h1 v, h2 v, (h1 v).symm, rfl, h3 v, (h2 v).symm, (h3 v).symm, rfl]

/-- A flat connection is flat in the coordinates of a sheet. -/
theorem IsSheet.formCurvature_eq_zero {p : ℝ × ℂ → N} (hp : IsSheet I d p) (hA : IsConnection I q A)
    (hflat : ∀ i j x, curvature he A i j x = 0) {x : ℝ × ℂ} (hx : x ∈ sheet) (v w : ℝ × ℂ) :
    formCurvature (formPullback he p A) x v w = 0 := by
  rw [curvature_formPullback isOpen_sheet hp.contMDiffOn (fun i => (hA i).1) hx]
  simp [hflat]

/-- **The frame of a critical point on the upper sheet.** -/
theorem IsNeckCritical.exists_up (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hκ : IsLoopProfile κ) (hκ' : IsSmallProfile κ)
    (hA : IsNeckCritical he q κ d up low A) : ∃ g T U V, T * T = -1 ∧ (U = 1 ∨ U = -1) ∧
      (V = 1 ∨ V = -1) ∧ IsGlobalFrame (q ∘ d) (formPullback he up A) ![T, U, V] g := by
  have hflat := hA.curvature_eq_zero hN ht hq hκ hκ'
  have hα := hN.isSheet_up.isSheetConnection (he := he) ht hA.isConnection
  obtain ⟨g, U, V, T, hg⟩ := exists_isSheetFrame hα fun x hx s s' =>
    hA.up.curvature_slice x s s' (cross_subset_sheet hx)
  have hT := hN.time_mul_self he ht hA.isConnection
    (fun x hx v w => hA.low x v w hx) hq.anticommute hg
  have him := hA.up.im_eq_zero hα hκ hκ' hg hT (mul_comm_of_eq_one hq.up_one)
    (mul_comm_of_eq_one hq.up_I)
  have hfc : ∀ x ∈ cross, ∀ v w, formCurvature (formPullback he up A) x v w = 0 := fun x hx v w =>
    hN.isSheet_up.formCurvature_eq_zero hA.isConnection hflat (cross_subset_sheet hx) v w
  have hU := eq_one_or_of_im_eq_zero (hg.norm_fst hα 0) (him 0).1
  have hV := eq_one_or_of_im_eq_zero (hg.norm_snd hα 0) (him 0).2
  obtain ⟨g', hg', -⟩ := exists_isGlobalFrame (h := ![T, U 0, V 0]) hα (hg.isFrameAlong_id hα hfc)
    (fun i => by
      fin_cases i
      exacts [hg.norm_time hα, hg.norm_fst hα 0, hg.norm_snd hα 0]) hg.add_time
    (fun x hx => by rw [hg.add_one x hx, hg.fst_eq hα hfc]; rfl)
    (fun x hx => by rw [hg.add_I x hx, hg.snd_eq hα hfc]; rfl)
    (forall_mul_mul_comm
      (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.up_one) (mul_comm_of_eq_one hU).symm)
      (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.up_I) (mul_comm_of_eq_one hV).symm)
      (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.up_I) (mul_comm_of_eq_one hU)))
  exact ⟨g', T, U 0, V 0, hT, hU, hV, hg'⟩

omit [BoundarylessManifold I N] in
/-- The frame on the upper sheet as a frame on the ring of the lower one. -/
theorem IsGenusTwoNeck.isFrameAlong_ring (hN : IsGenusTwoNeck I d d' up low) {g : ℝ × ℂ → ℍ[ℝ]}
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he up A) sheet g) :
    IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he low A)
      {x | x.2 ∈ gluingRing} (g ∘ ringMap) :=
  (hg.mono fun x hx => mem_sheet_of_mem_gluingRing (z := x.2) hx x.1).comp
    (isOpen_gluingRing.preimage continuous_snd) (isOpen_gluingRing.preimage continuous_snd)
    (fun _ hx => (contDiffAt_ringMap hx).contDiffWithinAt) (fun _ hx => ringInversion_mem hx)
    fun _ hx => hN.symm.formPullback_up he A hx

/-- **The frame on the lower sheet** which agrees with a frame on the upper one. -/
theorem IsGenusTwoNeck.exists_low (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hA : IsConnection I q A) (hflat : ∀ i j x, curvature he A i j x = 0)
    {g : ℝ × ℂ → ℍ[ℝ]}
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he up A) sheet g) :
    ∃ g' T U V, T * T = -1 ∧ V * V = -1 ∧ T * V = -(V * T) ∧ (U = 1 ∨ U = -1) ∧
      IsGlobalFrame (q ∘ d') (formPullback he low A) ![T, U, V] g' ∧
      ∀ t, ∀ z ∈ gluingRing, g (t, z) = g' (t, ringInversion z) := by
  have hα := hN.isSheet_low.isSheetConnection (he := he) ht hA
  have hf : ∀ x ∈ cross, ∀ v w, formCurvature (formPullback he low A) x v w = 0 := fun x hx v w =>
    hN.isSheet_low.formCurvature_eq_zero hA hflat (cross_subset_sheet hx) v w
  obtain ⟨g₀, U, V, T, h₀⟩ := exists_isSheetFrame hα fun x hx s s' => hf x hx _ _
  have hT := h₀.time_mul_self hα hf hq.anticommute
  have hG := hN.isFrameAlong_ring hg
  have hV1 := h₀.norm_snd hα 0
  have hV0 : V 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [hV1])
  have hT0 : T ≠ 0 := norm_ne_zero_iff.1 (by simp [h₀.norm_time hα])
  have hTV : T * V 0 = -(V 0 * T) := by
    have h1 := h₀.mul_snd_add_one hα (s := -1) (by rw [neg_one_smul]; exact hq.anticommute) 0
    rwa [h₀.snd_eq hα hf, neg_one_smul] at h1
  have hTU : T * U 0 = U 0 * T := by
    have h1 := h₀.mul_fst_add_one hα (s := 1)
      (by rw [one_smul]; exact mul_comm_of_eq_one hq.low_one) 0
    rwa [h₀.fst_eq hα hf, one_smul] at h1
  have h1 : ∀ x ∈ horizontal, g₀ (x + (0, 1)) = (q ∘ d') 1 * g₀ x * U 0 := fun x hx => by
    rw [h₀.add_one x hx, h₀.fst_eq hα hf]
  have h2 : ∀ x ∈ vertical, g₀ (x + (0, Complex.I)) = (q ∘ d') 2 * g₀ x * V 0 := fun x hx => by
    rw [h₀.add_I x hx, h₀.snd_eq hα hf]
  have hUV : U 0 * V 0 = V 0 * U 0 := mul_comm_of_ringFrame hα (h₀.isFrameAlong_id hα hf) h1 h2 hG
    (mul_comm_of_eq_one hq.low_one).symm
  have hU := eq_one_or_of_im_eq_zero (h₀.norm_fst hα 0)
    (im_eq_zero_of_commute hT hV0 hTV hTU hUV.symm)
  obtain ⟨g₁, hg₁, -⟩ := exists_isGlobalFrame (h := ![T, U 0, V 0]) hα (h₀.isFrameAlong_id hα hf)
    (fun i => by
      fin_cases i
      exacts [h₀.norm_time hα, h₀.norm_fst hα 0, h₀.norm_snd hα 0]) h₀.add_time h1 h2
    (forall_mul_mul_comm (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.low_one) hTU.symm)
      (mul_mul_comm_of_sign (s := -1) (by norm_num) (by rw [neg_one_smul]; exact hq.anticommute)
        (by rw [neg_one_smul]; exact (neg_eq_iff_eq_neg.2 hTV).symm))
      (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.low_one).symm hUV.symm))
  have hc := sheetCenter_mem_gluingRing
  have hc' := hG.norm_eq_one (0, sheetCenter) hc
  have hc₁ := hg₁.isFrameAlong.norm_eq_one (0, sheetCenter) (mem_sheet_of_mem_gluingRing hc 0)
  set k := star (g₁ (0, sheetCenter)) * (g ∘ ringMap) (0, sheetCenter) with hk
  have hk1 : ‖k‖ = 1 := by rw [hk, norm_mul, Quaternion.norm_star, hc', hc₁, one_mul]
  have hk0 : k ≠ 0 := norm_ne_zero_iff.1 (by simp [hk1])
  have hmul : ∀ {a b : ℍ[ℝ]}, k⁻¹ * a * k * (k⁻¹ * b * k) = k⁻¹ * (a * b) * k := fun {a b} => by
    simp only [mul_assoc, mul_inv_cancel_left₀ hk0]
  have hVV := mul_self_eq_neg_one_of_anticommute hV1 hT0 (neg_eq_iff_eq_neg.2 hTV).symm
  refine ⟨fun x => g₁ x * k, k⁻¹ * T * k, U 0, k⁻¹ * V 0 * k, ?_, ?_, ?_, hU,
    hg₁.mul_const hk1 fun i => ?_, fun t z hz => ?_⟩
  · simp [hmul, hT, hk0]
  · simp [hmul, hVV, hk0]
  · rw [hmul, hmul, hTV, mul_neg, neg_mul]
  · fin_cases i
    · simp [mul_assoc, hk0]
    · exact (mul_comm_of_eq_one hU).symm
    · simp [mul_assoc, hk0]
  · have hr : {x : ℝ × ℂ | x.2 ∈ gluingRing} ⊆ sheet := fun x hx =>
      mem_sheet_of_mem_gluingRing hx x.1
    have hpc : IsPreconnected {x : ℝ × ℂ | x.2 ∈ gluingRing} := by
      have h3 := (isPreconnected_univ (α := ℝ)).prod isPreconnected_gluingRing
      rwa [univ_prod] at h3
    have h3 := (hg₁.isFrameAlong.mono hr).star_mul_eq (hα.isConnectionOn.mono hr)
      (isOpen_gluingRing.preimage continuous_snd) hpc hG (x := (t, ringInversion z))
      (y := (0, sheetCenter)) (ringInversion_mem hz) hc
    have h4 := hg₁.isFrameAlong.norm_eq_one (t, ringInversion z) (hr (ringInversion_mem hz))
    have h5 : (g ∘ ringMap) (t, ringInversion z) = g (t, z) :=
      congrArg (fun w => g (t, w)) (ringInversion_ringInversion hz)
    rw [← hk, h5] at h3
    show g (t, z) = g₁ (t, ringInversion z) * k
    rw [← h3, ← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h4]
    simp

/-- **Frames of critical points.** -/
theorem IsNeckCritical.exists_isNeckFrame (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hκ : IsLoopProfile κ) (hκ' : IsSmallProfile κ)
    (hA : IsNeckCritical he q κ d up low A) : ∃ s g g', IsNeckFrame he q d d' up low A s g g' := by
  obtain ⟨g, T, U, V, hT, hU, hV, hg⟩ := hA.exists_up hN ht hq hκ hκ'
  obtain ⟨g', T', U', V', hT', hV', hTV', hU', hg', hgg⟩ := hN.exists_low ht hq hA.isConnection
    (hA.curvature_eq_zero hN ht hq hκ hκ') hg.isFrameAlong
  have hd := hN.time_eq fun g x => ht.eq_one_of_smul_eq g x
  have hq0 := ht.ne_zero
  -- the holonomies of the time agree
  have hTT : T = T' := by
    have hc := sheetCenter_mem_gluingRing
    have hs := mem_sheet_of_mem_gluingRing hc 0
    have h1 := hg.add_time _ hs
    have h2 := hg'.add_time _ (mem_sheet_of_mem_gluingRing (ringInversion_mem hc) 0)
    simp only [Prod.mk_add_mk, zero_add, add_zero, ← hgg _ _ hc] at h1 h2
    have h3 : g (0, sheetCenter) ≠ 0 :=
      norm_ne_zero_iff.1 (by simp [hg.isFrameAlong.norm_eq_one _ hs])
    have h4 := h1.symm.trans h2
    simp only [Function.comp_apply, hd] at h4
    exact mul_left_cancel₀ (mul_ne_zero (hq0 _) h3) h4
  subst hTT
  -- the quaternions of the twist
  have hqT := mul_self_eq_neg_one_of_anticommute (ht.norm_eq_one _) (hq0 _) hq.anticommute
  have hqV := mul_self_eq_neg_one_of_anticommute (ht.norm_eq_one _) (hq0 _)
    (neg_eq_iff_eq_neg.2 hq.anticommute).symm
  have hinv : ∀ {a b c : ℍ[ℝ]}, a * b = -c → b⁻¹ * a⁻¹ = -c⁻¹ := fun {a b c} h => by
    rw [← mul_inv_rev, h, inv_neg]
  obtain ⟨c, hc, hcT, hcV⟩ := exists_conj_pair (T' := (q (d' 0))⁻¹) (V' := (q (d' 2))⁻¹) hT hV' hTV'
    ((hinv hqT).trans (by simp)) ((hinv hqV).trans (by simp)) (by
      rw [hinv (c := q (d' 0) * q (d' 2)) (neg_eq_iff_eq_neg.2 hq.anticommute).symm, mul_inv_rev])
  have hsign : ∀ {U p : ℍ[ℝ]}, (U = 1 ∨ U = -1) → (p = 1 ∨ p = -1) →
      ∃ s : ℤˣ, U * c = c * ((s : ℤ) • p⁻¹) := by
    rintro U p (rfl | rfl) (rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨-1, by simp⟩, ⟨1, by simp⟩]
  obtain ⟨s₀, h0⟩ := hsign hU hq.up_one
  obtain ⟨s₁, h1⟩ := hsign hV hq.up_I
  obtain ⟨s₂, h2⟩ := hsign hU' hq.low_one
  exact ⟨![s₀, s₁, s₂], fun x => g x * c, fun x => g' x * c, hg.mul_const hc fun i => by
    fin_cases i
    exacts [hd ▸ hcT, h0, h1], hg'.mul_const hc fun i => by
    fin_cases i
    exacts [hcT, h2, hcV], fun t z hz => by rw [hgg t z hz]⟩

end FurtherProofs.PropertyP
