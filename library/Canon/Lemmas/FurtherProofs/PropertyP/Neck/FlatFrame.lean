/-
Parallel frames of the flat connections on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.Quaternion.FreeAction
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckFrame

/-!
# Frames of flat connections

A flat connection on the product of a circle and a surface of genus two has parallel frames on the
two sheets which agree on the ring.  The holonomy of the circle and that of one direction of the
lower sheet are those of the twist, the holonomy of the other direction is so up to a sign, and the
two holonomies of the upper sheet commute with that of the circle.

## Main definitions

* `FurtherProofs.PropertyP.IsFlatFrame`: frames on the two sheets with given holonomies.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_isFlatFrame`: existence.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- A quaternion with square `-1` has norm one. -/
theorem norm_eq_one_of_mul_eq {T : ℍ[ℝ]} (hT : T * T = -1) : ‖T‖ = 1 := by
  have h := congrArg norm hT
  rw [norm_mul, norm_neg, norm_one] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right fun h1 => by linarith [norm_nonneg T]

/-- A quaternion which commutes with a square root of `-1` is a combination of it and the unit. -/
theorem exists_eq_add_smul_of_commute {T U : ℍ[ℝ]} (hT : T * T = -1) (h : T * U = U * T) :
    ∃ r : ℝ, U = U.re + r • T := by
  have hsT : star T = -T := Quaternion.star_eq_neg.2 (Quaternion.re_eq_zero_of_mul_self hT)
  have h1 : T * U.im = U.im * T := by
    rw [← U.re_add_im, mul_add, add_mul, ← Quaternion.coe_commutes] at h
    simpa using h
  have h3 : star U.im = -U.im := Quaternion.star_eq_neg.2 U.re_im
  obtain ⟨r, hr⟩ : ∃ r : ℝ, T * U.im = r := ⟨_, Quaternion.star_eq_self.1 (by
    rw [star_mul, h3, hsT, neg_mul_neg, h1])⟩
  refine ⟨-r, ?_⟩
  have h6 : T * (T * U.im) = r • T := by rw [hr, Quaternion.mul_coe_eq_smul]
  rw [← mul_assoc, hT, neg_one_mul] at h6
  rw [neg_smul, ← h6, neg_neg, U.re_add_im]

/-- Quaternions which commute with a square root of `-1` commute. -/
theorem commute_of_commute_sqrt {T U V : ℍ[ℝ]} (hT : T * T = -1) (hU : T * U = U * T)
    (hV : T * V = V * T) : U * V = V * U := by
  obtain ⟨r, hr⟩ := exists_eq_add_smul_of_commute hT hU
  rw [hr, add_mul, mul_add, Quaternion.coe_commutes, smul_mul_assoc, mul_smul_comm, hV]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {A : ι → N → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- The functions `g` and `g'` are parallel frames of the connection `A` on the two sheets, which
agree on the ring, and the translations of the sheets change them by the holonomies `h` and `h'`. -/
structure IsFlatFrame (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (d d' : Fin 3 → G)
    (up low : ℝ × ℂ → N) (A : ι → N → ℍ[ℝ]) (h h' : Fin 3 → ℍ[ℝ]) (g g' : ℝ × ℂ → ℍ[ℝ]) :
    Prop where
  up : IsGlobalFrame (q ∘ d) (formPullback he up A) h g
  low : IsGlobalFrame (q ∘ d') (formPullback he low A) h' g'
  ring (t : ℝ) (z : ℂ) : z ∈ gluingRing → g (t, z) = g' (t, ringInversion z)

/-- **The frame of a flat connection on the upper sheet.** -/
theorem IsGenusTwoNeck.exists_up (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hA : IsConnection I q A)
    (hflat : ∀ i j x, curvature he A i j x = 0) : ∃ g T U V, T * T = -1 ∧ T * U = U * T ∧
      T * V = V * T ∧ IsGlobalFrame (q ∘ d) (formPullback he up A) ![T, U, V] g := by
  have hα := hN.isSheet_up.isSheetConnection (he := he) ht hA
  have hf : ∀ x ∈ cross, ∀ v w, formCurvature (formPullback he up A) x v w = 0 := fun x hx v w =>
    hN.isSheet_up.formCurvature_eq_zero hA hflat (cross_subset_sheet hx) v w
  obtain ⟨g, U, V, T, hg⟩ := exists_isSheetFrame hα fun x hx s s' => hf x hx _ _
  have hT := hN.time_mul_self he ht hA (fun x hx v w =>
    hN.isSheet_low.formCurvature_eq_zero hA hflat hx.1 v w) hq.anticommute hg
  have hTU : T * U 0 = U 0 * T := by
    have h1 := hg.mul_fst_add_one hα (s := 1)
      (by rw [one_smul]; exact mul_comm_of_eq_one hq.up_one) 0
    rwa [hg.fst_eq hα hf, one_smul] at h1
  have hTV : T * V 0 = V 0 * T := by
    have h1 := hg.mul_snd_add_one hα (s := 1)
      (by rw [one_smul]; exact mul_comm_of_eq_one hq.up_I) 0
    rwa [hg.snd_eq hα hf, one_smul] at h1
  obtain ⟨g', hg', -⟩ := exists_isGlobalFrame (h := ![T, U 0, V 0]) hα (hg.isFrameAlong_id hα hf)
    (fun i => by
      fin_cases i
      exacts [hg.norm_time hα, hg.norm_fst hα 0, hg.norm_snd hα 0]) hg.add_time
    (fun x hx => by rw [hg.add_one x hx, hg.fst_eq hα hf]; rfl)
    (fun x hx => by rw [hg.add_I x hx, hg.snd_eq hα hf]; rfl)
    (forall_mul_mul_comm
      (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.up_one) hTU.symm)
      (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.up_I) hTV.symm)
      (mul_mul_comm_of_comm (mul_comm_of_eq_one hq.up_I) (commute_of_commute_sqrt hT hTV hTU)))
  exact ⟨g', T, U 0, V 0, hT, hTU, hTV, hg'⟩

/-- **Frames of flat connections.** -/
theorem IsGenusTwoNeck.exists_isFlatFrame (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hA : IsConnection I q A)
    (hflat : ∀ i j x, curvature he A i j x = 0) : ∃ (s : ℤˣ) (U V : ℍ[ℝ]) (g g' : ℝ × ℂ → ℍ[ℝ]),
      (q (d 0))⁻¹ * U = U * (q (d 0))⁻¹ ∧ (q (d 0))⁻¹ * V = V * (q (d 0))⁻¹ ∧
      IsFlatFrame he q d d' up low A ![(q (d 0))⁻¹, U, V]
        ![(q (d' 0))⁻¹, (s : ℤ) • (q (d' 1))⁻¹, (q (d' 2))⁻¹] g g' := by
  obtain ⟨g, T, U, V, hT, hU, hV, hg⟩ := hN.exists_up ht hq hA hflat
  obtain ⟨g', T', U', V', hT', hV', hTV', hU', hg', hgg⟩ := hN.exists_low ht hq hA hflat
    hg.isFrameAlong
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
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, U' * c = c * ((s : ℤ) • (q (d' 1))⁻¹) := by
    rcases hU' with h | h <;> rcases hq.low_one with h' | h' <;> rw [h, h']
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨-1, by simp⟩, ⟨1, by simp⟩]
  have hT1 : (q (d' 0))⁻¹ = c⁻¹ * T * c := by rw [mul_assoc, hcT, inv_mul_cancel_left₀ hc0]
  have key : ∀ {U : ℍ[ℝ]}, T * U = U * T →
      (q (d' 0))⁻¹ * (c⁻¹ * U * c) = c⁻¹ * U * c * (q (d' 0))⁻¹ := fun {U} h => by
    have h1 : ∀ X Y : ℍ[ℝ], c⁻¹ * X * c * (c⁻¹ * Y * c) = c⁻¹ * (X * Y) * c := fun X Y => by
      simp only [mul_assoc, mul_inv_cancel_left₀ hc0]
    rw [hT1, h1, h1, h]
  have key' : ∀ U : ℍ[ℝ], U * c = c * (c⁻¹ * U * c) := fun U => by
    rw [mul_assoc, mul_inv_cancel_left₀ hc0]
  refine ⟨s, c⁻¹ * U * c, c⁻¹ * V * c, fun x => g x * c, fun x => g' x * c, hd ▸ key hU,
    hd ▸ key hV, hg.mul_const hc fun i => ?_, hg'.mul_const hc fun i => ?_,
    fun t z hz => by rw [hgg t z hz]⟩
  · fin_cases i
    exacts [hd ▸ hcT, key' U, key' V]
  · fin_cases i
    exacts [hcT, hs, hcV]

end FurtherProofs.PropertyP
