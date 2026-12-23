/-
Critical points of the perturbed Chern-Simons function on the product of a circle and a surface of
genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Descent
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.QuietPart
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Ring

/-!
# Critical points on the product of a circle and a surface of genus two

The bundle is twisted on the torus of the circle and one direction of the lower sheet.  The
perturbation lives on the upper sheet.

## Main definitions

* `FurtherProofs.PropertyP.IsNeckTwist q d d'`: the twist.
* `FurtherProofs.PropertyP.IsNeckCritical he q κ d up low A`: critical points.

## Main results

* `FurtherProofs.PropertyP.IsNeckCritical.curvature_eq_zero`: critical points are flat.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

section Sheet

variable {q : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]} {U V : ℝ → ℍ[ℝ]}
  {T : ℍ[ℝ]}

/-- On a flat twisted sheet the holonomy of the time is a square root of `-1`. -/
theorem IsSheetFrame.time_mul_self (hα : IsSheetConnection q α) (hg : IsSheetFrame q α g U V T)
    (hflat : ∀ x ∈ cross, ∀ v w, formCurvature α x v w = 0) (hq : q 0 * q 2 = -(q 2 * q 0)) :
    T * T = -1 := by
  have h1 := hg.mul_snd_add_one hα (s := -1) (by rw [hq, neg_one_smul]) 0
  rw [hg.snd_eq hα hflat, neg_one_smul] at h1
  exact mul_self_eq_neg_one_of_anticommute (hg.norm_time hα)
    (norm_ne_zero_iff.1 (by simp [hg.norm_snd hα 0])) h1

end Sheet

theorem sheetCenter_mem_gluingRing : sheetCenter ∈ gluingRing := by
  constructor <;> norm_num [sheetCenter, Complex.normSq_apply, abs_of_pos]

theorem ringInversion_center_mem_quietSquare (t : ℝ) :
    (t, ringInversion sheetCenter) ∈ quietSquare := by
  norm_num [quietSquare, ringInversion, sheetCenter, Complex.normSq_apply]

/-- The points of the lower sheet on the loops lie in the ring. -/
theorem exists_mem_gluingRing {x : ℝ × ℂ} (hx : x ∈ sheet) (hx' : x ∉ quietPart) :
    ∃ m n : ℤ, ∃ z ∈ gluingRing, x = (x.1, z) + latticeVector 0 m n := by
  have h : ¬∀ m n : ℤ,
      max |x.2.re - m| |x.2.im - n| ≤ 4 * ((x.2.re - m) ^ 2 + (x.2.im - n) ^ 2) :=
    fun h => hx' ⟨hx, h⟩
  push Not at h
  obtain ⟨m, n, h⟩ := h
  refine ⟨m, n, ⟨x.2.re - m, x.2.im - n⟩, ⟨lt_max_iff.2 (hx m n), ?_⟩, ?_⟩
  · rw [Complex.normSq_apply]
    have : 0 ≤ max |x.2.re - m| |x.2.im - n| := le_max_of_le_left (abs_nonneg _)
    show _ < max |x.2.re - m| |x.2.im - n| / 2
    nlinarith
  · exact Prod.ext (by simp [latticeVector]) (Complex.ext (by simp [latticeVector])
      (by simp [latticeVector]))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {A : ι → N → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [BoundarylessManifold I N] in
/-- The translations of the time on the two sheets are the same element of the group. -/
theorem IsGenusTwoNeck.time_eq (hN : IsGenusTwoNeck I d d' up low)
    (hG : ∀ (g : G) (x : N), g • x = x → g = 1) : d 0 = d' 0 := by
  have hc := sheetCenter_mem_gluingRing
  refine group_eq_of_smul_eq hG (x := up (0, sheetCenter)) ?_
  rw [← hN.isSheet_up.add_time _ (mem_sheet_of_mem_gluingRing hc 0), hN.up_eq 0 _ hc,
    ← hN.isSheet_low.add_time _ (mem_sheet_of_mem_gluingRing (ringInversion_mem hc) 0)]
  simpa using hN.up_eq 1 _ hc

/-- **The holonomy of the circle** is the same on both sheets. -/
theorem IsGenusTwoNeck.time_mul_self (hN : IsGenusTwoNeck I d d' up low)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hA : IsConnection I q A)
    (hlow : ∀ x ∈ quietPart, ∀ v w, formCurvature (formPullback he low A) x v w = 0)
    (hq : q (d' 0) * q (d' 2) = -(q (d' 2) * q (d' 0))) {g : ℝ × ℂ → ℍ[ℝ]} {U V : ℝ → ℍ[ℝ]}
    {T : ℍ[ℝ]} (hg : IsSheetFrame (q ∘ d) (formPullback he up A) g U V T) : T * T = -1 := by
  have hα := hN.isSheet_up.isSheetConnection (he := he) ht hA
  have hc := sheetCenter_mem_gluingRing
  have hg0 : g (0, sheetCenter) ≠ 0 := norm_ne_zero_iff.1 (by
    simp [hg.isFrameAlong.norm_eq_one _ (center_mem_cross 0)])
  have hL : loopTransport (formPullback he up A) (1, 0) (0, sheetCenter) =
      loopTransport (formPullback he low A) (1, 0) (0, ringInversion sheetCenter) := by
    refine congrArg (fun b => transport b 1) (funext fun s => ?_)
    simpa using hN.formPullback_up_time he A (t := s) hc
  have h1 : loopTransport (formPullback he up A) (1, 0) (0, sheetCenter) * g (0, sheetCenter) =
      g ((0, sheetCenter) + (1, 0)) := by
    have hs : ∀ s : ℝ, (0, sheetCenter) + s • ((1 : ℝ), (0 : ℂ)) = (s, sheetCenter) := fun s => by
      simp
    refine loopTransport_mul_of_fderiv (hα.isConnectionOn.mono cross_subset_sheet) isOpen_cross
      (fun s => ?_) (fun s => ?_) fun s => ?_
    · exact hs s ▸ center_mem_cross s
    · rw [hs]
      exact (hg.isFrameAlong.contDiffOn.contDiffAt
        (isOpen_cross.mem_nhds (center_mem_cross s))).differentiableAt (by simp)
    · rw [hs, hg.fderiv_center]
  have h2 := (hN.isSheet_low.isSheetConnection (he := he) ht hA).time_transport_mul_self hlow hq
    (ringInversion_center_mem_quietSquare 0)
  rw [hg.add_time _ (center_mem_cross 0), ← eq_mul_inv_iff_mul_eq₀ hg0] at h1
  simp only [← hL, h1, Function.comp_apply, ← hN.time_eq fun g x => ht.eq_one_of_smul_eq g x,
    mul_assoc, inv_mul_cancel_left₀ (ht.ne_zero (d 0)), inv_mul_cancel_left₀ hg0] at h2
  have h3 : T * T * (g (0, sheetCenter))⁻¹ = (g (0, sheetCenter))⁻¹ * -1 := by
    rw [← h2, inv_mul_cancel_left₀ hg0, mul_assoc]
  rw [mul_neg_one, ← neg_one_mul] at h3
  exact mul_right_cancel₀ (inv_ne_zero hg0) h3

/-- The quaternions of the twist: it is trivial on the upper sheet and in one direction of the lower
one, and not on the torus of the circle and the other direction. -/
structure IsNeckTwist (q : G → ℍ[ℝ]) (d d' : Fin 3 → G) : Prop where
  up_one : q (d 1) = 1 ∨ q (d 1) = -1
  up_I : q (d 2) = 1 ∨ q (d 2) = -1
  low_one : q (d' 1) = 1 ∨ q (d' 1) = -1
  anticommute : q (d' 0) * q (d' 2) = -(q (d' 2) * q (d' 0))

/-- The equation of a critical point: the curvature is that of the perturbation on the upper sheet,
and zero on the part of the lower one off the loops. -/
structure IsNeckCritical (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ])
    (κ : Fin 2 → ℝ → ℝ → ℝ) (d : Fin 3 → G) (up low : ℝ × ℂ → N) (A : ι → N → ℍ[ℝ]) : Prop where
  isConnection : IsConnection I q A
  up : IsCriticalSheet (q ∘ d) κ (formPullback he up A)
  low (x v w : ℝ × ℂ) : x ∈ quietPart → formCurvature (formPullback he low A) x v w = 0

variable {he : IsLocalFrameOn I E ∞ e univ} {κ : Fin 2 → ℝ → ℝ → ℝ}

theorem mul_comm_of_eq_one {a b : ℍ[ℝ]} (h : b = 1 ∨ b = -1) : a * b = b * a := by
  rcases h with rfl | rfl <;> simp

/-- **Critical points are flat.** -/
theorem IsNeckCritical.curvature_eq_zero (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hκ : IsLoopProfile κ) (hκ' : IsSmallProfile κ)
    (hA : IsNeckCritical he q κ d up low A) (i j : ι) (p : N) : curvature he A i j p = 0 := by
  have hG := fun (g : G) (x : N) => ht.eq_one_of_smul_eq g x
  have hα := hN.isSheet_up.isSheetConnection (he := he) ht hA.isConnection
  obtain ⟨g, U, V, T, hg⟩ := exists_isSheetFrame hα fun x hx s s' =>
    hA.up.curvature_slice x s s' (cross_subset_sheet hx)
  have hT := hN.time_mul_self he ht hA.isConnection
    (fun x hx v w => hA.low x v w hx) hq.anticommute hg
  have him := hA.up.im_eq_zero hα hκ hκ' hg hT (mul_comm_of_eq_one hq.up_one)
    (mul_comm_of_eq_one hq.up_I)
  have key : ∀ (γ : G) (p : N), curvature he A i j p = 0 → curvature he A i j (γ • p) = 0 :=
    fun γ p hp => by
      rw [hA.isConnection.isTwisted_curvature ht i j γ p, hp, mul_zero, zero_mul]
  have hflat : ∀ {s : ℝ × ℂ → N} {d : Fin 3 → G} {x : ℝ × ℂ}, IsSheet I d s → x ∈ sheet →
      (∀ v w, formCurvature (formPullback he s A) x v w = 0) → curvature he A i j (s x) = 0 :=
    fun {s d x} hs hx h => curvature_eq_zero_of_formCurvature isOpen_sheet hs.contMDiffOn
      (fun i => (hA.isConnection i).1) hx
      ((hs.isLocalDiffeomorphAt x hx).mfderivToContinuousLinearEquiv (by simp)).surjective h i j
  have hup : ∀ x ∈ sheet, curvature he A i j (up x) = 0 := fun x hx => by
    have hx' := cross_subset_sheet (sub_latticeVector_mem_cross hx)
    have h1 : up x = deckElement d 0 ⌊x.2.re⌋ ⌊x.2.im⌋ •
        up (x - latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋) := by
      rw [← hN.isSheet_up.add_latticeVector hx', sub_add_cancel]
    rw [h1]
    refine key _ _ (hflat hN.isSheet_up hx' fun v w => ?_)
    refine hA.up.formCurvature_eq_zero hα hκ hg him hx' ?_ ?_ v w
    · simpa [latticeVector] using Int.fract_lt_one x.2.re
    · simpa [latticeVector] using Int.fract_lt_one x.2.im
  obtain ⟨γ, x, hx, rfl | rfl⟩ := hN.exists_eq p
  · exact key γ _ (hup x hx)
  · by_cases hx' : x ∈ quietPart
    · exact key γ _ (hflat hN.isSheet_low hx fun v w => hA.low x v w hx')
    · obtain ⟨m, n, z, hz, h1⟩ := exists_mem_gluingRing hx hx'
      have h2 := mem_sheet_of_mem_gluingRing hz x.1
      rw [h1, hN.isSheet_low.add_latticeVector h2, hN.symm.up_eq x.1 z hz]
      exact key γ _ (key _ _ (hup _ (mem_sheet_of_mem_gluingRing (ringInversion_mem hz) x.1)))

end FurtherProofs.PropertyP
