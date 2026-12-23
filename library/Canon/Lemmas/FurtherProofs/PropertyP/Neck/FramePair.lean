/-
Flat connections on the product of a circle and a surface of genus two with given frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetForm

/-!
# Connections with given frames

Two functions on the sheets with values in the unit quaternions, which agree on the ring and on
which the translations act like on parallel frames, are the parallel frames of a connection.

## Main definitions

* `FurtherProofs.PropertyP.frameForm g`: the form for which the function `g` is parallel.
* `FurtherProofs.PropertyP.IsSheetFunction q h g`: the functions.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_isNeckFrame`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Form

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℍ[ℝ]} {W : Set F} {x : F}

/-- The one-form for which the function `g` with values in the unit quaternions is parallel. -/
def frameForm (g : F → ℍ[ℝ]) (x : F) : F →L[ℝ] ℍ[ℝ] :=
  -((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star (g x))).comp (fderiv ℝ g x)

theorem frameForm_apply (v : F) : frameForm g x v = -(fderiv ℝ g x v * star (g x)) := rfl

theorem contDiffOn_frameForm (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (frameForm g) W :=
  ((((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.comp_contDiffOn
    (conjugation.contDiff.comp_contDiffOn hg)).clm_comp
      (hg.fderiv_of_isOpen hW le_rfl))).neg

theorem re_frameForm (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (h1 : ∀ x ∈ W, ‖g x‖ = 1)
    (hx : x ∈ W) (v : F) : (frameForm g x v).re = 0 := by
  have hd := ((hg.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (hd.norm_sq.congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ))
    ((hW.eventually_mem hx).mono fun y hy => by simp [h1 y hy])).unique
      (hasFDerivAt_const (1 : ℝ) x)
  have h3 := DFunLike.congr_fun h2 v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
    nsmul_eq_mul, mul_eq_zero] at h3
  have h4 := h3.resolve_left (by norm_num)
  rw [frameForm_apply, Quaternion.re_neg, neg_eq_zero, ← Quaternion.inner_def, real_inner_comm]
  exact h4

theorem isFrameAlong_frameForm (hg : ContDiffOn ℝ ∞ g W) (h1 : ∀ x ∈ W, ‖g x‖ = 1) :
    IsFrameAlong (ContinuousLinearMap.id ℝ F) (frameForm g) W g :=
  ⟨hg, h1, fun x v hx => by
    rw [frameForm_apply, neg_mul, neg_neg, mul_assoc, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, h1 x hx]
    simp⟩

/-- The form of a composition. -/
theorem frameForm_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {φ : F' → F} {x : F'}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    frameForm (g ∘ φ) x = (frameForm g (φ x)).comp (fderiv ℝ φ x) :=
  ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.comp_apply, frameForm_apply, frameForm_apply, fderiv_comp x hg hφ]
    rfl

theorem frameForm_congr {g' : F → ℍ[ℝ]} (h : g =ᶠ[𝓝 x] g') : frameForm g x = frameForm g' x := by
  rw [frameForm, frameForm, h.fderiv_eq, h.eq_of_nhds]

/-- The form of a function which is multiplied by constants from both sides. -/
theorem frameForm_mul {p r : ℍ[ℝ]} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (hg : DifferentiableAt ℝ g x)
    (v : F) : frameForm (fun y => p * g y * r) x v = p * frameForm g x v * p⁻¹ := by
  have h1 : r * star r = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hr]
    simp
  have h2 : star p = p⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]
    simp)
  have h3 : fderiv ℝ (fun y => p * g y * r) x v = p * fderiv ℝ g x v * r := by
    rw [((hg.hasFDerivAt.const_mul p).mul_const' r).fderiv]
    rfl
  rw [frameForm_apply, frameForm_apply, h3, star_mul, star_mul, h2, mul_neg, neg_mul]
  simp only [mul_assoc]
  rw [← mul_assoc r, h1, one_mul]

end Form

/-- The function `g` on a sheet has values in the unit quaternions, and the translations multiply it
by the quaternions `q` and `h` from both sides, as they do it with a parallel frame. -/
structure IsSheetFunction (q h : Fin 3 → ℍ[ℝ]) (g : ℝ × ℂ → ℍ[ℝ]) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ g sheet
  norm_eq_one (x : ℝ × ℂ) : x ∈ sheet → ‖g x‖ = 1
  add_time (x : ℝ × ℂ) : x ∈ sheet → g (x + (1, 0)) = q 0 * g x * h 0
  add_one (x : ℝ × ℂ) : x ∈ sheet → g (x + (0, 1)) = q 1 * g x * h 1
  add_I (x : ℝ × ℂ) : x ∈ sheet → g (x + (0, Complex.I)) = q 2 * g x * h 2

namespace IsSheetFunction

variable {q h : Fin 3 → ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]} (hg : IsSheetFunction q h g)
include hg

theorem differentiableAt {x : ℝ × ℂ} (hx : x ∈ sheet) : DifferentiableAt ℝ g x :=
  (hg.contDiffOn.contDiffAt (isOpen_sheet.mem_nhds hx)).differentiableAt (by simp)

/-- The form is a connection on the sheet. -/
theorem isSheetConnection (hq : ∀ i, ‖q i‖ = 1) (hh : ∀ i, ‖h i‖ = 1) :
    IsSheetConnection q (frameForm g) := by
  have key : ∀ (τ : ℝ × ℂ) (i : Fin 3), (∀ y ∈ sheet, y + τ ∈ sheet) →
      (∀ y ∈ sheet, g (y + τ) = q i * g y * h i) → ∀ x v, x ∈ sheet →
      frameForm g (x + τ) v = q i * frameForm g x v * (q i)⁻¹ := fun τ i hτ hgτ x v hx => by
    have h1 : HasFDerivAt (fun y : ℝ × ℂ => y + τ) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) x :=
      (hasFDerivAt_id x).add_const τ
    have h2 := frameForm_comp (φ := fun y => y + τ) (hg.differentiableAt (hτ x hx))
      h1.differentiableAt
    rw [h1.fderiv, ContinuousLinearMap.comp_id] at h2
    rw [← h2, ← frameForm_mul (hq i) (hh i) (hg.differentiableAt hx)]
    exact DFunLike.congr_fun (frameForm_congr ((isOpen_sheet.eventually_mem hx).mono hgτ)) v
  exact ⟨⟨contDiffOn_frameForm isOpen_sheet hg.contDiffOn,
    fun x v hx => re_frameForm isOpen_sheet hg.contDiffOn hg.norm_eq_one hx v⟩, hq,
    key _ _ (fun _ => add_time_mem_sheet.2) hg.add_time,
    key _ _ (fun _ => add_one_mem_sheet.2) hg.add_one,
    key _ _ (fun _ => add_I_mem_sheet.2) hg.add_I⟩

/-- The function is a parallel frame of its form. -/
theorem isGlobalFrame {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} (hα : ∀ x ∈ sheet, α x = frameForm g x) :
    IsGlobalFrame q α h g :=
  ⟨⟨hg.contDiffOn, hg.norm_eq_one, fun x v hx => by
    rw [hα x hx]
    exact (isFrameAlong_frameForm hg.contDiffOn hg.norm_eq_one).fderiv_eq x v hx⟩,
    hg.add_time, hg.add_one, hg.add_I⟩

end IsSheetFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- **Connections with given frames.** -/
theorem IsGenusTwoNeck.exists_isNeckFrame (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hg : IsSheetFunction (q ∘ d)
      ![(q (d 0))⁻¹, (s 0 : ℤ) • (q (d 1))⁻¹, (s 1 : ℤ) • (q (d 2))⁻¹] g)
    (hg' : IsSheetFunction (q ∘ d')
      ![(q (d' 0))⁻¹, (s 2 : ℤ) • (q (d' 1))⁻¹, (q (d' 2))⁻¹] g')
    (hring : ∀ t, ∀ z ∈ gluingRing, g (t, z) = g' (t, ringInversion z)) :
    ∃ A, IsConnection I q A ∧ IsNeckFrame he q d d' up low A s g g' := by
  have hn : ∀ (s : ℤˣ) (g : G), ‖(s : ℤ) • (q g)⁻¹‖ = 1 := fun s g => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [ht.norm_eq_one g]
  have hn1 : ∀ g, ‖(q g)⁻¹‖ = 1 := fun g => by rw [norm_inv, ht.norm_eq_one, inv_one]
  obtain ⟨A, hA, h1, h2⟩ := hN.exists_isConnection (he := he) ht
    (hg.isSheetConnection (fun i => ht.norm_eq_one _) fun i => by
      fin_cases i; exacts [hn1 _, hn _ _, hn _ _])
    (hg'.isSheetConnection (fun i => ht.norm_eq_one _) fun i => by
      fin_cases i; exacts [hn1 _, hn _ _, hn1 _]) fun t z hz => by
      rw [← frameForm_comp (φ := ringMap) (x := (t, z)) (hg'.differentiableAt
        (mem_sheet_of_mem_gluingRing (ringInversion_mem hz) t))
        ((contDiffAt_ringMap hz).differentiableAt (by simp))]
      exact frameForm_congr (((isOpen_gluingRing.preimage continuous_snd).eventually_mem
        (show (t, z).2 ∈ gluingRing from hz)).mono fun x hx => hring x.1 x.2 hx)
  exact ⟨A, hA, hg.isGlobalFrame h1, hg'.isGlobalFrame h2, hring⟩

end FurtherProofs.PropertyP
