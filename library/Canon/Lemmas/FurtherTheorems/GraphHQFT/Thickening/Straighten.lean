/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Implant
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Order
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Germs along the square of a coupon, straightened

A map of space that carries the unit square to itself and keeps the framing differs from its
restriction to the square by a map that fixes the points of the square.  This map extends to all
points near the plane of the square.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.sheet`: the plane of the unit square.
* `FurtherTheorems.GraphHQFT.Thickening.column`: the nearest point of the column over the unit square.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_straight`: the extension.
-/

open Set Filter Function Topology RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The plane of the unit square. -/
def sheet : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

@[simp] theorem sheet_apply (x : ℝ × ℝ) : sheet x = (x.1, x.2, 0) := rfl

/-- The projection to the plane of the unit square. -/
def shadow : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (coord 0).prod (coord 1)

@[simp] theorem shadow_apply (p : ℝ × ℝ × ℝ) : shadow p = (p.1, p.2.1) := rfl

/-- The linear map that scales the coordinates. -/
def diag (a b c : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (a • coord 0).prod ((b • coord 1).prod (c • coord 2))

@[simp] theorem diag_apply (a b c : ℝ) (p : ℝ × ℝ × ℝ) :
    diag a b c p = (a * p.1, b * p.2.1, c * p.2.2) := rfl

/-- The nearest point of the unit interval. -/
def clip (s : ℝ) : ℝ :=
  max 0 (min 1 s)

theorem clip_mem (s : ℝ) : clip s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clip s = s := by
  rw [clip, min_eq_right hs.2, max_eq_right hs.1]

theorem abs_clip_sub_le (s t : ℝ) : |clip s - clip t| ≤ |s - t| :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))

theorem continuous_clip : Continuous clip := by
  unfold clip
  fun_prop

/-- The nearest point of the column over the unit square. -/
def column (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (clip p.1, clip p.2.1, p.2.2)

theorem continuous_column : Continuous column := by
  have := continuous_clip
  unfold column
  fun_prop

theorem dist_column_le (p q : ℝ × ℝ × ℝ) : dist (column p) (column q) ≤ dist p q := by
  refine max_le ((abs_clip_sub_le _ _).trans (abs_coord_sub_le 0 p q))
    (max_le ((abs_clip_sub_le _ _).trans (abs_coord_sub_le 1 p q)) (abs_coord_sub_le 2 p q))

theorem shadow_column_mem (p : ℝ × ℝ × ℝ) : shadow (column p) ∈ unitSquare :=
  ⟨clip_mem _, clip_mem _⟩

theorem column_of_mem {p : ℝ × ℝ × ℝ} (hp : shadow p ∈ unitSquare) : column p = p :=
  Prod.ext (clip_of_mem hp.1) (Prod.ext (clip_of_mem hp.2) rfl)

theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_Icc.prod isCompact_Icc

theorem uniqueDiffOn_unitSquare : UniqueDiffOn ℝ unitSquare :=
  UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one

/-- A map near the column which changes only with the height is, composed with the nearest point,
strictly differentiable everywhere. -/
theorem HasStrictDerivWithinAt.comp_column {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c : ℝ} {p : ℝ × ℝ × ℝ}
    (hh : HasStrictDerivWithinAt h (diag 0 0 c) (shadow ⁻¹' unitSquare) (column p)) :
    HasStrictDerivWithinAt (fun q => h (column q)) (diag 0 0 c) univ p := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have ht : Tendsto (Prod.map column column) (𝓝[univ ×ˢ univ] (p, p))
      (𝓝[(shadow ⁻¹' unitSquare) ×ˢ (shadow ⁻¹' unitSquare)] (column p, column p)) := by
    rw [univ_prod_univ, nhdsWithin_univ]
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_column.prodMap continuous_column).continuousAt, ?_⟩
    exact Eventually.of_forall fun q => ⟨shadow_column_mem _, shadow_column_mem _⟩
  filter_upwards [ht.eventually (hh.eventually hε)] with q hq
  have e : diag 0 0 c (column q.1 - column q.2) = diag 0 0 c (q.1 - q.2) := by
    simp [column]
  rw [Prod.map_fst, Prod.map_snd, e] at hq
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact dist_column_le _ _

/-- The inverse of a bijection of the unit square with invertible derivatives has such
derivatives. -/
theorem hasStrictDerivWithinAt_invFunOn {α : ℝ × ℝ → ℝ × ℝ} (hb : BijOn α unitSquare unitSquare)
    {A : ℝ × ℝ → (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ}
    (hα : ∀ x ∈ unitSquare, HasStrictDerivWithinAt α (A x : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare x)
    {y : ℝ × ℝ} (hy : y ∈ unitSquare) : HasStrictDerivWithinAt (invFunOn α unitSquare)
      ((A (invFunOn α unitSquare y)).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare y := by
  have hm : ∀ y ∈ unitSquare, invFunOn α unitSquare y ∈ unitSquare := fun y hy =>
    invFunOn_mem (hb.surjOn hy)
  have he : ∀ y ∈ unitSquare, α (invFunOn α unitSquare y) = y := fun y hy =>
    invFunOn_eq (hb.surjOn hy)
  have hc : ContinuousOn (invFunOn α unitSquare) unitSquare :=
    continuousOn_of_comp isCompact_unitSquare (fun x hx => (hα x hx).continuousWithinAt hx)
      hb.injOn hm
      (continuousOn_id.congr he)
  exact (hα _ (hm y hy)).of_comp (M := ((A (invFunOn α unitSquare y)).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ))
    (fun x => (A _).symm_apply_apply x) (hasStrictDerivWithinAt_affine (.id ℝ (ℝ × ℝ)) 0) (hc y hy)
    (by filter_upwards [self_mem_nhdsWithin] with q hq using hm q hq)
    (by filter_upwards [self_mem_nhdsWithin] with q hq; simpa using he q hq)

/-- **Germs along the unit square, straightened.** -/
theorem exists_straight {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {α : ℝ × ℝ → ℝ × ℝ}
    (hb : BijOn α unitSquare unitSquare) (hφ : ∀ x ∈ unitSquare, φ (sheet x) = sheet (α x))
    (hL : ∀ x ∈ unitSquare, ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasStrictDerivWithinAt φ L univ (sheet x) ∧ Injective L ∧ ∃ l > 0, L (0, 0, 1) = (0, 0, l)) :
    (∀ x ∈ unitSquare, ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasStrictDerivWithinAt α (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare x) ∧
    ∃ (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (l : ℝ × ℝ → ℝ) (ν : ℝ), 0 < ν ∧
      (∀ x, T (sheet x) = sheet x) ∧
      (∀ x, ν ≤ l x ∧ HasStrictDerivWithinAt T (diag 1 1 (l x)) univ (sheet x)) ∧
      ∀ x ∈ unitSquare, ∀ z, T ((α x).1, (α x).2, z) = φ (x.1, x.2, z) := by
  choose! L hL hi l hl hz using hL
  -- the map of the square
  have hα : ∀ x ∈ unitSquare,
      HasStrictDerivWithinAt α (shadow.comp ((L x).comp sheet)) unitSquare x := fun x hx => by
    have h₁ : HasStrictDerivWithinAt sheet sheet unitSquare x :=
      (hasStrictDerivWithinAt_affine sheet 0).congr (Eventually.of_forall fun q => by simp)
    have h₂ := (hL x hx).comp h₁ hx (Eventually.of_forall fun _ => mem_univ _)
    have h₃ := (hasStrictDerivWithinAt_affine shadow 0 (D := univ)).comp h₂ hx
      (Eventually.of_forall fun _ => mem_univ _)
    refine h₃.congr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hφ q hq]
    simp
  have hflat : ∀ x ∈ unitSquare, ∀ v, L x (sheet v) = sheet (shadow (L x (sheet v))) := by
    intro x hx v
    have h₁ : HasStrictDerivWithinAt sheet sheet unitSquare x :=
      (hasStrictDerivWithinAt_affine sheet 0).congr (Eventually.of_forall fun q => by simp)
    have h₂ := (hL x hx).comp h₁ hx (Eventually.of_forall fun _ => mem_univ _)
    have h₃ := (hasStrictDerivWithinAt_affine (coord 2) 0 (D := univ)).comp h₂ hx
      (Eventually.of_forall fun _ => mem_univ _)
    have h₄ : HasFDerivWithinAt (fun y => coord 2 (φ (sheet y)) + 0) (0 : ℝ × ℝ →L[ℝ] ℝ)
        unitSquare x :=
      (hasFDerivWithinAt_const (0 : ℝ) x unitSquare).congr (fun y hy => by rw [hφ y hy]; simp)
        (by rw [hφ x hx]; simp)
    have h₅ := DFunLike.congr_fun
      ((uniqueDiffOn_unitSquare x hx).eq (h₃.hasFDerivWithinAt hx) h₄) v
    exact Prod.ext rfl (Prod.ext rfl h₅)
  have hA : ∀ x ∈ unitSquare, ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, ∀ v, A v = shadow (L x (sheet v)) := by
    intro x hx
    refine ⟨(LinearEquiv.ofInjectiveEndo ((shadow.comp ((L x).comp sheet) : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) fun v w h => ?_).toContinuousLinearEquiv, fun v => rfl⟩
    have h₁ : L x (sheet v) = L x (sheet w) := by
      rw [hflat x hx, hflat x hx w]
      exact congrArg sheet h
    exact congrArg shadow (hi x hx h₁)
  choose! A hA using hA
  have hαA : ∀ x ∈ unitSquare, HasStrictDerivWithinAt α (A x : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare x :=
    fun x hx => (congrArg (HasStrictDerivWithinAt α · unitSquare x)
      (ContinuousLinearMap.ext fun v => hA x hx v)).mpr (hα x hx)
  refine ⟨fun x hx => ⟨A x, hαA x hx⟩, ?_⟩
  set β : ℝ × ℝ → ℝ × ℝ := invFunOn α unitSquare with hβ
  have hβm : ∀ y ∈ unitSquare, β y ∈ unitSquare := fun y hy => invFunOn_mem (hb.surjOn hy)
  have hαβ : ∀ y ∈ unitSquare, α (β y) = y := fun y hy => invFunOn_eq (hb.surjOn hy)
  have hβα : ∀ x ∈ unitSquare, β (α x) = x := hb.injOn.leftInvOn_invFunOn
  have hβd : ∀ y ∈ unitSquare,
      HasStrictDerivWithinAt β ((A (β y)).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) unitSquare y := fun y hy =>
    hasStrictDerivWithinAt_invFunOn hb hαA hy
  -- the extension
  set C : Set (ℝ × ℝ × ℝ) := shadow ⁻¹' unitSquare with hC
  set N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => sheet (β (shadow p)) + coord 2 p • (0, 0, 1) with hN
  set h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => φ (N p) - p with hh
  have hNs : ∀ y ∈ unitSquare, N (sheet y) = sheet (β y) := fun y hy => by simp [hN]
  have hhd : ∀ y ∈ unitSquare,
      HasStrictDerivWithinAt h (diag 0 0 (l (β y) - 1)) C (sheet y) := fun y hy => by
    have hyC : sheet y ∈ C := hy
    have h₁ : HasStrictDerivWithinAt shadow shadow C (sheet y) :=
      (hasStrictDerivWithinAt_affine shadow 0).congr (Eventually.of_forall fun q => by simp)
    have h₂ : HasStrictDerivWithinAt (fun p => β (shadow p)) _ C (sheet y) :=
      HasStrictDerivWithinAt.comp (f := shadow) (hβd y hy) h₁ hyC (by
        filter_upwards [self_mem_nhdsWithin] with q hq using hq)
    have h₃ : HasStrictDerivWithinAt (fun p => sheet (β (shadow p)) + 0) _ C (sheet y) :=
      (hasStrictDerivWithinAt_affine sheet 0 (D := univ)).comp h₂ hyC
        (Eventually.of_forall fun _ => mem_univ _)
    have h₄ : HasStrictDerivWithinAt N _ C (sheet y) := HasFDerivAtFilter.add
      (h₃.congr (Eventually.of_forall fun q => by simp))
      ((hasStrictDerivWithinAt_affine ((coord 2).smulRight ((0, 0, 1) : ℝ × ℝ × ℝ)) 0).congr
        (Eventually.of_forall fun q => by simp))
    have h₅ : HasStrictDerivWithinAt φ (L (β y)) univ (N (sheet y)) := by
      rw [hNs y hy]
      exact hL _ (hβm y hy)
    have h₆ := HasFDerivAtFilter.sub (h₅.comp h₄ hyC (Eventually.of_forall fun _ => mem_univ _))
      ((hasStrictDerivWithinAt_affine (.id ℝ (ℝ × ℝ × ℝ)) 0 (D := C) (p := sheet y)).congr
        (Eventually.of_forall fun q => (add_zero q).symm))
    refine (congrArg (HasStrictDerivWithinAt h · C (sheet y))
      (ContinuousLinearMap.ext fun w => ?_)).mpr h₆
    have e₁ : L (β y) (sheet ((A (β y)).symm (shadow w))) = sheet (shadow w) := by
      rw [hflat _ (hβm y hy), ← hA _ (hβm y hy), ContinuousLinearEquiv.apply_symm_apply]
    have e₂ : L (β y) (w.2.2 • (0, 0, 1)) = (0, 0, w.2.2 * l (β y)) := by
      rw [map_smul, hz _ (hβm y hy)]
      simp
    change diag 0 0 (l (β y) - 1) w = L (β y) (sheet ((A (β y)).symm (shadow w)) +
      w.2.2 • (0, 0, 1)) - w
    rw [map_add, e₁, e₂]
    simp [Prod.ext_iff]
    ring
  have hh₀ : ∀ y ∈ unitSquare, h (sheet y) = 0 := fun y hy => by
    simp only [hh, hNs y hy, hφ _ (hβm y hy), hαβ y hy, sub_self]
  have hcol : ∀ x, column (sheet x) = sheet (clip x.1, clip x.2) := fun x => rfl
  have hclip : ∀ x : ℝ × ℝ, (clip x.1, clip x.2) ∈ unitSquare := fun x => ⟨clip_mem _, clip_mem _⟩
  -- the framing
  have hlc : ContinuousOn l unitSquare := by
    have h₁ := continuousOn_strictDeriv (K := sheet '' unitSquare) (D := univ) (f := φ)
      (subset_univ _) (L := fun p => L (shadow p)) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hL x hx) (v := (0, 0, 1)) fun _ _ => Eventually.of_forall fun _ => mem_univ _
    have h₂ := (coord 2).continuous.comp_continuousOn
      (h₁.comp (f := sheet) sheet.continuous.continuousOn (mapsTo_image _ _))
    refine h₂.congr fun x hx => ?_
    simp [hz x hx]
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_unitSquare.exists_isMinOn ⟨(0, 0), by simp [unitSquare]⟩ hlc
  refine ⟨fun p => p + h (column p), fun x => l (β (clip x.1, clip x.2)), l x₀, hl x₀ hx₀,
    fun x => ?_, fun x => ⟨hmin (hβm _ (hclip x)), ?_⟩, fun x hx z => ?_⟩
  · simp only [hcol, hh₀ _ (hclip x), add_zero]
  · have h₁ : HasStrictDerivWithinAt (fun q => h (column q)) _ univ (sheet x) :=
      HasStrictDerivWithinAt.comp_column (hcol x ▸ hhd _ (hclip x))
    have h₂ := HasFDerivAtFilter.add
      ((hasStrictDerivWithinAt_affine (.id ℝ (ℝ × ℝ × ℝ)) 0 (D := univ) (p := sheet x)).congr
        (Eventually.of_forall fun q => (add_zero q).symm)) h₁
    refine (congrArg (HasStrictDerivWithinAt _ · univ (sheet x))
      (ContinuousLinearMap.ext fun w => ?_)).mpr h₂
    simp [Prod.ext_iff]
    ring
  · have h₁ : column ((α x).1, (α x).2, z) = ((α x).1, (α x).2, z) := column_of_mem (hb.mapsTo hx)
    simp only [h₁, hh, hN, shadow_apply, Prod.mk.eta, hβα x hx, coord_two]
    simp

end FurtherTheorems.GraphHQFT.Thickening

end
