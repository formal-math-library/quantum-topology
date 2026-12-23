/-
Connections on the product of a circle and a torus with one hole, in coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame
import Mathlib.Analysis.Complex.Convex

/-!
# Connections on a sheet

A sheet is the product of a circle and a torus with a square hole.  Its coordinates are a time and a
point of the plane off the closed squares of side `1/4` about the lattice of the Gaussian integers.
A fundamental domain is covered by the cross, the union of a horizontal and a vertical strip.  It is
star-shaped, so a connection which is flat along the slices of constant time has a parallel frame
there, and the translations change the frame by the two holonomies of the slices, which depend on
the time, and by the holonomy in the direction of the time.

## Main definitions

* `FurtherProofs.PropertyP.sheet`: the domain of the coordinates.
* `FurtherProofs.PropertyP.horizontal`, `vertical`, `cross`: the strips and their union.
* `FurtherProofs.PropertyP.IsSheetConnection q α`: connections, twisted by unit quaternions `q`.
* `FurtherProofs.PropertyP.IsSheetFrame q α g U V T`: frames and holonomies.

## Main results

* `FurtherProofs.PropertyP.exists_isSheetFrame`: existence.
-/

open scoped ContDiff Quaternion Topology
open Set Complex FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- The product of the line and the plane without the closed squares of side `1/4` about the
Gaussian integers. -/
def sheet : Set (ℝ × ℂ) := {x | ∀ m n : ℤ, 1 / 8 < |x.2.re - m| ∨ 1 / 8 < |x.2.im - n|}

/-- The translation by whole numbers. -/
def latticeVector (m n k : ℤ) : ℝ × ℂ := (m, ⟨n, k⟩)

theorem latticeVector_eq (m n k : ℤ) : latticeVector m n k =
    m • ((1 : ℝ), (0 : ℂ)) + n • ((0 : ℝ), (1 : ℂ)) + k • ((0 : ℝ), I) :=
  Prod.ext (by simp [latticeVector])
    (Complex.ext (by simp [latticeVector]) (by simp [latticeVector]))

theorem latticeVector_add (m n k m' n' k' : ℤ) :
    latticeVector (m + m') (n + n') (k + k') = latticeVector m n k + latticeVector m' n' k' :=
  Prod.ext (by simp [latticeVector])
    (Complex.ext (by simp [latticeVector]) (by simp [latticeVector]))

/-- The product of the line and a horizontal strip. -/
def horizontal : Set (ℝ × ℂ) := {x | x.2.im ∈ Ioo (1 / 8 : ℝ) (7 / 8)}

/-- The product of the line and a vertical strip. -/
def vertical : Set (ℝ × ℂ) := {x | x.2.re ∈ Ioo (1 / 8 : ℝ) (7 / 8)}

/-- The union of the two strips. -/
def cross : Set (ℝ × ℂ) := horizontal ∪ vertical

/-- The centre of the slices. -/
def sheetCenter : ℂ := ⟨1 / 5, 1 / 5⟩

theorem isOpen_horizontal : IsOpen horizontal :=
  isOpen_Ioo.preimage (continuous_im.comp continuous_snd)

theorem isOpen_vertical : IsOpen vertical :=
  isOpen_Ioo.preimage (continuous_re.comp continuous_snd)

theorem isOpen_cross : IsOpen cross := isOpen_horizontal.union isOpen_vertical

/-- The distance from the whole numbers. -/
theorem lt_abs_sub_intCast_of_lt {c r : ℝ} (h1 : c < r) (h2 : r < 1 - c) (m : ℤ) :
    c < |r - m| := by
  rcases le_or_gt m 0 with h | h
  · have h3 : (m : ℝ) ≤ 0 := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have h3 : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- The strip lies off the whole numbers. -/
theorem lt_abs_sub_intCast {r : ℝ} (hr : r ∈ Ioo (1 / 8 : ℝ) (7 / 8)) (m : ℤ) :
    1 / 8 < |r - m| :=
  lt_abs_sub_intCast_of_lt hr.1 (by linarith [hr.2]) m

theorem cross_subset_sheet : cross ⊆ sheet := fun _ hx m n =>
  hx.symm.imp (fun h => lt_abs_sub_intCast h m) fun h => lt_abs_sub_intCast h n

/-- Points near no whole number. -/
theorem fract_mem_Ioo {r : ℝ} (hr : ∀ m : ℤ, 1 / 8 < |r - m|) :
    Int.fract r ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  have h0 := hr ⌊r⌋
  have h1 := hr (⌊r⌋ + 1)
  rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg r)] at h0
  rw [Int.cast_add, Int.cast_one, ← sub_sub, Int.self_sub_floor,
    abs_of_neg (by linarith [Int.fract_lt_one r])] at h1
  exact ⟨h0, by linarith⟩

/-- The sheet is covered by translates of the cross. -/
theorem sub_latticeVector_mem_cross {x : ℝ × ℂ} (hx : x ∈ sheet) :
    x - latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋ ∈ cross := by
  by_cases h : ∀ m : ℤ, 1 / 8 < |x.2.re - m|
  · refine Or.inr ?_
    simpa [vertical, latticeVector] using fract_mem_Ioo h
  · obtain ⟨m, hm⟩ := not_forall.1 h
    have h1 := fract_mem_Ioo fun n => (hx m n).resolve_left hm
    refine Or.inl ?_
    simpa [horizontal, latticeVector] using h1

theorem add_latticeVector_mem_sheet {x : ℝ × ℂ} (hx : x ∈ sheet) (m n k : ℤ) :
    x + latticeVector m n k ∈ sheet := fun m' n' => by
  have h := hx (m' - n) (n' - k)
  simp only [Int.cast_sub] at h
  simp only [latticeVector, Prod.snd_add, add_re, add_im]
  rwa [show x.2.re + n - m' = x.2.re - (m' - n) by ring,
    show x.2.im + k - n' = x.2.im - (n' - k) by ring]

theorem add_latticeVector_mem_sheet_iff {x : ℝ × ℂ} (m n k : ℤ) :
    x + latticeVector m n k ∈ sheet ↔ x ∈ sheet := by
  refine ⟨fun h => ?_, fun h => add_latticeVector_mem_sheet h m n k⟩
  have h1 := add_latticeVector_mem_sheet h (-m) (-n) (-k)
  rwa [add_assoc, ← latticeVector_add, add_neg_cancel, add_neg_cancel, add_neg_cancel,
    latticeVector_eq, zero_zsmul, zero_zsmul, zero_zsmul, add_zero, add_zero, add_zero] at h1

theorem add_time_mem_sheet {x : ℝ × ℂ} : x + (1, 0) ∈ sheet ↔ x ∈ sheet := by
  simpa [latticeVector_eq] using add_latticeVector_mem_sheet_iff (x := x) 1 0 0

theorem add_one_mem_sheet {x : ℝ × ℂ} : x + (0, 1) ∈ sheet ↔ x ∈ sheet := by
  simpa [latticeVector_eq] using add_latticeVector_mem_sheet_iff (x := x) 0 1 0

theorem add_I_mem_sheet {x : ℝ × ℂ} : x + (0, I) ∈ sheet ↔ x ∈ sheet := by
  simpa [latticeVector_eq] using add_latticeVector_mem_sheet_iff (x := x) 0 0 1

theorem isOpen_sheet : IsOpen sheet := by
  have h : sheet = ⋃ m : ℤ × ℤ, (· - latticeVector 0 m.1 m.2) ⁻¹' cross :=
    Subset.antisymm
      (fun x hx => mem_iUnion.2 ⟨(⌊x.2.re⌋, ⌊x.2.im⌋), sub_latticeVector_mem_cross hx⟩)
      (iUnion_subset fun m x hx => by
        simpa using add_latticeVector_mem_sheet (cross_subset_sheet hx) 0 m.1 m.2)
  rw [h]
  exact isOpen_iUnion fun m => isOpen_cross.preimage (continuous_id.sub continuous_const)

theorem center_mem_horizontal (t : ℝ) : (t, sheetCenter) ∈ horizontal := by
  norm_num [horizontal, sheetCenter]

theorem center_mem_vertical (t : ℝ) : (t, sheetCenter) ∈ vertical := by
  norm_num [vertical, sheetCenter]

theorem center_mem_cross (t : ℝ) : (t, sheetCenter) ∈ cross := Or.inl (center_mem_horizontal t)

/-- The inclusion of the plane in the coordinates. -/
def slice : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ

@[simp] theorem slice_apply (s : ℂ) : slice s = (0, s) := rfl

/-- The slices of the cross are star-shaped. -/
theorem cross_starShaped (x : ℝ × ℂ) (hx : x ∈ cross) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    x - (1 - τ) • slice (x.2 - sheetCenter) ∈ cross := by
  obtain ⟨t, z⟩ := x
  refine hx.imp (fun h => ?_) fun h => ?_
  · have h1 : (1 : ℝ) / 8 < z.im ∧ z.im < 7 / 8 := h
    show _ ∈ Ioo (1 / 8 : ℝ) (7 / 8)
    simp only [slice_apply, Prod.smul_mk, Prod.mk_sub_mk, sub_im, real_smul, mul_im, ofReal_re,
      ofReal_im, zero_mul, add_zero, sheetCenter]
    constructor <;> nlinarith [hτ.1, hτ.2, h1.1, h1.2]
  · have h1 : (1 : ℝ) / 8 < z.re ∧ z.re < 7 / 8 := h
    show _ ∈ Ioo (1 / 8 : ℝ) (7 / 8)
    simp only [slice_apply, Prod.smul_mk, Prod.mk_sub_mk, sub_re, real_smul, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero, sheetCenter]
    constructor <;> nlinarith [hτ.1, hτ.2, h1.1, h1.2]

/-- The form `α` is a connection on the sheet, twisted by the unit quaternions `q` in the directions
of the time and the plane. -/
structure IsSheetConnection (q : Fin 3 → ℍ[ℝ]) (α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) : Prop where
  isConnectionOn : IsConnectionOn α sheet
  norm_eq_one (k : Fin 3) : ‖q k‖ = 1
  add_time (x v : ℝ × ℂ) : x ∈ sheet → α (x + (1, 0)) v = q 0 * α x v * (q 0)⁻¹
  add_one (x v : ℝ × ℂ) : x ∈ sheet → α (x + (0, 1)) v = q 1 * α x v * (q 1)⁻¹
  add_I (x v : ℝ × ℂ) : x ∈ sheet → α (x + (0, I)) v = q 2 * α x v * (q 2)⁻¹

/-- The function `g` is a frame on the cross which is parallel along the slices and along the line
of their centres, with the holonomies `U`, `V` of the slices and `T` of the time. -/
structure IsSheetFrame (q : Fin 3 → ℍ[ℝ]) (α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) (g : ℝ × ℂ → ℍ[ℝ])
    (U V : ℝ → ℍ[ℝ]) (T : ℍ[ℝ]) : Prop where
  isFrameAlong : IsFrameAlong slice α cross g
  fderiv_center (t : ℝ) : fderiv ℝ g (t, sheetCenter) (1, 0) =
    -(α (t, sheetCenter) (1, 0) * g (t, sheetCenter))
  add_time (x : ℝ × ℂ) : x ∈ cross → g (x + (1, 0)) = q 0 * g x * T
  add_one (x : ℝ × ℂ) : x ∈ horizontal → g (x + (0, 1)) = q 1 * g x * U x.1
  add_I (x : ℝ × ℂ) : x ∈ vertical → g (x + (0, I)) = q 2 * g x * V x.1

variable {q : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]}

theorem IsConnectionOn.mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : F → F →L[ℝ] ℍ[ℝ]} {W W' : Set F} (h : IsConnectionOn α W) (hW : W' ⊆ W) :
    IsConnectionOn α W' :=
  ⟨h.contDiffOn.mono hW, fun x v hx => h.re x v (hW hx)⟩

theorem isPreconnected_horizontal_slice : IsPreconnected {z : ℂ | z.im ∈ Ioo (1 / 8 : ℝ) (7 / 8)} :=
  ((convex_Ioo (1 / 8 : ℝ) (7 / 8)).linear_preimage imLm).isPreconnected

theorem isPreconnected_vertical_slice : IsPreconnected {z : ℂ | z.re ∈ Ioo (1 / 8 : ℝ) (7 / 8)} :=
  ((convex_Ioo (1 / 8 : ℝ) (7 / 8)).linear_preimage reLm).isPreconnected

theorem isPreconnected_cross_slice (t : ℝ) : IsPreconnected {z : ℂ | (t, z) ∈ cross} :=
  IsPreconnected.union sheetCenter (center_mem_horizontal t) (center_mem_vertical t)
    isPreconnected_horizontal_slice isPreconnected_vertical_slice

/-- The translate of a frame. -/
theorem IsFrameAlong.translate {F S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {j : S →L[ℝ] F} {α : F → F →L[ℝ] ℍ[ℝ]} {g : F → ℍ[ℝ]}
    {W W' : Set F} (hg : IsFrameAlong j α W g) (hW : IsOpen W) {τ : F} (hτ : ∀ x ∈ W', x + τ ∈ W)
    {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (hα : ∀ x ∈ W', ∀ v, α (x + τ) v = p * α x v * p⁻¹) :
    IsFrameAlong j α W' fun x => p⁻¹ * g (x + τ) := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have h1 : ContDiff ℝ ∞ fun x : F => x + τ := contDiff_id.add contDiff_const
  refine ⟨contDiffOn_const.mul (hg.contDiffOn.comp h1.contDiffOn hτ), fun x hx => ?_,
    fun x s hx => ?_⟩
  · rw [norm_mul, norm_inv, hp, hg.norm_eq_one _ (hτ x hx), inv_one, one_mul]
  · have hd : DifferentiableAt ℝ g (x + τ) :=
      (hg.contDiffOn.contDiffAt (hW.mem_nhds (hτ x hx))).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun x => p⁻¹ * g (x + τ)) (p⁻¹ • fderiv ℝ g (x + τ)) x :=
      ((hasFDerivAt_comp_add_right τ).2 hd.hasFDerivAt).const_mul p⁻¹
    rw [h2.fderiv, smul_apply, hg.fderiv_eq _ _ (hτ x hx), hα x hx, smul_eq_mul]
    rw [mul_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, mul_assoc]

/-- **Existence of a frame** on a sheet, for a connection which is flat along the slices. -/
theorem exists_isSheetFrame (hα : IsSheetConnection q α)
    (hflat : ∀ x ∈ cross, ∀ s s', formCurvature α x (slice s) (slice s') = 0) :
    ∃ g U V T, IsSheetFrame q α g U V T := by
  have hα' : IsConnectionOn α cross := hα.isConnectionOn.mono cross_subset_sheet
  have hι : ContDiff ℝ ∞ fun t : ℝ => (t, sheetCenter) := contDiff_id.prodMk contDiff_const
  let α₀ : ℝ → ℝ →L[ℝ] ℍ[ℝ] := fun t =>
    (α (t, sheetCenter)).comp (ContinuousLinearMap.inl ℝ ℝ ℂ)
  have hα₀ : IsConnectionOn α₀ univ := by
    refine ⟨?_, fun t v _ => hα'.re _ _ (center_mem_cross t)⟩
    exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℂ) ℍ[ℝ]).flip
      (ContinuousLinearMap.inl ℝ ℝ ℂ)).contDiff).comp_contDiffOn
        (hα'.contDiffOn.comp hι.contDiffOn fun t _ => center_mem_cross t)
  have hflat₀ : ∀ t ∈ (univ : Set ℝ), ∀ s s' : ℝ, formCurvature α₀ t
      (ContinuousLinearMap.id ℝ ℝ s) (ContinuousLinearMap.id ℝ ℝ s') = 0 := fun t _ s s' => by
    simpa using formCurvature_smul_smul α₀ t 1 s s'
  obtain ⟨c, hc, -⟩ := exists_isFrameAlong (σ := id) (h := fun _ => 1) hα₀ isOpen_univ hflat₀
    (fun x s => rfl) contDiff_id (fun x _ τ _ => mem_univ _) contDiffOn_const fun _ _ => norm_one
  obtain ⟨g, hg, hgc⟩ := exists_isFrameAlong (σ := fun x : ℝ × ℂ => x.2 - sheetCenter)
    (h := fun x => c x.1) hα' isOpen_cross hflat (fun x s => by simp [add_sub_right_comm])
    (contDiff_snd.sub contDiff_const) cross_starShaped
    (hc.contDiffOn.comp contDiff_fst.contDiffOn fun _ _ => mem_univ _)
    fun x _ => hc.norm_eq_one _ (mem_univ _)
  have hgc' : ∀ t, g (t, sheetCenter) = c t := fun t =>
    hgc _ (center_mem_cross t) (sub_self _)
  have hc0 : ∀ t, ‖c t‖ = 1 := fun t => hc.norm_eq_one t (mem_univ t)
  have hT : ∀ t, (q 0)⁻¹ * c (t + 1) = c t * (star (c 0) * ((q 0)⁻¹ * c (0 + 1))) := fun t => by
    have h1 := hc.translate (W' := univ) isOpen_univ (τ := 1) (fun _ _ => mem_univ _)
      (hα.norm_eq_one 0) fun x _ v => by
        have h2 := hα.add_time (x, sheetCenter) (v, 0)
          (cross_subset_sheet (center_mem_cross x))
        simp only [Prod.mk_add_mk, add_zero] at h2
        exact h2
    have h2 := hc.eq_mul_of_isPreconnected hα₀ isOpen_univ h1 isOpen_univ isPreconnected_univ
      (x := 0) (fun _ _ => mem_univ _) (mem_univ 0) (mem_univ t)
    simpa using h2
  have key : ∀ (W : Set (ℝ × ℂ)) (τ : ℝ × ℂ) (k : Fin 3), IsOpen W → W ⊆ cross →
      (∀ x ∈ W, x + τ ∈ cross) → (∀ x v, x ∈ sheet → α (x + τ) v = q k * α x v * (q k)⁻¹) →
      ∀ x ∈ W, (x.1, sheetCenter) ∈ W → IsPreconnected {z | (x.1, z) ∈ W} → g (x + τ) =
        q k * g x * (star (c x.1) * ((q k)⁻¹ * g ((x.1, sheetCenter) + τ))) := by
    intro W τ k hW hWc hτ hατ x hx hx0 hcon
    have hk : q k ≠ 0 := norm_ne_zero_iff.1 (by simp [hα.norm_eq_one k])
    have h1 := hg.translate isOpen_cross hτ (hα.norm_eq_one k) fun x hx v =>
      hατ x v (cross_subset_sheet (hWc hx))
    have h2 := IsFrameAlong.eq_mul_of_isPreconnected (hα'.mono hWc) hW
      (hg.mono hWc) h1 (x := (x.1, 0)) (hW.preimage (Continuous.prodMk_right x.1)) hcon
      (fun s hs => by simpa using hs) hx0 hx
    simp only [slice_apply, Prod.mk_add_mk, add_zero, zero_add, hgc'] at h2
    rw [mul_assoc, ← h2, mul_inv_cancel_left₀ hk]
  have hsub : ∀ t, (t, sheetCenter) + ((1 : ℝ), (0 : ℂ)) = (t + 1, sheetCenter) := fun t => by
    simp
  refine ⟨g, fun t => star (c t) * ((q 1)⁻¹ * g ((t, sheetCenter) + (0, 1))),
    fun t => star (c t) * ((q 2)⁻¹ * g ((t, sheetCenter) + (0, I))),
    star (c 0) * ((q 0)⁻¹ * c (0 + 1)), hg, fun t => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hd : DifferentiableAt ℝ g (t, sheetCenter) :=
      (hg.contDiffOn.contDiffAt (isOpen_cross.mem_nhds (center_mem_cross t))).differentiableAt
        (by simp)
    have h1 : HasDerivAt (fun s : ℝ => (s, sheetCenter)) ((1 : ℝ), (0 : ℂ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have h2 := hd.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : (g ∘ fun s : ℝ => (s, sheetCenter)) = c := funext hgc'
    rw [h3] at h2
    have h4 := hc.fderiv_eq t 1 (mem_univ t)
    rw [← h2.deriv, ← fderiv_apply_one_eq_deriv, hgc']
    exact h4
  · rw [key cross _ 0 isOpen_cross subset_rfl (fun x hx => by simpa [cross, horizontal, vertical]
      using hx) hα.add_time x hx (center_mem_cross _) (isPreconnected_cross_slice _), hsub, hgc',
      hT, ← mul_assoc (star (c x.1)), Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, hc0]
    simp
  · exact key horizontal _ 1 isOpen_horizontal subset_union_left
      (fun x hx => Or.inl (by simpa [horizontal] using hx)) hα.add_one x hx
      (center_mem_horizontal _) isPreconnected_horizontal_slice
  · exact key vertical _ 2 isOpen_vertical subset_union_right
      (fun x hx => Or.inr (by simpa [vertical] using hx)) hα.add_I x hx
      (center_mem_vertical _) isPreconnected_vertical_slice

end FurtherProofs.PropertyP
