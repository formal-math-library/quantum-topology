/-
The zeros of the field of a birth are linear.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.ModelField
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Mathlib.GroupTheory.Perm.Fin

/-!
# Linear coordinates at the two points of a birth

At the point `(u, 0)`, `u = ±1`, the first coordinate `(p₀ - u) / (p₀ + u)` turns the field
`axisField` into the linear one of the rate `u`.  So a field of a birth reading as `flowField` has
linear zeros: the old ones and two more, of the indices `j` and `j + 1`.

## Main definitions

* `BirthModel.axisChart u`: the linearising coordinates.

## Main results

* `HandleCalculus.IsBirth.isLinearChart_axis`: the linear chart at a new point.
* `HandleCalculus.IsBirth.isLinearZero_iff`: the zeros and their indices.
-/

noncomputable section

open Set Filter Metric Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

/-- The first coordinate which is linear at `(u, 0)`, with the others kept. -/
def axisMap (u : ℝ) (p : Space 3) : Space 3 :=
  WithLp.toLp 2 (Fin.cons ((p 0 - u) / (p 0 + u)) fun i => p i.succ)

/-- The inverse of `axisMap`. -/
def axisMapInv (u : ℝ) (q : Space 3) : Space 3 :=
  WithLp.toLp 2 (Fin.cons (u * (1 + q 0) / (1 - q 0)) fun i => q i.succ)

@[simp]
theorem axisMap_apply_zero (u : ℝ) (p : Space 3) : axisMap u p 0 = (p 0 - u) / (p 0 + u) := by
  simp [axisMap]

@[simp]
theorem axisMap_apply_succ (u : ℝ) (p : Space 3) (i : Fin 3) :
    axisMap u p i.succ = p i.succ := by
  simp [axisMap]

@[simp]
theorem axisMapInv_apply_zero (u : ℝ) (q : Space 3) :
    axisMapInv u q 0 = u * (1 + q 0) / (1 - q 0) := by
  simp [axisMapInv]

@[simp]
theorem axisMapInv_apply_succ (u : ℝ) (q : Space 3) (i : Fin 3) :
    axisMapInv u q i.succ = q i.succ := by
  simp [axisMapInv]

/-- The linearising coordinates at `(u, 0)`. -/
def axisChart {u : ℝ} (hu : u ≠ 0) : OpenPartialHomeomorph (Space 3) (Space 3) where
  toFun := axisMap u
  invFun := axisMapInv u
  source := {p | p 0 + u ≠ 0}
  target := {q | 1 - q 0 ≠ 0}
  map_source' p hp := by
    have hp' : p 0 + u ≠ 0 := hp
    show 1 - axisMap u p 0 ≠ 0
    rw [axisMap_apply_zero, one_sub_div hp']
    exact div_ne_zero (by ring_nf; simpa using hu) hp'
  map_target' q hq := by
    have hq' : 1 - q 0 ≠ 0 := hq
    show axisMapInv u q 0 + u ≠ 0
    rw [axisMapInv_apply_zero, div_add' _ _ _ hq']
    exact div_ne_zero (by ring_nf; simpa using hu) hq'
  left_inv' p hp := by
    have hp' : p 0 + u ≠ 0 := hp
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [axisMapInv_apply_zero, axisMap_apply_zero]
      rw [one_add_div hp', one_sub_div hp']
      field_simp
      ring_nf
      rw [mul_comm u, mul_assoc, mul_inv_cancel₀ hu, mul_one]
    · simp
  right_inv' q hq := by
    have hq' : 1 - q 0 ≠ 0 := hq
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [axisMap_apply_zero, axisMapInv_apply_zero, div_sub' hq', div_add' _ _ _ hq']
      field_simp
      ring_nf
    · simp
  open_source := isOpen_ne_fun ((PiLp.continuous_apply 2 _ 0).add continuous_const) continuous_const
  open_target := isOpen_ne_fun (continuous_const.sub (PiLp.continuous_apply 2 _ 0)) continuous_const
  continuousOn_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact ((PiLp.continuous_apply 2 _ 0).sub continuous_const).continuousOn.div
        ((PiLp.continuous_apply 2 _ 0).add continuous_const).continuousOn fun p hp => hp
    · exact (PiLp.continuous_apply 2 _ _).continuousOn
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact (continuous_const.mul
        (continuous_const.add (PiLp.continuous_apply 2 _ 0))).continuousOn.div
        (continuous_const.sub (PiLp.continuous_apply 2 _ 0)).continuousOn fun q hq => hq
    · exact (PiLp.continuous_apply 2 _ _).continuousOn

theorem contDiffOn_axisMap (u : ℝ) :
    ContDiffOn ℝ ∞ (axisMap u) {p | p 0 + u ≠ 0} := by
  refine contDiffOn_piLp' 2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [axisMap]
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).sub contDiff_const).contDiffOn.div
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).add contDiff_const).contDiffOn
      fun p hp => hp
  · fun_prop

theorem contDiffOn_axisMapInv (u : ℝ) :
    ContDiffOn ℝ ∞ (axisMapInv u) {q | 1 - q 0 ≠ 0} := by
  refine contDiffOn_piLp' 2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [axisMapInv]
  · exact (contDiff_const.mul
      (contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)).contDiffOn.div
      (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).contDiffOn
      fun q hq => hq
  · fun_prop

/-- The coordinates turn the linearisable field into the linear one with the rates `(u, s)`. -/
theorem fderiv_axisMap_axisField {u : ℝ} (hu : u ^ 2 = 1) (s : Fin 3 → ℝ) {p : Space 3}
    (hp : p 0 + u ≠ 0) (l : Fin 4) :
    fderiv ℝ (axisMap u) p (axisField s p) l = (Fin.cons u s : Fin 4 → ℝ) l * axisMap u p l := by
  have hd : DifferentiableAt ℝ (axisMap u) p :=
    ((contDiffOn_axisMap u).contDiffAt ((isOpen_ne_fun ((PiLp.continuous_apply 2 _ 0).add
      continuous_const) continuous_const).mem_nhds hp)).differentiableAt (by simp)
  have e : fderiv ℝ (axisMap u) p (axisField s p) l =
      fderiv ℝ (fun q => axisMap u q l) p (axisField s p) :=
    (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp p
      hd.hasFDerivAt).fderiv (axisField s p)).symm
  rw [e]
  refine Fin.cases ?_ (fun i => ?_) l
  · have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := p)
    have hw := ((hasDerivAt_id (p 0)).sub_const u).div ((hasDerivAt_id (p 0)).add_const u)
      (show id (p 0) + u ≠ 0 from hp)
    have h1 := hw.comp_hasFDerivAt_of_eq p h rfl
    have e1 : (fun q : Space 3 => axisMap u q 0) =
        ((fun t : ℝ => id t - u) / fun t : ℝ => id t + u) ∘ (EuclideanSpace.proj (0 : Fin 4)) :=
      funext fun q => by simp
    rw [e1, h1.fderiv, axisMap_apply_zero]
    simp
    field_simp
    linear_combination 2 * u * hu
  · simp only [axisMap_apply_succ]
    show fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i.succ) p (axisField s p) = _
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i.succ).fderiv]
    simp

/-- The rates at `(1, 0)` are sorted by a permutation. -/
theorem exists_perm_rates {j : ℕ} (hj : j ≤ 3) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ l,
      (Fin.cons 1 (morseSign j) : Fin 4 → ℝ) (σ l) = morseSign j l := by
  refine ⟨Fin.cycleRange ⟨j, Nat.lt_succ_of_le hj⟩, fun l => ?_⟩
  interval_cases j <;> fin_cases l <;> simp [morseSign, Fin.cycleRange_apply] <;> rfl

/-- The rates at `(-1, 0)` are sorted already. -/
theorem cons_neg_one_morseSign (j : ℕ) (l : Fin 4) :
    (Fin.cons (-1) (morseSign j) : Fin 4 → ℝ) l = morseSign (j + 1) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [morseSign]

end BirthModel

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {G G' : M → ℝ} {Y X : M → EuclideanSpace ℝ (Fin 4)} {j i : ℕ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph M (Space 3)}

/-- The chart at the new point over `(u, 0)`: the linearising coordinates, permuted. -/
def IsBirth.axisZeroChart (_ : IsBirth G G' j a c ψ) {u : ℝ} (hu : u ≠ 0)
    (σ : Equiv.Perm (Fin 4)) : OpenPartialHomeomorph M (Space 3) :=
  ((ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 47)).trans (axisChart hu)).transHomeomorph
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv.toHomeomorph

namespace IsBirth

variable (hb : IsBirth G G' j a c ψ)
include hb

omit [IsManifold (𝓡 4) ∞ M] in
theorem axisZeroChart_apply {u : ℝ} (hu : u ≠ 0) (σ : Equiv.Perm (Fin 4)) (x : M) (l : Fin 4) :
    hb.axisZeroChart hu σ x l = axisMap u (ψ x) (σ l) := by
  simp [axisZeroChart, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rfl

omit [IsManifold (𝓡 4) ∞ M] in
theorem mem_axisZeroChart_source {u : ℝ} (hu : u ≠ 0) (σ : Equiv.Perm (Fin 4)) (x : M) :
    x ∈ (hb.axisZeroChart hu σ).source ↔ x ∈ ψ.source ∧ ‖ψ x‖ < 47 ∧ ψ x 0 + u ≠ 0 := by
  rw [axisZeroChart, OpenPartialHomeomorph.transHomeomorph_source,
    OpenPartialHomeomorph.trans_source, ψ.restr_source' _ (ψ.isOpen_inter_preimage isOpen_ball)]
  simp [axisChart, and_assoc]

/-- Near a new point a field reading as `flowField` is linear in the coordinates of that point. -/
theorem isLinearChart_axis {u : ℝ} (hu : u ^ 2 = 1) {σ : Equiv.Perm (Fin 4)}
    (hσ : ∀ l, (Fin.cons u (morseSign j) : Fin 4 → ℝ) (σ l) = morseSign i l)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign j) (ψ x)) :
    IsLinearChart Y (ψ.symm (axisPoint 3 u)) i
      (hb.axisZeroChart (fun h : u = 0 => by simp [h] at hu) σ) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hn : ‖axisPoint 3 u‖ = 1 := by
    have := norm_sq_eq (axisPoint 3 u)
    simp [transSq, hu] at this
    rcases this with h | h <;> linarith [norm_nonneg (axisPoint 3 u)]
  have ht := hb.axisPoint_mem_target hu
  set L : Space 3 ≃L[ℝ] Space 3 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv
  have ho : IsOpen (ψ.source ∩ ψ ⁻¹' ball 0 47) := ψ.isOpen_inter_preimage isOpen_ball
  have hr := restr_mem_maximalAtlas' hb.mem_atlas ho
  refine ⟨?_, ?_, ?_, fun x hx l => ?_⟩
  · refine transHomeomorph_mem_maximalAtlas_of_contDiff ?_ L.toHomeomorph L.contDiff
      L.symm.contDiff
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contDiffOn_axisMap u).contMDiffOn.comp
        ((contMDiffOn_of_mem_maximalAtlas hr).mono inter_subset_left) fun z hz => hz.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hr).comp
        ((contDiffOn_axisMapInv u).contMDiffOn.mono inter_subset_left) fun z hz => hz.2
  · rw [hb.mem_axisZeroChart_source, ψ.right_inv ht, hn, axisPoint_apply_zero]
    exact ⟨ψ.map_target ht, by norm_num, by simpa using hu0⟩
  · ext l
    rw [hb.axisZeroChart_apply, ψ.right_inv ht]
    obtain h | ⟨i', h⟩ := Fin.eq_zero_or_eq_succ (σ l) <;> simp [h]
  · obtain ⟨hxs, hx47, hxu⟩ := (hb.mem_axisZeroChart_source hu0 σ x).1 hx
    have hA : DifferentiableAt ℝ (axisMap u) (ψ x) :=
      ((contDiffOn_axisMap u).contDiffAt ((isOpen_ne_fun ((PiLp.continuous_apply 2 _ 0).add
        continuous_const) continuous_const).mem_nhds hxu)).differentiableAt (by simp)
    have hc : DifferentiableAt ℝ (L ∘ axisMap u) (ψ x) := L.differentiableAt.comp _ hA
    have he : differential (𝓡 4) (𝓡 4) (hb.axisZeroChart hu0 σ) x (Y x) =
        L (fderiv ℝ (axisMap u) (ψ x) (differential (𝓡 4) (𝓡 4) ψ x (Y x))) := by
      have h := mfderiv_comp x hc.mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas hb.mem_atlas hxs).mdifferentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
      rw [mfderiv_eq_fderiv, fderiv_comp _ L.differentiableAt hA, L.fderiv] at h
      exact DFunLike.congr_fun h (Y x)
    rw [he, hread x hxs (by linarith), flowField_eq_axisField (morseSign_sq j) hx47.le,
      hb.axisZeroChart_apply, ← hσ, ← fderiv_axisMap_axisField hu (morseSign j) hxu]
    simp [L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- A pseudo-gradient of the function with the birth which reads as `flowField` near the new
points and agrees with a field with linear zeros off the chart has linear zeros: the old ones and
the two new ones. -/
theorem isLinearZero_iff [T2Space M]
    (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G') (hX : IsPseudoGradient G X) (hY : IsPseudoGradient G' Y)
    (hout : ∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign j) (ψ x))
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) :
    (∀ p, Y p = 0 → ∃ i, IsLinearZero Y p i) ∧ ∀ p i, IsLinearZero Y p i ↔
      (p ∉ ψ.source ∧ IsLinearZero X p i) ∨ (p = ψ.symm (axisPoint 3 1) ∧ i = j) ∨
        (p = ψ.symm (axisPoint 3 (-1)) ∧ i = j + 1) := by
  obtain ⟨σ, hσ⟩ := exists_perm_rates hb.le
  have hz₁ : IsLinearZero Y (ψ.symm (axisPoint 3 1)) j :=
    have hc := hb.isLinearChart_axis (one_pow 2) hσ hread
    ⟨hb.le.trans (by norm_num), _, hc.mem_atlas, hc.mem_source, hc.map_center,
      hc.differential_apply⟩
  have hz₂ : IsLinearZero Y (ψ.symm (axisPoint 3 (-1))) (j + 1) :=
    have hc := hb.isLinearChart_axis (u := -1) (σ := 1) (i := j + 1) (by norm_num)
      (fun l => cons_neg_one_morseSign j l) hread
    ⟨Nat.succ_le_succ hb.le, _, hc.mem_atlas, hc.mem_source, hc.map_center,
      hc.differential_apply⟩
  have hK : IsClosed (ψ.symm '' closedBall 0 120) :=
    ((isCompact_closedBall (0 : Space 3) 120).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
  have hev : ∀ p ∉ ψ.source, ∀ᶠ x in 𝓝 p, Y x = X x := fun p hp =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds fun h =>
      hp (hb.core_subset_source (by norm_num) h)) hout
  have hold : ∀ p ∉ ψ.source, ∀ k, IsLinearZero X p k → IsLinearZero Y p k := fun p hp k hk =>
    hk.congr (hev p hp)
  have hcases : ∀ p, Y p = 0 → (p ∉ ψ.source ∧ X p = 0) ∨ p = ψ.symm (axisPoint 3 1) ∨
      p = ψ.symm (axisPoint 3 (-1)) := fun p hp => by
    rcases hb.eq_or_of_isCriticalPoint hG' (hY.eq_zero_iff.1 hp) with h | h | ⟨h1, -, h2⟩
    exacts [.inr (.inl h), .inr (.inr h), .inl ⟨h1, hX.eq_zero p h2⟩]
  refine ⟨fun p hp => ?_, fun p k => ⟨fun hp => ?_, ?_⟩⟩
  · rcases hcases p hp with ⟨h1, h2⟩ | rfl | rfl
    · obtain ⟨k, hk⟩ := hlin p h2
      exact ⟨k, hold p h1 k hk⟩
    exacts [⟨j, hz₁⟩, ⟨j + 1, hz₂⟩]
  · have h0 : Y p = 0 := hp.field_eq_zero
    rcases hcases p h0 with ⟨h1, -⟩ | rfl | rfl
    · exact .inl ⟨h1, hp.congr ((hev p h1).mono fun x hx => hx.symm)⟩
    exacts [.inr (.inl ⟨rfl, hp.unique hz₁⟩), .inr (.inr ⟨rfl, hp.unique hz₂⟩)]
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hold p h1 k h2, hz₁, hz₂]

end IsBirth

end HandleCalculus

end
