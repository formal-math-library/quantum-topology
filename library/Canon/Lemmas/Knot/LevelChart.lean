/-
Level charts of a surface in `E × ℝ` below a level, and two derivatives read in them.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Level charts

The second coordinate of `E × ℝ` is the height.  A surface `F` in `E × ℝ` that lies below the
level `b` and meets it along its boundary curve, transversally, is described near each of its
points by a level chart: a diffeomorphism `φ` between open sets of `E × ℝ` and of `ℝ⁴` that
carries the part `u ≤ b` of its domain onto the part `y₀ ≥ 0` of its range and the part of `F`
in its domain onto the part of the half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` in its range.

## Main definitions and results

* `Knot.levelPlane`: the plane of the first two coordinates of `ℝ⁴`.
* `Knot.IsLevelChart F b φ`: the chart `φ` is a level chart of `F` below the level `b`.
* `Knot.IsLevelChart.snd_symm_eq`, `Knot.IsLevelChart.apply_zero_eq`: a level chart carries the
  level `u = b` onto the hyperplane `y₀ = 0`.
* `Knot.IsLevelChart.fderiv_depth_pos`: the depth `b - u`, read in a level chart, grows at a
  positive rate in the direction of `y₀` at the points of the level.
* `Knot.IsLevelChart.fderiv_longitude_ne_zero`: a function of the first component which is the
  time along a curve of `F` on the level has, read in a level chart, nonzero derivative in the
  direction of `y₁`.
-/

open Set
open scoped ContDiff Topology

namespace Knot

section LevelChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The plane of the first two coordinates of `ℝ⁴`, as a linear map of `ℝ × ℝ`:
`(y₀, y₁) ↦ (y₀, y₁, 0, 0)`. -/
noncomputable def levelPlane : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))

/-- The value of the inclusion of the plane of the first two coordinates. -/
theorem levelPlane_apply (y : ℝ × ℝ) :
    levelPlane y = y.1 • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      y.2 • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := rfl

/-- The coordinate `0` of the point `(y₀, y₁, 0, 0)` is `y₀`. -/
@[simp] theorem levelPlane_apply_zero (y : ℝ × ℝ) : levelPlane y 0 = y.1 := by
  simp [levelPlane_apply]

/-- The coordinate `1` of the point `(y₀, y₁, 0, 0)` is `y₁`. -/
@[simp] theorem levelPlane_apply_one (y : ℝ × ℝ) : levelPlane y 1 = y.2 := by
  simp [levelPlane_apply]

/-- The coordinate `2` of the point `(y₀, y₁, 0, 0)` vanishes. -/
@[simp] theorem levelPlane_apply_two (y : ℝ × ℝ) : levelPlane y 2 = 0 := by
  simp [levelPlane_apply]

/-- The coordinate `3` of the point `(y₀, y₁, 0, 0)` vanishes. -/
@[simp] theorem levelPlane_apply_three (y : ℝ × ℝ) : levelPlane y 3 = 0 := by
  simp [levelPlane_apply]

/-- A point of `ℝ⁴` whose last two coordinates vanish is the image of its first two
coordinates. -/
theorem levelPlane_eq {z : EuclideanSpace ℝ (Fin 4)} (h2 : z 2 = 0) (h3 : z 3 = 0) :
    levelPlane (z 0, z 1) = z := by
  ext i
  fin_cases i <;> simp [h2, h3]

/-- The chart `φ` of `E × ℝ` is a level chart of the set `F` below the level `b`: it is a
diffeomorphism between open sets of `E × ℝ` and of `ℝ⁴` that carries the part `u ≤ b` of its
domain onto the part `y₀ ≥ 0` of its range, and the part of `F` in its domain onto the part of
the half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` in its range. -/
structure IsLevelChart (F : Set (E × ℝ)) (b : ℝ)
    (φ : OpenPartialHomeomorph (E × ℝ) (EuclideanSpace ℝ (Fin 4))) : Prop where
  /-- The chart is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ φ φ.source
  /-- The inverse of the chart is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ φ.symm φ.target
  /-- The part below the level goes onto the half-space. -/
  image_le : φ '' (φ.source ∩ {x | x.2 ≤ b}) = φ.target ∩ {y | 0 ≤ y 0}
  /-- The set goes onto the half-plane. -/
  image_inter : φ '' (φ.source ∩ F) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}

namespace IsLevelChart

variable {F : Set (E × ℝ)} {b : ℝ}
  {φ : OpenPartialHomeomorph (E × ℝ) (EuclideanSpace ℝ (Fin 4))}

/-- The inverse of a level chart carries the half-space `y₀ ≥ 0` below the level. -/
theorem snd_symm_le (hφ : IsLevelChart F b φ) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ φ.target)
    (h0 : 0 ≤ z 0) : (φ.symm z).2 ≤ b := by
  have h1 : z ∈ φ '' (φ.source ∩ {x | x.2 ≤ b}) := hφ.image_le ▸ ⟨hz, h0⟩
  obtain ⟨x, ⟨hx, hxb⟩, rfl⟩ := h1
  rwa [φ.left_inv hx]

/-- A level chart carries the points below the level into the half-space `y₀ ≥ 0`. -/
theorem apply_zero_nonneg (hφ : IsLevelChart F b φ) {x : E × ℝ} (hx : x ∈ φ.source)
    (hxb : x.2 ≤ b) : 0 ≤ (φ x) 0 := by
  have h1 : φ x ∈ φ.target ∩ {y | 0 ≤ y 0} := hφ.image_le ▸ mem_image_of_mem φ ⟨hx, hxb⟩
  exact h1.2

/-- The inverse of a level chart carries the half-plane into the set. -/
theorem symm_mem (hφ : IsLevelChart F b φ) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ φ.target)
    (h0 : 0 ≤ z 0) (h2 : z 2 = 0) (h3 : z 3 = 0) : φ.symm z ∈ F := by
  have h1 : z ∈ φ '' (φ.source ∩ F) := hφ.image_inter ▸ ⟨hz, h0, h2, h3⟩
  obtain ⟨x, ⟨hx, hxF⟩, rfl⟩ := h1
  rwa [φ.left_inv hx]

/-- A level chart carries the points of the set into the half-plane. -/
theorem apply_of_mem (hφ : IsLevelChart F b φ) {x : E × ℝ} (hx : x ∈ φ.source) (hxF : x ∈ F) :
    0 ≤ (φ x) 0 ∧ (φ x) 2 = 0 ∧ (φ x) 3 = 0 := by
  have h1 : φ x ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} :=
    hφ.image_inter ▸ mem_image_of_mem φ ⟨hx, hxF⟩
  exact h1.2

/-- The points of the set in the domain of a level chart lie below the level. -/
theorem snd_le_of_mem (hφ : IsLevelChart F b φ) {x : E × ℝ} (hx : x ∈ φ.source) (hxF : x ∈ F) :
    x.2 ≤ b := by
  have h1 := hφ.snd_symm_le (φ.map_source hx) (hφ.apply_of_mem hx hxF).1
  rwa [φ.left_inv hx] at h1

/-- The inverse of a level chart carries the hyperplane `y₀ = 0` into the level. -/
theorem snd_symm_eq (hφ : IsLevelChart F b φ) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ φ.target)
    (h0 : z 0 = 0) : (φ.symm z).2 = b := by
  refine le_antisymm (hφ.snd_symm_le hz h0.ge) (not_lt.1 fun hlt => ?_)
  -- an open neighbourhood of the point below the level goes into the half-space
  have hO : IsOpen (φ.source ∩ {x : E × ℝ | x.2 < b}) :=
    φ.open_source.inter (isOpen_lt continuous_snd continuous_const)
  have hO' : IsOpen (φ '' (φ.source ∩ {x : E × ℝ | x.2 < b})) :=
    φ.isOpen_image_of_subset_source hO inter_subset_left
  have hzO : z ∈ φ '' (φ.source ∩ {x : E × ℝ | x.2 < b}) :=
    ⟨φ.symm z, ⟨φ.map_target hz, hlt⟩, φ.right_inv hz⟩
  have hline : Continuous fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
    fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
      φ '' (φ.source ∩ {x : E × ℝ | x.2 < b}) :=
    hline.continuousAt (hO'.mem_nhds (by simpa using hzO))
  obtain ⟨t, ⟨x, ⟨hx, hxb⟩, hxt⟩, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have h1 := hφ.apply_zero_nonneg hx (le_of_lt hxb)
  rw [hxt] at h1
  have h2 : (z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = t := by simp [h0]
  rw [h2] at h1
  exact absurd h1 (not_le.2 ht)

/-- A level chart carries the level into the hyperplane `y₀ = 0`. -/
theorem apply_zero_eq (hφ : IsLevelChart F b φ) {x : E × ℝ} (hx : x ∈ φ.source)
    (hxb : x.2 = b) : (φ x) 0 = 0 := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) (hφ.apply_zero_nonneg hx hxb.le)
  -- an open neighbourhood of the image in the open half-space comes from below the level
  have hO : IsOpen (φ.target ∩ {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0}) :=
    φ.open_target.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous)
  have hO' : IsOpen (φ.symm '' (φ.target ∩ {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0})) :=
    φ.symm.isOpen_image_of_subset_source hO inter_subset_left
  have hxO : x ∈ φ.symm '' (φ.target ∩ {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0}) :=
    ⟨φ x, ⟨φ.map_source hx, hlt⟩, φ.left_inv hx⟩
  have hline : Continuous fun t : ℝ => (x.1, x.2 + t) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (x.1, x.2 + t) ∈
      φ.symm '' (φ.target ∩ {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0}) :=
    hline.continuousAt (hO'.mem_nhds (by simpa using hxO))
  obtain ⟨t, ⟨y, ⟨hy, hy0⟩, hyt⟩, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h1 := hφ.snd_symm_le hy (le_of_lt hy0)
  rw [hyt] at h1
  have h2 : x.2 + t ≤ b := h1
  have ht' : 0 < t := ht
  exact h1.not_gt (lt_add_of_le_of_pos hxb.ge ht)

end IsLevelChart

end LevelChart

section LevelDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Set (E × ℝ)} {b : ℝ} {φ : OpenPartialHomeomorph (E × ℝ) (EuclideanSpace ℝ (Fin 4))}

/-- A real function on the line which vanishes at `0`, is nonnegative to the right of `0` and
has a derivative at `0` has a nonnegative derivative there. -/
theorem nonneg_of_hasDerivAt_of_nonneg {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (h0 : f 0 = 0) (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t) : 0 ≤ d := by
  have h1 : Filter.Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
      (nhdsWithin_mono _ fun t ht => ne_of_gt (show (0 : ℝ) < t from ht))
  refine ge_of_tendsto h1 ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg ht ht0'.le

/-- **The depth below the level grows inward.**  In a level chart, the function `b - u` read in
the chart has positive derivative in the direction of the coordinate `y₀` at the points of the
level. -/
theorem IsLevelChart.fderiv_depth_pos (hφ : IsLevelChart F b φ) {p : E × ℝ} (hp : p ∈ φ.source)
    (hpb : p.2 = b) :
    0 < fderiv ℝ (fun z => b - (φ.symm z).2) (φ p) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
  have hz : φ p ∈ φ.target := φ.map_source hp
  have hz0 : (φ p) 0 = 0 := hφ.apply_zero_eq hp hpb
  have hsymm : DifferentiableAt ℝ φ.symm (φ p) :=
    (hφ.contDiffOn_symm.contDiffAt (φ.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun z => b - (φ.symm z).2) (φ p) :=
    (differentiableAt_const b).sub (differentiableAt_snd.comp (φ p) hsymm)
  set G : EuclideanSpace ℝ (Fin 4) → ℝ := fun z => b - (φ.symm z).2 with hGdef
  set dG := fderiv ℝ G (φ p) with hdG
  have hlineC : ∀ j : Fin 4, Continuous fun t : ℝ => φ p + t • EuclideanSpace.single j (1 : ℝ) :=
    fun j => by fun_prop
  have hline : ∀ j : Fin 4, HasDerivAt
      (fun t : ℝ => φ p + t • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
      0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add (φ p)
  have hmem : ∀ j : Fin 4, ∀ᶠ t : ℝ in 𝓝 0,
      φ p + t • EuclideanSpace.single j (1 : ℝ) ∈ φ.target := fun j =>
    (hlineC j).continuousAt (φ.open_target.mem_nhds (by simpa using hz))
  have hcomp : ∀ j : Fin 4, HasDerivAt
      (fun t : ℝ => G (φ p + t • EuclideanSpace.single j (1 : ℝ)))
      (dG (EuclideanSpace.single j (1 : ℝ))) 0 := fun j => by
    have hG' : HasFDerivAt G dG (φ p + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using hG.hasFDerivAt
    exact hG'.comp_hasDerivAt (0 : ℝ) (hline j)
  -- the function vanishes on the hyperplane `y₀ = 0`
  have hzero : ∀ j : Fin 4, j ≠ 0 → dG (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    intro j hj
    have hev : (fun t : ℝ => G (φ p + t • EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hmem j] with t ht
      have h1 : (φ p + t • EuclideanSpace.single j (1 : ℝ)) 0 = 0 := by
        simp [hz0, Ne.symm hj]
      simp only [hGdef]
      rw [hφ.snd_symm_eq ht h1, sub_self]
    exact (hcomp j).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  -- it is nonnegative on the half-space `y₀ ≥ 0`
  have hnn : 0 ≤ dG (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
    refine nonneg_of_hasDerivAt_of_nonneg (hcomp 0) ?_ ?_
    · simp only [hGdef, zero_smul, add_zero]
      rw [φ.left_inv hp, hpb, sub_self]
    · filter_upwards [(hmem 0).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      have ht0' : (0 : ℝ) < t := ht0
      have h1 : 0 ≤ (φ p + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 := by
        simp [hz0, ht0'.le]
      simp only [hGdef]
      exact sub_nonneg.2 (hφ.snd_symm_le ht h1)
  -- its derivative does not vanish, the depth being the function read in the chart
  have hne : dG ≠ 0 := by
    intro h0
    have hφd : DifferentiableAt ℝ φ p :=
      (hφ.contDiffOn.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
    have h1 : HasFDerivAt (G ∘ φ) (dG.comp (fderiv ℝ φ p)) p :=
      hG.hasFDerivAt.comp p hφd.hasFDerivAt
    have h2 : HasFDerivAt (fun x : E × ℝ => b - x.2) (-(ContinuousLinearMap.snd ℝ E ℝ)) p := by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub b
    have h3 : (G ∘ φ) =ᶠ[𝓝 p] fun x : E × ℝ => b - x.2 := by
      filter_upwards [φ.open_source.mem_nhds hp] with x hx
      simp only [Function.comp_apply, hGdef]
      rw [φ.left_inv hx]
    have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
    rw [h0] at h4
    have h5 := DFunLike.congr_fun h4 ((0 : E), (1 : ℝ))
    simp at h5
  refine lt_of_le_of_ne hnn fun h0 => hne ?_
  have h1 : (dG : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) = 0 := by
    refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    by_cases hj : j = 0
    · subst hj
      simpa using h0.symm
    · simpa using hzero j hj
  exact ContinuousLinearMap.coe_injective h1

/-- **A longitude has nonzero derivative along the edge.**  Let `c` be a curve in `E`, lifted to
the level `b`, which runs in the set `F` near the time `t₀`, and let `lam` be a function on `E`
with `lam (c t) = t` near `t₀`.  In a level chart at the point `(c t₀, b)`, the function `lam` of
the first component, read in the chart, has nonzero derivative in the direction of the
coordinate `y₁`: the chart carries the lifted curve into the line `y₀ = y₂ = y₃ = 0`. -/
theorem IsLevelChart.fderiv_longitude_ne_zero (hφ : IsLevelChart F b φ) {c : ℝ → E} {t₀ : ℝ}
    (hc : DifferentiableAt ℝ c t₀) (hp : (c t₀, b) ∈ φ.source)
    (hcF : ∀ᶠ t in 𝓝 t₀, (c t, b) ∈ F) {lam : E → ℝ} (hlam : DifferentiableAt ℝ lam (c t₀))
    (hev : ∀ᶠ t in 𝓝 t₀, lam (c t) = t) :
    fderiv ℝ (fun z => lam (φ.symm z).1) (φ (c t₀, b))
      (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) ≠ 0 := by
  have hz : φ (c t₀, b) ∈ φ.target := φ.map_source hp
  have hsymm : DifferentiableAt ℝ φ.symm (φ (c t₀, b)) :=
    (hφ.contDiffOn_symm.contDiffAt (φ.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hφd : DifferentiableAt ℝ φ (c t₀, b) :=
    (hφ.contDiffOn.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hL : DifferentiableAt ℝ (fun z => lam (φ.symm z).1) (φ (c t₀, b)) := by
    have h1 : DifferentiableAt ℝ lam (φ.symm (φ (c t₀, b))).1 := by
      rw [φ.left_inv hp]
      exact hlam
    exact h1.comp (φ (c t₀, b)) (differentiableAt_fst.comp (φ (c t₀, b)) hsymm)
  set dL := fderiv ℝ (fun z => lam (φ.symm z).1) (φ (c t₀, b)) with hdL
  -- the lifted curve read in the chart
  set γ' : EuclideanSpace ℝ (Fin 4) := fderiv ℝ φ (c t₀, b) (deriv c t₀, (0 : ℝ)) with hγ'
  have hγ : HasDerivAt (fun t => φ (c t, b)) γ' t₀ :=
    hφd.hasFDerivAt.comp_hasDerivAt t₀ (hc.hasDerivAt.prodMk (hasDerivAt_const t₀ b))
  have hsrc : ∀ᶠ t in 𝓝 t₀, (c t, b) ∈ φ.source :=
    (hc.continuousAt.prodMk continuousAt_const).eventually (φ.open_source.mem_nhds hp)
  have hcoord : ∀ j : Fin 4, j ≠ 1 → γ' j = 0 := by
    intro j hj
    have h1 : HasDerivAt (fun t => (φ (c t, b)) j) (γ' j) t₀ :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγ
    have h2 : (fun t => (φ (c t, b)) j) =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
      filter_upwards [hsrc, hcF] with t ht htF
      fin_cases j
      · exact hφ.apply_zero_eq ht rfl
      · exact absurd rfl hj
      · exact (hφ.apply_of_mem ht htF).2.1
      · exact (hφ.apply_of_mem ht htF).2.2
    exact h1.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq h2)
  have hγ1 : γ' = γ' 1 • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
    ext j
    by_cases hj : j = 1
    · subst hj
      simp
    · rw [hcoord j hj]
      simp [hj]
  -- the function of the first component is the time along the curve
  have h1 : HasDerivAt ((fun z => lam (φ.symm z).1) ∘ fun t => φ (c t, b)) (dL γ') t₀ :=
    hL.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have h2 : ((fun z => lam (φ.symm z).1) ∘ fun t => φ (c t, b)) =ᶠ[𝓝 t₀] fun t => t := by
    filter_upwards [hsrc, hev] with t ht htl
    simp only [Function.comp_apply]
    rw [φ.left_inv ht]
    exact htl
  have h3 : dL γ' = 1 := h1.unique ((hasDerivAt_id t₀).congr_of_eventuallyEq h2)
  intro h0
  rw [hγ1, map_smul, h0, smul_zero] at h3
  exact zero_ne_one h3

end LevelDeriv

end Knot
