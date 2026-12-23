/-
Maps of the half-space of dimension four near an axis in its boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Dumbbell
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.FibreSqueeze
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Local diffeomorphisms along an axis

The half-space of dimension four has an axis in its boundary, and beside it a direction in the
boundary, that of a band.  A germ at the origin of a local diffeomorphism which keeps both is
continued along the whole axis by a linear map: at the points of the axis the differentials of the
germ and of the linear map lie in one convex set of invertible matrices.

## Main definitions

* `FurtherNotions.RelativeHandlebody.besideDiffeomorph`: the half-space is the product of the axis and a
  half-space of dimension three.
* `FurtherNotions.RelativeHandlebody.axisPoint s`: the points of the axis.
* `FurtherNotions.RelativeHandlebody.IsAxisFrame κ A`: the convex set of matrices.
* `FurtherNotions.RelativeHandlebody.otherScale κ`: the linear map.

## Main results

* `FurtherNotions.RelativeHandlebody.hasMFDerivAt_halfSpace_iff`: differentials of maps of half-spaces
  are derivatives in `ℝⁿ`.
* `FurtherNotions.RelativeHandlebody.exists_axisMap_of_germ`: the continuation of the germ.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The half-space of dimension four is the product of the axis and a half-space of dimension
three. -/
def besideDiffeomorph : (ℝ × EuclideanHalfSpace 3) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡∂ 3), 𝓡∂ 4⟯
    EuclideanHalfSpace 4 where
  toFun q := beside q.1 q.2
  invFun x := (x.1 1, ⟨!₂[x.1 0, x.1 2, x.1 3], x.2⟩)
  left_inv q := Prod.ext rfl (Subtype.ext (by
    ext i
    fin_cases i <;> rfl))
  right_inv x := Subtype.ext (by
    ext i
    fin_cases i <;> rfl)
  contMDiff_toFun := by
    have h (i : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × EuclideanHalfSpace 3 => p.2.1 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp
        (contMDiff_val_halfSpace.comp contMDiff_snd)
    refine isSmoothDomain_halfSpace.contMDiff_of_comp ?_
    have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => !₂[q.1.1, q.1.2, q.2.1, q.2.2] :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        · exact contDiff_fst.comp contDiff_fst
        · exact contDiff_snd.comp contDiff_fst
        · exact contDiff_fst.comp contDiff_snd
        · exact contDiff_snd.comp contDiff_snd
    exact h2.contMDiff.comp (((h 0).prodMk_space contMDiff_fst).prodMk_space
      ((h 1).prodMk_space (h 2)))
  contMDiff_invFun := by
    have h (i : Fin 4) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 4 => x.1 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp contMDiff_val_halfSpace
    refine (h 1).prodMk (isSmoothDomain_halfSpace.contMDiff_of_comp ?_)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => !₂[q.1, q.2.1, q.2.2] :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        · exact contDiff_fst
        · exact contDiff_fst.comp contDiff_snd
        · exact contDiff_snd.comp contDiff_snd
    exact h2.contMDiff.comp ((h 0).prodMk_space ((h 2).prodMk_space (h 3)))

/-- The differential of a map of a half-space as a derivative in `ℝⁿ`. -/
theorem hasMFDerivAt_halfSpace_iff {n : ℕ} [NeZero n]
    {f : EuclideanHalfSpace n → EuclideanHalfSpace n} {x : EuclideanHalfSpace n}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f x) :
    HasMFDerivAt (𝓡∂ n) (𝓡∂ n) f x A ↔
      HasFDerivWithinAt (fun y => (f ((𝓡∂ n).symm y)).1) A {y | 0 ≤ y 0} x.1 := by
  rw [← range_modelWithCornersEuclideanHalfSpace n]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

/-- The linear map `A` of `ℝ⁴` (depth, axis, direction of the band, other direction) keeps the
half-space, the axis, and the band beside it, with their directions; the sign of `κ` is that of the
last entry. -/
structure IsAxisFrame (κ : ℝ) (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Prop where
  depth : 0 < A (EuclideanSpace.single 0 1) 0
  axis_depth : A (EuclideanSpace.single 1 1) 0 = 0
  axis : 0 < A (EuclideanSpace.single 1 1) 1
  axis_band : A (EuclideanSpace.single 1 1) 2 = 0
  axis_other : A (EuclideanSpace.single 1 1) 3 = 0
  band_depth : A (EuclideanSpace.single 2 1) 0 = 0
  band : 0 < A (EuclideanSpace.single 2 1) 2
  band_other : A (EuclideanSpace.single 2 1) 3 = 0
  other_depth : A (EuclideanSpace.single 3 1) 0 = 0
  other : 0 < κ * A (EuclideanSpace.single 3 1) 3

/-- A linear map by its columns. -/
theorem apply_eq_sum_columns (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    A v j = v 0 * A (EuclideanSpace.single 0 1) j + v 1 * A (EuclideanSpace.single 1 1) j +
      v 2 * A (EuclideanSpace.single 2 1) j + v 3 * A (EuclideanSpace.single 3 1) j := by
  have hs : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp
  conv_lhs => rw [hs, map_sum]
  simp [Fin.sum_univ_four]

/-- These matrices are triangular, hence invertible. -/
theorem IsAxisFrame.bijective {κ : ℝ}
    {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (h : IsAxisFrame κ A) :
    Bijective A := by
  have hi : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    have hA (j) := (apply_eq_sum_columns A v j).symm.trans
      (congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w j) hv)
    have h0 : v 0 = 0 := by
      have := hA 0
      rw [h.axis_depth, h.band_depth, h.other_depth] at this
      simpa [h.depth.ne'] using this
    have h3 : v 3 = 0 := by
      have := hA 3
      rw [h0, h.axis_other, h.band_other] at this
      simpa [right_ne_zero_of_mul h.other.ne'] using this
    have h2 : v 2 = 0 := by
      have := hA 2
      rw [h0, h3, h.axis_band] at this
      simpa [h.band.ne'] using this
    have h1 : v 1 = 0 := by
      have := hA 1
      rw [h0, h3, h2] at this
      simpa [h.axis.ne'] using this
    ext i
    fin_cases i <;> assumption
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The point of the axis with the coordinate `s`. -/
def axisPoint (s : ℝ) : EuclideanHalfSpace 4 :=
  beside s ⟨0, le_rfl⟩

/-- The points of the axis are the multiples of the second basis vector. -/
theorem val_axisPoint (s : ℝ) : (axisPoint s).1 = s • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [axisPoint, beside]

/-- The differential at a boundary point that goes to a boundary point keeps the half-space. -/
theorem depth_of_hasFDerivWithinAt {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4}
    {x : EuclideanHalfSpace 4} {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hx : x.1 0 = 0) (hfx : (f x).1 0 = 0)
    (hA : HasFDerivWithinAt (fun y => (f ((𝓡∂ 4).symm y)).1) A {y | 0 ≤ y 0} x.1)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : 0 ≤ v 0) : 0 ≤ A v 0 := by
  have h1 : HasFDerivWithinAt (fun y => (f ((𝓡∂ 4).symm y)).1 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp A) {y | 0 ≤ y 0} x.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasFDerivWithinAt x.1 hA
  have h2 : (𝓡∂ 4).symm x.1 = x := (𝓡∂ 4).left_inv x
  have hmin : IsLocalMinOn (fun y => (f ((𝓡∂ 4).symm y)).1 0) {y | 0 ≤ y 0} x.1 := by
    refine Eventually.of_forall fun y => ?_
    change (f ((𝓡∂ 4).symm x.1)).1 0 ≤ _
    rw [h2, hfx]
    exact (f ((𝓡∂ 4).symm y)).2
  refine hmin.hasFDerivWithinAt_nonneg h1 (mem_posTangentConeAt_of_segment_subset ?_)
  refine (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).isLinear
    0).segment_subset hx.ge ?_
  change 0 ≤ x.1 0 + v 0
  rwa [hx, zero_add]

/-- The derivative of a map along a curve in the half-space. -/
theorem hasDerivAt_comp_curve {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4}
    {c : ℝ → EuclideanHalfSpace 4} {s : ℝ} {v : EuclideanSpace ℝ (Fin 4)}
    {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : HasFDerivWithinAt (fun y => (f ((𝓡∂ 4).symm y)).1) A {y | 0 ≤ y 0} (c s).1)
    (hc : HasDerivAt (fun t => (c t).1) v s) (i : Fin 4) :
    HasDerivAt (fun t => (f (c t)).1 i) (A v i) s := by
  have h1 : HasDerivAt (fun t => (f ((𝓡∂ 4).symm (c t).1)).1) (A v) s :=
    HasFDerivWithinAt.comp_hasDerivAt (f := fun t => (c t).1) s hA hc
      (Eventually.of_forall fun t => (c t).2)
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
    h1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact congrArg (fun z => (f z).1 i) ((𝓡∂ 4).left_inv (c t)).symm

/-- The direction of the axis. -/
theorem hasDerivAt_axisPoint (s : ℝ) :
    HasDerivAt (fun t => (axisPoint t).1) (EuclideanSpace.single 1 1) s := by
  simp only [val_axisPoint]
  simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))

/-- The direction of the band. -/
theorem hasDerivAt_besidePoint (s : ℝ) :
    HasDerivAt (fun t => (beside s ⟨!₂[0, t, 0], le_rfl⟩).1) (EuclideanSpace.single 2 1) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const
    (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).const_add (axisPoint s).1
  rw [one_smul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  ext k
  fin_cases k <;> simp [axisPoint, beside]

/-- The differentials, near the origin of the axis, of a germ that keeps the axis and the band. -/
theorem exists_isAxisFrame {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4}
    (hf : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (axisPoint 0)) {σ : ℝ → ℝ}
    (hσ : ∀ᶠ s in 𝓝 0, f (axisPoint s) = axisPoint (σ s)) (hσ' : 0 < deriv σ 0)
    (hd : ∀ᶠ s in 𝓝 0, ∃ m > 0,
      HasDerivAt (fun t => (f (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 2) m 0 ∧
      HasDerivAt (fun t => (f (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 3) 0 0) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧
      ∀ᶠ s in 𝓝 0, IsAxisFrame κ (mfderiv (𝓡∂ 4) (𝓡∂ 4) f (axisPoint s)) := by
  have hax : Continuous axisPoint := besideDiffeomorph.continuous.comp
    (f := fun s : ℝ => (s, (⟨0, le_rfl⟩ : EuclideanHalfSpace 3))) (by fun_prop)
  have hfe : ∀ᶠ s in 𝓝 0, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (axisPoint s) := by
    obtain ⟨Φ, hx, h⟩ := hf
    exact hax.continuousAt.eventually ((Φ.open_source.eventually_mem hx).mono
      fun y hy => ⟨Φ, hy, h⟩)
  let S : Set (EuclideanSpace ℝ (Fin 4)) := {y | 0 ≤ y 0}
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => (f ((𝓡∂ 4).symm y)).1
  let A : ℝ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun s => mfderiv (𝓡∂ 4) (𝓡∂ 4) f (axisPoint s)
  have hA {s} (h : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (axisPoint s)) :
      HasFDerivWithinAt g (A s) S (axisPoint s).1 :=
    (hasMFDerivAt_halfSpace_iff h.contMDiffAt.continuousAt).1
      (h.mdifferentiableAt (by simp)).hasMFDerivAt
  have hS : UniqueDiffOn ℝ S := by
    have h := (𝓡∂ 4).uniqueDiffOn
    rwa [range_modelWithCornersEuclideanHalfSpace 4] at h
  have hAc : ContinuousAt A 0 := by
    have h1 : ContDiffWithinAt ℝ ∞ g S (axisPoint 0).1 := by
      have h := (contMDiffAt_iff.1 hf.contMDiffAt).2
      rw [range_modelWithCornersEuclideanHalfSpace 4] at h
      exact h
    have h2 := (h1.fderivWithin_right (m := 0) hS (by simp) (axisPoint 0).2).continuousWithinAt
    have h3 : Tendsto (fun s => (axisPoint s).1) (𝓝 0) (𝓝[S] (axisPoint 0).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.comp hax).continuousAt,
        Eventually.of_forall fun s => (axisPoint s).2⟩
    have h4 : Tendsto (fun s => fderivWithin ℝ g S (axisPoint s).1) (𝓝 0)
        (𝓝 (fderivWithin ℝ g S (axisPoint 0).1)) := h2.tendsto.comp h3
    rw [(hA hf).fderivWithin (hS _ (axisPoint 0).2)] at h4
    exact h4.congr' (hfe.mono fun s hs => (hA hs).fderivWithin (hS _ (axisPoint s).2))
  have hcol0 (s : ℝ) (hs : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (axisPoint s))
      (h0 : f (axisPoint s) = axisPoint (σ s)) (j : Fin 4) (hj : j ≠ 0) :
      A s (EuclideanSpace.single j 1) 0 = 0 := by
    have h1 := depth_of_hasFDerivWithinAt rfl (by rw [h0]; rfl) (hA hs)
      (v := EuclideanSpace.single j 1) (by simp [hj])
    have h2 := depth_of_hasFDerivWithinAt rfl (by rw [h0]; rfl) (hA hs)
      (v := -EuclideanSpace.single j 1) (by simp [hj])
    rw [map_neg, PiLp.neg_apply] at h2
    linarith
  have hax1 (s : ℝ) (hs : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (axisPoint s))
      (h0 : ∀ᶠ t in 𝓝 s, f (axisPoint t) = axisPoint (σ t)) (i : Fin 4) :
      HasDerivAt (fun t => (axisPoint (σ t)).1 i) (A s (EuclideanSpace.single 1 1) i) s :=
    (hasDerivAt_comp_curve (hA hs) (hasDerivAt_axisPoint s) i).congr_of_eventuallyEq
      (h0.mono fun t ht => congrArg (fun z : EuclideanHalfSpace 4 => z.1 i) ht.symm)
  have hkey : ∀ᶠ s in 𝓝 0, 0 < A s (EuclideanSpace.single 0 1) 0 ∧
      (∀ j ≠ 0, A s (EuclideanSpace.single j 1) 0 = 0) ∧
      A s (EuclideanSpace.single 1 1) 2 = 0 ∧ A s (EuclideanSpace.single 1 1) 3 = 0 ∧
      0 < A s (EuclideanSpace.single 2 1) 2 ∧ A s (EuclideanSpace.single 2 1) 3 = 0 ∧
      A s (EuclideanSpace.single 3 1) 3 ≠ 0 := by
    filter_upwards [hfe, hσ, eventually_eventually_nhds.2 hσ, hd] with s hs h0 h1 h2
    have hb : Surjective (A s) := (hs.bijective_mfderiv (by simp)).2
    have hj := hcol0 s hs h0
    have hz (i : Fin 4) (hi : i ≠ 1) : A s (EuclideanSpace.single 1 1) i = 0 := by
      refine (hax1 s hs h1 i).unique ?_
      simp only [val_axisPoint, PiLp.smul_apply, PiLp.single_apply, hi, if_false, smul_zero]
      exact hasDerivAt_const _ _
    obtain ⟨m, hm, h2, h3⟩ := h2
    have hband (i : Fin 4) {c : ℝ}
        (h : HasDerivAt (fun t => (f (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 i) c 0) :
        A s (EuclideanSpace.single 2 1) i = c := by
      refine (hasDerivAt_comp_curve ?_ (hasDerivAt_besidePoint s) i).unique h
      convert hA hs using 1
      exact congrArg (fun y => (beside s y).1) (Subtype.ext (by simp))
    have h0' : A s (EuclideanSpace.single 0 1) 0 ≠ 0 := by
      obtain ⟨v, hv⟩ := hb (EuclideanSpace.single 0 1)
      have h := apply_eq_sum_columns (A s) v 0
      rw [hv, hj 1 (by simp), hj 2 (by simp), hj 3 (by simp)] at h
      intro h'
      simp [h'] at h
    refine ⟨lt_of_le_of_ne (depth_of_hasFDerivWithinAt rfl (by rw [h0]; rfl) (hA hs) (by simp))
      h0'.symm, hj, hz 2 (by simp), hz 3 (by simp), (hband 2 h2).symm ▸ hm, hband 3 h3, ?_⟩
    obtain ⟨v, hv⟩ := hb (EuclideanSpace.single 3 1)
    have h4 := apply_eq_sum_columns (A s) v 0
    rw [hv, hj 1 (by simp), hj 2 (by simp), hj 3 (by simp)] at h4
    have h5 : v 0 = 0 := by simpa [h0'] using h4
    have h6 := apply_eq_sum_columns (A s) v 3
    rw [hv, h5, hz 3 (by simp), hband 3 h3] at h6
    intro h'
    simp [h'] at h6
  obtain ⟨-, -, -, -, -, -, h3⟩ := hkey.self_of_nhds
  have hc (i j : Fin 4) : ContinuousAt (fun s => A s (EuclideanSpace.single i 1) j) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp
      (hAc.clm_apply continuousAt_const)
  have h1 : A 0 (EuclideanSpace.single 1 1) 1 = deriv σ 0 := by
    have h := hax1 0 hf hσ 1
    simp only [val_axisPoint] at h
    simpa using h.deriv.symm
  have h1' : ∀ᶠ s in 𝓝 0, 0 < A s (EuclideanSpace.single 1 1) 1 :=
    (hc 1 1).eventually_const_lt (hσ'.trans_eq h1.symm)
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ 0 < κ * A 0 (EuclideanSpace.single 3 1) 3 := by
    rcases lt_or_gt_of_ne h3 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hkey, h1', ((hc 3 3).const_mul κ).eventually_const_lt hκ0] with s h hs1 hs3
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := h
  exact ⟨a1, a2 1 (by simp), hs1, a3, a4, a2 2 (by simp), a5, a6, a2 3 (by simp), hs3⟩

/-- The last coordinate multiplied by `κ`. -/
def otherScale (κ : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearMap.id ℝ _ +
    (κ - 1) • (EuclideanSpace.proj (𝕜 := ℝ) 3).smulRight (EuclideanSpace.single 3 1)

/-- The coordinates of the vector whose last coordinate is multiplied by `κ`. -/
theorem otherScale_apply (κ : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    otherScale κ y i = if i = 3 then κ * y 3 else y i := by
  fin_cases i <;> simp [otherScale]
  ring

/-- For a sign `κ` this map keeps the half-space, the axis and the band beside it, with their
directions. -/
theorem isAxisFrame_otherScale {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) : IsAxisFrame κ (otherScale κ) := by
  have h : 0 < κ * κ := by rcases hκ with rfl | rfl <;> norm_num
  constructor <;> simp [otherScale_apply, h]

/-- These matrices form a convex set, which is kept when the axis is stretched. -/
theorem IsAxisFrame.mix {κ : ℝ}
    {A B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hA : IsAxisFrame κ A)
    (hB : IsAxisFrame κ B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {D : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {c : ℝ}
    (hD : ∀ j ≠ 1, D (EuclideanSpace.single j 1) = 0)
    (hc : 0 ≤ D (EuclideanSpace.single 1 1) * c) :
    IsAxisFrame κ (B + (r • (A - B) + D.smulRight (c • EuclideanSpace.single 1 1))) := by
  have hp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < b + r * (a - b) := by
    rcases hr.2.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_nonneg hr.1 ha.le, mul_pos (sub_pos.2 h) hb]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hA
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hB
  constructor
  · simpa [hD] using hp a1 b1
  · simp [a2, b2]
  · have := hp a3 b3
    simp
    linarith
  · simp [a4, b4]
  · simp [a5, b5]
  · simp [a6, b6, hD]
  · simpa [hD] using hp a7 b7
  · simp [a8, b8, hD]
  · simp [a9, b9, hD]
  · have := hp a10 b10
    simp [hD]
    linarith

/-- **A germ along the axis continued.**  A local diffeomorphism `f` at the origin which keeps the
axis and the direction of the band, and does not stretch the axis, agrees near the origin with a map
`F` which is a local diffeomorphism at all points of the axis, keeps the axis and the direction of
the band, and is linear at the distance `r` from the origin. -/
theorem exists_axisMap_of_germ {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4}
    (hf : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f (axisPoint 0)) {σ : ℝ → ℝ}
    (hσ : ∀ᶠ s in 𝓝 0, f (axisPoint s) = axisPoint (σ s) ∧ |σ s| ≤ |s|) (hσ' : 0 < deriv σ 0)
    (hd : ∀ᶠ s in 𝓝 0, ∃ m > 0,
      HasDerivAt (fun t => (f (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 2) m 0 ∧
      HasDerivAt (fun t => (f (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 3) 0 0) {r : ℝ} (hr : 0 < r) :
    ∃ (κ : ℝ) (F : EuclideanHalfSpace 4 → EuclideanHalfSpace 4) (τ : ℝ → ℝ), (κ = 1 ∨ κ = -1) ∧
      (∀ᶠ x in 𝓝 (axisPoint 0), F x = f x) ∧ (∀ x, r ≤ ‖x.1‖ → (F x).1 = otherScale κ x.1) ∧
      (∀ s, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ F (axisPoint s)) ∧
      StrictMono τ ∧ (∀ s, F (axisPoint s) = axisPoint (τ s)) ∧
      ∀ s, ∃ m > 0, HasDerivAt (fun t => (F (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 0) 0 0 ∧
        HasDerivAt (fun t => (F (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 2) m 0 ∧
        HasDerivAt (fun t => (F (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 3) 0 0 := by
  obtain ⟨κ, hκ, hfr⟩ := exists_isAxisFrame hf (hσ.mono fun s h => h.1) hσ' hd
  have hz : (axisPoint 0).1 = 0 := by simp [val_axisPoint]
  obtain ⟨ε, hε, hεr, h1, h2⟩ : ∃ ε > 0, ε ≤ r ∧
      (∀ x : EuclideanHalfSpace 4, ‖x.1‖ < ε → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x) ∧
      ∀ s, |s| < ε → (f (axisPoint s) = axisPoint (σ s) ∧ |σ s| ≤ |s|) ∧
        IsAxisFrame κ (mfderiv (𝓡∂ 4) (𝓡∂ 4) f (axisPoint s)) := by
    obtain ⟨Φ, hx, h⟩ := hf
    have h3 := Φ.open_source.mem_nhds hx
    have hind : IsInducing fun x : EuclideanHalfSpace 4 => x.1 := IsInducing.subtypeVal
    rw [hind.nhds_eq_comap, (nhds_basis_ball.comap _).mem_iff] at h3
    obtain ⟨ε₁, hε₁, h1⟩ := h3
    obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 (hσ.and hfr)
    refine ⟨min r (min ε₁ ε₂), lt_min hr (lt_min hε₁ hε₂), min_le_left _ _, fun x hx => ?_,
      fun s hs => h2 ?_⟩
    · refine ⟨Φ, h1 ?_, h⟩
      rw [mem_preimage, hz, mem_ball_zero_iff]
      exact hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · rw [Real.dist_0_eq_abs]
      exact hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let ρ : EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun y => Real.smoothTransition (2 - ‖y‖ ^ 2 / (ε / 2) ^ 2)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const _))
  have hρ01 (y) : ρ y ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρ1 {y} (hy : ‖y‖ ≤ ε / 2) : ρ y = 1 := Real.smoothTransition.one_of_one_le (by
    have h : ‖y‖ ^ 2 / (ε / 2) ^ 2 ≤ 1 := div_le_one_of_le₀ (by gcongr) (by positivity)
    linarith)
  have hρ0 {y} (hy : 3 / 4 * ε ≤ ‖y‖) : ρ y = 0 := Real.smoothTransition.zero_of_nonpos (by
    have h : 2 ≤ ‖y‖ ^ 2 / (ε / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith)
  let K := otherScale κ
  have hK0 (y) : K y 0 = y 0 := by simp [K, otherScale_apply]
  let F : EuclideanHalfSpace 4 → EuclideanHalfSpace 4 := fun x =>
    ⟨K x.1 + ρ x.1 • ((f x).1 - K x.1), by
      have h3 := mul_nonneg (sub_nonneg.2 (hρ01 x.1).2) x.2
      have h4 := mul_nonneg (hρ01 x.1).1 (f x).2
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hK0]
      linarith⟩
  have hFfar {x : EuclideanHalfSpace 4} (hx : 3 / 4 * ε ≤ ‖x.1‖) : (F x).1 = K x.1 := by
    change K x.1 + ρ x.1 • _ = _
    rw [hρ0 hx, zero_smul, add_zero]
  have hval : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fun x : EuclideanHalfSpace 4 => x.1 :=
    contMDiff_val_halfSpace
  have hFs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ F := by
    refine isSmoothDomain_halfSpace.contMDiff_of_comp fun x => ?_
    have hK : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fun x : EuclideanHalfSpace 4 => K x.1 :=
      K.contDiff.contMDiff.comp hval
    by_cases hx : ‖x.1‖ < ε
    · exact (hK x).add (((hρ.contMDiff.comp hval) x).smul
        (((hval (f x)).comp x (h1 x hx).contMDiffAt).sub (hK x)))
    · refine (hK x).congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ y : EuclideanHalfSpace 4 in 𝓝 x, 3 / 4 * ε < ‖y.1‖ :=
        (hval.continuous.norm.continuousAt).eventually_const_lt (by linarith [not_lt.1 hx])
      exact h3.mono fun y hy => hFfar hy.le
  have hn (s : ℝ) : ‖(axisPoint s).1‖ = |s| := by
    rw [val_axisPoint, norm_smul]
    simp
  have hKa (s : ℝ) : K (axisPoint s).1 = (axisPoint s).1 := by
    ext i
    rw [val_axisPoint]
    fin_cases i <;> simp [K, otherScale_apply]
  have hr4 {y : EuclideanSpace ℝ (Fin 4)} (hy : 0 ≤ y 0) : ((𝓡∂ 4).symm y).1 = y :=
    (𝓡∂ 4).right_inv (by rwa [range_modelWithCornersEuclideanHalfSpace 4])
  have hFS {y : EuclideanSpace ℝ (Fin 4)} (hy : 0 ≤ y 0) : (F ((𝓡∂ 4).symm y)).1 =
      K y + ρ y • ((f ((𝓡∂ 4).symm y)).1 - K y) := by
    change K ((𝓡∂ 4).symm y).1 + ρ ((𝓡∂ 4).symm y).1 • (_ - K ((𝓡∂ 4).symm y).1) = _
    rw [hr4 hy]
  have hkey (s : ℝ) : ∃ A, IsAxisFrame κ A ∧ HasFDerivWithinAt
      (fun y => (F ((𝓡∂ 4).symm y)).1) A {y | 0 ≤ y 0} (axisPoint s).1 := by
    by_cases hs : |s| < ε
    · obtain ⟨⟨h3, h4⟩, h5⟩ := h2 s hs
      have h6 := h1 (axisPoint s) (by rwa [hn])
      have hA := (hasMFDerivAt_halfSpace_iff h6.contMDiffAt.continuousAt).1
        (h6.mdifferentiableAt (by simp)).hasMFDerivAt
      set p := (axisPoint s).1 with hp
      obtain ⟨d, hd0, hρd⟩ : ∃ d : ℝ, d ≤ 0 ∧ HasFDerivAt ρ (d • innerSL ℝ p) p := by
        have h7 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => 2 - ‖y‖ ^ 2 / (ε / 2) ^ 2) _ p :=
          ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.mul_const ((ε / 2) ^ 2)⁻¹).const_sub 2
        have h8 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
          (2 - ‖p‖ ^ 2 / (ε / 2) ^ 2)).hasDerivAt.comp_hasFDerivAt p h7
        refine ⟨deriv Real.smoothTransition (2 - ‖p‖ ^ 2 / (ε / 2) ^ 2) * -(((ε / 2) ^ 2)⁻¹ * 2),
          mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
            (neg_nonpos.2 (by positivity)), h8.congr_fderiv ?_⟩
        ext v
        simp
        ring
      have h9 : (f ((𝓡∂ 4).symm p)).1 - K p = (σ s - s) • EuclideanSpace.single 1 (1 : ℝ) := by
        have h10 : (𝓡∂ 4).symm p = axisPoint s := (𝓡∂ 4).left_inv (axisPoint s)
        rw [h10, h3, hp, hKa, val_axisPoint, val_axisPoint, sub_smul]
      have hpj (j : Fin 4) : (d • innerSL ℝ p) (EuclideanSpace.single j 1) =
          if j = 1 then d * s else 0 := by
        rw [hp, val_axisPoint]
        fin_cases j <;> simp [EuclideanSpace.inner_single_left]
      refine ⟨_, h5.mix (isAxisFrame_otherScale hκ) (hρ01 p) (D := d • innerSL ℝ p) (c := σ s - s)
        (fun j hj => by rw [hpj, if_neg hj]) ?_, ?_⟩
      · rw [hpj, if_pos rfl]
        have h10 : s * σ s ≤ s * s := (le_abs_self _).trans (by
          rw [abs_mul, ← abs_mul_abs_self s]
          exact mul_le_mul_of_nonneg_left h4 (abs_nonneg s))
        nlinarith
      · rw [← h9]
        refine (K.hasFDerivAt.hasFDerivWithinAt.add (hρd.hasFDerivWithinAt.smul
          (hA.sub K.hasFDerivAt.hasFDerivWithinAt))).congr (fun y hy => ?_) ?_
        · exact hFS hy
        · exact hFS (axisPoint s).2
    · refine ⟨K, isAxisFrame_otherScale hκ, K.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
        ?_ (hFfar (x := (𝓡∂ 4).symm (axisPoint s).1) ?_ |>.trans ?_)⟩
      · have h3 : ∀ᶠ y in 𝓝 (axisPoint s).1, 3 / 4 * ε < ‖y‖ :=
          continuous_norm.continuousAt.eventually_const_lt
            ((by linarith [not_lt.1 hs] : _ < |s|).trans_eq (hn s).symm)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with y hy hy2
        rw [hFS hy, hρ0 hy2.le, zero_smul, add_zero]
      · rw [hr4 (axisPoint s).2, hn]
        linarith [not_lt.1 hs]
      · rw [hr4 (axisPoint s).2]
  have hex (s : ℝ) : ∃ t, F (axisPoint s) = axisPoint t := by
    by_cases hs : |s| < ε
    · refine ⟨s + ρ (axisPoint s).1 * (σ s - s), Subtype.ext ?_⟩
      change K _ + ρ _ • (_ - K _) = _
      rw [hKa, (h2 s hs).1.1]
      simp only [val_axisPoint, ← sub_smul, smul_smul, ← add_smul]
    · refine ⟨s, Subtype.ext ?_⟩
      rw [hFfar (by rw [hn]; linarith [not_lt.1 hs]), hKa]
  choose τ hτ using hex
  refine ⟨κ, F, τ, hκ, ?_, fun x hx => hFfar (by linarith), fun s => ?_,
    strictMono_of_deriv_pos fun s => ?_, hτ, fun s => ?_⟩
  · have h3 : ∀ᶠ x : EuclideanHalfSpace 4 in 𝓝 (axisPoint 0), ‖x.1‖ < ε / 2 :=
      hval.continuous.norm.continuousAt.eventually_lt_const (by
        change ‖(axisPoint 0).1‖ < _
        rw [hz, norm_zero]
        positivity)
    filter_upwards [h3] with x hx
    refine Subtype.ext ?_
    change K _ + ρ _ • (_ - K _) = _
    rw [hρ1 hx.le, one_smul, add_sub_cancel]
  · obtain ⟨A, hA, hA'⟩ := hkey s
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hFs ?_ ?_
    · rw [((hasMFDerivAt_halfSpace_iff hFs.continuous.continuousAt).2 hA').mfderiv]
      exact hA.bijective
    · refine Eventually.of_forall fun y hy => ?_
      by_cases h3 : ‖y.1‖ < ε
      · have h4 := ((h1 y h3).isBoundaryPoint_iff (by simp)).1 hy
        rw [Manifold.HalfSpace.mem_boundary_iff] at hy ⊢
        have h5 : (f y).1 0 = 0 := Manifold.HalfSpace.mem_boundary_iff.1 h4
        simp [F, hK0, hy, h5]
      · rw [Manifold.HalfSpace.mem_boundary_iff] at hy ⊢
        rw [hFfar (by linarith), hK0, hy]
  · obtain ⟨A, hA, hA'⟩ := hkey s
    have h3 : HasDerivAt τ (A (EuclideanSpace.single 1 1) 1) s :=
      (hasDerivAt_comp_curve hA' (hasDerivAt_axisPoint s) 1).congr_of_eventuallyEq
        (Eventually.of_forall fun t =>
          congrArg (fun z : EuclideanHalfSpace 4 => z.1 1) (hτ t).symm)
    rw [h3.deriv]
    exact hA.axis
  · obtain ⟨A, hA, hA'⟩ := hkey s
    have h3 (i : Fin 4) : HasDerivAt (fun t => (F (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 i)
        (A (EuclideanSpace.single 2 1) i) 0 := by
      refine hasDerivAt_comp_curve ?_ (hasDerivAt_besidePoint s) i
      convert hA' using 1
      exact congrArg (fun y => (beside s y).1) (Subtype.ext (by simp))
    exact ⟨_, hA.band, (h3 0).congr_deriv hA.band_depth, h3 2, (h3 3).congr_deriv hA.band_other⟩

end FurtherNotions.RelativeHandlebody

end
