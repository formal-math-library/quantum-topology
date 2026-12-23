/-
A periodic collar of the boundary as a map of the half space, and its cutoff.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# A periodic collar as a map of the half space

A collar `c` of the boundary, periodic with period `1` in the first two variables, is read as a
map of the half space, flattened above height `1 / 2`.

* `Gauge.collarMap c`: this map, a local diffeomorphism below height `1 / 2`.
* `Gauge.exists_collarCutoff`: a smooth function on the manifold which is `1` near the boundary
  and is the function `Gauge.collarCutoff` of the height in the collar.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

/-- The identity up to `1 / 2`, flattened to zero from `3 / 4` on. -/
def collarHeight (s : ℝ) : ℝ := s * Real.smoothTransition (3 - 4 * s)

/-- A function of the height which is `1` up to `1 / 6` and `0` from `1 / 4` on. -/
def collarCutoff (s : ℝ) : ℝ := Real.smoothTransition (3 - 12 * s)

/-- The point of the collar given by a point of the half space. -/
def collarPoint (z : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × Icc (0 : ℝ) 1 :=
  ((z 1, z 2), projIcc 0 1 zero_le_one (collarHeight (z 0)))

/-- A collar, as a map of the half space. -/
def collarMap {M : Type*} (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) (z : EuclideanSpace ℝ (Fin 3)) : M :=
  c (collarPoint z)

/-- The height is not changed up to `1 / 2`. -/
theorem collarHeight_eq {s : ℝ} (hs : s ≤ 1 / 2) : collarHeight s = s := by
  rw [collarHeight, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The flattened height lies in `[0, 1]`. -/
theorem collarHeight_mem {s : ℝ} (hs : 0 ≤ s) : collarHeight s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg hs (Real.smoothTransition.nonneg _), ?_⟩
  rcases le_or_gt 1 s with h | h
  · rw [collarHeight, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    exact zero_le_one
  · exact (mul_le_of_le_one_right hs (Real.smoothTransition.le_one _)).trans h.le

/-- The flattened height is smooth. -/
theorem contDiff_collarHeight : ContDiff ℝ ∞ collarHeight :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul contDiff_id)))

/-- The cutoff is smooth. -/
theorem contDiff_collarCutoff : ContDiff ℝ ∞ collarCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The cutoff is `1` up to `1 / 6`. -/
theorem collarCutoff_eq_one {s : ℝ} (hs : s ≤ 1 / 6) : collarCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff vanishes from `1 / 4` on. -/
theorem collarCutoff_eq_zero {s : ℝ} (hs : 1 / 4 ≤ s) : collarCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The height of a collar point below `1 / 2`. -/
theorem collarPoint_snd {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ z 0) (h : z 0 ≤ 1 / 2) :
    ((collarPoint z).2 : ℝ) = z 0 := by
  show ((projIcc 0 1 zero_le_one (collarHeight (z 0)) : Icc (0 : ℝ) 1) : ℝ) = z 0
  rw [collarHeight_eq h, projIcc_of_mem zero_le_one ⟨h0, by linarith⟩]

/-- The collar point is smooth on the half space. -/
theorem contMDiffOn_collarPoint :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) ∞ collarPoint
      (range (𝓡∂ 3)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => ((z 1, z 2) : ℝ × ℝ) := by fun_prop
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      fun z : EuclideanSpace ℝ (Fin 3) => collarHeight (z 0) :=
    (contDiff_collarHeight.comp (by fun_prop)).contMDiff
  refine h1.contMDiff.contMDiffOn.prodMk (contMDiffOn_projIcc.comp h2.contMDiffOn ?_)
  intro z hz
  rw [range_modelWithCornersEuclideanHalfSpace] at hz
  exact collarHeight_mem hz

/-- The differential of the collar point below height `1 / 2`: it keeps the two horizontal
coordinates, and it is injective. -/
theorem mfderivWithin_collarPoint {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ z 0)
    (h : z 0 < 1 / 2) (w : EuclideanSpace ℝ (Fin 3)) :
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) collarPoint
        (range (𝓡∂ 3)) z w).1 = (w 1, w 2) ∧
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) collarPoint
        (range (𝓡∂ 3)) z w = 0 → w = 0) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set s := range (𝓡∂ 3) with hs
  have hzs : z ∈ s := by
    rw [hs, range_modelWithCornersEuclideanHalfSpace]
    exact h0
  set P := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) collarPoint
    s z
  have hP : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1))
      collarPoint s z P :=
    ((contMDiffOn_collarPoint z hzs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ s z := (𝓡∂ 3).uniqueDiffOn z hzs
  have hfst := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((hasMFDerivAt_fst (collarPoint z)).comp_hasMFDerivWithinAt z hP)
  set L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))
  have e1 : ∀ v, (P v).1 = L₁ v := fun v => by
    have hL : HasFDerivWithinAt (Prod.fst ∘ collarPoint) L₁ s z := L₁.hasFDerivWithinAt
    obtain ⟨A, hA, hA'⟩ : ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ,
        (∀ v, A v = (P v).1) ∧ HasFDerivWithinAt (Prod.fst ∘ collarPoint) A s z :=
      ⟨_, fun _ => rfl, hfst⟩
    exact (hA v).symm.trans (DFunLike.congr_fun (hu.eq hA' hL) v)
  have hval := ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)
    (collarPoint z).2).mdifferentiableAt (by simp)).hasMFDerivAt
  have hsnd := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((hval.comp (collarPoint z) (hasMFDerivAt_snd (collarPoint z))).comp_hasMFDerivWithinAt z hP)
  have hlin : HasFDerivWithinAt (((fun t : Icc (0 : ℝ) 1 => (t : ℝ)) ∘ Prod.snd) ∘ collarPoint)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) s z := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivWithinAt.congr_of_eventuallyEq ?_
      (collarPoint_snd h0 h.le)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).mem_nhds h)]
      with y hy hy'
    rw [hs, range_modelWithCornersEuclideanHalfSpace] at hy
    exact collarPoint_snd hy (le_of_lt hy')
  refine ⟨e1 w, fun hw => ?_⟩
  obtain ⟨B, hB, hB'⟩ : ∃ B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      (∀ v, P v = 0 → B v = 0) ∧
        HasFDerivWithinAt (((fun t : Icc (0 : ℝ) 1 => (t : ℝ)) ∘ Prod.snd) ∘ collarPoint) B s z :=
    ⟨_, fun v hv => by
      show mfderiv _ _ _ _ (P v).2 = (0 : ℝ)
      rw [hv]
      exact map_zero _, hsnd⟩
  have h2 : ((w 1, w 2) : ℝ × ℝ) = 0 := by
    have := e1 w
    rw [hw] at this
    exact this.symm
  have h3 : w 0 = 0 := by
    have := hB w hw
    rw [hu.eq hB' hlin] at this
    exact this
  rw [Prod.mk_eq_zero] at h2
  ext i
  fin_cases i
  exacts [h3, h2.1, h2.2]

section Periodic

variable {M : Type*} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}

/-- The collar map at a point of small height. -/
theorem collarMap_eq_of_snd_eq {z : EuclideanSpace ℝ (Fin 3)} {t : Icc (0 : ℝ) 1}
    (hz : z 0 = t) (ht : (t : ℝ) ≤ 1 / 2) : collarMap c z = c ((z 1, z 2), t) := by
  refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
  rw [collarPoint_snd (hz ▸ t.2.1) (hz ▸ ht), hz]

variable (hcp : ∀ p q : (ℝ × ℝ) × Icc (0 : ℝ) 1, c p = c q ↔
      p.2 = q.2 ∧ (∃ k : ℤ, p.1.1 - q.1.1 = k) ∧ ∃ k : ℤ, p.1.2 - q.1.2 = k)

include hcp

/-- Points with the same image under the collar map. -/
theorem collarMap_eq_collarMap {z z' : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ z 0)
    (h : z 0 ≤ 1 / 2) (h0' : 0 ≤ z' 0) (h' : z' 0 ≤ 1 / 2)
    (he : collarMap c z = collarMap c z') :
    z 0 = z' 0 ∧ (∃ k : ℤ, z 1 - z' 1 = k) ∧ ∃ k : ℤ, z 2 - z' 2 = k := by
  obtain ⟨e, h1, h2⟩ := (hcp _ _).1 he
  exact ⟨by rw [← collarPoint_snd h0 h, ← collarPoint_snd h0' h', e], h1, h2⟩

/-- Every point of the lower half of the collar is the image of a point of the unit square. -/
theorem exists_collarMap_eq (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) (hp : (p.2 : ℝ) ≤ 1 / 2) :
    ∃ z : EuclideanSpace ℝ (Fin 3), z 0 = p.2 ∧ z 1 ∈ Ico (0 : ℝ) 1 ∧ z 2 ∈ Ico (0 : ℝ) 1 ∧
      collarMap c z = c p := by
  refine ⟨WithLp.toLp 2 ![(p.2 : ℝ), Int.fract p.1.1, Int.fract p.1.2], rfl,
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  rw [collarMap_eq_of_snd_eq (t := p.2) rfl hp]
  refine (hcp _ _).2 ⟨rfl, ⟨-⌊p.1.1⌋, ?_⟩, ⟨-⌊p.1.2⌋, ?_⟩⟩
  · show Int.fract p.1.1 - p.1.1 = _
    push_cast
    exact Int.fract_sub_self _
  · show Int.fract p.1.2 - p.1.2 = _
    push_cast
    exact Int.fract_sub_self _

end Periodic

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The collar map is smooth on the half space. -/
theorem contMDiffOn_collarMap (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ (collarMap c) (range (𝓡∂ 3)) :=
  hc.comp_contMDiffOn contMDiffOn_collarPoint

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential of the collar map is that of the collar after that of the collar point. -/
theorem mfderivWithin_collarMap (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c)
    {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ z 0) :
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) (range (𝓡∂ 3)) z =
      (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c (collarPoint z)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) collarPoint
          (range (𝓡∂ 3)) z) := by
  have hzs : z ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact h0
  exact (((hc _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z
    ((contMDiffOn_collarPoint z hzs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      ).mfderivWithin ((𝓡∂ 3).uniqueDiffOn z hzs).uniqueMDiffWithinAt

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The collar map is smooth as a map of the half space. -/
theorem contMDiff_collarMap_model (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (collarMap c ∘ (𝓡∂ 3)) :=
  (contMDiffOn_collarMap hc).comp_contMDiff (𝓡∂ 3).contMDiff fun u => mem_range_self u

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential of the collar map on the half space. -/
theorem mfderiv_collarMap_model (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c)
    (u : EuclideanHalfSpace 3) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (collarMap c ∘ (𝓡∂ 3)) u w =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) (range (𝓡∂ 3))
        ((𝓡∂ 3) u) w := by
  have h1 : HasMFDerivWithinAt (𝓡∂ 3) (𝓡∂ 3) (collarMap c ∘ (𝓡∂ 3)) univ u
      ((mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) (range (𝓡∂ 3))
        ((𝓡∂ 3) u)).comp (ContinuousLinearMap.id ℝ _)) :=
    ((contMDiffOn_collarMap hc _ (mem_range_self u)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp u (𝓡∂ 3).hasMFDerivAt.hasMFDerivWithinAt
      fun y _ => mem_range_self y
  exact DFunLike.congr_fun (hasMFDerivWithinAt_univ.1 h1).mfderiv w

section

variable (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c)
  (hcd : ∀ p, Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c p))

include hc hcd

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential of the collar map is bijective below height `1 / 2`. -/
theorem bijective_mfderivWithin_collarMap {z : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ z 0)
    (h : z 0 < 1 / 2) :
    Function.Bijective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c)
      (range (𝓡∂ 3)) z) := by
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) (collarMap c) (range (𝓡∂ 3)) z with hL
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    rw [hL, mfderivWithin_collarMap hc h0] at hw
    exact (mfderivWithin_collarPoint h0 h w).2 (hcd (collarPoint z) (hw.trans (map_zero _).symm))
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The same on the half space. -/
theorem bijective_mfderiv_collarMap_model {u : EuclideanHalfSpace 3}
    (h : ((𝓡∂ 3) u) 0 < 1 / 2) :
    Function.Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (collarMap c ∘ (𝓡∂ 3)) u) := by
  have h0 : 0 ≤ ((𝓡∂ 3) u) 0 := u.2
  have e := funext (mfderiv_collarMap_model hc u)
  exact e ▸ bijective_mfderivWithin_collarMap hc hcd h0 h

end

section

variable (hcp : ∀ p q : (ℝ × ℝ) × Icc (0 : ℝ) 1, c p = c q ↔
      p.2 = q.2 ∧ (∃ k : ℤ, p.1.1 - q.1.1 = k) ∧ ∃ k : ℤ, p.1.2 - q.1.2 = k)

include hcp

variable (hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c)
  (hcd : ∀ p, Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) c p))
  (hcb : ((𝓡∂ 3).boundary M) = c '' {p | (p.2 : ℝ) = 0})

include hc hcd hcb

omit [T2Space M] [CompactSpace M] hcp in
/-- The collar map is a local diffeomorphism of the half space below height `1 / 2`. -/
theorem isLocalDiffeomorphAt_collarMap {u : EuclideanHalfSpace 3}
    (h : ((𝓡∂ 3) u) 0 < 1 / 2) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (collarMap c ∘ (𝓡∂ 3)) u := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary (contMDiff_collarMap_model hc)
    (bijective_mfderiv_collarMap_model hc hcd h) (Eventually.of_forall fun y hy => ?_)
  have hy0 : ((𝓡∂ 3) y) 0 = 0 := (mem_boundary_euclideanHalfSpace_iff y).1 hy
  rw [hcb]
  refine ⟨collarPoint ((𝓡∂ 3) y), ?_, rfl⟩
  show ((collarPoint ((𝓡∂ 3) y)).2 : ℝ) = 0
  rw [collarPoint_snd hy0.ge (by rw [hy0]; norm_num), hy0]

omit [CompactSpace M] in
/-- A smooth function which is `1` near the boundary, is the cutoff of the height in the lower
half of the collar, and vanishes outside the lowest quarter of the collar. -/
theorem exists_collarCutoff :
    ∃ χ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x ∈ (𝓡∂ 3).boundary M, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      (∀ z : EuclideanSpace ℝ (Fin 3), 0 ≤ z 0 → z 0 < 1 / 2 →
        χ (collarMap c z) = collarCutoff (z 0)) ∧
      ∃ K : Set M, IsClosed K ∧ (∀ x ∉ K, χ x = 0) ∧
        ∀ x ∈ K, ∃ z : EuclideanSpace ℝ (Fin 3), 0 ≤ z 0 ∧ z 0 ≤ 1 / 4 ∧ z 1 ∈ Ico (0 : ℝ) 1 ∧
          z 2 ∈ Ico (0 : ℝ) 1 ∧ collarMap c z = x := by
  classical
  set χ : M → ℝ := fun x =>
    if h : ∃ z : EuclideanSpace ℝ (Fin 3), (0 ≤ z 0 ∧ z 0 < 1 / 2) ∧ collarMap c z = x
    then collarCutoff (h.choose 0) else 0 with hχdef
  have hχ : ∀ z : EuclideanSpace ℝ (Fin 3), 0 ≤ z 0 → z 0 < 1 / 2 →
      χ (collarMap c z) = collarCutoff (z 0) := by
    intro z h0 h
    have hex : ∃ y : EuclideanSpace ℝ (Fin 3), (0 ≤ y 0 ∧ y 0 < 1 / 2) ∧
        collarMap c y = collarMap c z := ⟨z, ⟨h0, h⟩, rfl⟩
    simp only [hχdef, dif_pos hex]
    obtain ⟨⟨a, b⟩, e⟩ := hex.choose_spec
    rw [(collarMap_eq_collarMap hcp a b.le h0 h.le e).1]
  set S : Set ((ℝ × ℝ) × Icc (0 : ℝ) 1) :=
    (Icc 0 1 ×ˢ Icc 0 1) ×ˢ {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 4}
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).prod
      (isClosed_le continuous_subtype_val continuous_const).isCompact
  set K : Set M := c '' S
  have hK : IsClosed K := (hS.image hc.continuous).isClosed
  have hKz : ∀ x ∈ K, ∃ z : EuclideanSpace ℝ (Fin 3), 0 ≤ z 0 ∧ z 0 ≤ 1 / 4 ∧
      z 1 ∈ Ico (0 : ℝ) 1 ∧ z 2 ∈ Ico (0 : ℝ) 1 ∧ collarMap c z = x := by
    rintro _ ⟨p, hp, rfl⟩
    have hp4 : (p.2 : ℝ) ≤ 1 / 4 := hp.2
    obtain ⟨z, hz0, hz1, hz2, hz⟩ := exists_collarMap_eq hcp p (hp4.trans (by norm_num))
    exact ⟨z, hz0 ▸ p.2.2.1, hz0 ▸ hp4, hz1, hz2, hz⟩
  have hzero : ∀ x ∉ K, χ x = 0 := by
    intro x hx
    by_cases hex : ∃ z : EuclideanSpace ℝ (Fin 3), (0 ≤ z 0 ∧ z 0 < 1 / 2) ∧ collarMap c z = x
    · obtain ⟨z, ⟨h0, h⟩, rfl⟩ := hex
      rw [hχ z h0 h]
      refine collarCutoff_eq_zero (le_of_not_gt fun h4 => hx ?_)
      obtain ⟨y, hy0, hy1, hy2, hy⟩ :=
        exists_collarMap_eq hcp (collarPoint z) (by rw [collarPoint_snd h0 h.le]; linarith)
      rw [collarPoint_snd h0 h.le] at hy0
      refine ⟨((y 1, y 2), (collarPoint z).2), ⟨⟨Ico_subset_Icc_self hy1, Ico_subset_Icc_self hy2⟩,
        show ((collarPoint z).2 : ℝ) ≤ 1 / 4 by rw [collarPoint_snd h0 h.le]; exact h4.le⟩, ?_⟩
      refine ((collarMap_eq_of_snd_eq (c := c) (z := y) (t := (collarPoint z).2)
        (by rw [hy0, collarPoint_snd h0 h.le])
        (by rw [collarPoint_snd h0 h.le]; linarith)).symm.trans hy).trans rfl
    · simp only [hχdef, dif_neg hex]
  -- the cutoff near the image of a point of the half space
  have hnhds : ∀ u : EuclideanHalfSpace 3, ((𝓡∂ 3) u) 0 < 1 / 2 →
      ∃ ψ : M → EuclideanHalfSpace 3, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ ψ (collarMap c ((𝓡∂ 3) u)) ∧
        ψ (collarMap c ((𝓡∂ 3) u)) = u ∧
        χ =ᶠ[𝓝 (collarMap c ((𝓡∂ 3) u))] fun y => collarCutoff (((𝓡∂ 3) (ψ y)) 0) := by
    intro u hu
    obtain ⟨Φ, huΦ, hΦ⟩ := isLocalDiffeomorphAt_collarMap hc hcd hcb hu
    have hx : collarMap c ((𝓡∂ 3) u) = Φ u := hΦ huΦ
    have hxt : collarMap c ((𝓡∂ 3) u) ∈ Φ.target := hx ▸ Φ.map_source huΦ
    refine ⟨Φ.invFun, (Φ.contMDiffOn_invFun _ hxt).contMDiffAt (Φ.open_target.mem_nhds hxt),
      by rw [hx]; exact Φ.left_inv huΦ, ?_⟩
    have hcont : ContinuousAt (fun y => ((𝓡∂ 3) (Φ.invFun y)) 0) (collarMap c ((𝓡∂ 3) u)) := by
      have h1 : ContinuousAt Φ.invFun (collarMap c ((𝓡∂ 3) u)) :=
        ((Φ.contMDiffOn_invFun _ hxt).contMDiffAt (Φ.open_target.mem_nhds hxt)).continuousAt
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
        (𝓡∂ 3).continuous).continuousAt.comp h1
    have hlt : ((𝓡∂ 3) (Φ.invFun (collarMap c ((𝓡∂ 3) u)))) 0 < 1 / 2 := by
      rw [hx]
      show ((𝓡∂ 3) (Φ.toPartialEquiv.symm (Φ.toPartialEquiv u))) 0 < 1 / 2
      rw [Φ.left_inv huΦ]
      exact hu
    filter_upwards [Φ.open_target.mem_nhds hxt, hcont.preimage_mem_nhds (Iio_mem_nhds hlt)]
      with y hy hy'
    have hsrc : Φ.invFun y ∈ Φ.source := Φ.map_target hy
    have hy'' : collarMap c ((𝓡∂ 3) (Φ.invFun y)) = y :=
      (hΦ hsrc).trans (Φ.right_inv hy)
    conv_lhs => rw [← hy'']
    exact hχ _ (Φ.invFun y).2 hy'
  have hproj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      fun u : EuclideanHalfSpace 3 => collarCutoff (((𝓡∂ 3) u) 0) :=
    (contDiff_collarCutoff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contMDiff.comp
      (𝓡∂ 3).contMDiff
  refine ⟨χ, fun x => ?_, fun x hx => ?_, hχ, K, hK, hzero, hKz⟩
  · by_cases hxK : x ∈ K
    · obtain ⟨z, h0, h4, -, -, rfl⟩ := hKz x hxK
      obtain ⟨ψ, hψ, -, hev⟩ := hnhds ⟨z, h0⟩ (show z 0 < 1 / 2 by linarith)
      exact ((hproj _).comp _ hψ).congr_of_eventuallyEq hev
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) hzero)
  · rw [hcb] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hp0 : (p.2 : ℝ) = 0 := hp
    obtain ⟨z, hz0, -, -, hz⟩ := exists_collarMap_eq hcp p (by rw [hp0]; norm_num)
    rw [← hz]
    obtain ⟨ψ, hψ, hψu, hev⟩ := hnhds ⟨z, by rw [hz0, hp0]⟩
      (show z 0 < 1 / 2 by rw [hz0, hp0]; norm_num)
    have hcont : ContinuousAt (fun y => ((𝓡∂ 3) (ψ y)) 0) (collarMap c z) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
        (𝓡∂ 3).continuous).continuousAt.comp hψ.continuousAt
    have hlt : ((𝓡∂ 3) (ψ (collarMap c z))) 0 < 1 / 6 := by
      have : ψ (collarMap c z) = ⟨z, by rw [hz0, hp0]⟩ := hψu
      rw [this]
      show z 0 < 1 / 6
      rw [hz0, hp0]
      norm_num
    filter_upwards [hev, hcont.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy hy'
    rw [hy]
    exact collarCutoff_eq_one (le_of_lt hy')

end

end Gauge
