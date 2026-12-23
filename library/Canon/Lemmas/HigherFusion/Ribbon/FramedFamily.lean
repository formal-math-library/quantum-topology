import Canon.Lemmas.HigherFusion.Ribbon.CurveFamily
import Canon.Lemmas.HigherFusion.Ribbon.SmoothFrame
import Canon.Tangle.FramedIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A family of normally framed curves in a box gives a smooth family of framed tangles

Over the interval `[0, 1]` of parameters the part in the box of a family of oriented curves with a
continuous normal field is the image of a smooth family of parametrised framed tangles: the
curves run forward, and the smooth framing is joined to the given field by straight segments of
nowhere tangent fields.  So the members over `0` and over `1` are isotopic with free ends.

## Main results

* `HigherFusion.Ribbon.exists_framedTangle_family`: the smooth family of framed tangles.
-/

open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

/-- Euclidean space of dimension three, with coordinates `x`, `y` and height. -/
abbrev EuclideanThree : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a point, as a point of the space of the boxes of tangles. -/
def toBox : EuclideanThree ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp
      right_inv := fun p => by simp
      map_add' := fun x y => by simp
      map_smul' := fun t x => by simp }

/-- The height coordinate. -/
def height : EuclideanThree →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (toBox : EuclideanThree →L[ℝ] ℝ × ℝ × ℝ)

/-- The framing vector at the ends of a framed tangle. -/
def endVector : EuclideanThree :=
  toBox.symm (0, -1, 0)

/-- Coordinates of a point with height. -/
theorem toBox_snd_snd (x : EuclideanThree) : (toBox x).2.2 = height x :=
  rfl

/-- The end vector read in the box. -/
theorem toBox_endVector : toBox endVector = (0, -1, 0) :=
  toBox.apply_symm_apply _

/-- The family lies in the box of width `W` and height `H`, and crosses its faces on the middle
lines. -/
structure IsBoxFamily (M : Set (EuclideanThree × ℝ)) (W H c d : ℝ) : Prop
    extends IsCurveFamily M height 0 H c d where
  width_pos : 0 < W
  inside : ∀ y ∈ M, height y.1 ∈ Icc 0 H →
    (toBox y.1).1 ∈ Ioo 0 W ∧ (toBox y.1).2.1 ∈ Ioo (-1 : ℝ) 1
  on_line : ∀ y ∈ M, height y.1 = 0 ∨ height y.1 = H → (toBox y.1).2.1 = 0

/-- A normal field of a family with tangent field `v`, with the standard value on the faces. -/
structure IsFramingField (M : Set (EuclideanThree × ℝ)) (H : ℝ)
    (v ν : EuclideanThree × ℝ → EuclideanThree) : Prop where
  continuousOn : ContinuousOn ν M
  normal : ∀ y ∈ M, height y.1 ∈ Icc 0 H → ∀ t : ℝ, ν y ≠ t • v y
  at_faces : ∀ y ∈ M, height y.1 = 0 ∨ height y.1 = H → ν y = endVector

/-- The framed tangle `T` presents the part in the box `[0, W] × [-1, 1] × [0, H]` of the oriented
curve `S` with tangent field `v` and normal field `ν`. -/
structure IsPresentation {m n : ℕ} (T : FramedTangleB m n) (S : Set EuclideanThree) (W H : ℝ)
    (v ν : EuclideanThree → EuclideanThree) : Prop where
  width_eq : T.width = W
  height_eq : T.height = H
  carrier_eq : T.carrier = toBox '' (S ∩ height ⁻¹' Icc 0 H)
  arc_forward : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < ⟪toBox.symm (deriv (T.arc i) t),
    v (toBox.symm (T.arc i t))⟫
  circle_forward : ∀ j t, 0 < ⟪toBox.symm (deriv (T.circle j) t),
    v (toBox.symm (T.circle j t))⟫
  arc_frame : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ segment ℝ (toBox (ν (toBox.symm (T.arc i t))))
    (T.arcFrame i t), ∀ r : ℝ, u ≠ r • deriv (T.arc i) t
  circle_frame : ∀ j t, ∀ u ∈ segment ℝ (toBox (ν (toBox.symm (T.circle j t))))
    (T.circleFrame j t), ∀ r : ℝ, u ≠ r • deriv (T.circle j) t

/-- The image of a slab parametrisation read in the box is a parametrised tangle. -/
def tangleOfParam {S : Set EuclideanThree} {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    {v : EuclideanThree → EuclideanThree} {m n : ℕ} {arc : Fin m → ℝ → EuclideanThree}
    {circle : Fin n → ℝ → EuclideanThree} (P : IsSlabParam S height 0 H v arc circle)
    (hin : ∀ x ∈ S, height x ∈ Icc 0 H →
      (toBox x).1 ∈ Ioo 0 W ∧ (toBox x).2.1 ∈ Ioo (-1 : ℝ) 1)
    (hline : ∀ x ∈ S, height x = 0 ∨ height x = H → (toBox x).2.1 = 0) : TangleB m n where
  width := W
  height := H
  width_pos := hW
  height_pos := hH
  arc i t := toBox (arc i t)
  circle j t := toBox (circle j t)
  arc_contDiff i := toBox.contDiff.comp (P.arc_contDiff i)
  circle_contDiff j := toBox.contDiff.comp (P.circle_contDiff j)
  circle_periodic j t := congrArg toBox (P.circle_periodic j t)
  arc_deriv_ne_zero i t ht h0 := by
    have hd : deriv (fun t => toBox (arc i t)) t = toBox (deriv (arc i) t) :=
      (toBox.hasFDerivAt.comp_hasDerivAt t
        ((P.arc_contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    have h1 : deriv (arc i) t = 0 := toBox.injective (by rw [map_zero, ← hd]; exact h0)
    simpa [h1] using P.arc_forward i t ht
  circle_deriv_ne_zero j t h0 := by
    have hd : deriv (fun t => toBox (circle j t)) t = toBox (deriv (circle j) t) :=
      (toBox.hasFDerivAt.comp_hasDerivAt t
        ((P.circle_contDiff j).differentiable (by simp) t).hasDerivAt).deriv
    have h1 : deriv (circle j) t = 0 := toBox.injective (by rw [map_zero, ← hd]; exact h0)
    simpa [h1] using P.circle_forward j t
  arc_injective i i' t ht t' ht' e := P.arc_injective i i' t ht t' ht' (toBox.injective e)
  circle_injective j j' t ht t' ht' e := P.circle_injective j j' t ht t' ht' (toBox.injective e)
  arc_ne_circle i j t ht t' e := P.arc_ne_circle i j t ht t' (toBox.injective e)
  arc_mem_openBox i t ht := by
    have hh := P.arc_inside i t ht
    obtain ⟨hx, hy⟩ := hin _ (P.arc_mem i t) (Ioo_subset_Icc_self hh)
    exact ⟨hx.1, hx.2, hy.1, hy.2, hh.1, hh.2⟩
  circle_mem_openBox j t := by
    have hh := P.circle_inside j t
    have hm : circle j t ∈ S :=
      ((Set.ext_iff.1 P.union_eq _).1 (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1
    obtain ⟨hx, hy⟩ := hin _ hm (Ioo_subset_Icc_self hh)
    exact ⟨hx.1, hx.2, hy.1, hy.2, hh.1, hh.2⟩
  arc_zero_mem i := by
    have hh := P.arc_zero i
    have hI : height (arc i 0) ∈ Icc 0 H := by
      rcases hh with h | h <;> rw [h] <;> constructor <;> linarith
    obtain ⟨hx, -⟩ := hin _ (P.arc_mem i 0) hI
    exact ⟨hx.1, hx.2, hline _ (P.arc_mem i 0) hh, hh⟩
  arc_one_mem i := by
    have hh := P.arc_one i
    have hI : height (arc i 1) ∈ Icc 0 H := by
      rcases hh with h | h <;> rw [h] <;> constructor <;> linarith
    obtain ⟨hx, -⟩ := hin _ (P.arc_mem i 1) hI
    exact ⟨hx.1, hx.2, hline _ (P.arc_mem i 1) hh, hh⟩

variable {M : Set (EuclideanThree × ℝ)} {W H c d : ℝ}
  {v ν : EuclideanThree × ℝ → EuclideanThree}

/-- The velocity of a member of a smooth family. -/
theorem deriv_slice {A : ℝ × ℝ → EuclideanThree} (hA : ContDiff ℝ ∞ A) (s t : ℝ) :
    deriv (fun u => A (s, u)) t = fderiv ℝ A (s, t) (0, 1) :=
  ((hA.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv

/-- A vector that is not a multiple of `x` is, read in the box, not a multiple of `toBox x`. -/
theorem toBox_ne_smul {u : ℝ × ℝ × ℝ} {x : EuclideanThree} {r : ℝ}
    (h : toBox.symm u ≠ r • x) : u ≠ r • toBox x := fun e => h <| by
  rw [e, map_smul, toBox.symm_apply_apply]

/-- **Families of framed tangles.**  The part in the box of a family of oriented normally framed
curves is presented over `[0, 1]` by a smooth family of framed tangles. -/
theorem exists_framedTangle_family (hM : IsBoxFamily M W H c d) (hv : IsFibreField M v)
    (hν : IsFramingField M H v ν) :
    ∃ (m n : ℕ) (F : ℝ → FramedTangleB m n), FramedTangleB.IsSmoothFamily F ∧
      ∀ s, IsPresentation (F s) (slice M (Real.smoothTransition s)) W H
        (fun x => v (x, Real.smoothTransition s)) fun x => ν (x, Real.smoothTransition s) := by
  classical
  have hw : height (toBox.symm (0, 0, 1)) = 1 := by
    rw [← toBox_snd_snd, toBox.apply_symm_apply]
  obtain ⟨P⟩ := hM.toIsCurveFamily.nonempty_slice_slabCurves hv hw 0
  obtain ⟨A, C, hA, hC, -, -, hP, -⟩ := hM.toIsCurveFamily.exists_param_family hv 0 P
  have hvelA : ∀ i, Continuous fun p : ℝ × ℝ => fderiv ℝ (A i) p (0, 1) := fun i =>
    ((hA i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hvelC : ∀ j, Continuous fun p : ℝ × ℝ => fderiv ℝ (C j) p (0, 1) := fun j =>
    ((hC j).continuous_fderiv (by simp)).clm_apply continuous_const
  -- a normal vector is no multiple of a forward velocity
  have hkey : ∀ {s : ℝ} {x w : EuclideanThree}, x ∈ slice M s → height x ∈ Icc 0 H →
      0 < ⟪w, v (x, s)⟫ → (∃ r : ℝ, r • v (x, s) = w) →
      ∀ t : ℝ, ν (x, s) ≠ t • w := by
    rintro s x w hx hh - ⟨r, rfl⟩ t e
    rw [smul_smul] at e
    exact hν.normal (x, s) hx hh _ e
  have hpar : ∀ {γ : ℝ → EuclideanThree} {s t : ℝ}, ContDiff ℝ ∞ γ →
      (∀ u, γ u ∈ slice M s) → ∃ r : ℝ, r • v (γ t, s) = deriv γ t := by
    intro γ s t hγ hγm
    obtain ⟨hv0, k, F, hk, ⟨hFc, hsurj, U, hU, hyU, hSU⟩, hFv⟩ :=
      (hM.toIsCurveFamily.isTangentField_slice hv s).2 _ (hγm t)
    have hdt : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
    have hkill : fderiv ℝ F (γ t) (deriv γ t) = 0 := by
      refine ((hFc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hdt).unique
        ((hasDerivAt_const t (0 : Fin k → ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hγ.continuous.continuousAt (hU.mem_nhds hyU)] with u huU
      exact ((Set.ext_iff.1 hSU (γ u)).1 ⟨hγm u, huU⟩).1
    have hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ F (γ t)).toLinearMap) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (γ t)).toLinearMap
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h1
      omega
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim
      (x := (⟨v (γ t, s), hFv⟩ : LinearMap.ker (fderiv ℝ F (γ t)).toLinearMap))
      (fun h => hv0 (congrArg Subtype.val h)) ⟨deriv γ t, hkill⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  have hCmem : ∀ j s t, C j (s, t) ∈ slice M s := fun j s t =>
    ((Set.ext_iff.1 (hP s).union_eq _).1 (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1
  have hAin : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, height (A i (s, t)) ∈ Icc 0 H := fun i s t ht =>
    ((Set.ext_iff.1 (hP s).union_eq _).1 (.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))).2
  have hframeA : ∀ i, ∃ η : ℝ × ℝ → EuclideanThree, ContDiff ℝ ∞ η ∧
      (∀ s ∈ Icc (0 : ℝ) 1, η (s, 0) = endVector ∧ η (s, 1) = endVector) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ u ∈ segment ℝ (ν (A i p, p.1)) (η p),
        ∀ r : ℝ, u ≠ r • fderiv ℝ (A i) p (0, 1) := fun i => by
    refine exists_smooth_frame_arc (hvelA i) (fun p hp h0 => ?_) ?_ (fun p hp t => ?_)
      (e := fun _ => endVector) contDiff_const fun s _ => ?_
    · have h := (hP p.1).arc_forward i p.2 hp.2
      rw [deriv_slice (hA i), h0, inner_zero_left] at h
      exact lt_irrefl 0 h
    · exact hν.continuousOn.comp ((hA i).continuous.prodMk continuous_fst).continuousOn
        fun p _ => (hP p.1).arc_mem i p.2
    · have h := (hP p.1).arc_forward i p.2 hp.2
      rw [deriv_slice (hA i)] at h
      refine hkey ((hP p.1).arc_mem i p.2) (hAin i p.1 p.2 hp.2) h ?_ t
      have := hpar (s := p.1) (t := p.2) ((hP p.1).arc_contDiff i) ((hP p.1).arc_mem i)
      rwa [deriv_slice (hA i)] at this
    · exact ⟨hν.at_faces _ ((hP s).arc_mem i 0) ((hP s).arc_zero i),
        hν.at_faces _ ((hP s).arc_mem i 1) ((hP s).arc_one i)⟩
  have hperC : ∀ j s t, C j (s, t + 1) = C j (s, t) := fun j s t => (hP s).circle_periodic j t
  have hframeC : ∀ j, ∃ η : ℝ × ℝ → EuclideanThree, ContDiff ℝ ∞ η ∧
      (∀ s t, η (s, t + 1) = η (s, t)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ u ∈ segment ℝ (ν (C j (s, t), s)) (η (s, t)),
        ∀ r : ℝ, u ≠ r • fderiv ℝ (C j) (s, t) (0, 1) := fun j => by
    refine exists_smooth_frame_circle (hvelC j) (fun s t => ?_) (fun s _ t h0 => ?_)
      (ξ := fun p => ν (C j p, p.1)) ?_ (fun s t => by simp only [hperC])
      fun s _ t r => ?_
    · rw [← deriv_slice (hC j), ← deriv_slice (hC j),
        ← deriv_comp_add_const (f := fun u => C j (s, u)) 1 t]
      simp only [hperC]
    · have h := (hP s).circle_forward j t
      rw [deriv_slice (hC j), h0, inner_zero_left] at h
      exact lt_irrefl 0 h
    · exact hν.continuousOn.comp ((hC j).continuous.prodMk continuous_fst).continuousOn
        fun p _ => hCmem j p.1 p.2
    · have h := (hP s).circle_forward j t
      rw [deriv_slice (hC j)] at h
      refine hkey (hCmem j s t) (Ioo_subset_Icc_self ((hP s).circle_inside j t)) h ?_ r
      have := hpar (s := s) (t := t) ((hP s).circle_contDiff j) (hCmem j s)
      rwa [deriv_slice (hC j)] at this
  choose η hη hηe hηn using hframeA
  choose ζ hζ hζp hζn using hframeC
  set σ := Real.smoothTransition
  have hσ (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let T : ℝ → TangleB P.numArcs P.numCircles := fun s =>
    tangleOfParam hM.width_pos hM.lt (hP (σ s)) (fun x hx => hM.inside (x, σ s) hx)
      fun x hx => hM.on_line (x, σ s) hx
  have hdA : ∀ i s t, deriv ((T s).arc i) t = toBox (fderiv ℝ (A i) (σ s, t) (0, 1)) :=
    fun i s t => by
      rw [← deriv_slice (hA i)]
      exact (toBox.hasFDerivAt.comp_hasDerivAt t
        (((hP (σ s)).arc_contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have hdC : ∀ j s t, deriv ((T s).circle j) t = toBox (fderiv ℝ (C j) (σ s, t) (0, 1)) :=
    fun j s t => by
      rw [← deriv_slice (hC j)]
      exact (toBox.hasFDerivAt.comp_hasDerivAt t
        (((hP (σ s)).circle_contDiff j).differentiable (by simp) t).hasDerivAt).deriv
  let F : ℝ → FramedTangleB P.numArcs P.numCircles := fun s =>
    { T s with
      arcFrame := fun i t => toBox (η i (σ s, t))
      circleFrame := fun j t => toBox (ζ j (σ s, t))
      arcFrame_not_tangent := fun i t ht r => by
        rw [hdA]
        refine toBox_ne_smul ?_
        rw [toBox.symm_apply_apply]
        exact hηn i (σ s, t) ⟨hσ s, ht⟩ _ (right_mem_segment ℝ _ _) r
      arcFrame_zero := fun i => by rw [(hηe i _ (hσ s)).1, toBox_endVector]
      arcFrame_one := fun i => by rw [(hηe i _ (hσ s)).2, toBox_endVector]
      arcFrame_contDiff := fun i =>
        toBox.contDiff.comp ((hη i).comp (contDiff_prodMk_right _))
      circleFrame_not_tangent := fun j t r => by
        rw [hdC]
        refine toBox_ne_smul ?_
        rw [toBox.symm_apply_apply]
        exact hζn j (σ s) (hσ s) t _ (right_mem_segment ℝ _ _) r
      circleFrame_periodic := fun j t => congrArg toBox (hζp j _ t)
      circleFrame_contDiff := fun j =>
        toBox.contDiff.comp ((hζ j).comp (contDiff_prodMk_right _)) }
  have hσp : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨_, _, F, ⟨⟨fun _ => rfl, fun _ => rfl,
    fun i => toBox.contDiff.comp ((hA i).comp hσp),
    fun j => toBox.contDiff.comp ((hC j).comp hσp)⟩,
    fun i => toBox.contDiff.comp ((hη i).comp hσp),
    fun j => toBox.contDiff.comp ((hζ j).comp hσp)⟩, fun s => ?_⟩
  refine ⟨rfl, rfl, ?_, fun i t ht => ?_, fun j t => ?_, fun i t ht u hu r => ?_,
    fun j t u hu r => ?_⟩
  · show (⋃ i, (T s).arc i '' Icc (0 : ℝ) 1) ∪ (⋃ j, range ((T s).circle j)) = _
    rw [← (hP (σ s)).union_eq, image_union, image_iUnion, image_iUnion]
    simp only [← image_comp, ← range_comp]
    rfl
  · show 0 < ⟪toBox.symm (deriv ((T s).arc i) t), v (toBox.symm (toBox (A i (σ s, t))), σ s)⟫
    rw [hdA, toBox.symm_apply_apply, toBox.symm_apply_apply, ← deriv_slice (hA i)]
    exact (hP (σ s)).arc_forward i t ht
  · show 0 < ⟪toBox.symm (deriv ((T s).circle j) t),
      v (toBox.symm (toBox (C j (σ s, t))), σ s)⟫
    rw [hdC, toBox.symm_apply_apply, toBox.symm_apply_apply, ← deriv_slice (hC j)]
    exact (hP (σ s)).circle_forward j t
  · show u ≠ r • deriv ((T s).arc i) t
    rw [hdA]
    refine toBox_ne_smul (hηn i (σ s, t) ⟨hσ s, ht⟩ _ ?_ r)
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hu
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    show _ = toBox.symm (α • toBox (ν (toBox.symm (toBox (A i (σ s, t))), σ s)) +
      β • toBox (η i (σ s, t)))
    simp
  · show u ≠ r • deriv ((T s).circle j) t
    rw [hdC]
    refine toBox_ne_smul (hζn j (σ s) (hσ s) t _ ?_ r)
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hu
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    show _ = toBox.symm (α • toBox (ν (toBox.symm (toBox (C j (σ s, t))), σ s)) +
      β • toBox (ζ j (σ s, t)))
    simp

end HigherFusion.Ribbon
