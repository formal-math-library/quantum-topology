/-
The circle as a polarised manifold, cut into two arcs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.EmptyPiece
import Canon.Lemmas.FieldTheory.BVBFV.IntervalHalves
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.Orientation.ModelChange

/-!
# The circle and its two halves

The circle is a polarised manifold without boundary.  Cut at the points `1` and `-1` it falls into
two arcs, the images of two intervals.

## Main definitions

* `FurtherNotions.BVBFV.CircleGluing.circle`: the circle as a polarised manifold.
* `FurtherNotions.BVBFV.CircleGluing.arc`: the arcs.
* `FurtherNotions.BVBFV.CircleGluing.isCutAlong_arcs`
-/

open Set Function Topology Module Manifold
open scoped Manifold ContDiff
open BVBFV IntervalModel EmptyModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV.CircleGluing

/-- The unit interval, a manifold of dimension `0 + 1`. -/
local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- The unit circle as a manifold over the half-line. -/
abbrev Loop : Type :=
  OverHalfSpace 1 Circle

local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) Loop :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) Loop)

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ Loop :=
  inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (OverHalfSpace 1 Circle))

/-- The counterclockwise orientation of the circle. -/
abbrev loopOrientation : Manifold.Orientation (𝓡∂ 1) Loop :=
  OverHalfSpace.orientation 1 Surface.circleOrientation

/-- The point `exp (π i s)` of the circle. -/
def point (s : ℝ) : Loop :=
  OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp (Real.pi * s))

/-- The parametrisation of the circle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_point : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ point := fun s =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) Loop (isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero s)
    ((OverHalfSpace.diffeomorph 1 Circle ∞).isLocalDiffeomorph _)

/-- It preserves orientation. -/
theorem preserves_point : lineOrientation.Preserves loopOrientation point := fun s => by
  have h1 : lineOrientation.PreservesAt lineOrientation (fun t : ℝ => Real.pi * t) s :=
    Orientation.preservesAt_real_of_deriv_pos rfl rfl (by
      simpa using Real.pi_pos)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => Real.pi * t) s :=
    (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => Real.pi * t) s).mdifferentiableAt
  have h2 : lineOrientation.PreservesAt Surface.circleOrientation
      (Circle.exp ∘ fun t : ℝ => Real.pi * t) s :=
    (Surface.preserves_circleExp (Real.pi * s)).comp h1 (mdifferentiableAt_circleExp _) hd
  exact (ModelChange.preservesAt_equiv_comp_iff (contMDiffOn_expChart 1 1)
    (contMDiffOn_expChart_symm 1 1) ((mdifferentiableAt_circleExp _).comp s hd)).2 h2

/-- It has period two. -/
theorem point_eq_iff {s t : ℝ} : point s = point t ↔ ∃ m : ℤ, s = t + m * 2 := by
  refine (OverHalfSpace.diffeomorph 1 Circle ∞).injective.eq_iff.trans
    (Circle.exp_eq_exp.trans (exists_congr fun m => ?_))
  rw [show Real.pi * t + m * (2 * Real.pi) = Real.pi * (t + m * 2) by ring]
  exact mul_right_inj' Real.pi_ne_zero

/-- It is onto. -/
theorem surjective_point : Surjective point := fun x => by
  obtain ⟨y, hy⟩ := (OverHalfSpace.diffeomorph 1 Circle ∞).surjective x
  obtain ⟨s, hs⟩ := Circle.exp_surjective y
  refine ⟨s / Real.pi, ?_⟩
  rw [point, mul_div_cancel₀ _ Real.pi_ne_zero, hs]
  exact hy

/-- The arc `t ↦ exp (π i (a + t))`. -/
def arc (a : ℝ) (t : unitInterval) : Loop :=
  point (a + t)

/-- A translation of the interval into the line is smooth. -/
theorem contMDiff_add_val (a : ℝ) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : unitInterval => a + (t : ℝ) :=
  (contDiff_const.add contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc

/-- An arc is smooth. -/
theorem contMDiff_arc (a : ℝ) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (arc a) :=
  isLocalDiffeomorph_point.contMDiff.comp (contMDiff_add_val a)

/-- The differentials of an arc are bijective, at the ends too. -/
theorem bijective_mfderiv_arc (a : ℝ) (t : unitInterval) :
    Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (arc a) t) := by
  have h1 : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : unitInterval => a + (t : ℝ)) t) :=
    injective_mfderiv_comp_subtypeVal_Icc (γ := fun s => a + s) t (by fun_prop) (by
      simp)
  have h2 : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) point (a + t)) :=
    ((isLocalDiffeomorph_point (a + t)).mfderivToContinuousLinearEquiv (by simp)).injective
  have h3 : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (arc a) t) := by
    have e : mfderiv (𝓡∂ 1) (𝓡∂ 1) (point ∘ fun t : unitInterval => a + (t : ℝ)) t = _ :=
      mfderiv_comp t ((isLocalDiffeomorph_point.contMDiff _).mdifferentiableAt (by simp))
        ((contMDiff_add_val a t).mdifferentiableAt (by simp))
    show Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (point ∘ fun t : unitInterval => a + (t : ℝ)) t)
    rw [e]
    exact h2.comp h1
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (arc a) t
  exact ⟨h3, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h3⟩

/-- An arc preserves orientation. -/
theorem preserves_arc (a : ℝ) :
    (Manifold.Orientation.icc 0 1).Preserves loopOrientation (arc a) := fun t => by
  have h : ∀ t : unitInterval, (t : ℝ) < 1 →
      (Manifold.Orientation.icc 0 1).PreservesAt loopOrientation (arc a) t := fun t ht => by
    have h1 : lineOrientation.PreservesAt lineOrientation (fun s : ℝ => a + s) t :=
      Orientation.preservesAt_real_of_deriv_pos rfl rfl (by simp)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a + s) t :=
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => a + s) t).mdifferentiableAt
    have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t :=
      (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero
    exact Orientation.PreservesAt.comp (f := fun t : unitInterval => a + (t : ℝ))
      (preserves_point (a + t)) (h1.comp (Orientation.preservesAt_subtypeVal_icc ht) hd hv)
      ((isLocalDiffeomorph_point.contMDiff _).mdifferentiableAt (by simp)) (hd.comp t hv)
  refine Orientation.preservesAt_of_mem_closure ((contMDiff_arc a t).of_le (by simp))
    (bijective_mfderiv_arc a t) (closure_mono (s := {1}ᶜ) (fun t ht => h t (lt_of_le_of_ne t.2.2
      fun h1 => ht (Subtype.ext h1))) (dense_compl_singleton (1 : unitInterval) t))

/-- An arc is injective. -/
theorem injective_arc (a : ℝ) : Injective (arc a) := fun s t h => by
  obtain ⟨m, hm⟩ := point_eq_iff.1 h
  have h1 := s.2.1
  have h2 := s.2.2
  have h3 := t.2.1
  have h4 := t.2.2
  have h5 : (m : ℝ) < 1 := by linarith
  have h6 : (-1 : ℝ) < m := by linarith
  have h7 : m = 0 := by
    have h8 : m < 1 := by exact_mod_cast h5
    have h9 : -1 < m := by exact_mod_cast h6
    omega
  rw [h7, Int.cast_zero, zero_mul, add_zero] at hm
  exact Subtype.ext (add_left_cancel hm)

/-- The two arcs meet in their ends. -/
theorem arc_eq_arc_iff {s t : unitInterval} :
    arc 0 s = arc 1 t ↔ s = 1 ∧ t = 0 ∨ s = 0 ∧ t = 1 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := point_eq_iff.1 h
    have h1 := s.2.1
    have h2 := s.2.2
    have h3 := t.2.1
    have h4 := t.2.2
    have h5 : (m : ℝ) < 1 := by linarith
    have h6 : (-2 : ℝ) < m := by linarith
    have h7 : m = 0 ∨ m = -1 := by
      have h8 : m < 1 := by exact_mod_cast h5
      have h9 : -2 < m := by exact_mod_cast h6
      omega
    rcases h7 with rfl | rfl
    · rw [Int.cast_zero, zero_mul] at hm
      exact Or.inl ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
        Subtype.ext (show (t : ℝ) = 0 by linarith)⟩
    · rw [Int.cast_neg, Int.cast_one] at hm
      exact Or.inr ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
        Subtype.ext (show (t : ℝ) = 1 by linarith)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact point_eq_iff.2 ⟨0, by simp⟩
    · exact point_eq_iff.2 ⟨-1, by norm_num⟩

/-- The ends of the first interval in the circle. -/
def seam : Ends → Loop :=
  arc 0 ∘ endMap

/-- The ends of an interval are its two end points. -/
theorem range_endMap : range endMap = {0, 1} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u | u, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro _ (rfl | rfl)
    exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inr 0, rfl⟩]

/-- The two ends are different. -/
theorem injective_endMap : Injective endMap := by
  rintro (u | u) (v | v) h
  · exact congrArg _ (Subsingleton.elim u v)
  · exact absurd h zero_ne_one
  · exact absurd h one_ne_zero
  · exact congrArg _ (Subsingleton.elim u v)

/-- A map of the two end points is smooth. -/
theorem contMDiff_ends {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
    (f : Ends → X) : ContMDiff (𝓡 0) (𝓡∂ 1) ∞ f := by
  have h : f = Sum.elim (fun _ => f (Sum.inl 0)) fun _ => f (Sum.inr 0) := funext fun x => by
    rcases x with u | u <;> exact congrArg (fun v => f _) (Subsingleton.elim u 0)
  rw [h]
  exact contMDiff_const.sumElim contMDiff_const

/-- An injective map of the two end points is a smooth embedding. -/
theorem seam_spec {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 1) X] {f : Ends → X} (hf : Injective f) :
    ContMDiff (𝓡 0) (𝓡∂ 1) ∞ f ∧ IsEmbedding f ∧
      ∀ y, Injective (mfderiv (𝓡 0) (𝓡∂ 1) f y) :=
  ⟨contMDiff_ends f, ((contMDiff_ends f).continuous.isClosedEmbedding hf).isEmbedding,
    fun _ x y _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x y⟩

/-- The two arcs are the circle cut at two points. -/
theorem isCutAlong_arcs :
    IsCutAlong (𝓡∂ 1) (𝓡∂ 1) (𝓡 0) seam (Sum.elim (arc 0) (arc 1)) (Sum.inl ∘ endMap)
      (Sum.inr ∘ endMap ∘ Sum.swap) := by
  have hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (Sum.elim (arc 0) (arc 1)) :=
    (contMDiff_arc 0).sumElim (contMDiff_arc 1)
  have h1 := seam_spec ((injective_arc 0).comp injective_endMap)
  have hswap : ∀ x : Ends, arc 1 (endMap x.swap) = seam x := by
    rintro (u | u)
    · exact (arc_eq_arc_iff.2 (Or.inr ⟨rfl, rfl⟩)).symm
    · exact (arc_eq_arc_iff.2 (Or.inl ⟨rfl, rfl⟩)).symm
  have hr : range (endMap ∘ Sum.swap) = range endMap :=
    (Equiv.sumComm _ _).surjective.range_comp endMap
  refine ⟨by simp, ⟨h1.1, h1.2.1, h1.2.2, ?_⟩,
    seam_spec (Sum.inl_injective.comp injective_endMap),
    seam_spec (Sum.inr_injective.comp (injective_endMap.comp (Sum.swap_leftInverse.injective))),
    ?_, ⟨hs, hs.continuous.isProperMap, ?_, ?_⟩, ⟨rfl, funext hswap, ?_, ?_⟩, ?_⟩
  · rw [ModelWithCorners.interior_eq_univ]
    exact subset_univ _
  · exact disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ => Sum.inl_ne_inr (hy.trans hz.symm)
  · intro x
    obtain ⟨s, rfl⟩ := surjective_point x
    have h0 : (⌊s / 2⌋ : ℝ) ≤ s / 2 := Int.floor_le _
    have h2 : s / 2 < ⌊s / 2⌋ + 1 := Int.lt_floor_add_one _
    rcases le_total (s - ⌊s / 2⌋ * 2) 1 with h | h
    · exact ⟨Sum.inl ⟨s - ⌊s / 2⌋ * 2, by linarith, h⟩, point_eq_iff.2 ⟨-⌊s / 2⌋, by
        push_cast; ring⟩⟩
    · exact ⟨Sum.inr ⟨s - ⌊s / 2⌋ * 2 - 1, by linarith, by linarith⟩,
        point_eq_iff.2 ⟨-⌊s / 2⌋, by push_cast; ring⟩⟩
  · rintro (t | t)
    · rw [← mfderiv_comp_inl _ t, Sum.elim_comp_inl]
      exact bijective_mfderiv_arc 0 t
    · rw [← mfderiv_comp_inr _ t, Sum.elim_comp_inr]
      exact bijective_mfderiv_arc 1 t
  · ext (t | t)
    · refine ⟨fun ⟨e, he⟩ => Or.inl ⟨e, congrArg Sum.inl (injective_arc 0 he)⟩, ?_⟩
      rintro (⟨e, he⟩ | ⟨e, he⟩)
      · exact ⟨e, congrArg (arc 0) (Sum.inl.inj he)⟩
      · exact absurd he Sum.inr_ne_inl
    · refine ⟨fun ⟨e, he⟩ => Or.inr ⟨e, congrArg Sum.inr
        (injective_arc 1 ((hswap e).trans he))⟩, ?_⟩
      rintro (⟨e, he⟩ | ⟨e, he⟩)
      · exact absurd he Sum.inl_ne_inr
      · exact ⟨e, (hswap e).symm.trans (congrArg (arc 1) (Sum.inr.inj he))⟩
  · have key : ∀ s t : unitInterval, arc 0 s = arc 1 t → arc 0 s ∈ range seam := by
      intro s t h
      rcases arc_eq_arc_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [⟨Sum.inr 0, rfl⟩, ⟨Sum.inl 0, rfl⟩]
    rintro (s | s) hs' (t | t) ht h
    · exact congrArg _ (injective_arc 0 h)
    · exact absurd (key s t h) hs'
    · exact absurd (key t s h.symm) ht
    · exact congrArg _ (injective_arc 1 h)
  · rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc,
      ModelWithCorners.Boundaryless.boundary_eq_empty, preimage_empty, empty_union, range_comp,
      range_comp Sum.inr, hr, range_endMap]
    rfl

/-- The circle, with nothing to polarise. -/
def circle : PolarisedManifold 0 where
  M := Loop
  orientation := loopOrientation
  N := (emptyPiece 0).N
  topN := (emptyPiece 0).topN
  chartedN := (emptyPiece 0).chartedN
  smoothN := (emptyPiece 0).smoothN
  t2N := (emptyPiece 0).t2N
  compactN := (emptyPiece 0).compactN
  boundaryOrientation := noPoints 0
  incl := fun x => (x : Empty).elim
  smooth_incl := fun x => (x : Empty).elim
  isBoundary := ⟨fun x => (x : Empty).elim,
    @IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _,
    (eq_empty_of_forall_notMem fun x hx => (hx.choose : Empty).elim).trans
      (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 1) (M := Loop)).symm,
    fun x => (x : Empty).elim, by simp, fun x => (x : Empty).elim⟩
  aPart := univ
  isClopen_aPart := isClopen_univ

/-- The orientation of the ends of an interval is reversed when they are exchanged. -/
theorem reverses_swap : ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)).Reverses
    ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)) (Sum.swap : Ends → Ends) := by
  rw [Orientation.Reverses, Orientation.neg_sum, Orientation.neg_neg]
  exact Orientation.preserves_sumSwap _ _

end FurtherNotions.BVBFV.CircleGluing

end
