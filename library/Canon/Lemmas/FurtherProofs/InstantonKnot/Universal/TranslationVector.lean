/-
The tangent vector of the translations at a solution on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.EndSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Values

/-!
# The translation vector

On a part `J × N` of a cylinder the horizontal vectors of the slices are a connection for the gauge
group.  The contraction of the curvature of a solution with the direction of time is a horizontal
vector, the derivative of the translates of the solution.  On this vector and another tangent vector
`b` the curvature of the horizontal vectors is the time component of the horizontal part of `b`.  So
the two-form of a surface in the direction of time is zero on the translation vector.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.sub_covForm_apply_zero`: the time component of the
  horizontal part.
* `FurtherProofs.InstantonKnot.QuaternionBundle.sub_covForm_apply_zero_of_selfDual`: the same at a
  solution of the equation without a term.
* `FurtherProofs.InstantonKnot.QuaternionBundle.sum_inner_translation_eq_zero`: surfaces in the
  direction of time.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {S : MetricFrame I N n} [S.HasGreen]
  [I.Boundaryless] {G : QuaternionBundle S} {A b : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {f g : ℝ → N → ℍ[ℝ]} {J : Set ℝ} {t : ℝ}

omit [I.Boundaryless] in
/-- Horizontal vectors have no vertical part. -/
theorem gaugePart_eq_zero {A b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : G.forms.IsSmooth A)
    (hirr : G.IsIrreducible A) (hb : G.IsConnection b) (h : ∀ y, G.covDivergence A b y = 0) :
    G.gaugePart A b = 0 := by
  have h1 := gaugePart_smul hA hirr hb 0
  rw [zero_smul, zero_smul] at h1
  refine Eq.trans (congrArg (G.green A) (funext fun y => (h y).trans ?_)) h1
  have h2 := covDivergence_smul (A := A) (hb.1.isDiffAt y) 0
  rw [zero_smul, zero_smul] at h2
  exact h2.symm

/-- The curvature in the direction of time of the connection with the slices `A` and the time
component `f`. -/
def timeCurvature (G : QuaternionBundle S) (A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (f : ℝ → N → ℍ[ℝ]) (t : ℝ) (y : N) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  _root_.deriv (fun s => A s y) t - G.covForm (A t) (f t) y

/-- The curvature of the horizontal vectors on a family of tangent vectors and the velocity. -/
theorem horizontalCurvature_timeCurvature (hJ : IsOpen J) (hA : G.forms.IsSmoothFamily J A)
    (hb : G.forms.IsSmoothFamily J b) (hf : G.IsSmoothFamily J f) (hg : G.IsSmoothFamily J g)
    (hA0 : ∀ s ∈ J, ∀ y i, (A s y i).re = 0) (hb0 : ∀ s ∈ J, ∀ y i, (b s y i).re = 0)
    (hf0 : ∀ s ∈ J, ∀ y, (f s y).re = 0) (hg0 : ∀ s ∈ J, ∀ y, (g s y).re = 0)
    (hirr : ∀ s ∈ J, G.IsIrreducible (A s)) (ht : t ∈ J)
    (h0 : ∀ y, G.covDivergence (A t) (G.timeCurvature A f t) y = 0)
    (h1 : ∀ y, _root_.deriv (fun r : ℝ => G.covDivergence (A t + r • b t)
      (G.timeCurvature (A + r • b) (f + r • g) t) y) 0 = 0) (y : N) :
    G.horizontalCurvature (A t) (b t) (G.timeCurvature A f t) y =
      g t y - _root_.deriv (fun s => G.gaugePart (A s) (b s) y) t +
        ⁅G.gaugePart (A t) (b t) y, f t y⁆ := by
  let ξ (s : ℝ) : N → ℍ[ℝ] := G.gaugePart (A s) (b s)
  let U : Set (ℝ × ℝ) := univ ×ˢ J
  let B (q : ℝ × ℝ) (y : N) : PiLp 2 fun _ : Fin n => ℍ[ℝ] := A q.2 y + q.1 • b q.2 y
  let Θ (q : ℝ × ℝ) (y : N) : ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ξ q.2 y) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (f q.2 y + q.1 • g q.2 y)
  have hU : IsOpen U := isOpen_univ.prod hJ
  have hm : MapsTo Prod.snd U J := fun q hq => hq.2
  have hp : ((0, t) : ℝ × ℝ) ∈ U := ⟨mem_univ _, ht⟩
  have hcb (s : ℝ) (hs : s ∈ J) : G.IsConnection (b s) := ⟨hb.isSmooth hs, hb0 s hs⟩
  have hA' := hA.isSmooth ht
  have hξ : G.IsSmoothFamily J ξ := isSmoothFamily_green hJ hA hirr
    (isSmoothFamily_covDivergence hJ hA hb) fun s hs y =>
      re_covDivergence ((hb.isSmooth hs).isDiffAt y) (hb0 s hs)
  have hB : G.forms.IsSmoothFamily U B := (hA.comp_param contDiffOn_snd hm).add
    ((hb.comp_param contDiffOn_snd hm).smul contDiffOn_fst)
  have hΘ (v : ℝ × ℝ) : G.IsSmoothFamily U fun q y => Θ q y v :=
    ((hξ.comp_param contDiffOn_snd hm).const_smul v.1).add
      (((hf.comp_param contDiffOn_snd hm).add
        ((hg.comp_param contDiffOn_snd hm).smul contDiffOn_fst)).const_smul v.2)
  have hB0 (s : ℝ) : B (0, s) = A s := funext fun y => by simp [B]
  -- the curvature in the mixed directions
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : ℝ × ℝ → V}
      (hφ : ContDiffOn ℝ ∞ φ U) {q : ℝ × ℝ} (hq : q ∈ U) :
      HasDerivAt (fun r => φ (r, q.2)) (fderiv ℝ φ q (1, 0)) q.1 ∧
        HasDerivAt (fun s => φ (q.1, s)) (fderiv ℝ φ q (0, 1)) q.2 := by
    have h2 := ((hφ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    exact ⟨h2.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)),
      h2.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))⟩
  have hm1 (s : ℝ) (hs : s ∈ J) : G.mixedCurvature B Θ (0, s) (1, 0) =
      G.horizontalPart (A s) (b s) := by
    funext y
    have h2 := (hd (hB.contDiffOn y) (q := (0, s)) ⟨mem_univ _, hs⟩).1.unique
      (((hasDerivAt_id (0 : ℝ)).smul_const (b s y)).const_add (A s y))
    have h3 : (fun y => Θ (0, s) y (1, 0)) = ξ s := funext fun y => by simp [Θ]
    rw [mixedCurvature, h2, horizontalPart, hB0, h3, one_smul]
  have hm2 (r : ℝ) : G.mixedCurvature B Θ (r, t) (0, 1) =
      G.timeCurvature (A + r • b) (f + r • g) t := by
    funext y
    have h2 := (hd (hB.contDiffOn y) (q := (r, t)) ⟨mem_univ _, ht⟩).2.deriv
    have h3 : (fun y => Θ (r, t) y (0, 1)) = (f + r • g) t := funext fun y => by simp [Θ]
    rw [mixedCurvature, ← h2, timeCurvature, h3]
    rfl
  have hm0 : G.mixedCurvature B Θ (0, t) (0, 1) = G.timeCurvature A f t := by
    rw [hm2, zero_smul, zero_smul, add_zero, add_zero]
  -- their divergences vanish to first order
  have hc (v : ℝ × ℝ) (y : N) := (isSmoothFamily_covDivergence hU hB
    (isSmoothFamily_mixedCurvature hU hB hΘ v)).contDiffOn y
  have h2 (y : N) : fderiv ℝ (fun q => G.covDivergence (B q) (G.mixedCurvature B Θ q (1, 0)) y)
      (0, t) (0, 1) = 0 := by
    refine (hd (hc (1, 0) y) hp).2.unique ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => ?_))
    simp only [hB0, hm1 s hs]
    exact covDivergence_horizontalPart (hA.isSmooth hs) (hirr s hs) (hcb s hs) y
  have h3 (y : N) : fderiv ℝ (fun q => G.covDivergence (B q) (G.mixedCurvature B Θ q (0, 1)) y)
      (0, t) (1, 0) = 0 := by
    refine (hd (hc (0, 1) y) hp).1.deriv.symm.trans ((congrArg (fun f : ℝ → ℍ[ℝ] =>
      _root_.deriv f 0) (funext fun r => ?_)).trans (h1 y))
    simp only [hm2]
    rfl
  -- the curvature on the two directions of the parameters
  have h4 (y : N) : localCurvature (fun q => Θ q y) univ (0, t) (1, 0) (0, 1) =
      g t y - _root_.deriv (fun s => ξ s y) t + ⁅ξ t y, f t y⁆ := by
    have h5 : fderiv ℝ (fun q => Θ q y (0, 1)) (0, t) (1, 0) = g t y := by
      refine (hd ((hΘ (0, 1)).contDiffOn y) hp).1.unique ((((hasDerivAt_id (0 : ℝ)).smul_const
        (g t y)).const_add (f t y) |>.congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq
          (.of_forall fun r => ?_))
      simp [Θ]
    have h6 : fderiv ℝ (fun q => Θ q y (1, 0)) (0, t) (0, 1) = _root_.deriv (fun s => ξ s y) t := by
      refine (hd ((hΘ (1, 0)).contDiffOn y) hp).2.deriv.symm.trans
        (congrArg (fun f : ℝ → ℍ[ℝ] => _root_.deriv f t) (funext fun r => ?_))
      simp [Θ]
    rw [localCurvature_eq hU hΘ hp, h5, h6]
    simp [Θ]
  have hv := (isSmoothFamily_mixedCurvature hU hB hΘ (0, 1)).isSmooth hp
  rw [hm0] at hv
  have hv0 : G.IsConnection (G.timeCurvature A f t) := ⟨hv, fun y i =>
    (Quaternion.re_sub _ _).trans (sub_eq_zero.2 (((isConnection_fderiv hJ hA hA0 ht 1).2 y i).trans
      ((isConnection_covForm ⟨hA', hA0 t ht⟩ (hf.isSmooth ht) (hf0 t ht)).2 y i).symm))⟩
  have h5 : G.horizontalPart (A t) (G.timeCurvature A f t) = G.timeCurvature A f t := by
    have h6 := gaugePart_eq_zero hA' (hirr t ht) hv0 h0
    have h7 := covForm_smul (A t) (hf.isSmooth ht) 0
    rw [zero_smul, zero_smul] at h7
    funext y
    rw [horizontalPart, h6, h7]
    exact sub_zero _
  rw [horizontalCurvature, h5]
  refine Eq.trans (congrFun (eq_green hA' (hirr t ht) ((isSmoothFamily_localCurvature hU hΘ (1, 0)
    (0, 1)).isSmooth hp) (fun y => ?_) fun y => ?_).symm y) (h4 y)
  · have h6 : (_root_.deriv (fun s => ξ s y) t).re = 0 := by
      have h7 := (((hξ.contDiffOn y).contDiffAt (hJ.mem_nhds ht)).differentiableAt
        (by simp)).hasDerivAt
      exact (PropertyP.realPart.hasFDerivAt.comp_hasDerivAt t h7).unique ((hasDerivAt_const t
        (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => re_green _ y))
    rw [h4, Quaternion.re_add, Quaternion.re_sub, hg0 t ht, h6, Ring.lie_def, Quaternion.re_sub,
      Quaternion.re_mul, Quaternion.re_mul]
    ring
  · have h6 := covDivergence_covForm_localCurvature_eq hU hB hΘ hp (1, 0) (0, 1) y
    rw [h2, h3, hm0, hm1 t ht, hB0, h0,
      covDivergence_horizontalPart hA' (hirr t ht) (hcb t ht)] at h6
    simpa [Ring.lie_def] using h6

end Slices

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N]

section

variable {n : ℕ} {T : MetricFrame I M (n + 1)} {S : MetricFrame I' N n} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {J : Set ℝ} {t : ℝ}
  [I'.Boundaryless] [I.Boundaryless] {A b : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {ξ : M → ℍ[ℝ]}
  (h : G.cylinder.IsIdentification F.toMetricBundle j) (hj : J ×ˢ univ ⊆ j.source)
include h hj

omit [I.Boundaryless] [I'.Boundaryless] in
/-- Parts of the slices of a one-form are smooth families. -/
theorem isSmoothFamily_comp_slice {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {K : MetricBundle S V}
    {L : (PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) →ₗ[ℝ] V}
    (hL : IsParallel G.cylinder.forms K.cylinder L) (hA : F.forms.IsSmooth A) :
    K.IsSmoothFamily J fun t y => L (A (j (t, y))) := fun l => by
  have h1 := h.forms.contMDiffOn_read (hA.isSmoothFamily (P := ℝ) (U := univ)) l
  have h2 := h1.comp (s := J ×ˢ S.source l) (contMDiff_const.prodMk contMDiff_id :
    ContMDiff (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) ∞
      fun z : ℝ × N => ((0 : ℝ), z)).contMDiffOn fun z hz =>
        ⟨mem_univ _, hj ⟨hz.1, mem_univ _⟩, hz.2⟩
  exact (L.toContinuousLinearMap.contMDiff.comp_contMDiffOn h2).congr fun z hz =>
    hL.turn (k := l) (x := z) hz.2 _

/-- The curvature of the slices in the direction of time. -/
theorem timeCurvature_slice (hA : F.IsConnection A) (ht : t ∈ J) :
    G.timeCurvature (fun s => sliceForm j s A) (fun s y => A (j (s, y)) 0) t =
      sliceForm j t fun x => F.curvatureForm A x 0 :=
  funext fun y => PiLp.ext fun i =>
    (curvature_slice h (fun y => hj ⟨ht, mem_univ y⟩) hA i y).symm

/-- **The time component of the horizontal part of a tangent vector** is the curvature of the
horizontal vectors on this vector and on the contraction of the curvature with the direction of
time, if the latter is horizontal to first order. -/
theorem sub_covForm_apply_zero [S.HasGreen] (hJ : IsOpen J) (hA : F.IsConnection A)
    (hb : F.IsConnection b) (hirr : ∀ s ∈ J, sliceForm j s A ∈ G.irreducibles) (ht : t ∈ J)
    (h0 : ∀ y, G.covDivergence (sliceForm j t A)
      (sliceForm j t fun x => F.curvatureForm A x 0) y = 0)
    (h1 : ∀ y, _root_.deriv (fun r : ℝ => G.covDivergence (sliceForm j t (A + r • b))
      (sliceForm j t fun x => F.curvatureForm (A + r • b) x 0) y) 0 = 0)
    (hξ : ∀ s ∈ J, ∀ y, ξ (j (s, y)) = G.gaugePart (sliceForm j s A) (sliceForm j s b) y) (y : N) :
    (b - F.covForm A ξ) (j (t, y)) 0 = G.horizontalCurvature (sliceForm j t A) (sliceForm j t b)
      (sliceForm j t fun x => F.curvatureForm A x 0) y := by
  have hz {a : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (ha : F.IsConnection a) :
      G.IsSmoothFamily J fun s y => a (j (s, y)) 0 :=
    isSmoothFamily_comp_slice h hj (K := G.toMetricBundle) (isParallel_fstL.comp
      ((G.isParallel_cylinder_prod G.forms).comp G.isParallel_consForm.symm)) ha.1
  have hs {a : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (ha : F.IsConnection a) :
      G.forms.IsSmoothFamily J fun s => sliceForm j s a :=
    isSmoothFamily_comp_slice (V := PiLp 2 fun _ : Fin n => ℍ[ℝ]) h hj (K := G.forms)
      (L := tailForm n ℍ[ℝ]) G.isParallel_tailForm ha.1
  have h2 := horizontalCurvature_timeCurvature (G := G) (A := fun s => sliceForm j s A)
    (b := fun s => sliceForm j s b) (f := fun s y => A (j (s, y)) 0)
    (g := fun s y => b (j (s, y)) 0) hJ (hs hA) (hs hb) (hz hA) (hz hb)
    (fun s _ y i => hA.2 _ _) (fun s _ y i => hb.2 _ _) (fun s _ y => hA.2 _ _)
    (fun s _ y => hb.2 _ _) (fun s hs => (hirr s hs).2) ht (fun y => ?_) (fun y => ?_) y
  · rw [timeCurvature_slice h hj hA ht] at h2
    rw [h2]
    have hy : (t, y) ∈ j.source := hj ⟨ht, mem_univ y⟩
    have h3 : G.cylinder.IsDiffAt (ξ ∘ j) (t, y) := by
      have h4 : G.IsSmoothFamily J fun s => G.gaugePart (sliceForm j s A) (sliceForm j s b) :=
        isSmoothFamily_green hJ (hs hA) (fun s hs => (hirr s hs).2)
          (isSmoothFamily_covDivergence hJ (hs hA) (hs hb)) fun s hs' y => re_covDivergence
            (((hs hb).isSmooth hs').isDiffAt y) fun _ _ => hb.2 _ _
      have h5 := ((h4 (S.index y)).contMDiffAt (x := (t, y)) ((hJ.prod
        (S.isOpen_source _)).mem_nhds ⟨ht, S.mem_source_index y⟩)).mdifferentiableAt (by simp)
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [(hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩] with z hz
      exact congrArg (G.turn (S.index y) z.2) (hξ z.1 hz.1 z.2)
    have h4 : F.deriv 0 ξ (j (t, y)) = _root_.deriv
        (fun s => G.gaugePart (sliceForm j s A) (sliceForm j s b) y) t := by
      rw [← h.deriv_comp hy ((h.isDiffAt_comp_iff hy).1 h3)]
      exact (MetricBundle.cylinder_deriv_zero (F := G.toMetricBundle) h3).trans
        (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hJ.mem_nhds ht)
          fun s hs => hξ s hs y))
    show b (j (t, y)) 0 - F.covForm A ξ (j (t, y)) 0 = _
    rw [covForm_apply, h4, hξ t ht, Ring.lie_def, Ring.lie_def]
    abel
  · rw [timeCurvature_slice h hj hA ht]
    exact h0 y
  · refine (congrArg (fun f : ℝ → ℍ[ℝ] => _root_.deriv f 0) (funext fun r => ?_)).trans (h1 y)
    rw [← timeCurvature_slice h hj (hA.add (hb.const_smul r)) ht, map_add, map_smul]
    rfl

end

variable {T : MetricFrame I M 4} {S : MetricFrame I' N 3} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {J : Set ℝ} {t : ℝ}
  {A b : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {ξ : M → ℍ[ℝ]}

section

variable [I'.Boundaryless] [I.Boundaryless] (h : G.cylinder.IsIdentification F.toMetricBundle j)
include h

/-- At a solution the translation vector is horizontal to first order in the directions of the
solutions of the linearised equation. -/
theorem exists_covDivergence_eq (hj : ∀ y, (t, y) ∈ j.source) (hA : F.IsConnection A)
    (hb : F.IsConnection b) (h1 : ∀ y i, F.selfDualCurvature A i (j (t, y)) = 0)
    (h2 : ∀ y (i : Fin 3), F.deformation A b (j (t, y)) i.succ = 0) (y : N) :
    ∃ p q : ℍ[ℝ], ∀ r : ℝ, G.covDivergence (sliceForm j t (A + r • b))
      (sliceForm j t fun x => F.curvatureForm (A + r • b) x 0) y = r ^ 2 • (p + r • q) := by
  let c (y : N) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := WithLp.toLp 2 fun i =>
    (1 / 2 : ℝ) • PropertyP.formBracket (b (j (t, y))) (b (j (t, y))) i.succ
  have hAb (r : ℝ) : F.IsConnection (A + r • b) := hA.add (hb.const_smul r)
  have hV (r : ℝ) : (sliceForm j t fun x => F.curvatureForm (A + r • b) x 0) =
      r ^ 2 • c - G.starCurvature (sliceForm j t (A + r • b)) := by
    funext y
    ext i : 1
    have h3 := selfDualCurvature_add (hA.1.isDiffAt (j (t, y)))
      ((hb.const_smul r).1.isDiffAt (j (t, y))) i
    rw [deformation_const_smul _ _ (hb.1.isDiffAt _), h1, PiLp.smul_apply, h2, smul_zero, zero_add,
      zero_add] at h3
    simp only [Pi.smul_apply, map_smul, _root_.smul_apply, PiLp.smul_apply] at h3
    have h4 := (hAb r).1.isDiffAt (j (t, y))
    have h5 : G.starCurvature (sliceForm j t (A + r • b)) y i =
        F.curvature (A + r • b) (i + 1).succ (i + 2).succ (j (t, y)) := by
      rw [← curvature_comp h (hj y) h4, curvature_cylinder_succ ((h.forms.isDiffAt_comp_iff
        (hj y)).2 h4)]
      rfl
    show F.curvature (A + r • b) 0 i.succ (j (t, y)) =
      r ^ 2 • c y i - G.starCurvature (sliceForm j t (A + r • b)) y i
    rw [h5]
    refine eq_sub_of_add_eq (h3.trans ?_)
    simp only [c]
    module
  have hs (r : ℝ) := isConnection_starCurvature (isConnection_slice h hj (hAb r))
  have hc : G.forms.IsSmooth c := by
    have h3 : (sliceForm j t fun x => F.curvatureForm (A + (1 : ℝ) • b) x 0) =
        velocity j t (A + (1 : ℝ) • b) - G.covForm (sliceForm j t (A + (1 : ℝ) • b)) fun y =>
          (A + (1 : ℝ) • b) (j (t, y)) 0 :=
      funext fun y => PiLp.ext fun i => curvature_slice h hj (hAb 1) i y
    have h4 := (isConnection_velocity h hj (hAb 1)).1.sub (isSmooth_covForm
      (isConnection_slice h hj (hAb 1)).1 (isSmooth_slice_zero h hj (hAb 1)))
    refine (congrArg G.forms.IsSmooth ?_).mp (h4.add (hs 1).1)
    show velocity j t (A + (1 : ℝ) • b) - G.covForm (sliceForm j t (A + (1 : ℝ) • b)) (fun y =>
      (A + (1 : ℝ) • b) (j (t, y)) 0) + G.starCurvature (sliceForm j t (A + (1 : ℝ) • b)) = c
    rw [← h3, hV 1, sub_add_cancel, one_pow, one_smul]
  refine ⟨G.covDivergence (sliceForm j t A) c y, ∑ i, ⁅sliceForm j t b y i, c y i⁆, fun r => ?_⟩
  have h3 : G.covDivergence (sliceForm j t (A + r • b))
      (G.starCurvature (sliceForm j t (A + r • b))) y = 0 :=
    divergence_starCurvature (isConnection_slice h hj (hAb r)) y
  have hr : G.forms.IsDiffAt (r ^ 2 • c) y := (hc.const_smul _).isDiffAt y
  rw [hV, covDivergence_sub hr ((hs r).1.isDiffAt y), covDivergence_smul (hc.isDiffAt y), h3,
    sub_zero, covDivergence, covDivergence]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_sub, ← Finset.smul_sum]
  module

/-- **The time component of the horizontal part** of a solution of the linearised equation at an
anti-self-dual connection. -/
theorem sub_covForm_apply_zero_of_selfDual [S.HasGreen] (hj : J ×ˢ univ ⊆ j.source) (hJ : IsOpen J)
    (hA : F.IsConnection A) (hb : F.IsConnection b)
    (hirr : ∀ s ∈ J, sliceForm j s A ∈ G.irreducibles) (ht : t ∈ J)
    (h1 : ∀ y i, F.selfDualCurvature A i (j (t, y)) = 0)
    (h2 : ∀ y (i : Fin 3), F.deformation A b (j (t, y)) i.succ = 0)
    (hξ : ∀ s ∈ J, ∀ y, ξ (j (s, y)) = G.gaugePart (sliceForm j s A) (sliceForm j s b) y) (y : N) :
    (b - F.covForm A ξ) (j (t, y)) 0 = G.horizontalCurvature (sliceForm j t A) (sliceForm j t b)
      (sliceForm j t fun x => F.curvatureForm A x 0) y := by
  have h3 := exists_covDivergence_eq h (fun y => hj ⟨ht, mem_univ y⟩) hA hb h1 h2
  refine sub_covForm_apply_zero h hj hJ hA hb hirr ht (fun y => ?_) (fun y => ?_) hξ y
  · obtain ⟨p, q, h4⟩ := h3 y
    simpa using h4 0
  · obtain ⟨p, q, h4⟩ := h3 y
    have h5 := (hasDerivAt_pow 2 (0 : ℝ)).smul (((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p)
    refine (congrArg (fun f : ℝ → ℍ[ℝ] => _root_.deriv f 0) (funext h4)).trans (h5.deriv.trans ?_)
    simp

end

/-- **Surfaces in the direction of time**: the product of their bivector with the square of the
curvature vanishes on the translation vector. -/
theorem sum_inner_translation_eq_zero {n : ℕ} {T : MetricFrame I M (n + 1)} (F : QuaternionBundle T)
    (A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (x : M)
    {β : PiLp 2 fun _ : Fin (n + 1) => PiLp 2 fun _ : Fin (n + 1) => ℝ}
    (hβ : ∀ i k, β i k = -β k i) (hβ' : ∀ i k : Fin n, β i.succ k.succ = 0)
    (c : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) :
    ∑ i, ∑ k, β i k * (⟪-c 0, F.curvature A i k x⟫ - 2 * ⟪F.curvature A 0 i x, c k⟫) = 0 := by
  have h0 : F.curvature A 0 0 x = 0 := by
    have h := F.curvature_swap A 0 0 x
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
  have h1 : β 0 0 = 0 := self_eq_neg.1 (hβ 0 0)
  simp only [Fin.sum_univ_succ, hβ', h0, h1, zero_mul, zero_add, Finset.sum_const_zero, add_zero,
    inner_zero_left, mul_zero, sub_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hβ i.succ 0, F.curvature_swap A i.succ 0 x, inner_neg_left, inner_neg_right, inner_neg_left,
    real_inner_comm (c 0)]
  ring

end Cylinder

end FurtherProofs.InstantonKnot.QuaternionBundle
