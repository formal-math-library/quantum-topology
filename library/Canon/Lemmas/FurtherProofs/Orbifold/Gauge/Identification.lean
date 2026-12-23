/-
Identifications of open sets of orbifolds with bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Lift

/-!
# Identifications of orbifolds

Let `j` be a partial homeomorphism between two orbifolds with bundles which near each point lifts to
a partial diffeomorphism of the manifolds over them.  It is an identification if the lift carries
the frames, the fibres and the connection to each other at the regular points and at the chosen
point over the given one.  Then a section is carried along `j` as a function, and smoothness and
derivatives agree.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification`: identifications of orbifolds.
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification`: identifications of bundles.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.isSmoothAt_comp_iff`: smooth sections
  correspond.
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.deriv_comp`: derivatives agree.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

/-- The lift `e` of `j` near `x` carries the frames of the manifold over the first orbifold to those
of the other at the regular points and at the chosen point over `x`. -/
structure MetricFrame.IsLift (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    (j : OpenPartialHomeomorph X' X) (x : X')
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) : Prop
    extends OrbifoldSpace.IsLift j x e where
  mfderiv_frame (i : Fin n) {y : Cover I' X'} : y ∈ e.source → y ∈ insert (lift x) regular →
    mfderiv I' I e y (T'.cover.frame i y) = T.cover.frame i (e y)

/-- A partial homeomorphism which lifts to partial diffeomorphisms that carry the frame `T'` to the
frame `T`. -/
def MetricFrame.IsIdentification (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    (j : OpenPartialHomeomorph X' X) : Prop :=
  ∀ x ∈ j.source, ∃ e, T'.IsLift T j x e

namespace MetricFrame.IsLift

variable (h : T'.IsLift T j x e)
include h

/-- The inverse of a lift which carries the frames does so as well. -/
theorem symm : T.IsLift T' j.symm (j x) e.symm where
  toIsLift := h.toIsLift.symm
  mfderiv_frame i {y} hy hy' := by
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source, e z = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    have h1 : z ∈ insert (lift x) regular := hy'.imp
      (fun h2 => e.injOn hz h.lift_mem_source (h2.trans h.apply_lift.symm)) (h.mem_regular_iff hz).1
    have h2 : e.MDifferentiable I' I := ⟨h.contMDiffOn.mdifferentiableOn (by simp),
      h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    rw [← h.mfderiv_frame i hz h1, e.left_inv hz]
    exact congrArg (fun L : TangentSpace I' z →L[ℝ] TangentSpace I' z => L (T'.cover.frame i z))
      (h2.symm_comp_deriv hz)

/-- Derivatives along the frames agree. -/
theorem frameDeriv_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X → W}
    (hf : IsDiffFunctionAt I f (j x)) (i : Fin n) :
    T'.frameDeriv i (f ∘ j) x = T.frameDeriv i f (j x) := by
  have h1 : Manifold.frameDeriv T'.cover.frame i ((f ∘ j) ∘ proj) (lift x) =
      Manifold.frameDeriv T'.cover.frame i ((f ∘ proj) ∘ e) (lift x) :=
    congrArg (fun L : TangentSpace I' (lift x) →L[ℝ] W => L (T'.cover.frame i (lift x)))
      (h.comp_eventuallyEq f h.lift_mem_source).mfderiv_eq
  rw [IsDiffFunctionAt, ← h.apply_lift] at hf
  rw [frameDeriv, h1, Manifold.frameDeriv, mfderiv_comp _ (hf.mdifferentiableAt one_ne_zero)
    ((h.contMDiffAt h.lift_mem_source).mdifferentiableAt (by simp))]
  refine (congrArg (mfderiv I 𝓘(ℝ, W) (f ∘ proj) (e (lift x)))
    (h.mfderiv_frame i h.lift_mem_source (mem_insert _ _))).trans ?_
  rw [h.apply_lift]
  rfl

variable {k : T.cover.Index} {l : T'.cover.Index} {y : Cover I' X'}

/-- The matrix between the frames of two gauges. -/
theorem pushMatrix_eq (hy : y ∈ e.source) (hy' : y ∈ insert (lift x) regular)
    (hk : e y ∈ T.cover.source k) : T'.cover.pushMatrix T.cover e k l (e y) =
      T'.cover.turn l y * (T.cover.turn k (e y)).transpose := by
  rw [InstantonKnot.MetricFrame.pushMatrix_eq (B := 1) l hk fun i => ?_, e.left_inv hy, mul_one]
  rw [InstantonKnot.push_apply _ hy, h.mfderiv_frame i hy hy']
  simp [Matrix.one_apply]

end MetricFrame.IsLift

/-- The matrix between the frames of two gauges is smooth. -/
theorem OrbifoldSpace.IsLift.contMDiffAt_pushMatrix (h : OrbifoldSpace.IsLift j x e)
    {k : T.cover.Index} {l : T'.cover.Index} {y : Cover I' X'} (hy : y ∈ e.source)
    (hk : e y ∈ T.cover.source k) (hl : y ∈ T'.cover.source l) (a b : Fin n) :
    ContMDiffAt I' 𝓘(ℝ) ∞ (fun y => T'.cover.pushMatrix T.cover e k l (e y) a b) y := by
  have h1 : e.target ∩ e.symm ⁻¹' T'.cover.source l ∩ T.cover.source k ∈ 𝓝 (e y) :=
    ((e.isOpen_inter_preimage_symm (T'.cover.isOpen_source l)).inter
      (T.cover.isOpen_source k)).mem_nhds
        ⟨⟨e.map_source hy, by rwa [mem_preimage, e.left_inv hy]⟩, hk⟩
  exact ((InstantonKnot.MetricFrame.contMDiffOn_pushMatrix h.contMDiffOn h.contMDiffOn_symm k l a
    b).contMDiffAt h1).comp y (h.contMDiffAt hy)

namespace MetricFrame.IsIdentification

/-- Derivatives along the frames agree. -/
theorem frameDeriv_comp (h : T'.IsIdentification T j) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (hx : x ∈ j.source) (i : Fin n) {f : X → W}
    (hf : IsDiffFunctionAt I f (j x)) : T'.frameDeriv i (f ∘ j) x = T.frameDeriv i f (j x) := by
  obtain ⟨e, he⟩ := h x hx
  exact he.frameDeriv_comp hf i

/-- The inverse of an identification is one. -/
theorem symm (h : T'.IsIdentification T j) : T.IsIdentification T' j.symm := fun y hy => by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
  obtain ⟨e, he⟩ := h x hx
  exact ⟨_, he.symm⟩

end MetricFrame.IsIdentification

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The lift `e` of `j` near `x` carries the frames and the connection of `F'` to those of `F`,
where the fibres are identified by the identity, at the regular points and at the chosen point over
`x`; in gauges the identifications of the fibres extend to a smooth map. -/
structure IsLift (F' : MetricBundle T' V) (F : MetricBundle T V) (j : OpenPartialHomeomorph X' X)
    (x : X') (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) : Prop
    extends toFrameLift : T'.IsLift T j x e where
  isIdentification : F'.cover.IsIdentification F.cover (e.restrOpen regular isOpen_regular)
  exists_transition_index : ∃ A : Cover I' X' → V →L[ℝ] V,
    (∀ᶠ y in 𝓝 (lift x), ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ A y) ∧
    F'.cover.transition F.cover e (T.cover.index (lift (j x))) (T'.cover.index (lift x))
      =ᶠ[𝓝[insert (lift x) regular] lift x] A

/-- A partial homeomorphism which lifts to partial diffeomorphisms that carry the frames and the
connection of `F'` to those of `F`, where the fibres are identified by the identity. -/
def IsIdentification (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph X' X) : Prop :=
  ∀ x ∈ j.source, ∃ e, F'.IsLift F j x e

variable {F' : MetricBundle T' V} {F : MetricBundle T V}

theorem IsIdentification.toIsIdentification (h : F'.IsIdentification F j) :
    T'.IsIdentification T j :=
  fun x hx => (h x hx).imp fun _ he => he.toFrameLift

variable [FiniteDimensional ℝ V] {k : T.cover.Index} {l : T'.cover.Index}

namespace IsLift

variable (h : F'.IsLift F j x e)
include h

/-- In any gauges the identifications of the fibres extend to a smooth map. -/
theorem exists_transition (hk : lift (j x) ∈ T.cover.source k) (hl : lift x ∈ T'.cover.source l) :
    ∃ A : Cover I' X' → V →L[ℝ] V,
      (∀ᶠ y in 𝓝 (lift x), ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ A y) ∧
      F'.cover.transition F.cover e k l =ᶠ[𝓝[insert (lift x) regular] lift x] A := by
  obtain ⟨A, hA, hA'⟩ := h.exists_transition_index
  refine ⟨fun y => (F.cover.change k (T.cover.index (lift (j x))) (e y)).comp ((A y).comp
    (F'.cover.change (T'.cover.index (lift x)) l y)), ?_, ?_⟩
  · filter_upwards [hA, e.open_source.mem_nhds h.lift_mem_source,
      h.tendsto_lift.eventually ((T.cover.isOpen_source k).mem_nhds hk),
      h.tendsto_lift.eventually ((T.cover.isOpen_source _).mem_nhds (T.cover.mem_source_index _)),
      (T'.cover.isOpen_source l).mem_nhds hl,
      (T'.cover.isOpen_source _).mem_nhds (T'.cover.mem_source_index _)] with y hy h1 h2 h3 h4 h5
    exact ((F.cover.contMDiffAt_change h2 h3).comp y (h.contMDiffAt h1)).clm_comp
      (hy.clm_comp (F'.cover.contMDiffAt_change h5 h4))
  · filter_upwards [hA'] with y hy
    refine ContinuousLinearMap.ext fun p => ?_
    simp [← hy, InstantonKnot.MetricBundle.transition_apply,
      InstantonKnot.MetricBundle.change_apply]

theorem exists_inverse (hk : lift (j x) ∈ T.cover.source k) (hl : lift x ∈ T'.cover.source l) :
    ∃ B : Cover I' X' → V →L[ℝ] V,
      (∀ᶠ y in 𝓝 (lift x), ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ B y) ∧
      (fun y => (F'.cover.transition F.cover e k l y).inverse)
        =ᶠ[𝓝[insert (lift x) regular] lift x] B := by
  obtain ⟨A, hA, hA'⟩ := h.exists_transition hk hl
  refine ⟨fun y => (A y).inverse, ?_, hA'.fun_comp ContinuousLinearMap.inverse⟩
  have h1 : range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V) ∈ 𝓝 (A (lift x)) := by
    rw [← hA'.eq_of_nhdsWithin (mem_insert _ _)]
    exact ContinuousLinearEquiv.nhds _
  filter_upwards [hA, hA.self_of_nhds.continuousAt.eventually h1] with y hy ⟨u, hu⟩
  have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (A y) :=
    hu ▸ contDiffAt_map_inverse u
  exact h2.comp_contMDiffAt hy

omit [FiniteDimensional ℝ V] in
/-- The readings of a section and of the one which is carried along `j`. -/
theorem read_comp {y : Cover I' X'} (hy : y ∈ e.source) (f : X → V) :
    F'.cover.read l ((f ∘ j) ∘ proj) y =
      (F'.cover.transition F.cover e k l y).inverse (F.cover.read k (f ∘ proj) (e y)) := by
  rw [InstantonKnot.MetricBundle.transition, ContinuousLinearMap.inverse_equiv]
  simp [InstantonKnot.MetricBundle.read, h.proj_apply hy]

/-- The inverse of a lift is one. -/
theorem symm : F.IsLift F' j.symm (j x) e.symm where
  toFrameLift := h.toFrameLift.symm
  isIdentification := by
    refine h.isIdentification.symm.of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    ext y
    exact and_congr_right fun hy => (h.toIsLift.symm.mem_regular_iff hy).symm
  exists_transition_index := by
    have h1 := h.toIsLift.symm
    rw [j.left_inv h.mem_source]
    obtain ⟨B, hB, hB'⟩ := h.exists_inverse (T.cover.mem_source_index (lift (j x)))
      (T'.cover.mem_source_index (lift x))
    have h2 := h1.tendsto_insert
    have h3 := h1.tendsto_lift
    rw [j.left_inv h.mem_source] at h2 h3
    refine ⟨B ∘ e.symm, ?_, ?_⟩
    · filter_upwards [h3.eventually hB, e.open_target.mem_nhds h1.lift_mem_source] with y hy hye
        using hy.comp y (h1.contMDiffAt hye)
    filter_upwards [h2.eventually hB',
      mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds h1.lift_mem_source)] with y hy hye
    rw [InstantonKnot.MetricBundle.transition_symm _ _ hye]
    exact hy

theorem isContinuousAt_comp {f : X → V} (hf : F.IsContinuousAt f (j x)) :
    F'.IsContinuousAt (f ∘ j) x := by
  obtain ⟨B, hB, hB'⟩ := h.exists_inverse (T.cover.mem_source_index (lift (j x)))
    (T'.cover.mem_source_index (lift x))
  have h1 : Tendsto e (𝓝[regular] lift x) (𝓝[regular] (lift (j x))) :=
    h.apply_lift ▸ (h.map_nhdsWithin h.lift_mem_source).le
  have h2 : ContinuousWithinAt (F.cover.read (T.cover.index (lift (j x))) (f ∘ proj) ∘ e) regular
      (lift x) := by
    rw [ContinuousWithinAt, Function.comp_apply, h.apply_lift]
    exact hf.tendsto.comp h1
  have h3 : F'.cover.read (T'.cover.index (lift x)) ((f ∘ j) ∘ proj)
      =ᶠ[𝓝[insert (lift x) regular] lift x]
        fun y => B y (F.cover.read (T.cover.index (lift (j x))) (f ∘ proj) (e y)) := by
    filter_upwards [hB', mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds h.lift_mem_source)]
      with y hy hye
    rw [← hy, h.read_comp hye]
  exact (hB.self_of_nhds.continuousAt.continuousWithinAt.clm_apply h2).congr_of_eventuallyEq
    (h3.filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
    (h3.eq_of_nhdsWithin (mem_insert _ _))

variable [I'.Boundaryless]

/-- The potentials correspond at the chosen point. -/
private theorem transition_form (hk : lift (j x) ∈ T.cover.source k)
    (hl : lift x ∈ T'.cover.source l) {A : Cover I' X' → V →L[ℝ] V}
    (hA : ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ A (lift x))
    (hA' : F'.cover.transition F.cover e k l =ᶠ[𝓝[insert (lift x) regular] lift x] A) (i : Fin n)
    (p : V) : A (lift x) (F'.cover.form l i (lift x) p) =
      Manifold.frameDeriv T'.cover.frame i A (lift x) p +
        F.cover.form k i (lift (j x)) (A (lift x) p) := by
  have hc := h.lift_mem_source
  have hk' : e (lift x) ∈ T.cover.source k := h.apply_lift ▸ hk
  -- the difference in the frame and in the frame of the gauge
  let D (i : Fin n) (y : Cover I' X') : V := A y (F'.cover.form l i y p) -
    Manifold.frameDeriv T'.cover.frame i A y p - F.cover.form k i (e y) (A y p)
  let G (a : Fin n) (y : Cover I' X') : V := A y (F'.cover.gaugeForm l a y p) -
    Manifold.frameDeriv (T'.cover.gauge l) a A y p -
      ∑ b, T'.cover.pushMatrix T.cover e k l (e y) a b • F.cover.gaugeForm k b (e y) (A y p)
  have hGD (a : Fin n) {y : Cover I' X'} (hy : y ∈ e.source) (hy' : y ∈ insert (lift x) regular)
      (hk : e y ∈ T.cover.source k) : G a y = ∑ i, T'.cover.turn l y a i • D i y := by
    have h1 : Manifold.frameDeriv (T'.cover.gauge l) a A y p =
        ∑ i, T'.cover.turn l y a i • Manifold.frameDeriv T'.cover.frame i A y p := by
      have h3 : Manifold.frameDeriv (T'.cover.gauge l) a A y =
          ∑ i, T'.cover.turn l y a i • Manifold.frameDeriv T'.cover.frame i A y :=
        (map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => map_smul _ _ _)
      rw [h3]
      simp
    have h2 : ∑ b, T'.cover.pushMatrix T.cover e k l (e y) a b •
        F.cover.gaugeForm k b (e y) (A y p) =
          ∑ i, T'.cover.turn l y a i • F.cover.form k i (e y) (A y p) := by
      simp only [h.toFrameLift.pushMatrix_eq hy hy' hk, InstantonKnot.MetricBundle.gaugeForm_apply]
      rw [InstantonKnot.sum_smul_sum_smul, Matrix.mul_assoc, T.cover.transpose_mul_turn, mul_one]
    show _ - _ - _ = _
    rw [h1, h2]
    simp only [D, smul_sub, Finset.sum_sub_distrib, InstantonKnot.MetricBundle.gaugeForm_apply,
      map_sum, map_smul]
  have hG (a : Fin n) : ContinuousAt (G a) (lift x) := by
    have h1 := (hA.clm_apply ((F'.cover.contMDiffAt_gaugeForm hl a).clm_apply
      (contMDiffAt_const (c := p)))).continuousAt
    have h2 := ((InstantonKnot.contMDiffAt_frameDeriv ((T'.cover.isLocalFrameOn_gauge l).contMDiffAt
      (T'.cover.isOpen_source l) hl a) hA).clm_apply (contMDiffAt_const (c := p))).continuousAt
    have h3 (b : Fin n) := ((h.toIsLift.contMDiffAt_pushMatrix hc hk' hl a b).smul
      ((((F.cover.contMDiffAt_gaugeForm hk' b).comp _ (h.contMDiffAt hc))).clm_apply
        (hA.clm_apply (contMDiffAt_const (c := p))))).continuousAt
    exact (h1.sub h2).sub (tendsto_finsetSum _ fun b _ => h3 b)
  have h0 (a : Fin n) : G a =ᶠ[𝓝[regular] lift x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((e.isOpen_inter_preimage
      (T.cover.isOpen_source k)).mem_nhds ⟨hc, hk'⟩), mem_nhdsWithin_of_mem_nhds
        ((T'.cover.isOpen_source l).mem_nhds hl), mem_nhdsWithin_of_mem_nhds
          (eventually_nhdsWithin_iff.1 hA').eventually_nhds] with y hy hye hyl hyA
    have h1 : F'.cover.transition F.cover e k l =ᶠ[𝓝 y] A := by
      filter_upwards [hyA, isOpen_regular.mem_nhds hy] with z hz hz' using hz (.inr hz')
    rw [hGD a hye.1 (.inr hy) hye.2]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 : F'.cover.transition F.cover e k l y (F'.cover.form l i y p) =
        Manifold.frameDeriv T'.cover.frame i (F'.cover.transition F.cover e k l) y p +
          F.cover.form k i (e y) (F'.cover.transition F.cover e k l y p) :=
      h.isIdentification.transition_form i p ⟨hye.1, hy⟩ hye.2 hyl
    rw [Manifold.frameDeriv, h1.mfderiv_eq, h1.eq_of_nhds] at h2
    have h3 : D i y = 0 := sub_eq_zero.2 (sub_eq_iff_eq_add'.2 h2)
    rw [h3, smul_zero]
  have h1 (a : Fin n) : G a (lift x) = 0 := tendsto_nhds_unique
    ((hG a).continuousWithinAt (s := regular)).tendsto (tendsto_const_nhds.congr' (h0 a).symm)
  have h2 := InstantonKnot.sum_smul_sum_smul (T'.cover.turn l (lift x)).transpose
    (T'.cover.turn l (lift x)) (fun i => D i (lift x)) i
  simp only [← hGD _ hc (mem_insert _ _) hk', h1, T'.cover.transpose_mul_turn, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_zero,
    Finset.sum_const_zero] at h2
  have h3 := sub_eq_iff_eq_add'.1 (sub_eq_zero.1 h2.symm)
  rwa [h.apply_lift] at h3

end IsLift

namespace IsIdentification

variable (h : F'.IsIdentification F j)
include h

/-- The inverse of an identification is one. -/
theorem symm : F.IsIdentification F' j.symm := fun y hy => by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
  obtain ⟨e, he⟩ := h x hx
  exact ⟨_, he.symm⟩

variable [I'.Boundaryless]

private theorem contMDiffAt_read_comp {a : WithTop ℕ∞} (ha : a ≤ ∞) {f : X → V} (hx : x ∈ j.source)
    (hc : ∀ᶠ y in 𝓝 (j x), F.IsContinuousAt f y) (hf : ContMDiffAt I 𝓘(ℝ, V) a
      (F.cover.read (T.cover.index (lift (j x))) (f ∘ proj)) (lift (j x))) :
    ContMDiffAt I' 𝓘(ℝ, V) a
      (F'.cover.read (T'.cover.index (lift x)) ((f ∘ j) ∘ proj)) (lift x) := by
  obtain ⟨e, he⟩ := h x hx
  obtain ⟨B, hB, hB'⟩ := he.exists_inverse (T.cover.mem_source_index (lift (j x)))
    (T'.cover.mem_source_index (lift x))
  refine contMDiffAt_read_of_regular (T'.cover.mem_source_index _) ?_
    ((hB.self_of_nhds.of_le ha).clm_apply
    (hf.comp_of_eq ((he.contMDiffAt he.lift_mem_source).of_le ha) he.apply_lift)) ?_
  · rw [proj_lift]
    filter_upwards [(j.continuousAt hx).eventually hc, j.open_source.mem_nhds hx] with y hy hyj
    obtain ⟨e', he'⟩ := h y hyj
    exact he'.isContinuousAt_comp hy
  · filter_upwards [hB'.filter_mono (nhdsWithin_mono _ (subset_insert _ _)),
      mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he.lift_mem_source)] with y hy hye
    rw [he.read_comp hye]
    exact congrArg (fun L : V →L[ℝ] V => L _) hy

variable [I.Boundaryless] {f : X → V}

private theorem isDiffAt_comp (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) :
    F'.IsDiffAt (f ∘ j) x :=
  h.contMDiffAt_read_comp (by simp) hx (hf.eventually.mono fun _ h => h.isContinuousAt) hf

private theorem isSmoothAt_comp (hx : x ∈ j.source) (hf : F.IsSmoothAt f (j x)) :
    F'.IsSmoothAt (f ∘ j) x :=
  h.contMDiffAt_read_comp le_rfl hx (hf.eventually_isDiffAt.mono fun _ h => h.isContinuousAt) hf

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] h [I'.Boundaryless]
  [I.Boundaryless] in
private theorem comp_symm_eventuallyEq (f : X → V) (hx : x ∈ j.source) :
    f =ᶠ[𝓝 (j x)] (f ∘ j) ∘ j.symm := by
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
  exact congrArg f (j.right_inv hy).symm

/-- Differentiable sections are carried to differentiable sections. -/
theorem isDiffAt_comp_iff (hx : x ∈ j.source) : F'.IsDiffAt (f ∘ j) x ↔ F.IsDiffAt f (j x) :=
  ⟨fun hf => (h.symm.isDiffAt_comp (j.map_source hx) (by rwa [j.left_inv hx])).congr_of_eventuallyEq
    (comp_symm_eventuallyEq f hx), h.isDiffAt_comp hx⟩

/-- **Smooth sections are carried to smooth sections.** -/
theorem isSmoothAt_comp_iff (hx : x ∈ j.source) : F'.IsSmoothAt (f ∘ j) x ↔ F.IsSmoothAt f (j x) :=
  ⟨fun hf => (h.symm.isSmoothAt_comp (j.map_source hx)
    (by rwa [j.left_inv hx])).congr_of_eventuallyEq (comp_symm_eventuallyEq f hx),
      h.isSmoothAt_comp hx⟩

/-- **Derivatives agree.** -/
theorem deriv_comp (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) (i : Fin n) :
    F'.deriv i (f ∘ j) x = F.deriv i f (j x) := by
  obtain ⟨e, he⟩ := h x hx
  have hk := T.cover.mem_source_index (lift (j x))
  have hl := T'.cover.mem_source_index (lift x)
  set k := T.cover.index (lift (j x))
  set l := T'.cover.index (lift x)
  obtain ⟨A, hA, hA'⟩ := he.exists_transition hk hl
  replace hA := hA.self_of_nhds
  have hc := he.lift_mem_source
  have hf' := (h.isDiffAt_comp_iff hx).2 hf
  set u := F'.cover.read l ((f ∘ j) ∘ proj) with hu
  have hB := ContMDiffAt.comp_of_eq hf ((he.contMDiffAt hc).of_le (by simp)) he.apply_lift
  have h1 : (fun y => A y (u y)) =ᶠ[𝓝 (lift x)] F.cover.read k (f ∘ proj) ∘ e := by
    refine eventuallyEq_of_contMDiffAt ((hA.of_le (by simp)).clm_apply hf') hB ?_
    filter_upwards [hA'.filter_mono (nhdsWithin_mono _ (subset_insert _ _)),
      mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hc)] with y hy hye
    rw [← hy]
    simp [hu, InstantonKnot.MetricBundle.transition_apply, InstantonKnot.MetricBundle.read,
      he.proj_apply hye]
  have h2 := InstantonKnot.frameDeriv_fun_apply T'.cover.frame i (hA.mdifferentiableAt (by simp))
    (ContMDiffAt.mdifferentiableAt hf' one_ne_zero)
  have h3 : frameDeriv T'.cover.frame i (fun y => A y (u y)) (lift x) =
      frameDeriv T.cover.frame i (F.cover.read k (f ∘ proj)) (lift (j x)) := by
    have hv : MDifferentiableAt I 𝓘(ℝ, V) (F.cover.read k (f ∘ proj)) (e (lift x)) :=
      he.apply_lift ▸ ContMDiffAt.mdifferentiableAt hf one_ne_zero
    rw [frameDeriv, h1.mfderiv_eq, mfderiv_comp _ hv
      ((he.contMDiffAt hc).mdifferentiableAt (by simp))]
    refine (congrArg (mfderiv I 𝓘(ℝ, V) (F.cover.read k (f ∘ proj)) (e (lift x)))
      (he.mfderiv_frame i hc (mem_insert _ _))).trans ?_
    rw [he.apply_lift]
    rfl
  have h4 (w : V) : F.cover.turn k (lift (j x)) w = A (lift x) (F'.cover.turn l (lift x) w) := by
    rw [← hA'.eq_of_nhdsWithin (mem_insert _ _), InstantonKnot.MetricBundle.transition_apply,
      LinearIsometryEquiv.symm_apply_apply, he.apply_lift]
  have h5 := he.transition_form hk hl hA hA' i (u (lift x))
  have h6 := h1.eq_of_nhds
  rw [Function.comp_apply, he.apply_lift] at h6
  refine (F.cover.turn k (lift (j x))).injective ?_
  rw [h4, deriv, deriv, InstantonKnot.MetricBundle.turn_deriv hl
    (ContMDiffAt.mdifferentiableAt hf' one_ne_zero), InstantonKnot.MetricBundle.turn_deriv hk
      (ContMDiffAt.mdifferentiableAt hf one_ne_zero), map_add, ← hu, h5, ← h3, h2, ← h6]
  abel

end IsIdentification

end MetricBundle

section Restrict

theorem MetricFrame.IsLift.restrOpen (h : T'.IsLift T j x e) {s : Set X'} (hs : IsOpen s)
    (hx : x ∈ s) : T'.IsLift T (j.restrOpen s hs) x
      (e.restrOpen (proj ⁻¹' s) (hs.preimage continuous_proj)) where
  toIsLift := h.toIsLift.restrOpen hs hx
  mfderiv_frame i _ hy hy' := h.mfderiv_frame i hy.1 hy'

/-- Part of an identification is one. -/
theorem MetricFrame.IsIdentification.restrOpen (h : T'.IsIdentification T j) {s : Set X'}
    (hs : IsOpen s) : T'.IsIdentification T (j.restrOpen s hs) := fun x hx => by
  obtain ⟨e, he⟩ := h x hx.1
  exact ⟨_, he.restrOpen hs hx.2⟩

/-- Part of an identification is one. -/
theorem MetricBundle.IsIdentification.restrOpen {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V}
    (h : F'.IsIdentification F j) {s : Set X'} (hs : IsOpen s) :
    F'.IsIdentification F (j.restrOpen s hs) := fun x hx => by
  obtain ⟨e, he⟩ := h x hx.1
  refine ⟨_, he.toFrameLift.restrOpen hs hx.2, (he.isIdentification.restrOpen
    (hs.preimage continuous_proj)).of_eqOnSource ⟨?_, fun _ _ => rfl⟩, he.exists_transition_index⟩
  exact inter_right_comm _ _ _

end Restrict

section Trans

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {T'' : MetricFrame I'' X'' n}
  {i : OpenPartialHomeomorph X'' X'} {x : X''}
  {e' : OpenPartialHomeomorph (Cover I'' X'') (Cover I' X')}

theorem MetricFrame.IsLift.trans (h : T''.IsLift T' i x e') (h' : T'.IsLift T j (i x) e) :
    T''.IsLift T (i.trans j) x (e'.trans e) where
  toIsLift := h.toIsLift.trans h'.toIsLift
  mfderiv_frame m {y} hy hy' := by
    have h1 := mfderiv_comp y ((h'.contMDiffAt hy.2).mdifferentiableAt (by simp))
      ((h.contMDiffAt hy.1).mdifferentiableAt (by simp))
    have h2 : e' y ∈ insert (lift (i x)) regular :=
      hy'.imp (fun h3 : y = lift x => by rw [h3, h.apply_lift]) (h.mem_regular_iff hy.1).2
    refine (congrArg (fun L : TangentSpace I'' y →L[ℝ] TangentSpace I (e (e' y)) =>
      L (T''.cover.frame m y)) h1).trans ?_
    exact (congrArg (mfderiv I' I e (e' y)) (h.mfderiv_frame m hy.1 hy')).trans
      (h'.mfderiv_frame m hy.2 h2)

/-- Identifications compose. -/
theorem MetricFrame.IsIdentification.trans (h : T''.IsIdentification T' i)
    (h' : T'.IsIdentification T j) : T''.IsIdentification T (i.trans j) := fun x hx => by
  obtain ⟨e', he'⟩ := h x hx.1
  obtain ⟨e, he⟩ := h' (i x) hx.2
  exact ⟨_, he'.trans he⟩

/-- Identifications compose. -/
theorem MetricBundle.IsIdentification.trans {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F'' : MetricBundle T'' V}
    {F' : MetricBundle T' V} {F : MetricBundle T V} (h : F''.IsIdentification F' i)
    (h' : F'.IsIdentification F j) : F''.IsIdentification F (i.trans j) := fun x hx => by
  obtain ⟨e', he'⟩ := h x hx.1
  obtain ⟨e, he⟩ := h' (i x) hx.2
  refine ⟨_, he'.toFrameLift.trans he.toFrameLift, (he'.isIdentification.trans
    he.isIdentification).of_eqOnSource ⟨?_, fun _ _ => rfl⟩, ?_⟩
  · ext y
    refine ⟨fun hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2, (he'.mem_regular_iff hy.1.1).2 hy.2⟩,
      fun hy => ⟨⟨hy.1.1, hy.2.1⟩, hy.1.2⟩⟩
  · obtain ⟨A', hA', h1⟩ := he'.exists_transition_index
    obtain ⟨A, hA, h2⟩ := he.exists_transition_index
    refine ⟨fun y => (A (e' y)).comp (A' y), ?_, ?_⟩
    · filter_upwards [hA', he'.tendsto_lift.eventually hA,
        e'.open_source.mem_nhds he'.lift_mem_source] with y hy hy' hye
        using (hy'.comp y (he'.contMDiffAt hye)).clm_comp hy
    filter_upwards [h1, he'.tendsto_insert.eventually h2] with y hy hy'
    rw [← hy, ← hy']
    exact ContinuousLinearMap.ext fun p => by
      simp [InstantonKnot.MetricBundle.transition_apply]

end Trans

section Constructions

theorem MetricFrame.IsIdentification.of_eqOnSource {i : OpenPartialHomeomorph X' X}
    (h : T'.IsIdentification T j) (hi : i ≈ j) : T'.IsIdentification T i := fun x hx => by
  obtain ⟨e, he⟩ := h x (hi.source_eq ▸ hx)
  exact ⟨e, he.toIsLift.of_eqOnSource hi, he.mfderiv_frame⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F' : MetricBundle T' V}
  {F : MetricBundle T V}

/-- A partial homeomorphism which agrees with an identification on its source is one. -/
theorem MetricBundle.IsIdentification.of_eqOnSource {i : OpenPartialHomeomorph X' X}
    (h : F'.IsIdentification F j) (hi : i ≈ j) : F'.IsIdentification F i := fun x hx => by
  obtain ⟨e, he⟩ := h x (hi.source_eq ▸ hx)
  refine ⟨e, ⟨he.toIsLift.of_eqOnSource hi, he.mfderiv_frame⟩, he.isIdentification, ?_⟩
  rw [hi.eqOn hx]
  exact he.exists_transition_index

/-- If the lift identifies the manifolds with their frames, then it does so for the orbifolds. -/
theorem MetricFrame.IsLift.of_cover (h : OrbifoldSpace.IsLift j x e)
    (he : T'.cover.IsIdentification T.cover e) : T'.IsLift T j x e :=
  ⟨h, fun i _ hy _ => he.mfderiv_frame i _ hy⟩

/-- If the lift identifies the bundles over the manifolds, then it does so over the orbifolds. -/
theorem MetricBundle.IsLift.of_cover (h : OrbifoldSpace.IsLift j x e)
    (he : F'.cover.IsIdentification F.cover e) : F'.IsLift F j x e where
  toFrameLift := .of_cover h he.toIsIdentification
  isIdentification := he.restrOpen isOpen_regular
  exists_transition_index := by
    refine ⟨_, ?_, .rfl⟩
    filter_upwards [e.open_source.mem_nhds h.lift_mem_source, h.tendsto_lift.eventually
      ((T.cover.isOpen_source _).mem_nhds (T.cover.mem_source_index _)),
      (T'.cover.isOpen_source _).mem_nhds (T'.cover.mem_source_index _)] with y hy h1 h2
      using he.contMDiffAt_transition hy h1 h2

/-- An open set is identified with itself. -/
theorem MetricBundle.isIdentification_ofSet [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {s : Set X} (hs : IsOpen s) : F.IsIdentification F (OpenPartialHomeomorph.ofSet s hs) :=
  fun _ hx => ⟨_, .of_cover (isLift_ofSet hs hx) (F.cover.isIdentification_ofSet _)⟩

theorem MetricBundle.isIdentification_refl [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    F.IsIdentification F (OpenPartialHomeomorph.refl X) :=
  (F.isIdentification_ofSet isOpen_univ).of_eqOnSource ⟨rfl, fun _ _ => rfl⟩

end Constructions

end FurtherProofs.Orbifold
