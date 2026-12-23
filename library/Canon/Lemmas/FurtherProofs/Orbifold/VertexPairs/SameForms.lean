/-
One-forms over orbifolds with the same parallel sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PointSections
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidParts
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# One-forms with the same parallel sections

At a regular point of an orbifold there are sections of a bundle of quaternion algebras with any
value which are parallel there.  They determine the one-form of a connection.  So connections over
two open sets fit together if they have the same parallel sections at the regular points where the
sets meet.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_covForm_eq_zero`,
  `FurtherProofs.Orbifold.QuaternionBundle.eq_of_forall_covForm`: sections which are parallel at a
  point.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConnection_union`: connections over two open
  sets.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_push`: connections which are carried
  over by a map of bundles.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap headForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- Sections which agree on a dense set agree where they are smooth. -/
theorem MetricBundle.eq_of_frequently {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : MetricBundle T V} {f g : X → V} {x : X} (hf : F.IsSmoothAt f x) (hg : F.IsSmoothAt g x)
    (h : ∃ᶠ z in 𝓝 (lift x : Cover I X), f (proj z) = g (proj z)) : f x = g x := by
  have h1 := tendsto_nhds_unique_of_frequently_eq (ContMDiffAt.continuousAt hf).tendsto
    (ContMDiffAt.continuousAt hg).tendsto (h.mono fun z hz => congrArg (F.cover.turn _ z) hz)
  have h2 := (F.cover.turn _ _).injective h1
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h2

namespace QuaternionBundle

variable [I.Boundaryless] {F : QuaternionBundle T}
  {A A' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X}

omit [I.Boundaryless] in
/-- **Sections which are parallel at a regular point**, with any value. -/
theorem exists_covForm_eq_zero (F : QuaternionBundle T) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (hx : lift x ∈ (regular : Set (Cover I X))) (w : ℍ[ℝ]) :
    ∃ φ, F.IsSmoothAt φ x ∧ φ x = w ∧ F.covForm A φ x = 0 := by
  obtain ⟨τ, hτs, hτ, hτ'⟩ := F.cover.exists_deriv_eq (lift x) w fun i => -⁅A x i, w⁆
  obtain ⟨W, hW, hxW, -, hinj⟩ := exists_injOn_proj hx
  have : Nonempty (Cover I X) := ⟨lift x⟩
  have h1 : (τ ∘ Function.invFunOn proj W) ∘ proj =ᶠ[𝓝 (lift x)] τ := by
    filter_upwards [hW.mem_nhds hxW] with z hz
    exact congrArg τ (hinj.leftInvOn_invFunOn hz)
  have h2 := h1.self_of_nhds
  rw [Function.comp_apply, proj_lift, hτ] at h2
  refine ⟨τ ∘ Function.invFunOn proj W, hτs.congr_of_eventuallyEq h1, h2, PiLp.ext fun i => ?_⟩
  rw [covForm_apply, h2]
  refine (congrArg (· + _) ((InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1 i).trans
    (hτ' i))).trans ?_
  exact neg_add_cancel _

omit [I.Boundaryless] in
/-- One-forms are equal at a point if sections with all values are parallel for both. -/
theorem eq_of_forall_covForm (hA : ∀ i, (A x i).re = 0) (hA' : ∀ i, (A' x i).re = 0)
    (h : ∀ w, ∃ φ, φ x = w ∧ F.covForm A φ x = 0 ∧ F.covForm A' φ x = 0) : A x = A' x := by
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun w => ?_)
  · rw [Quaternion.re_sub, hA, hA', sub_zero]
  · obtain ⟨φ, rfl, h1, h2⟩ := h w
    have h3 := congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) (h1.trans h2.symm)
    rw [covForm_apply, covForm_apply] at h3
    have h4 := add_left_cancel h3
    rw [Ring.lie_def, Ring.lie_def] at h4
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h4, sub_self]

/-- **Connections over two parts** which agree at the regular points where the parts meet. -/
theorem exists_isConnection_union {S S' : Set X} (hS : IsOpen S) (hS' : IsOpen S')
    (hu : S ∪ S' = univ) (hA : ∀ x ∈ S, F.forms.IsSmoothAt A x ∧ ∀ i, (A x i).re = 0)
    (hA' : ∀ x ∈ S', F.forms.IsSmoothAt A' x ∧ ∀ i, (A' x i).re = 0)
    (h : ∀ x ∈ S ∩ S', lift x ∈ (regular : Set (Cover I X)) → A x = A' x) :
    ∃ B, F.IsConnection B ∧ EqOn B A S ∧ EqOn B A' S' := by
  classical
  have h1 (x) (hx : x ∈ S) (hx' : x ∈ S') : A x = A' x := by
    refine MetricBundle.eq_of_frequently (hA x hx).1 (hA' x hx').1 ?_
    refine (mem_closure_iff_frequently.1 (dense_regular (lift x))).mp ?_
    have h2 : S ∩ S' ∈ 𝓝 (proj (lift x : Cover I X)) :=
      (hS.inter hS').mem_nhds (by rw [proj_lift]; exact ⟨hx, hx'⟩)
    filter_upwards [continuous_proj.continuousAt.preimage_mem_nhds h2] with z hz hr
    exact h _ hz (lift_mem_regular_iff.2 hr)
  have h2 : EqOn (S.piecewise A A') A' S' := fun x hx' => by
    by_cases hx : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hx, h1 x hx hx']
    · rw [piecewise_eq_of_notMem _ _ _ hx]
  have h3 (x : X) : F.forms.IsSmoothAt (S.piecewise A A') x ∧
      ∀ i, (S.piecewise A A' x i).re = 0 := by
    rcases hu.ge (mem_univ x) with hx | hx
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact ⟨(hA x hx).1.congr_of_eventuallyEq (by
        filter_upwards [hS.mem_nhds hx] with y hy using piecewise_eq_of_mem _ _ _ hy), (hA x hx).2⟩
    · rw [h2 hx]
      exact ⟨(hA' x hx).1.congr_of_eventuallyEq (by
        filter_upwards [hS'.mem_nhds hx] with y hy using h2 hy), (hA' x hx).2⟩
  exact ⟨S.piecewise A A', ⟨MetricBundle.isSmooth_iff.2 fun x => (h3 x).1, fun x => (h3 x).2⟩,
    piecewise_eqOn _ _ _, h2⟩

omit [I.Boundaryless] in
/-- Covariant derivatives of sections which do not depend on the time. -/
theorem covForm_comp_snd (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) {f : X → ℍ[ℝ]} {p : ℝ × X}
    (hf : F.IsSmoothAt f p.2) :
    F.cylinder.covForm (fun q => headForm n ℍ[ℝ] (A q.2)) (fun q => f q.2) p =
      headForm n ℍ[ℝ] (F.covForm A f p.2) := by
  have h1 := (MetricBundle.IsSmoothAt.comp_snd (F := F.toMetricBundle) hf).isDiffAt
  refine PiLp.ext fun i => ?_
  rw [covForm_apply]
  induction i using Fin.cases with
  | zero =>
    have h2 := (MetricBundle.hasDerivAt_cylinder h1).unique (hasDerivAt_const p.1 (f p.2))
    refine (congrArg (· + _) h2).trans ?_
    simp [InstantonKnot.headForm_apply, Ring.lie_def]
  | succ i =>
    exact congrArg (· + _) (MetricBundle.cylinder_deriv_succ h1 i)

/-- The curvature of a connection which does not depend on the time. -/
theorem curvature_comp_snd (hA : F.IsConnection A) {p : ℝ × X}
    (h0 : ∀ i l, F.curvature A i l p.2 = 0) (i l : Fin (n + 1)) :
    F.cylinder.curvature (fun q => headForm n ℍ[ℝ] (A q.2)) i l p = 0 := by
  have h1 : F.cylinder.forms.IsDiffAt (fun q => headForm n ℍ[ℝ] (A q.2)) p :=
    (F.toMetricBundle.isParallel_headForm.isSmooth hA.1.comp_snd).isDiffAt p
  have h2 (l : Fin n) :
      F.cylinder.curvature (fun q => headForm n ℍ[ℝ] (A q.2)) 0 l.succ p = 0 := by
    have h2 : F.deriv l (fun _ => 0) p.2 = 0 :=
      MetricBundle.deriv_eq_zero_of_notMem_tsupport l (by simp [tsupport])
    refine (curvature_cylinder_zero h1 l).trans ?_
    simp [InstantonKnot.headForm_apply, h2, Ring.lie_def]
  induction i using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero =>
      have h3 := eq_neg_iff_add_eq_zero.1 (curvature_swap (F := F.cylinder)
        (A := fun q => headForm n ℍ[ℝ] (A q.2)) 0 0 p)
      rwa [← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h3
    | succ l => exact h2 l
  | succ i =>
    induction l using Fin.cases with
    | zero => rw [curvature_swap, h2, neg_zero]
    | succ l => exact (curvature_cylinder_succ h1 i l).trans (h0 i l)

/-- **Connections which do not depend on the time.** -/
theorem IsConnection.comp_snd (hA : F.IsConnection A) :
    F.cylinder.IsConnection fun p => headForm n ℍ[ℝ] (A p.2) :=
  ⟨F.toMetricBundle.isParallel_headForm.isSmooth hA.1.comp_snd, fun p => Fin.cases rfl (hA.2 p.2)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Parallel sections** are carried to parallel sections. -/
theorem IsBundleMap.covForm_push (h : F'.IsBundleMap F j U B b) (hj : T'.IsPositive T j)
    {x : X'} (hx : x ∈ j.source) {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {A' : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : formMap (B x) (U x).symm (A (j x)) + b x = A' x)
    {ψ : X' → ℍ[ℝ]} (hψ : F'.IsSmoothAt ψ x) (h0 : F'.covForm A' ψ x = 0) :
    F.IsSmoothAt (fun y => U (j.symm y) (ψ (j.symm y))) (j x) ∧
      F.covForm A (fun y => U (j.symm y) (ψ (j.symm y))) (j x) = 0 := by
  have h1 : F.IsSmoothAt (fun y => U (j.symm y) (ψ (j.symm y))) (j x) :=
    (h.symm hj).isSmoothAt_comp (j.map_source hx) ((j.left_inv hx).symm ▸ hψ)
  refine ⟨h1, ?_⟩
  have h2 := h.covForm_comp hx (A := A) h1.isDiffAt
  have h3 : (fun y => (U y).symm (U (j.symm (j y)) (ψ (j.symm (j y))))) =ᶠ[𝓝 x] ψ := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [j.left_inv hy, LinearIsometryEquiv.symm_apply_apply]
  have h4 : F'.covForm (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
      (fun y => (U y).symm (U (j.symm (j y)) (ψ (j.symm (j y))))) x = 0 := by
    rw [← h0]
    refine PiLp.ext fun i => ?_
    rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq h3, hA,
      j.left_inv hx, LinearIsometryEquiv.symm_apply_apply]
  rw [h4] at h2
  have h5 := congrArg (formMap (B x)⁻¹ (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h2
  rw [map_zero, InstantonKnot.formMap_formMap,
    Matrix.nonsing_inv_mul _ (h.det_pos hj hx).ne'.isUnit] at h5
  simpa using h5.symm

/-- **Connections are carried over** by maps of bundles.  They are flat where the given ones are. -/
theorem IsBundleMap.exists_push (h : F'.IsBundleMap F j U B b) (hj : T'.IsPositive T j)
    {A : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F'.IsConnection A) :
    ∃ A', (∀ x ∈ j.source, formMap (B x) (U x).symm (A' (j x)) + b x = A x) ∧
      (∀ y ∈ j.target, F.forms.IsSmoothAt A' y ∧ ∀ i, (A' y i).re = 0) ∧
        ∀ x ∈ j.source, (∀ᶠ z in 𝓝 x, ∀ i l, F'.curvature A i l z = 0) →
          ∀ i l, F.curvature A' i l (j x) = 0 := by
  have hs := h.symm hj
  refine ⟨fun y => formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j.symm y)) +
      -formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y)),
    fun x hx => ?_, fun y hy => ⟨?_, fun i => ?_⟩, fun x hx h0 i l => ?_⟩
  · simp only [j.left_inv hx, ← sub_eq_add_neg]
    rw [← map_sub, InstantonKnot.formMap_formMap,
      Matrix.mul_nonsing_inv _ (h.det_pos hj hx).ne'.isUnit]
    simp
  · exact (hs.isSmoothAt_form hy (hA.1.isSmoothAt _)).add (hs.isSmoothAt_shift hy)
  · have h2 : (formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j.symm y)) i).re =
        0 := by
      rw [InstantonKnot.formMap_apply_eq]
      refine (InstantonKnot.re_apply_of_map_mul (h.map_mul _) _).trans
        (InstantonKnot.QuaternionBundle.re_sum_eq_zero fun i => ?_)
      rw [Quaternion.re_smul, hA.2, smul_zero]
    exact (congrArg₂ (· + ·) h2 (hs.re_eq_zero y i)).trans (add_zero 0)
  · have hy := j.map_source hx
    obtain ⟨e, W, C, c, he⟩ := hs.exists_lift hy
    have h1 := hs.isFibreMap_forms.eventuallyEq he.isFibreLift_forms (hA.1.isDiffAt _)
    refine (InstantonKnot.QuaternionBundle.curvature_congr (h1.add (hs.shift_eventuallyEq he))
      i l).trans (he.isBundleMap.curvature_eq_zero he.lift_mem_source
        (isConnection_comp_proj_iff.2 hA) ?_ i l)
    have h2 : Tendsto proj (𝓝 (e (lift (j x)))) (𝓝 x) :=
      continuous_proj.tendsto' _ _ (by rw [he.apply_lift, proj_lift, j.left_inv hx])
    filter_upwards [h2.eventually h0] with z hz i l
    exact (curvature_proj (hA.1.isDiffAt _) i l).trans (hz i l)

end QuaternionBundle

end FurtherProofs.Orbifold
