/-
Signs which belong to the ends of a continuous path of two-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.StructureMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothNear
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.HomotopicForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingParts

/-!
# Signs and continuous paths of two-forms

Let the two-forms of a continuous path over a four-orbifold have no zeros, and let their squares not
be negative.  They need not be smooth between the ends of the path.  Their self-dual parts are near
to smooth ones.  So signs which belong to one end of the path belong to the other one.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsFormPath`: continuous paths of two-forms.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.of_isFormPath`: **the same signs**
  belong to the ends of a path.
-/

open scoped Manifold Matrix Topology
open Filter Set
open FurtherProofs.InstantonKnot (fieldForm headForm norm_headForm)
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open MetricBundle (trivial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- The two-forms `a s` for `0 ≤ s ≤ 1` are a continuous path.  They have no zeros, and their
squares are not negative.  Off the set `K` they are convex combinations of the ends of the path.  At
a point only the regular points near it are considered. -/
structure MetricFrame.IsFormPath (T : MetricFrame I M 4) (K : Set M)
    (a : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  continuousWithinAt {k : T.cover.Index} {s : ℝ} {y : Cover I M} :
    s ∈ Icc (0 : ℝ) 1 → y ∈ T.cover.source k → ContinuousWithinAt (fun q : ℝ × Cover I M =>
      T.cover.turn k q.2 * a q.1 (proj q.2) * (T.cover.turn k q.2).transpose)
        (Icc 0 1 ×ˢ regular) (s, y)
  transpose_eq {s : ℝ} (x : M) : s ∈ Icc (0 : ℝ) 1 → (a s x).transpose = -a s x
  nonneg {s : ℝ} (x : M) : s ∈ Icc (0 : ℝ) 1 →
    0 ≤ a s x 0 1 * a s x 2 3 - a s x 0 2 * a s x 1 3 + a s x 0 3 * a s x 1 2
  ne_zero {s : ℝ} (x : M) : s ∈ Icc (0 : ℝ) 1 → a s x ≠ 0
  mem_segment {s : ℝ} {x : M} : s ∈ Icc (0 : ℝ) 1 → x ∉ K → a s x ∈ segment ℝ (a 0 x) (a 1 x)

/-- **An orienting two-form** is a constant path. -/
theorem MetricFrame.IsOrientingForm.isFormPath {T : MetricFrame I M 4}
    {a : M → Matrix (Fin 4) (Fin 4) ℝ} (ha : T.IsOrientingForm a) (K : Set M) :
    T.IsFormPath K fun _ => a where
  continuousWithinAt {k s y} _ hy := by
    have h1 : ContinuousAt (fun y => MetricFrame.tensor
        (T.cover.turn k y * a (proj y) * (T.cover.turn k y)ᵀ)) y :=
      ((InstantonKnot.MetricBundle.isSmoothAt_iff hy).1
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt ha.isSmooth y)).continuousAt.congr
          (.of_forall fun y => MetricFrame.read_tensor k _ y)
    have h2 : Continuous fun P : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ =>
        (fun i l => P i l : Matrix (Fin 4) (Fin 4) ℝ) := by fun_prop
    exact ((h2.continuousAt.comp h1).comp_of_eq continuousAt_snd rfl).continuousWithinAt
  transpose_eq x _ := ha.transpose_eq x
  nonneg x _ := ha.nonneg x
  ne_zero x _ := ha.ne_zero x
  mem_segment _ _ := left_mem_segment ..

section Parts

variable {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M'] {T' : MetricFrame I' M' 4}
  {j : OpenPartialHomeomorph M' M}

/-- The self-dual part of a two-form, made of length one. -/
private def unitPart (a : Matrix (Fin 4) (Fin 4) ℝ) : PiLp 2 fun _ : Fin 3 => ℝ :=
  NormedSpace.normalize (WithLp.toLp 2 (selfDual a))

/-- The self-dual part in a gauge. -/
private theorem turn_unitPart (k : T'.cover.Index) (y : Cover I' M')
    {a : Matrix (Fin 4) (Fin 4) ℝ} (ha : aᵀ = -a) :
    (trivial T' ℝ).values.cover.turn k y (fieldForm (unitPart a)) =
      fieldForm (unitPart (T'.cover.turn k y * a * (T'.cover.turn k y)ᵀ)) := by
  set L := (trivial T' ℝ).values.cover.turn k y
  set R := T'.cover.turn k y
  have h1 : L (headForm 3 ℝ (WithLp.toLp 2 (selfDual a))) =
      headForm 3 ℝ (WithLp.toLp 2 (selfDual (R * a * Rᵀ))) :=
    WithLp.ofLp_injective 2 (InstantonKnot.fieldForm_turn (T'.cover.turn_mem k y) ha).symm
  have h2 := congrArg norm h1
  rw [LinearIsometryEquiv.norm_map, norm_headForm, norm_headForm] at h2
  change L (headForm 3 ℝ (NormedSpace.normalize _)) = headForm 3 ℝ (NormedSpace.normalize _)
  rw [NormedSpace.normalize, NormedSpace.normalize, map_smul, map_smul, map_smul, h1, h2]

/-- The self-dual part depends continuously on the two-form. -/
private theorem continuousAt_unitPart {a : Matrix (Fin 4) (Fin 4) ℝ} (ha : selfDual a ≠ 0) :
    ContinuousAt unitPart a := by
  have h1 : Continuous fun a : Matrix (Fin 4) (Fin 4) ℝ => selfDual a := by
    refine continuous_pi fun i => ?_
    have h (i j) : Continuous fun a : Matrix (Fin 4) (Fin 4) ℝ => a i j :=
      continuous_id.matrix_elem i j
    exact (h _ _).add (h _ _)
  have h2 : Continuous fun a : Matrix (Fin 4) (Fin 4) ℝ => WithLp.toLp 2 (selfDual a) :=
    (PiLp.continuous_toLp 2 _).comp h1
  exact (h2.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 fun h => ha (congrArg WithLp.ofLp h))).smul
    h2.continuousAt

/-- The self-dual part of the pull-back of the two-form `a` along lifts, made of length one. -/
private def pulledPart (T' : MetricFrame I' M' 4) (T : MetricFrame I M 4)
    (a : M → Matrix (Fin 4) (Fin 4) ℝ) (e : M' → OpenPartialHomeomorph (Cover I' M') (Cover I M))
    (x : M') : PiLp 2 fun _ : Fin 3 => ℝ :=
  unitPart (pullMatrix T' T a (e x) (lift x))

variable {K : Set M} {a : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ}

private theorem norm_pulledPart [I'.Boundaryless] (ha : T.IsFormPath K a)
    {e : M' → OpenPartialHomeomorph (Cover I' M') (Cover I M)} (he : ∀ x, IsLift j x (e x))
    (hj : T'.IsPositive T j) (hs : s ∈ Icc (0 : ℝ) 1) (x : M') :
    ‖pulledPart T' T (a s) e x‖ = 1 :=
  NormedSpace.norm_normalize fun h => selfDual_ne_zero (ha.transpose_eq _ hs) (ha.nonneg _ hs)
    (ha.ne_zero _ hs) (hj.det_pos (he x) (he x).lift_mem_source) (congrArg WithLp.ofLp h)

/-- The pull-backs of a path of two-forms in a gauge are a continuous path. -/
theorem MetricFrame.IsFormPath.continuousWithinAt_pullMatrix [I'.Boundaryless]
    (ha : T.IsFormPath K a) {x : M'} {e : OpenPartialHomeomorph (Cover I' M') (Cover I M)}
    (he : OrbifoldSpace.IsLift j x e) (hs : s ∈ Icc (0 : ℝ) 1) {l : T'.cover.Index}
    {y : Cover I' M'} (hy : y ∈ e.source) (hl : y ∈ T'.cover.source l) :
    ContinuousWithinAt (fun q : ℝ × Cover I' M' => T'.cover.turn l q.2 *
      pullMatrix T' T (a q.1) e q.2 * (T'.cover.turn l q.2)ᵀ) (Icc 0 1 ×ˢ regular) (s, y) := by
  have hk := T.cover.mem_source_index (e y)
  set k := T.cover.index (e y)
  set B := fun y => T'.cover.pushMatrix T.cover e k l (e y)
  have hf : Tendsto (fun q : ℝ × Cover I' M' => q.2) (𝓝[Icc 0 1 ×ˢ regular] (s, y)) (𝓝 y) :=
    continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun q : ℝ × Cover I' M' => (q.1, e q.2)) (𝓝[Icc 0 1 ×ˢ regular] (s, y))
      (𝓝[Icc 0 1 ×ˢ regular] (s, e y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_fst.tendsto.mono_left
      nhdsWithin_le_nhds).prodMk_nhds ((he.contMDiffAt hy).continuousAt.tendsto.comp hf), ?_⟩
    filter_upwards [hf.eventually (e.open_source.mem_nhds hy), self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq'.1, (he.mem_regular_iff hq).2 hq'.2⟩
  have h1 := (ha.continuousWithinAt hs hk).tendsto.comp h0
  have h2 : Tendsto (fun q : ℝ × Cover I' M' => B q.2) (𝓝[Icc 0 1 ×ˢ regular] (s, y)) (𝓝 (B y)) :=
    (continuousAt_pi.2 fun i => continuousAt_pi.2 fun m =>
      (he.contMDiffAt_pushMatrix hy hk hl i m).continuousAt : ContinuousAt B y).tendsto.comp hf
  have h3 := (h2.mul h1).mul ((continuous_id.matrix_transpose.tendsto _).comp h2)
  rw [ContinuousWithinAt, turn_mul_pullMatrix_mul (a s) l hy hk]
  refine h3.congr' ?_
  filter_upwards [hf.eventually ((e.isOpen_inter_preimage (T.cover.isOpen_source k)).mem_nhds
    ⟨hy, hk⟩)] with q hq
  exact (turn_mul_pullMatrix_mul (a q.1) l hq.1 hq.2).symm

/-- The self-dual parts of the pull-backs of a path of two-forms are a continuous path. -/
private theorem continuousWithinAt_read [I'.Boundaryless] (ha : T.IsFormPath K a)
    {e : M' → OpenPartialHomeomorph (Cover I' M') (Cover I M)} (he : ∀ x, IsLift j x (e x))
    (hj : T'.IsPositive T j) (hs : s ∈ Icc (0 : ℝ) 1) (x : M') :
    ContinuousWithinAt (fun q : ℝ × Cover I' M' => (trivial T' ℝ).values.cover.read
      (T'.cover.index (lift x)) ((fun x => fieldForm (pulledPart T' T (a q.1) e x)) ∘ proj) q.2)
        (Icc 0 1 ×ˢ regular) (s, lift x) := by
  have hy := (he x).lift_mem_source
  have hl := T'.cover.mem_source_index (lift x)
  set y₀ : Cover I' M' := lift x
  set l := T'.cover.index y₀
  have hP {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : Cover I' M') :
      (pullMatrix T' T (a s) (e x) y)ᵀ = -pullMatrix T' T (a s) (e x) y := by
    simp [pullMatrix, Matrix.transpose_mul, ha.transpose_eq _ hs, Matrix.mul_assoc]
  have h4 : selfDual (T'.cover.turn l y₀ * pullMatrix T' T (a s) (e x) y₀ *
      (T'.cover.turn l y₀)ᵀ) ≠ 0 :=
    InstantonKnot.selfDual_turn_ne_zero (T'.cover.turn_mem l y₀) (hP hs y₀) (selfDual_ne_zero
      (ha.transpose_eq _ hs) (ha.nonneg _ hs) (ha.ne_zero _ hs) (hj.det_pos (he x) hy))
  have key {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : Cover I' M'}
      (h : pullMatrix T' T (a s) (e (proj y)) (lift (proj y)) = pullMatrix T' T (a s) (e x) y) :
      (trivial T' ℝ).values.cover.read l ((fun x => fieldForm (pulledPart T' T (a s) e x)) ∘ proj)
        y = headForm 3 ℝ (unitPart
          (T'.cover.turn l y * pullMatrix T' T (a s) (e x) y * (T'.cover.turn l y)ᵀ)) := by
    rw [← h]
    exact turn_unitPart l y (h ▸ hP hs y)
  rw [ContinuousWithinAt, key hs (by rw [proj_lift])]
  refine (((headForm 3 ℝ).continuous_of_finiteDimensional.tendsto _).comp
    ((continuousAt_unitPart h4).tendsto.comp
      (ha.continuousWithinAt_pullMatrix (T' := T') (he x) hs hy hl))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuousAt_snd.preimage_mem_nhds ((e x).open_source.mem_nhds hy))] with q hq hqe
  exact (key hq.1 (pullMatrix_eq (he x) hqe hq.2 (he _)).symm).symm

/-- Over a compact set the self-dual parts move little in a short time. -/
private theorem eventually_norm_sub_le [I'.Boundaryless] (ha : T.IsFormPath K a)
    {e : M' → OpenPartialHomeomorph (Cover I' M') (Cover I M)} (he : ∀ x, IsLift j x (e x))
    (hj : T'.IsPositive T j) (hs : s ∈ Icc (0 : ℝ) 1) {C : Set M'} (hC : IsCompact C) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ t in 𝓝 s, ∀ x ∈ C, t ∈ Icc (0 : ℝ) 1 →
      lift x ∈ (regular : Set (Cover I' M')) →
        ‖pulledPart T' T (a t) e x - pulledPart T' T (a s) e x‖ ≤ δ := by
  refine hC.eventually_forall_of_forall_eventually fun x _ => ?_
  have h1 := eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1
    (continuousWithinAt_read ha he hj hs x) (δ / 2) (half_pos hδ))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h1
  have h2 : proj '' V ∈ 𝓝 x := by
    simpa only [proj_lift] using isOpenMap_proj.image_mem_nhds hV
  filter_upwards [prod_mem_nhds hU h2]
  rintro ⟨t, _⟩ ⟨ht, y, hy, rfl⟩ h0 hr
  have hr' := lift_mem_regular_iff.1 hr
  have h3 := hUV (mk_mem_prod ht hy) ⟨h0, hr'⟩
  have h4 := hUV (mk_mem_prod (mem_of_mem_nhds hU) hy) ⟨hs, hr'⟩
  have h5 := (dist_triangle_right _ _ _).trans (add_le_add h3.le h4.le)
  rw [add_halves, dist_eq_norm] at h5
  refine le_trans (le_of_eq ?_) h5
  simp only [InstantonKnot.MetricBundle.read]
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact (norm_headForm _).symm.trans (congrArg norm (map_sub (headForm 3 ℝ) _ _))

end Parts

section Near

variable {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M' : Type*} [TopologicalSpace M']
  [OrbifoldSpace I' M'] [MeasurableSpace M'] [BorelSpace M'] [T2Space M'] {T' : MetricFrame I' M' 4}
  {j : OpenPartialHomeomorph M' M} {K : Set M} {a : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ}

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M'] [T2Space M'] in
/-- Inequalities for continuous functions hold everywhere if they do so at the regular points. -/
private theorem le_of_forall_regular {f : M' → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ x, lift x ∈ (regular : Set (Cover I' M')) → c ≤ f x) (x : M') : c ≤ f x := by
  have h1 := dense_regular.closure_eq.ge (mem_univ (lift x : Cover I' M'))
  have h2 : lift x ∈ (f ∘ proj) ⁻¹' Ici c :=
    closure_minimal (fun y hy => h _ (lift_mem_regular_iff.2 hy))
      (isClosed_Ici.preimage (hf.comp continuous_proj)) h1
  simpa [proj_lift] using h2

omit [MeasurableSpace E'] [BorelSpace E'] [I'.Boundaryless] [MeasurableSpace M'] [BorelSpace M']
  [T2Space M'] in
/-- The self-dual part of a smooth section is smooth. -/
private theorem isSmooth_tailForm {g : M' → PiLp 2 fun _ : Fin 4 => ℝ}
    (hg : (trivial T' ℝ).values.IsSmooth g) :
    (trivial T' ℝ).values.IsSmooth fun x => fieldForm (InstantonKnot.tailForm 3 ℝ (g x)) := by
  set L : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0
  have hL : IsParallel (trivial T' ℝ).values (trivial T' ℝ) L :=
    (trivial T' ℝ).cover.isParallel_values_proj
  refine (congrArg (trivial T' ℝ).values.IsSmooth (funext fun x => ?_)).mp
    (hg.sub (hL.adjoint.isSmooth (hL.isSmooth hg)))
  refine ext_inner_right ℝ fun w => ?_
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  simp [L, PiLp.inner_apply, fieldForm, Fin.sum_univ_succ]

variable {F : QuaternionBundle T'} {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*}
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} [J.Boundaryless] {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {v : ∀ k, (N k).UnitForm}

/-- Smooth two-forms near those of a path. -/
private theorem exists_twoForm_near (ha : T.IsFormPath K a)
    {e : M' → OpenPartialHomeomorph (Cover I' M') (Cover I M)} (he : ∀ x, IsLift j x (e x))
    (hj : T'.IsPositive T j) (hs : s ∈ Icc (0 : ℝ) 1) {w : F.TwoForm}
    (hw : (trivial T' ℝ).values.IsSmooth fun x => fieldForm (w.toFun x)) (hW : W.IsAtEnds v w)
    {C : ℝ} (hC : ∀ x, C < W.time x → lift x ∈ (regular : Set (Cover I' M')) →
      pulledPart T' T (a s) e x = w.toFun x) : ∃ u : F.TwoForm,
      ((trivial T' ℝ).values.IsSmooth fun x => fieldForm (u.toFun x)) ∧ W.IsAtEnds v u ∧
        ∀ x, lift x ∈ (regular : Set (Cover I' M')) →
          ‖u.toFun x - pulledPart T' T (a s) e x‖ ≤ 1 / 4 := by
  obtain ⟨g, hg, hgf⟩ := MetricBundle.exists_isSmooth_sub_le (F := (trivial T' ℝ).values)
    (f := fun x => fieldForm (pulledPart T' T (a s) e x)) (W.isEndSystem.isCompact_le (C + 1))
    (fun x _ => (continuousWithinAt_read ha he hj hs x).comp (f := fun y => (s, y))
      (by fun_prop) fun y hy => ⟨hs, hy⟩) (ε := 1 / 8) (by norm_num)
  set f := pulledPart T' T (a s) e
  set ρ := fun x => Real.smoothTransition (C + 1 - W.time x)
  have hρ : IsSmoothFunction I' ρ := fun y =>
    (Real.smoothTransition.contDiff.contDiffAt.contMDiffAt).comp y
      (contMDiffAt_const.sub (W.isEndSystem.contMDiff y))
  set z := fun x => w.toFun x + ρ x • (InstantonKnot.tailForm 3 ℝ (g x) - w.toFun x)
  have hz : (trivial T' ℝ).values.IsSmooth fun x => fieldForm (z x) := by
    refine (congrArg (trivial T' ℝ).values.IsSmooth (funext fun x => ?_)).mp
      (hw.add (((isSmooth_tailForm hg).sub hw).smul hρ))
    change headForm 3 ℝ _ + ρ x • (headForm 3 ℝ _ - headForm 3 ℝ _) = headForm 3 ℝ _
    rw [← map_sub, ← map_smul, ← map_add]
    rfl
  have h1 (x : M') (hx : lift x ∈ (regular : Set (Cover I' M'))) : ‖z x - f x‖ ≤ 1 / 8 := by
    have h1 (h : W.time x ≤ C + 1) : ‖InstantonKnot.tailForm 3 ℝ (g x) - f x‖ ≤ 1 / 8 := by
      have h2 := hgf (lift x) hx (by rwa [proj_lift])
      rw [proj_lift] at h2
      exact (InstantonKnot.norm_tailForm_le (g x - headForm 3 ℝ (f x))).trans h2
    rcases le_or_gt (W.time x) C with h | h
    · have h3 : ρ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simpa [z, h3] using h1 (by linarith)
    · have h2 : z x - f x = ρ x • (InstantonKnot.tailForm 3 ℝ (g x) - f x) := by
        simp only [z, ← hC x h hx]
        exact add_sub_cancel_left _ _
      rw [h2, norm_smul]
      rcases le_or_gt (W.time x) (C + 1) with h' | h'
      · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h1 h')
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      · rw [show ρ x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
        norm_num
  have hf (x : M') : ‖f x‖ = 1 := norm_pulledPart ha he hj hs x
  have h2 (x : M') : 7 / 8 ≤ ‖z x‖ := by
    refine le_of_forall_regular (I' := I') (hz.continuous_norm.congr fun x => norm_headForm (z x))
      (fun x hx => ?_) x
    have h2 := norm_sub_norm_le (f x) (z x)
    rw [hf, norm_sub_rev] at h2
    linarith [h1 x hx]
  have h0 (x : M') : z x ≠ 0 := norm_pos_iff.1 (by linarith [h2 x])
  obtain ⟨R, hR⟩ := hW
  have hz' (k : κ) (p : ℝ × (N k).Slice) (hp : max (max R (C + 1)) 0 < ε k * p.1) :
      NormedSpace.normalize (z ((W.endAt k).map p)) = (v k).toFun p.2 := by
    simp only [max_lt_iff] at hp
    have h3 : W.time ((W.endAt k).map p) = ε k * p.1 :=
      W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 hp.2)
    have h4 : z ((W.endAt k).map p) = w.toFun ((W.endAt k).map p) := by
      simp only [z, ρ, h3]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
    rw [h4, NormedSpace.normalize_eq_self_of_norm_eq_one (w.norm_eq_one _), hR k p hp.1.1]
  obtain ⟨u, hu, hu'⟩ := W.exists_isAtEnds (v := v) (isSmooth_normalize hz h0)
    (fun x => NormedSpace.norm_normalize (h0 x)) ⟨_, hz'⟩
  refine ⟨u, hu ▸ isSmooth_normalize hz h0, hu', fun x hx => ?_⟩
  rw [hu]
  have h3 : NormedSpace.normalize (z x) - z x =
      (‖f x‖ - ‖z x‖) • NormedSpace.normalize (z x) := by
    rw [sub_smul, NormedSpace.norm_smul_normalize, hf, one_smul]
  have h4 := norm_sub_le_norm_sub_add_norm_sub (NormedSpace.normalize (z x)) (z x) (f x)
  rw [h3, norm_smul, NormedSpace.norm_normalize (h0 x), mul_one] at h4
  have h5 := abs_norm_sub_norm_le (f x) (z x)
  rw [norm_sub_rev] at h5
  rw [Real.norm_eq_abs] at h4
  linarith [h1 x hx]

omit [I'.Boundaryless] [T2Space M'] in
/-- The self-dual part of the pull-back does not depend on the lifts at regular points. -/
private theorem pulledPart_eq {a : M → Matrix (Fin 4) (Fin 4) ℝ}
    {e : M' → OpenPartialHomeomorph (Cover I' M') (Cover I M)} (he : ∀ x, IsLift j x (e x))
    (hjs : j.source = univ) {w : F.TwoForm} (hw : w.IsPartOf T j a) {x : M'}
    (hx : lift x ∈ (regular : Set (Cover I' M'))) : pulledPart T' T a e x = w.toFun x := by
  obtain ⟨b, ⟨e', he', c, hc, hb⟩, hbw⟩ := hw x (hjs ▸ mem_univ x)
  have h1 := pullMatrix_eq (T' := T') (T := T) (a := a) (he x) (he x).lift_mem_source hx
    (e' := e') (by rwa [proj_lift])
  have h2 : pullMatrix T' T a e' (lift x) = c • b := by
    rw [pullMatrix, he'.apply_lift, proj_lift]
    exact hb.symm
  have h3 : WithLp.toLp 2 (selfDual (c • b)) = c • w.toFun x := PiLp.ext fun i => by
    simp [← hbw, selfDual, mul_add]
  rw [pulledPart, h1, proj_lift, h2, unitPart, h3, NormedSpace.normalize_smul_of_pos hc,
    NormedSpace.normalize_eq_self_of_norm_eq_one (w.norm_eq_one x)]

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M'] [T2Space M'] in
/-- Where the path consists of convex combinations of two forms with the same self-dual parts, up to
positive factors, the self-dual parts do not move. -/
private theorem pulledPart_eq_of_notMem (ha : T.IsFormPath K a)
    {e : M' → OpenPartialHomeomorph (Cover I' M') (Cover I M)} (he : ∀ x, IsLift j x (e x))
    (hj : T'.IsPositive T j) (hs : s ∈ Icc (0 : ℝ) 1) {x : M'} (hx : j x ∉ K)
    {w : PiLp 2 fun _ : Fin 3 => ℝ} (h0 : pulledPart T' T (a 0) e x = w)
    (h1 : pulledPart T' T (a 1) e x = w) : pulledPart T' T (a s) e x = w := by
  obtain ⟨α, β, hα, hβ, hαβ, h2⟩ := ha.mem_segment hs hx
  set p : (M → Matrix (Fin 4) (Fin 4) ℝ) → PiLp 2 fun _ : Fin 3 => ℝ :=
    fun a => WithLp.toLp 2 (selfDual (pullMatrix T' T a (e x) (lift x)))
  have h3 : p (a s) = (α * ‖p (a 0)‖ + β * ‖p (a 1)‖) • w := by
    have h3 : p (a s) = α • p (a 0) + β • p (a 1) := PiLp.ext fun i => by
      have h4 : proj (e x (lift x)) = j x := by rw [(he x).apply_lift, proj_lift]
      simp only [p, pullMatrix, h4, ← h2, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        selfDual, PiLp.add_apply, PiLp.smul_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have h4 : ‖p (a 0)‖ • w = p (a 0) := h0 ▸ NormedSpace.norm_smul_normalize _
    have h5 : ‖p (a 1)‖ • w = p (a 1) := h1 ▸ NormedSpace.norm_smul_normalize _
    rw [h3, add_smul, mul_smul, mul_smul, h4, h5]
  have h4 := norm_pulledPart ha he hj hs x
  change ‖NormedSpace.normalize (p (a s))‖ = 1 at h4
  change NormedSpace.normalize (p (a s)) = w
  rw [h3] at h4 ⊢
  have h5 : 0 < α * ‖p (a 0)‖ + β * ‖p (a 1)‖ := by
    refine lt_of_le_of_ne (by positivity) fun h => ?_
    simp [← h] at h4
  rw [NormedSpace.normalize_smul_of_pos h5, NormedSpace.normalize_eq_self_of_norm_eq_one]
  rw [← h0]
  exact norm_pulledPart ha he hj (left_mem_Icc.2 zero_le_one) x

/-- **Signs which belong to one end** of a continuous path of two-forms belong to the other one. -/
theorem QuaternionBundle.Ends.AreFormSigns.of_isFormPath [Fintype κ] [DecidableEq κ]
    {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {σ : (∀ k, SliceDatum.Label (D k).unitForm) →
      T'.Metric → InstantonKnot.BorderFunction F.imaginaryForms.jets
        (MeasureTheory.Lp (InstantonKnot.ImaginaryForm 4) 2 T'.volume)}
    (ha : T.IsFormPath K a) (hK : IsCompact K) (hj : T'.IsPositive T j) (hjs : j.source = univ)
    (hKj : K ⊆ j.target) {w w' : F.TwoForm}
    (hw : (trivial T' ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
    (hw' : (trivial T' ℝ).values.IsSmooth fun x => fieldForm (w'.toFun x))
    (hW : W.IsAtEnds (fun k => (D k).unitForm) w) (hW' : W.IsAtEnds (fun k => (D k).unitForm) w')
    (hwa : w.IsPartOf T j (a 0)) (hwa' : w'.IsPartOf T j (a 1)) (hN : ∀ k, (N k).term.IsRegular)
    (h : W.AreFormSigns D r w σ) : W.AreFormSigns D r w' σ := by
  choose e he _ using fun x => hj x (hjs ▸ mem_univ x)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- far out nothing moves
  obtain ⟨C, hC⟩ : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, C < W.time x →
      lift x ∈ (regular : Set (Cover I' M')) → pulledPart T' T (a s) e x = w.toFun x := by
    obtain ⟨R, hR⟩ := id hW
    obtain ⟨R', hR'⟩ := id hW'
    obtain ⟨C, hC⟩ := (((hK.image_of_continuousOn (j.continuousOn_symm.mono hKj)).union
      (W.isEndSystem.isCompact_le (max (max R R') 0))).image
        (IsSmoothFunction.continuous W.isEndSystem.contMDiff)).bddAbove
    refine ⟨C, fun s hs x hx hr => ?_⟩
    have h2 := fun h => (hC (mem_image_of_mem _ h)).not_gt hx
    have h3 : max (max R R') 0 < W.time x := not_le.1 fun h => h2 (.inr h)
    have h4 : w'.toFun x = w.toFun x := by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt h3)
      have h5 : max (max R R') 0 < ε k * p.1 := h3.trans_eq (W.isEndSystem.apply_map k p hp)
      simp only [max_lt_iff] at h5
      exact (hR' k p h5.1.2).trans (hR k p h5.1.1).symm
    exact pulledPart_eq_of_notMem ha he hj hs
      (fun h => h2 (.inl ⟨j x, h, j.left_inv (hjs ▸ mem_univ x)⟩)) (pulledPart_eq he hjs hwa hr)
        ((pulledPart_eq he hjs hwa' hr).trans h4)
  set f := fun s => pulledPart T' T (a s) e
  let P (s : ℝ) (u : F.TwoForm) : Prop :=
    ((trivial T' ℝ).values.IsSmooth fun x => fieldForm (u.toFun x)) ∧
      W.IsAtEnds (fun k => (D k).unitForm) u ∧
        ∀ x, lift x ∈ (regular : Set (Cover I' M')) → ‖u.toFun x - f s x‖ ≤ 1 / 4
  have key : ∀ u u', P 0 u → P 1 u' → (W.AreFormSigns D r u σ ↔ W.AreFormSigns D r u' σ) := by
    refine isPreconnected_Icc.induction₂ (fun s t => ∀ u u', P s u → P t u' →
      (W.AreFormSigns D r u σ ↔ W.AreFormSigns D r u' σ)) (fun s hs => ?_) ?_ ?_ h0 h1
    · filter_upwards [nhdsWithin_le_nhds (eventually_norm_sub_le ha he hj hs
        (W.isEndSystem.isCompact_le C) (δ := 1 / 8) (by norm_num)), self_mem_nhdsWithin]
        with t ht ht' u u' ⟨hu, huW, hus⟩ ⟨hu', huW', hus'⟩
      have h2 (x : M') : 1 ≤ ‖u.toFun x + u'.toFun x‖ := by
        refine le_of_forall_regular (I' := I') ((hu.add hu').continuous_norm.congr fun x =>
          (congrArg norm (map_add (headForm 3 ℝ) _ _)).symm.trans (norm_headForm _))
            (fun x hx => ?_) x
        have h3 : ‖f t x - f s x‖ ≤ 1 / 8 := by
          rcases le_or_gt (W.time x) C with h | h
          · exact ht x h ht' hx
          · rw [show f t x = f s x from (hC t ht' x h hx).trans (hC s hs x h hx).symm]
            norm_num
        have h4 := norm_sub_le_norm_sub_add_norm_sub (u.toFun x) (f s x) (u'.toFun x)
        have h5 := norm_sub_le_norm_sub_add_norm_sub (f s x) (f t x) (u'.toFun x)
        have h6 := norm_add_le (u.toFun x + u'.toFun x) (u.toFun x - u'.toFun x)
        rw [add_add_sub_cancel, ← two_smul ℝ, norm_smul, u.norm_eq_one, Real.norm_two] at h6
        rw [norm_sub_rev (f s x) (f t x), norm_sub_rev (f t x) (u'.toFun x)] at h5
        linarith [hus x hx, hus' x hx]
      have h3 (x : M') : u.toFun x + u'.toFun x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (h2 x))
      exact ⟨fun h => h.of_add_ne_zero hu hu' huW huW' h3 hN,
        fun h => h.of_add_ne_zero hu' hu huW' huW (fun x => add_comm (u.toFun x) _ ▸ h3 x) hN⟩
    · intro s t r hs ht hr h h' u u' hu hu'
      obtain ⟨v, hv⟩ := exists_twoForm_near ha he hj ht hw hW (hC t ht)
      exact (h u v hu hv).trans (h' v u' hv hu')
    · exact fun s t _ _ h u u' hu hu' => (h u' u hu' hu).symm
  refine (key w w' ⟨hw, hW, fun x hx => ?_⟩ ⟨hw', hW', fun x hx => ?_⟩).1 h
  · rw [← pulledPart_eq he hjs hwa hx]
    norm_num [f]
  · rw [← pulledPart_eq he hjs hwa' hx]
    norm_num [f]

end Near

end FurtherProofs.Orbifold
