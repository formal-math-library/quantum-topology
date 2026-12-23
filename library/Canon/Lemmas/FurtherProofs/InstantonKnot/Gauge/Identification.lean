/-
Identifications of open sets of manifolds with bundles.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv

/-!
# Identifications

Let `j` be a partial diffeomorphism between two manifolds with bundles which carries the frames to
the frames and the connection to the connection, where the fibres are identified by the identity.
Then a section is carried along `j` as a function, and smoothness and derivatives agree.  Since
frames need not be continuous, parts of manifolds which are isometric can always be identified in
this way.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification`: identifications of manifolds.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification`: identifications of bundles.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.contMDiffAt_read_comp_iff`: smooth
  sections correspond.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.deriv_comp`: derivatives agree.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  (e : ι → (x : M) → TangentSpace I x) (i : ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : M → V →L[ℝ] W} {x : M}

/-- The derivative of a field of linear maps at a vector. -/
theorem frameDeriv_fun_apply_const (hA : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) A x) (p : V) :
    frameDeriv e i (fun y => A y p) x = frameDeriv e i A x p :=
  frameDeriv_clm_apply e i (ContinuousLinearMap.apply ℝ W p) hA

/-- The Leibniz rule for a field of linear maps. -/
theorem frameDeriv_fun_apply (hA : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) A x) {f : M → V}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    frameDeriv e i (fun y => A y (f y)) x =
      frameDeriv e i A x (f x) + A x (frameDeriv e i f x) :=
  frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hA hf

end Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- A partial diffeomorphism which carries the frame `T'` to the frame `T`. -/
structure MetricFrame.IsIdentification (T' : MetricFrame I' N n) (T : MetricFrame I M n)
    (j : OpenPartialHomeomorph N M) : Prop where
  contMDiffOn : ContMDiffOn I' I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I I' ∞ j.symm j.target
  mfderiv_frame (i : Fin n) (x : N) : x ∈ j.source →
    mfderiv I' I j x (T'.frame i x) = T.frame i (j x)

namespace MetricFrame.IsIdentification

variable (h : T'.IsIdentification T j) {x : N}
include h

theorem contMDiffAt (hx : x ∈ j.source) : ContMDiffAt I' I ∞ j x :=
  h.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx)

theorem contMDiffAt_symm (hx : x ∈ j.source) : ContMDiffAt I I' ∞ j.symm (j x) :=
  h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (j.map_source hx))

/-- The differential of the inverse is a left inverse of the differential. -/
theorem mfderiv_symm_mfderiv (hx : x ∈ j.source) (v : TangentSpace I' x) :
    mfderiv I I' j.symm (j x) (mfderiv I' I j x v) = v := by
  have h1 : j.symm ∘ j =ᶠ[𝓝 x] id := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    exact j.left_inv hy
  have h2 := mfderiv_comp x ((h.contMDiffAt_symm hx).mdifferentiableAt (by simp))
    ((h.contMDiffAt hx).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_id] at h2
  exact (congrArg (fun L : TangentSpace I' x →L[ℝ] TangentSpace I' x => L v) h2).symm

/-- The inverse of an identification is one. -/
theorem symm : T.IsIdentification T' j.symm where
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := by simpa using h.contMDiffOn
  mfderiv_frame i y hy := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    rw [← h.mfderiv_frame i x hx, h.mfderiv_symm_mfderiv hx, j.left_inv hx]

/-- Derivatives along the frames agree. -/
theorem frameDeriv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hx : x ∈ j.source)
    (i : Fin n) {f : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f (j x)) :
    frameDeriv T'.frame i (f ∘ j) x = frameDeriv T.frame i f (j x) := by
  unfold frameDeriv
  rw [mfderiv_comp x hf ((h.contMDiffAt hx).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv I 𝓘(ℝ, V) f (j x)) (h.mfderiv_frame i x hx)

end MetricFrame.IsIdentification

/-- If the manifolds have the same model, these are the identifications of framed manifolds. -/
theorem MetricFrame.isIdentification_iff {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
    [IsManifold I ∞ K] {T' : MetricFrame I K n} {j : OpenPartialHomeomorph K M} :
    T'.IsIdentification T j ↔ IsFrameIdentification T'.frame T.frame j :=
  ⟨fun h => ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx i => h.mfderiv_frame i x hx⟩,
    fun h => ⟨h.contMDiffOn, h.contMDiffOn_symm, fun i x hx => h.mfderiv_eq x hx i⟩⟩

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The rotation to a gauge on `M` from one on `N`, where the fibres are identified by `j`. -/
def transition (F' : MetricBundle T' V) (F : MetricBundle T V) (j : OpenPartialHomeomorph N M)
    (k : T.Index) (l : T'.Index) (x : N) : V →L[ℝ] V :=
  ((F'.turn l x).symm.trans (F.turn k (j x))).toContinuousLinearEquiv

/-- A partial diffeomorphism which carries the frames and the connection of `F'` to those of `F`,
where the fibres are identified by the identity. -/
structure IsIdentification (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph N M) : Prop extends T'.IsIdentification T j where
  contMDiffAt_transition {k : T.Index} {l : T'.Index} {x : N} : x ∈ j.source → j x ∈ T.source k →
    x ∈ T'.source l → ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ (F'.transition F j k l) x
  transition_form {k : T.Index} {l : T'.Index} {x : N} (i : Fin n) (p : V) : x ∈ j.source →
    j x ∈ T.source k → x ∈ T'.source l → F'.transition F j k l x (F'.form l i x p) =
      frameDeriv T'.frame i (F'.transition F j k l) x p +
        F.form k i (j x) (F'.transition F j k l x p)

variable {F' : MetricBundle T' V} {F : MetricBundle T V} {k : T.Index} {l : T'.Index} {x : N}

theorem transition_apply (k : T.Index) (l : T'.Index) (x : N) (p : V) :
    F'.transition F j k l x p = F.turn k (j x) ((F'.turn l x).symm p) := rfl

theorem transition_read (f : M → V) (k : T.Index) (l : T'.Index) (x : N) :
    F'.transition F j k l x (F'.read l (f ∘ j) x) = F.read k f (j x) := by
  simp [transition_apply, read]

/-- The rotation back is the inverse. -/
theorem transition_symm (k : T.Index) (l : T'.Index) {y : M} (hy : y ∈ j.target) :
    F.transition F' j.symm l k y = (F'.transition F j k l (j.symm y)).inverse := by
  refine ContinuousLinearMap.ext fun p => ?_
  rw [transition, transition, ContinuousLinearMap.inverse_equiv, j.right_inv hy]
  rfl

theorem transition_symm_transition (k : T.Index) (l : T'.Index) (hx : x ∈ j.source) (p : V) :
    F'.transition F j k l x (F.transition F' j.symm l k (j x) p) = p := by
  simp [transition_apply, j.left_inv hx]

private theorem read_eventuallyEq (hx : x ∈ j.source) (f : M → V) (k : T.Index) (l : T'.Index) :
    F.read k f =ᶠ[𝓝 (j x)] (fun y => F'.transition F j k l y (F'.read l (f ∘ j) y)) ∘ j.symm := by
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with z hz
  exact (congrArg (F.read k f) (j.right_inv hz).symm).trans (transition_read f k l (j.symm z)).symm

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [ChartedSpace H' N]
  [IsManifold I' ∞ N] in
private theorem comp_symm_eventuallyEq (hx : x ∈ j.source) (f : M → V) (k : T.Index) :
    F.read k ((f ∘ j) ∘ j.symm) =ᶠ[𝓝 (j x)] F.read k f := by
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with z hz
  exact congrArg (F.turn k z) (congrArg f (j.right_inv hz))

namespace IsIdentification

variable (h : F'.IsIdentification F j)
include h

private theorem contMDiffAt_transition_symm [FiniteDimensional ℝ V] (hx : x ∈ j.source)
    (hk : j x ∈ T.source k) (hl : x ∈ T'.source l) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (F.transition F' j.symm l k) (j x) := by
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (F'.transition F j k l x) := contDiffAt_map_inverse _
  refine ((h1.comp_contMDiffAt (h.contMDiffAt_transition hx hk hl)).comp_of_eq
    (h.contMDiffAt_symm hx) (j.left_inv hx)).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with z hz using transition_symm k l hz

/-- The inverse of an identification is one. -/
theorem symm [FiniteDimensional ℝ V] : F.IsIdentification F' j.symm where
  toIsIdentification := h.toIsIdentification.symm
  contMDiffAt_transition {l k y} hy hl hk := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    exact h.contMDiffAt_transition_symm hx hk (by rwa [j.left_inv hx] at hl)
  transition_form {l k y} i p hy hl hk := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    rw [j.left_inv hx] at hl ⊢
    have hA := (h.contMDiffAt_transition hx hk hl).mdifferentiableAt (by simp)
    have hB := (h.contMDiffAt_transition_symm hx hk hl).mdifferentiableAt (by simp)
    have hj := (h.contMDiffAt hx).mdifferentiableAt (by simp)
    have h1 := frameDeriv_fun_apply T'.frame i hA
      (f := fun y => F.transition F' j.symm l k (j y) p)
      ((hB.comp x hj).clm_apply (mdifferentiableAt_const (c := p)))
    have h2 : (fun y => F'.transition F j k l y (F.transition F' j.symm l k (j y) p)) =ᶠ[𝓝 x]
        fun _ => p := by
      filter_upwards [j.open_source.mem_nhds hx] with y hy using transition_symm_transition k l hy p
    have h3 : frameDeriv T'.frame i (fun y => F.transition F' j.symm l k (j y) p) x =
        frameDeriv T.frame i (F.transition F' j.symm l k) (j x) p :=
      (frameDeriv_fun_apply_const T'.frame i (hB.comp x hj) p).trans
        (congrArg (fun L : V →L[ℝ] V => L p) (h.frameDeriv_comp hx i hB))
    have h4 : frameDeriv T'.frame i
        (fun y => F'.transition F j k l y (F.transition F' j.symm l k (j y) p)) x = 0 :=
      (congrArg (fun L : TangentSpace I' x →L[ℝ] V => L (T'.frame i x)) h2.mfderiv_eq).trans
        (frameDeriv_fun_const T'.frame i p x)
    rw [h3, h4] at h1
    have hinj : Function.Injective (F'.transition F j k l x) :=
      ((F'.turn l x).symm.trans (F.turn k (j x))).injective
    refine hinj ?_
    rw [transition_symm_transition k l hx, map_add, h.transition_form i _ hx hk hl,
      transition_symm_transition k l hx, ← add_assoc, add_comm (F'.transition F j k l x _), ← h1,
      zero_add]

private theorem contMDiffAt_read_of_comp {f : M → V} (hx : x ∈ j.source) (hk : j x ∈ T.source k)
    (hl : x ∈ T'.source l) (hf : ContMDiffAt I' 𝓘(ℝ, V) ∞ (F'.read l (f ∘ j)) x) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read k f) (j x) :=
  (((h.contMDiffAt_transition hx hk hl).clm_apply hf).comp_of_eq (h.contMDiffAt_symm hx)
    (j.left_inv hx)).congr_of_eventuallyEq (read_eventuallyEq hx f k l)

/-- **Smooth sections are carried to smooth sections.** -/
theorem contMDiffAt_read_comp_iff [FiniteDimensional ℝ V] {f : M → V} (hx : x ∈ j.source)
    (hk : j x ∈ T.source k) (hl : x ∈ T'.source l) :
    ContMDiffAt I' 𝓘(ℝ, V) ∞ (F'.read l (f ∘ j)) x ↔
      ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read k f) (j x) := by
  refine ⟨h.contMDiffAt_read_of_comp hx hk hl, fun hf => ?_⟩
  have h1 := h.symm.contMDiffAt_read_of_comp (f := f ∘ j) (k := l) (l := k) (j.map_source hx)
    (by rwa [j.left_inv hx]) hk (hf.congr_of_eventuallyEq (comp_symm_eventuallyEq hx f k))
  rwa [j.left_inv hx] at h1

private theorem isDiffAt_of_comp {f : M → V} (hx : x ∈ j.source) (hf : F'.IsDiffAt (f ∘ j) x) :
    F.IsDiffAt f (j x) := by
  have h1 := ((h.contMDiffAt_transition hx (T.mem_source_index _)
    (T'.mem_source_index x)).mdifferentiableAt (by simp)).clm_apply hf
  exact (h1.comp_of_eq (j x) ((h.contMDiffAt_symm hx).mdifferentiableAt (by simp))
    (j.left_inv hx)).congr_of_eventuallyEq (read_eventuallyEq hx f _ _)

/-- Differentiable sections are carried to differentiable sections. -/
theorem isDiffAt_comp_iff [FiniteDimensional ℝ V] {f : M → V} (hx : x ∈ j.source) :
    F'.IsDiffAt (f ∘ j) x ↔ F.IsDiffAt f (j x) := by
  refine ⟨h.isDiffAt_of_comp hx, fun hf => ?_⟩
  have h1 := h.symm.isDiffAt_of_comp (f := f ∘ j) (j.map_source hx)
    (MDifferentiableAt.congr_of_eventuallyEq hf (comp_symm_eventuallyEq hx f _))
  rwa [j.left_inv hx] at h1

/-- **Derivatives agree.** -/
theorem deriv_comp [FiniteDimensional ℝ V] {f : M → V} (hx : x ∈ j.source)
    (hf : F.IsDiffAt f (j x)) (i : Fin n) : F'.deriv i (f ∘ j) x = F.deriv i f (j x) := by
  have hk := T.mem_source_index (j x)
  have hl := T'.mem_source_index x
  have h1 := frameDeriv_fun_apply T'.frame i ((h.contMDiffAt_transition hx hk hl).mdifferentiableAt
    (by simp)) ((h.isDiffAt_comp_iff hx).2 hf)
  have h2 : (fun y => F'.transition F j (T.index (j x)) (T'.index x) y
      (F'.read (T'.index x) (f ∘ j) y)) = F.read (T.index (j x)) f ∘ j :=
    funext fun y => transition_read f _ _ y
  have h3 : F.turn (T.index (j x)) (j x) (F'.deriv i (f ∘ j) x) =
      F'.transition F j (T.index (j x)) (T'.index x) x (frameDeriv T'.frame i
        (F'.read (T'.index x) (f ∘ j)) x + F'.form (T'.index x) i x
          (F'.read (T'.index x) (f ∘ j) x)) := rfl
  rw [h2, h.toIsIdentification.frameDeriv_comp hx i hf] at h1
  refine (F.turn (T.index (j x)) (j x)).injective ?_
  rw [h3, turn_deriv hk hf, map_add, h.transition_form i _ hx hk hl, transition_read, h1,
    add_left_comm, ← add_assoc]

end IsIdentification

/-- An open set is identified with itself. -/
theorem isIdentification_ofSet [FiniteDimensional ℝ V] (F : MetricBundle T V) {s : Set M}
    (hs : IsOpen s) : F.IsIdentification F (OpenPartialHomeomorph.ofSet s hs) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_frame i x _ := by
    show mfderiv I I id x (T.frame i x) = T.frame i x
    rw [mfderiv_id]
    rfl
  contMDiffAt_transition _ hk hl := F.contMDiffAt_change hk hl
  transition_form {k l x} i p _ hk hl := (F.turn_form k l i x p hk hl).trans
    (congrArg (· + F.form k i x _) (frameDeriv_fun_apply_const T.frame i
      ((F.contMDiffAt_change hk hl).mdifferentiableAt (by simp)) p))

/-- Part of an identification is one. -/
theorem IsIdentification.restrOpen (h : F'.IsIdentification F j) {s : Set N} (hs : IsOpen s) :
    F'.IsIdentification F (j.restrOpen s hs) where
  contMDiffOn := h.contMDiffOn.mono inter_subset_left
  contMDiffOn_symm := h.contMDiffOn_symm.mono inter_subset_left
  mfderiv_frame i x hx := h.mfderiv_frame i x hx.1
  contMDiffAt_transition hx := h.contMDiffAt_transition hx.1
  transition_form i p hx := h.transition_form i p hx.1

section Trans

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {K : Type*} [TopologicalSpace K]
  [ChartedSpace H'' K] [IsManifold I'' ∞ K] {T'' : MetricFrame I'' K n}
  {F'' : MetricBundle T'' V} {i : OpenPartialHomeomorph K N}

private theorem transition_trans (k : T.Index) (m : T'.Index) (l : T''.Index) (x : K) :
    (F'.transition F j k m (i x)).comp (F''.transition F' i m l x) =
      F''.transition F (i.trans j) k l x :=
  ContinuousLinearMap.ext fun p => by simp [transition_apply]

/-- Identifications compose. -/
theorem IsIdentification.trans (h : F''.IsIdentification F' i) (h' : F'.IsIdentification F j) :
    F''.IsIdentification F (i.trans j) where
  contMDiffOn := h'.contMDiffOn.comp' h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp' h'.contMDiffOn_symm
  mfderiv_frame m x hx := by
    have h1 := mfderiv_comp x ((h'.contMDiffAt hx.2).mdifferentiableAt (by simp))
      ((h.contMDiffAt hx.1).mdifferentiableAt (by simp))
    refine (congrArg (fun L : TangentSpace I'' x →L[ℝ] TangentSpace I (j (i x)) =>
      L (T''.frame m x)) h1).trans ?_
    exact (congrArg (mfderiv I' I j (i x)) (h.mfderiv_frame m x hx.1)).trans
      (h'.mfderiv_frame m (i x) hx.2)
  contMDiffAt_transition {k l x} hx hk hl := by
    have hm := T'.mem_source_index (i x)
    refine (((h'.contMDiffAt_transition hx.2 hk hm).comp x (h.contMDiffAt hx.1)).clm_comp
      (h.contMDiffAt_transition hx.1 hm hl)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact (transition_trans k _ l y).symm
  transition_form {k l x} m p hx hk hl := by
    have hx' : i x ∈ j.source := hx.2
    have hr := T'.mem_source_index (i x)
    have hA := (h.contMDiffAt_transition hx.1 hr hl).mdifferentiableAt (by simp)
    have hB := (h'.contMDiffAt_transition hx' hk hr).mdifferentiableAt (by simp)
    have hi := (h.contMDiffAt hx.1).mdifferentiableAt (by simp)
    have h1 := frameDeriv_fun_bilin T''.frame m (ContinuousLinearMap.compL ℝ V V V)
      (hB.comp x hi) hA
    have h2 : (fun y => ContinuousLinearMap.compL ℝ V V V
        ((F'.transition F j k (T'.index (i x)) ∘ i) y) (F''.transition F' i (T'.index (i x)) l y)) =
        F''.transition F (i.trans j) k l := funext fun y => transition_trans k _ l y
    rw [h2, h.frameDeriv_comp hx.1 m hB] at h1
    rw [h1, ← transition_trans k (T'.index (i x)) l x, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h.transition_form m p hx.1 hr hl, map_add,
      h'.transition_form m _ hx' hk hr, ← add_assoc]
    exact congrArg (· + F.form k m (j (i x)) _) (add_comm _ _)

end Trans

end MetricBundle

end FurtherProofs.InstantonKnot
