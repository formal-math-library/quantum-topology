/-
Identifications of bundles carry one-forms to one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Tensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union

/-!
# Identifications and one-forms

An identification of two manifolds with bundles preserves the Levi-Civita connection.  So it is an
identification of the bundles of one-forms, and exterior derivatives and divergences agree.
Subbundles with the same fibre are identified, too.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsGaugeMap`: maps which carry gauges to gauges.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.bracket_eq`: gauges which correspond
  have the same structure functions.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.exists_isGaugeMap`: identifications
  are made of maps which carry gauges to gauges.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.forms`: the bundles of one-forms are
  identified.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.restrict`: so are subbundles.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {k : T.Index} {l : T'.Index} {x : N}

namespace MetricFrame.IsIdentification

variable (h : T'.IsIdentification T j)
include h

omit [CompleteSpace E] [CompleteSpace E'] in
theorem isInvertible_mfderiv (hx : x ∈ j.source) : (mfderiv I' I j x).IsInvertible :=
  have hd : j.MDifferentiable I' I :=
    ⟨h.contMDiffOn.mdifferentiableOn (by simp), h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  ⟨hd.mfderiv hx, rfl⟩

omit [CompleteSpace E] [CompleteSpace E'] in
theorem mfderiv_gauge (hx : x ∈ j.source) (ht : T.turn k (j x) = T'.turn l x) (i : Fin n) :
    mfderiv I' I j x (T'.gauge l i x) = T.gauge k i (j x) := by
  rw [gauge, map_sum, gauge, ht]
  exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans
    (congrArg (fun v : TangentSpace I (j x) => T'.turn l x i m • v) (h.mfderiv_frame m x hx))

omit [CompleteSpace E] [CompleteSpace E'] in
private theorem coeff_mfderiv (hx : x ∈ j.source) (hl : x ∈ T'.source l) (hk : j x ∈ T.source k)
    (ht : T.turn k (j x) = T'.turn l x) (m : Fin n) (v : (x : N) → TangentSpace I' x) :
    (T.isLocalFrameOn_gauge k).coeff m (j x) (mfderiv I' I j x (v x)) =
      (T'.isLocalFrameOn_gauge l).coeff m x (v x) := by
  conv_lhs => rw [(T'.isLocalFrameOn_gauge l).coeff_sum_eq v hl, map_sum]
  simp only [map_smul, h.mfderiv_gauge hx ht, map_sum, (T.isLocalFrameOn_gauge k).coeff_self hk]
  simp

omit [CompleteSpace E] in
/-- **Gauges which correspond have the same structure functions.** -/
theorem bracket_eq (hx : x ∈ j.source) (hl : x ∈ T'.source l) (hk : j x ∈ T.source k)
    (ht : ∀ y ∈ j.source, T.turn k (j y) = T'.turn l y) (a b m : Fin n) :
    T'.bracket l a b m x = T.bracket k a b m (j x) := by
  have hpull (m) : VectorField.mpullback I' I j (T.gauge k m) =ᶠ[𝓝 x] T'.gauge l m := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [VectorField.mpullback_apply, ← h.mfderiv_gauge hy (ht y hy),
      (h.isInvertible_mfderiv hy).inverse_apply_self]
  have hd (m) := ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk m).mdifferentiableAt
    (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le h2
  have h1 := VectorField.mpullback_mlieBracket (hd a) (hd b) (h.contMDiffAt hx) h2
  rw [(hpull a).mlieBracket_vectorField_eq (hpull b), VectorField.mpullback_apply] at h1
  rw [bracket, bracket, ← h.coeff_mfderiv hx hl hk (ht x hx), ← h1,
    (h.isInvertible_mfderiv hx).self_apply_inverse]

omit [CompleteSpace E] in
/-- **The Levi-Civita connection is preserved.** -/
theorem connection_eq (hx : x ∈ j.source) (hs : x ∈ T'.source l ↔ j x ∈ T.source k)
    (ht : ∀ y ∈ j.source, T.turn k (j y) = T'.turn l y) (i : Fin n) :
    T'.connection l i x = T.connection k i (j x) := by
  have h1 (a b m : Fin n) : T'.bracket l a b m x = T.bracket k a b m (j x) := by
    by_cases hl : x ∈ T'.source l
    · exact h.bracket_eq hx hl (hs.1 hl) ht a b m
    · rw [bracket, bracket, IsLocalFrameOn.coeff_apply_of_notMem _ hl,
        IsLocalFrameOn.coeff_apply_of_notMem _ (mt hs.2 hl)]
      rfl
  ext a m
  simp only [connection, leviCivita, h1, ht x hx]

end MetricFrame.IsIdentification

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V}

/-- The partial diffeomorphism `j` carries every gauge of `F'` to a gauge of `F`. -/
structure IsGaugeMap (F' : MetricBundle T' V) (F : MetricBundle T V) (j : OpenPartialHomeomorph N M)
    (g : T'.Index → T.Index) : Prop extends T'.IsIdentification T j where
  mem_source_iff (k : T'.Index) {x : N} : x ∈ j.source → (x ∈ T'.source k ↔ j x ∈ T.source (g k))
  frame_turn (k : T'.Index) {x : N} : x ∈ j.source → T.turn (g k) (j x) = T'.turn k x
  turn (k : T'.Index) {x : N} : x ∈ j.source → F.turn (g k) (j x) = F'.turn k x
  form (k : T'.Index) (i : Fin n) {x : N} : x ∈ j.source → F.form (g k) i (j x) = F'.form k i x

namespace IsGaugeMap

variable {g : T'.Index → T.Index}

omit [CompleteSpace E] [CompleteSpace E'] in
theorem isIdentification (h : IsGaugeMap F' F j g) : F'.IsIdentification F j :=
  isIdentification_of_gauge h.toIsIdentification g (fun k _ hx => (h.mem_source_iff k hx).1)
    (fun k _ hx => h.turn k hx) fun k i _ hx => h.form k i hx

omit [CompleteSpace E] [FiniteDimensional ℝ V] in
theorem connection_eq (h : IsGaugeMap F' F j g) (k : T'.Index) (i : Fin n) (hx : x ∈ j.source) :
    T'.connection k i x = T.connection (g k) i (j x) :=
  h.toIsIdentification.connection_eq hx (h.mem_source_iff k hx) (fun _ hy => h.frame_turn k hy) i

/-- Gauges of the bundles of one-forms are carried to gauges. -/
theorem forms (h : IsGaugeMap F' F j g) : IsGaugeMap F'.forms F.forms j g where
  toIsIdentification := h.toIsIdentification
  mem_source_iff := h.mem_source_iff
  frame_turn := h.frame_turn
  turn k x hx := by
    ext a i
    rw [forms_turn_apply, forms_turn_apply, h.frame_turn k hx, h.turn k hx]
  form k i x hx := by
    ext a m
    rw [forms_form_apply, forms_form_apply, h.form k i hx, h.connection_eq k i hx]

omit [CompleteSpace E] [CompleteSpace E'] in
/-- Gauges of tensor products with bundles given by the same matrices are carried to gauges. -/
theorem tensor {m : ℕ} {Q' : MatrixBundle T' m} {Q : MatrixBundle T m} (h : IsGaugeMap F' F j g)
    (ht : ∀ k, ∀ x ∈ j.source, Q.turn (g k) (j x) = Q'.turn k x)
    (hf : ∀ k i, ∀ x ∈ j.source, Q.form (g k) i (j x) = Q'.form k i x) :
    IsGaugeMap (F'.tensor Q') (F.tensor Q) j g where
  toIsIdentification := h.toIsIdentification
  mem_source_iff := h.mem_source_iff
  frame_turn := h.frame_turn
  turn k x hx := by
    ext a i
    rw [tensor_turn_apply, tensor_turn_apply, ht k x hx, h.turn k hx]
  form k i x hx := by
    ext a m
    rw [tensor_form_apply, tensor_form_apply, h.form k i hx, hf k i x hx]

end IsGaugeMap

omit [CompleteSpace E] [CompleteSpace E'] in
/-- **Every identification is made of gauge maps**, to the union of the two manifolds. -/
theorem IsIdentification.exists_isGaugeMap (h : F'.IsIdentification F j) :
    ∃ (S : MetricFrame I' N n) (G : MetricBundle S V) (g : T'.Index → S.Index)
      (g' : T.Index → S.Index), IsGaugeMap F' G (OpenPartialHomeomorph.refl N) g ∧
        IsGaugeMap F G j.symm g' := by
  have h0 : (OpenPartialHomeomorph.refl N).trans j.symm.symm = j := by
    rw [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.symm_symm]
  have hU : T'.IsUnion I' T (OpenPartialHomeomorph.refl N) j.symm :=
    { contMDiffOn_left := contMDiff_id.contMDiffOn
      contMDiffOn_left_symm := contMDiff_id.contMDiffOn
      contMDiffOn_right := h.contMDiffOn_symm
      contMDiffOn_right_symm := by simpa using h.contMDiffOn
      union_target := by simp
      isIdentification := by
        rw [h0]
        exact h.toIsIdentification }
  have hF : F'.IsIdentification F ((OpenPartialHomeomorph.refl N).trans j.symm.symm) := by rwa [h0]
  exact ⟨hU.union, F'.union hU F hF, Sum.inl, Sum.inr,
    { toIsIdentification := hU.isIdentification_left
      mem_source_iff := fun _ x _ => (and_iff_right (mem_univ x)).symm
      frame_turn := fun k _ hx => pushFun_apply _ _ hx
      turn := fun k _ hx => pushFun_apply _ _ hx
      form := fun k i _ hx => pushFun_apply _ _ hx },
    { toIsIdentification := hU.isIdentification_right
      mem_source_iff := fun k y hy => by
        show _ ↔ j.symm y ∈ j.symm.target ∩ j.symm.symm ⁻¹' T.source k
        rw [mem_inter_iff, and_iff_right (j.symm.map_source hy), mem_preimage, j.symm.left_inv hy]
      frame_turn := fun k _ hx => pushFun_apply _ _ hx
      turn := fun k _ hx => pushFun_apply _ _ hx
      form := fun k i _ hx => pushFun_apply _ _ hx }⟩

variable (h : F'.IsIdentification F j)
include h

/-- **One-forms are carried to one-forms.** -/
theorem IsIdentification.forms : F'.forms.IsIdentification F.forms j := by
  obtain ⟨S, G, g, g', h1, h2⟩ := h.exists_isGaugeMap
  have h3 := h1.forms.isIdentification.trans h2.forms.isIdentification.symm
  rwa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.symm_symm] at h3

/-- Exterior derivatives agree. -/
theorem IsIdentification.extDeriv_comp {a : M → PiLp 2 fun _ : Fin n => V} (hx : x ∈ j.source)
    (ha : F.forms.IsDiffAt a (j x)) (m p : Fin n) :
    F'.extDeriv (a ∘ j) m p x = F.extDeriv a m p (j x) := by
  rw [extDeriv, extDeriv, h.forms.deriv_comp hx ha, h.forms.deriv_comp hx ha]

/-- Divergences agree. -/
theorem IsIdentification.divergence_comp {a : M → PiLp 2 fun _ : Fin n => V} (hx : x ∈ j.source)
    (ha : F.forms.IsDiffAt a (j x)) : F'.divergence (a ∘ j) x = F.divergence a (j x) := by
  simp only [divergence, h.forms.deriv_comp hx ha]

omit h [CompleteSpace E] [CompleteSpace E'] in
private theorem transition_restrict {V₀ : Submodule ℝ V} (h₀ : F.IsInvariant V₀)
    (h₀' : F'.IsInvariant V₀) (k : T.Index) (l : T'.Index) (x : N) :
    (restrict h₀').transition (restrict h₀) j k l x =
      (ContinuousLinearMap.compL ℝ V₀ V V₀ V₀.orthogonalProjectionOnto ∘L
        (ContinuousLinearMap.compL ℝ V₀ V V).flip V₀.subtypeL) (F'.transition F j k l x) :=
  ContinuousLinearMap.ext fun p =>
    (V₀.orthogonalProjectionOnto_mem_subspace_eq_self
      ((restrict h₀').transition (restrict h₀) j k l x p)).symm

omit [CompleteSpace E] [CompleteSpace E'] in
/-- **Subbundles are carried to subbundles.** -/
theorem IsIdentification.restrict {V₀ : Submodule ℝ V} (h₀ : F.IsInvariant V₀)
    (h₀' : F'.IsInvariant V₀) :
    (MetricBundle.restrict h₀').IsIdentification (MetricBundle.restrict h₀) j where
  toIsIdentification := h.toIsIdentification
  contMDiffAt_transition {k l x} hx hk hl := by
    rw [funext fun y => transition_restrict (j := j) h₀ h₀' k l y]
    exact (ContinuousLinearMap.contMDiff _).contMDiffAt.comp x (h.contMDiffAt_transition hx hk hl)
  transition_form {k l x} i p hx hk hl := by
    have h1 := congrArg V₀.orthogonalProjectionOnto (h.transition_form i (p : V) hx hk hl)
    rw [map_add] at h1
    rw [funext fun y => transition_restrict (j := j) h₀ h₀' k l y, frameDeriv_clm_apply T'.frame i _
      ((h.contMDiffAt_transition hx hk hl).mdifferentiableAt (by simp))]
    refine h1.trans (congrArg (_ + ·) ((V₀.orthogonalProjectionOnto_mem_subspace_eq_self _).trans
      (congrArg (fun A : V₀ →L[ℝ] V₀ => (MetricBundle.restrict h₀).form k i (j x) (A p))
        (transition_restrict h₀ h₀' k l x))))

end MetricBundle

end FurtherProofs.InstantonKnot
