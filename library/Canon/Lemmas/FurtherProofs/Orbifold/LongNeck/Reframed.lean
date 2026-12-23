/-
Families of metrics and perturbations over orbifolds which are the same in other frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.ImaginaryMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrices
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedOperators

/-!
# The same families over orbifolds in other frames

A four-orbifold has two frames, which differ by matrices.  Metrics and perturbations may be given in
both of them, and sections correspond.  If the halves of a long neck have other frames, too, then
the matrices on the whole are those on the halves.  So data which are joined in the neck are joined
in the other frames, and cutting and glueing do not depend on the frames.

## Main definition

* `FurtherProofs.Orbifold.Family.IsReframed`: a family in other frames.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsJoinedAt.reframe`: joined data in other frames.
* `FurtherProofs.Orbifold.LongNeck.isCarried_pieces_reframe`: cuts in other frames.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (ImaginaryForm formMap formMap_apply formMap_mul_id formMap_one_id imaginaryMap
  imaginaryMap_mul imaginaryMap_one sum_mul_smul toForm toForm_imaginaryMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T T₁ T₂ : MetricFrame I M 4} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The family `P₁` is the family `P` in the frame which is given by the matrices `B`, and sections
are carried over by `a` and `b`. -/
structure Family.IsReframed (P : Family F Λ) (P₁ : Family F₁ Λ)
    (B : M → Matrix (Fin 4) (Fin 4) ℝ) (a : F.imaginaryForms.jets ≃L[ℝ] F₁.imaginaryForms.jets)
    (b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁.volume) : Prop where
  mem_matrices : B ∈ T.matrices
  matrices_eq : T₁.matrices = T.matrices
  frame_eq (i : Fin 4) (y : Cover I M) :
    T₁.cover.frame i y = ∑ j, B (proj y) i j • T.cover.frame j y
  metric_eq (l : Λ) (x : M) : (P.metric l).toFun x = (P₁.metric l).toFun x * B x
  isConnection_iff {A : M → FormSpace} :
    F₁.IsConnection (fun x => formMap (B x) (.id ℝ _) (A x)) ↔ F.IsConnection A
  term_eq (l : Λ) {A : M → FormSpace} : F.IsConnection A →
    P₁.term l (fun x => formMap (B x) (.id ℝ _) (A x)) = P.term l A
  ae_eq : ae T₁.volume = ae T.volume
  jetValue_eq (u : F.imaginaryForms.jets) : F₁.imaginaryForms.jetValue (a u) =ᵐ[T₁.volume]
    fun x => imaginaryMap (B x) (F.imaginaryForms.jetValue u x)
  apply_eq (f : Lp (ImaginaryForm 4) 2 T.volume) : b f =ᵐ[T₁.volume] f

namespace Family.IsReframed

variable {P : Family F Λ} {P₁ : Family F₁ Λ} {P₂ : Family F₂ Λ}
  {B B' : M → Matrix (Fin 4) (Fin 4) ℝ} {a : F.imaginaryForms.jets ≃L[ℝ] F₁.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁.volume}
  {a' : F₁.imaginaryForms.jets ≃L[ℝ] F₂.imaginaryForms.jets}
  {b' : Lp (ImaginaryForm 4) 2 T₁.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₂.volume}

theorem isUnit_det (h : P.IsReframed P₁ B a b) (x : M) : IsUnit (B x).det := by
  obtain ⟨G, rfl⟩ := h.mem_matrices
  exact (G.det_pos x).ne'.isUnit

theorem trans (h : P.IsReframed P₁ B a b) (h' : P₁.IsReframed P₂ B' a' b') :
    P.IsReframed P₂ (fun x => B' x * B x) (a.trans a') (b.trans b') := by
  have h1 (A : M → FormSpace) : (fun x => formMap (B' x * B x) (.id ℝ ℍ[ℝ]) (A x)) =
      fun x => formMap (B' x) (.id ℝ _) (formMap (B x) (.id ℝ _) (A x)) :=
    funext fun x => formMap_mul_id _ _ _
  refine ⟨MetricFrame.mul_mem_matrices (h.matrices_eq ▸ h'.mem_matrices) h.mem_matrices,
    h'.matrices_eq.trans h.matrices_eq, fun i x => ?_, fun l x => ?_, fun {A} => ?_,
    fun l A hA => ?_, ?_, fun u => ?_, fun f => ?_⟩
  · rw [h'.frame_eq, sum_mul_smul]
    simp only [h.frame_eq]
  · rw [h.metric_eq, h'.metric_eq, mul_assoc]
  · rw [h1, h'.isConnection_iff, h.isConnection_iff]
  · rw [h1, h'.term_eq l (h.isConnection_iff.2 hA), h.term_eq l hA]
  · exact h'.ae_eq.trans h.ae_eq
  · filter_upwards [h'.jetValue_eq (a u), h'.ae_eq.symm ▸ h.jetValue_eq u] with x h2 h3
    exact h2.trans ((congrArg (imaginaryMap (B' x)) h3).trans
      (DFunLike.congr_fun (imaginaryMap_mul (B' x) (B x)) _).symm)
  · filter_upwards [h'.apply_eq (b f), h'.ae_eq.symm ▸ h.apply_eq f] with x h2 h3
    exact h2.trans h3

theorem symm [I.Boundaryless] (h : P.IsReframed P₁ B a b) :
    P₁.IsReframed P (fun x => (B x)⁻¹) a.symm b.symm := by
  have hu := h.isUnit_det
  have h1 (A : M → FormSpace) :
      (fun x => formMap (B x) (.id ℝ ℍ[ℝ]) (formMap (B x)⁻¹ (.id ℝ _) (A x))) = A :=
    funext fun x => by
      rw [← formMap_mul_id, Matrix.mul_nonsing_inv _ (hu x), formMap_one_id]
      rfl
  have h2 {x : M} (c : ImaginaryForm 4) : imaginaryMap (B x)⁻¹ (imaginaryMap (B x) c) = c := by
    have h3 := DFunLike.congr_fun (imaginaryMap_mul (B x)⁻¹ (B x)) c
    rw [Matrix.nonsing_inv_mul _ (hu x), imaginaryMap_one] at h3
    exact h3.symm
  refine ⟨h.matrices_eq ▸ MetricFrame.inv_mem_matrices h.mem_matrices, h.matrices_eq.symm,
    fun i x => ?_, fun l x => ?_, fun {A} => ?_, fun l A hA => ?_, ?_, fun u => ?_, fun f => ?_⟩
  · simp only [h.frame_eq]
    rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ (hu _)]
    simp [Matrix.one_apply]
  · rw [h.metric_eq, Matrix.mul_nonsing_inv_cancel_right _ _ (hu x)]
  · rw [← h.isConnection_iff, h1]
  · rw [← h.term_eq l (h.isConnection_iff.1 (by rwa [h1])), h1]
  · exact h.ae_eq.symm
  · have h3 := h.jetValue_eq (a.symm u)
    rw [a.apply_symm_apply, h.ae_eq] at h3
    filter_upwards [h3] with x h3
    rw [h3, h2]
  · have h3 := h.apply_eq (b.symm f)
    rw [b.apply_symm_apply, h.ae_eq] at h3
    exact h3.symm

theorem isCarriedAlong (h : P.IsReframed P₁ B a b) :
    IsCarriedAlong a b id (fun x => imaginaryMap (B x)) fun _ => .id ℝ _ :=
  ⟨h.ae_eq.le, h.jetValue_eq, h.apply_eq⟩

/-- The same for a family which agrees with the given one at connections. -/
theorem congr_left {P₀ : Family F Λ} (h : P.IsReframed P₁ B a b)
    (h₀ : ∀ l, P₀.CoincidesAt l P l) : P₀.IsReframed P₁ B a b where
  __ := h
  metric_eq l x := (congrArg (fun G : T.Stretch => G.toFun x) (h₀ l).1).trans (h.metric_eq l x)
  term_eq l A hA := (h.term_eq l hA).trans ((h₀ l).2 A hA).symm

end Family.IsReframed

theorem Family.isReframed_refl (P : Family F Λ) :
    P.IsReframed P (fun _ => 1) (.refl ℝ _) (.refl ℝ _) := by
  have h1 (A : M → FormSpace) :
      (fun x => formMap (1 : Matrix (Fin 4) (Fin 4) ℝ) (.id ℝ ℍ[ℝ]) (A x)) = A :=
    funext fun x => by
      rw [formMap_one_id]
      rfl
  refine ⟨MetricFrame.one_mem_matrices, rfl, fun i x => by simp [Matrix.one_apply],
    fun l x => (mul_one _).symm, fun {A} => by rw [h1], fun l A _ => by rw [h1], rfl, fun u => ?_,
    fun f => .rfl⟩
  simp only [imaginaryMap_one]
  exact .rfl

/-- The family in the frames of the metric `G`. -/
theorem Family.isReframed_stretch [I.Boundaryless] [T2Space M]
    (P : Family F Λ) {G : T.Stretch} {C : Set M} (hC : IsCompact C)
    (hG : ∀ x ∉ C, G.toFun x = 1) :
    P.IsReframed (P.stretch hC hG) G.toFun (P.frameJets hC hG) (P.frameValues hC hG) := by
  have hu (x : M) : IsUnit (G.toFun x).det := (G.det_pos x).ne'.isUnit
  have h := F.isEquivalence_stretch hC hG
  have h1 (A : M → FormSpace) :
      (fun x => formMap (G.toFun x) (.id ℝ ℍ[ℝ]) (A x)) = G.components A :=
    funext fun x => PiLp.ext fun i => (formMap_apply _ _ _ _).trans (G.components_apply A x i).symm
  refine ⟨⟨G, rfl⟩, MetricFrame.matrices_stretch G, fun _ _ => rfl, fun l x => ?_,
    fun {A} => ?_, fun l A _ => ?_, ?_, fun u => ?_, (P.isCarriedAlong_frame hC hG).apply_eq⟩
  · exact (Matrix.nonsing_inv_mul_cancel_right _ _ (hu x)).symm
  · rw [h1, F.isConnection_components]
  · rw [h1, P.term_stretch hC hG]
  · exact le_antisymm (fun s hs => (h.ae_iff (· ∈ s)).2 hs) fun s hs => (h.ae_iff (· ∈ s)).1 hs
  · filter_upwards [(P.isCarriedAlong_frame hC hG).jetValue_eq u] with x h3
    refine h3.trans (toForm.injective ((G.toForm_formMap x _).trans ?_))
    rw [toForm_imaginaryMap]
    exact (congrFun (h1 fun _ => toForm (F.imaginaryForms.jetValue u x)) x).symm

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] {T' T₁' : MetricFrame I₁ L 4}
  {T'' T₁'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r c : ℝ}
  {F' : QuaternionBundle T'} {F₁' : QuaternionBundle T₁'} {F'' : QuaternionBundle T''}
  {F₁'' : QuaternionBundle T₁''} {X : LongNeck T' s T'' s' T r} {Y : LongNeck T₁' s T₁'' s' T₁ r}
  {Λ' Λ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] {P : Family F Λ} {P₁ : Family F₁ Λ} {P' : Family F' Λ'} {P₁' : Family F₁' Λ'}
  {P'' : Family F'' Λ''} {P₁'' : Family F₁'' Λ''} {B : M → Matrix (Fin 4) (Fin 4) ℝ}
  {B' : L → Matrix (Fin 4) (Fin 4) ℝ} {B'' : R → Matrix (Fin 4) (Fin 4) ℝ}
  {a : F.imaginaryForms.jets ≃L[ℝ] F₁.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁.volume}
  {a' : F'.imaginaryForms.jets ≃L[ℝ] F₁'.imaginaryForms.jets}
  {b' : Lp (ImaginaryForm 4) 2 T'.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁'.volume}
  {a'' : F''.imaginaryForms.jets ≃L[ℝ] F₁''.imaginaryForms.jets}
  {b'' : Lp (ImaginaryForm 4) 2 T''.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁''.volume} {l : Λ}
  {l' : Λ'} {l'' : Λ''}

omit [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless] [MeasurableSpace R] [BorelSpace R] in
/-- The matrices between the frames are those on the left half. -/
theorem matrix_left (h : P.IsReframed P₁ B a b) (h' : P'.IsReframed P₁' B' a' b')
    (hl : ∀ x, Y.left x = X.left x) {x : L} (hx : s x < 2 * r) : B (X.left x) = B' x :=
  X.isNeckHalf_left.toIsIdentification.matrix_eq Y.isNeckHalf_left.toIsIdentification
    h.mem_matrices h'.mem_matrices h.frame_eq h'.frame_eq
    ⟨Y.isNeckHalf_left.source_eq.trans X.isNeckHalf_left.source_eq.symm, fun x _ => hl x⟩
    (X.isNeckHalf_left.source_eq.ge hx)

omit [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless] [MeasurableSpace R] [BorelSpace R] in
/-- **The data on a half** in other frames. -/
theorem IsHalfAt.reframe [I.Boundaryless] (hX : X.IsHalfAt c P l P' l') (hc : 0 ≤ c) (hcr : c < r)
    (h : P.IsReframed P₁ B a b) (h' : P'.IsReframed P₁' B' a' b')
    (hl : ∀ x, Y.left x = X.left x) : Y.IsHalfAt c P₁ l P₁' l' where
  metric_eq {x} hx := by
    have h1 := hX.metric_eq hx
    rw [h.metric_eq, h'.metric_eq, matrix_left h h' hl (by linarith)] at h1
    rw [hl]
    exact ((Matrix.isUnit_iff_isUnit_det _).2 (h'.isUnit_det x)).mul_right_cancel h1
  term_eq {A A' x} hA hA' hx hAA' := by
    rw [← h.symm.term_eq l hA, ← h'.symm.term_eq l' hA', hl]
    refine hX.term_eq (h.symm.isConnection_iff.2 hA) (h'.symm.isConnection_iff.2 hA') hx
      fun y hy => ?_
    have h1 : s y < 2 * r := ((le_max_right _ _).trans_eq hy).trans_lt
      (max_lt (by linarith) (by linarith))
    show formMap (B (X.left y))⁻¹ _ (A (X.left y)) = formMap (B' y)⁻¹ _ (A' y)
    rw [matrix_left h h' hl h1, ← hl, hAA' y hy]

/-- **Joined data** in other frames. -/
theorem IsJoinedAt.reframe [I.Boundaryless] (hX : X.IsJoinedAt P l P' l' P'' l'')
    (h : P.IsReframed P₁ B a b) (h' : P'.IsReframed P₁' B' a' b')
    (h'' : P''.IsReframed P₁'' B'' a'' b'') (hl : ∀ x, Y.left x = X.left x)
    (hr : ∀ x, Y.right x = X.right x) : Y.IsJoinedAt P₁ l P₁' l' P₁'' l'' := by
  obtain ⟨c, hc, hcr, h1, h2⟩ := hX
  exact ⟨c, hc, hcr, h1.reframe hc hcr h h' hl, h2.reframe hc hcr h h'' hr⟩

/-- **Cutting and glueing** in other frames. -/
theorem isCarried_pieces_reframe [I.Boundaryless] [T2Space M] [T2Space L] [T2Space R]
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right}
    {hL₁ : F₁'.imaginaryForms.IsIdentification F₁.imaginaryForms Y.left}
    {hR₁ : F₁''.imaginaryForms.IsIdentification F₁.imaginaryForms Y.right}
    (h : P.IsReframed P₁ B a b) (h' : P'.IsReframed P₁' B' a' b')
    (h'' : P''.IsReframed P₁'' B'' a'' b'') (hl : ∀ x, Y.left x = X.left x)
    (hr : ∀ x, Y.right x = X.right x) :
    (X.pieces (ImaginaryForm 4) hL hR).IsCarried (Y.pieces (ImaginaryForm 4) hL₁ hR₁) a b
      (a'.prodCongr a'') (b'.prodCongr b'') := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₁ L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₂ R
  refine LongNeck.isCarried_pieces h.isCarriedAlong h'.isCarriedAlong h''.isCarriedAlong
    (fun _ => rfl) (fun _ => rfl) (fun x hx => ⟨hl x, ?_, rfl⟩) fun x hx => ⟨hr x, ?_, rfl⟩
  · rw [hl, matrix_left h h' hl (by linarith [X.pos])]
  · rw [hr]
    exact congrArg _ (matrix_left (X := X.swap) (Y := Y.swap) h h'' hr (by linarith [X.pos]))

end LongNeck

end FurtherProofs.Orbifold
