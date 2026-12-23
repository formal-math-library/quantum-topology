/-
Forms over product pieces of a bifold, read by maps of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceValues

/-!
# Forms over product pieces, read by maps of bundles

Over a product piece a bundle over a bifold of dimension four is that of the cylinder over the
slice.  Let a map of bundles from the cylinder be given by the isomorphisms of the fibres of the
piece at the regular points.  Then it reads sections and one-forms as paths of sections and of
one-forms on the slice, also at singular points.  If it keeps the connections, then the connection
does not depend on the time.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.symm_toSection`: sections.
* `FurtherProofs.Orbifold.Official.IsPiece.formMap_toForm_of_eq`: one-forms.
* `FurtherProofs.Orbifold.Official.IsPiece.formMap_toValue_of_eq`: self-dual two-forms.
* `FurtherProofs.Orbifold.Official.IsPiece.eq_of_isBundleMap_zero`: connections.
-/

open scoped Quaternion
open Set InstantonWeb
open FarTopology.Excision (selfDual)
open FurtherProofs.InstantonKnot (consForm formMap)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official.IsPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {K : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W K} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {K' : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M K'} {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ}
  {c : ℝ × M → W} {k : A'.Index → A.Index} {P : BifoldBundle A} {Q : BifoldBundle A'}
  (h : IsPiece g g' T c k) (hPQ : IsPullBack P Q T k) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (ho' : A'.IsOriented) (hA' : ∀ i, Convex ℝ (A'.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B) {B' : FrameOneForm A'} (hB' : Q.IsConnection B')
  {O : Set ℝ} (hO : IsOpen O) (hOT : O ⊆ T) {V : ℝ × Bifold A' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : ℝ × Bifold A' → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ × Bifold A' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  (hC : (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap (quaternionBundle g ho hA hB)
    (h.map.restrOpen _ (hO.preimage continuous_fst)) V C s)
  (hV : ∀ q : ℝ × Bifold A', q.1 ∈ O → q.2 ∉ K' → V q = pieceTurn P k q)
include hPQ hOT hC hV

/-- At regular points the map is that of the piece. -/
private theorem exists_eq_of_notMem : ∃ C' s',
    (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap (quaternionBundle g ho hA hB) h.map
      (pieceTurn P k) C' s' ∧
        ∀ q : ℝ × Bifold A', q.1 ∈ O → q.2 ∉ K' → C q = C' q ∧ s q = s' q := by
  obtain ⟨C', s', h1⟩ := h.exists_isBundleMap hPQ ho hA ho' hA' hB hB'
  have hr (y : Bifold A') : lift y ∈ (regular : Set (Over A')) ↔ y ∉ K' :=
    lift_mem_regular_iff_notMem y
  exact ⟨C', s', h1, fun q hq hK => hC.eq_of_regular ⟨⟨hOT hq, mem_univ _⟩, hq⟩ (h1.restrOpen _)
    ⟨mem_univ _, (hr q.2).2 hK⟩ fun y hy hy' => hV y hy.2 ((hr y.2).1 hy'.2)⟩

/-- **Sections** are paths of sections on the slice. -/
theorem symm_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) {q : ℝ × Bifold A'}
    (hq : q.1 ∈ O) : (V q).symm (toSection γ (h.map q)) =
      toSection (fun i x => γ (k i) (timeCons q.1 x)) q.2 := by
  have h1 (y : Bifold A') : (quaternionBundle g' ho' hA' hB').cylinder.IsSmoothAt
      (fun p => (V p).symm (toSection γ (h.map p))) (q.1, y) :=
    hC.isSmoothAt_comp (x := (q.1, y)) ⟨⟨hOT hq, mem_univ _⟩, hq⟩
      ((isSmooth_toSection g ho hA hB hγ).isSmoothAt _)
  have h2 := MetricBundle.isSmooth_slice_of_isSmoothAt
    (F := (quaternionBundle g' ho' hA' hB').toMetricBundle) h1
  have h3 := isSmooth_toSection g' ho' hA' hB' (h.isZeroForm_slice hPQ (hOT hq) hγ)
  have h4 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense h2 h3 dense_regular fun y hy => ?_
  · have h5 := congrFun h4 (lift q.2)
    simp only [Function.comp_apply, proj_lift] at h5
    exact h5
  · have hK : proj y ∉ K' := (lift_mem_regular_iff_notMem (proj y)).1 (lift_mem_regular_iff.2 hy)
    show (V (q.1, proj y)).symm (toSection γ (h.map (q.1, proj y))) = _
    rw [hV (q.1, proj y) hq hK, h.toSection_eq (q := (q.1, proj y)) hγ (hOT hq)]
    exact (pieceTurn P k (q.1, proj y)).symm_apply_apply _

/-- **One-forms** are paths of sections and of one-forms on the slice. -/
theorem formMap_toForm_of_eq {a : FrameOneForm A} (ha : P.IsOneForm a) {q : ℝ × Bifold A'}
    (hq : q.1 ∈ O) : formMap (C q) (V q).symm (toForm g hA a (h.map q)) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (timePart k a q.1) q.2,
        toForm g' hA' (slicePart k a q.1) q.2)) := by
  set F := quaternionBundle g ho hA hB
  set F' := quaternionBundle g' ho' hA' hB'
  have h1 (y : Bifold A') : F'.cylinder.forms.IsSmoothAt
      (fun p => formMap (C p) (V p).symm (toForm g hA a (h.map p))) (q.1, y) :=
    hC.isSmoothAt_form (x := (q.1, y)) ⟨⟨hOT hq, mem_univ _⟩, hq⟩
      ((isSmooth_toForm g ho hA hB ha).isSmoothAt _)
  have h2 := MetricBundle.isSmooth_slice_of_isSmoothAt (F := F'.prod F'.forms)
    fun y => F'.isParallel_consForm.symm.isSmoothAt (h1 y)
  have h3 : (F'.prod F'.forms).IsSmooth fun y => WithLp.toLp 2
      (toSection (timePart k a q.1) y, toForm g' hA' (slicePart k a q.1) y) := by
    have h4 := h.isOneForm_slicePart hPQ (hOT hq) ha
    exact MetricBundle.isSmooth_prod.2
      ⟨isSmooth_toSection g' ho' hA' hB' h4.1, isSmooth_toForm g' ho' hA' hB' h4.2⟩
  have h4 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense h2 h3 dense_regular fun y hy => ?_
  · have h5 := congrFun h4 (lift q.2)
    simp only [Function.comp_apply, proj_lift] at h5
    exact (LinearEquiv.eq_symm_apply _).1 h5.symm |>.symm
  · have hK : proj y ∉ K' := (lift_mem_regular_iff_notMem (proj y)).1 (lift_mem_regular_iff.2 hy)
    obtain ⟨C', s', h5, h6⟩ := h.exists_eq_of_notMem hPQ ho hA ho' hA' hB hB' hO hOT hC hV
    have h4 := h.formMap_toForm ho hA ho' hA' hB hB' h5 (q := (q.1, proj y)) ha (hOT hq) hK
    rw [← (h6 (q.1, proj y) hq hK).1, ← hV (q.1, proj y) hq hK] at h4
    exact (congrArg (consForm 3 ℍ[ℝ]).symm h4).trans ((consForm 3 ℍ[ℝ]).symm_apply_apply _)

/-- **Sections and self-dual two-forms** are paths of sections and of one-forms on the slice. -/
theorem formMap_toValue_of_eq (hCo : ∀ q, C q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {v : FrameZeroForm A × FrameTwoForm A} (h₁ : P.IsZeroForm v.1) (h₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) {q : ℝ × Bifold A'}
    (hq : q.1 ∈ O) : formMap (valueTurn (C q)) (V q).symm (toValue g hA v (h.map q)) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (fun i x => v.1 (k i) (timeCons q.1 x)) q.2,
        toForm g' hA' ((2 : ℝ) • timeContraction k v.2 q.1) q.2)) := by
  set F := quaternionBundle g ho hA hB
  set F' := quaternionBundle g' ho' hA' hB'
  have h1 (y : Bifold A') : F'.cylinder.values.IsSmoothAt (fun p => formMap (valueTurn (C p))
      (V p).symm (toValue g hA v (h.map p))) (q.1, y) :=
    (hC.isFibreMap_values fun p _ => hCo p).isSmoothAt (x := (q.1, y)) ⟨⟨hOT hq, mem_univ _⟩, hq⟩
      ((isSmooth_toValue g ho hA hB h₁ h₂).isSmoothAt _)
  have h2 := MetricBundle.isSmooth_slice_of_isSmoothAt (F := F'.prod F'.forms)
    fun y => F'.isParallel_consForm.symm.isSmoothAt (F'.toMetricBundle.cylinder_values ▸ h1 y)
  have h3 : (F'.prod F'.forms).IsSmooth fun y => WithLp.toLp 2
      (toSection (fun i x => v.1 (k i) (timeCons q.1 x)) y,
        toForm g' hA' ((2 : ℝ) • timeContraction k v.2 q.1) y) :=
    MetricBundle.isSmooth_prod.2 ⟨isSmooth_toSection g' ho' hA' hB' (h.isZeroForm_slice hPQ (hOT hq)
      h₁), isSmooth_toForm g' ho' hA' hB'
        (GaugeAnalysis.isOneForm_smul 2 (h.isOneForm_timeContraction hPQ h₂ (hOT hq)))⟩
  have h4 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense h2 h3 dense_regular fun y hy => ?_
  · have h5 := congrFun h4 (lift q.2)
    simp only [Function.comp_apply, proj_lift] at h5
    exact (LinearEquiv.eq_symm_apply _).1 h5.symm |>.symm
  · have hK : proj y ∉ K' := (lift_mem_regular_iff_notMem (proj y)).1 (lift_mem_regular_iff.2 hy)
    obtain ⟨C', s', h5, h6⟩ := h.exists_eq_of_notMem hPQ ho hA ho' hA' hB hB' hO hOT hC hV
    have h4 := h.formMap_toValue ho hA ho' hA' hB hB' h5 (q := (q.1, proj y)) (hOT hq) hK h₁ h₂ hv
    rw [← (h6 (q.1, proj y) hq hK).1, ← hV (q.1, proj y) hq hK] at h4
    exact (congrArg (consForm 3 ℍ[ℝ]).symm h4).trans ((consForm 3 ℍ[ℝ]).symm_apply_apply _)

/-- **Connections which are that of the cylinder** do not depend on the time. -/
theorem eq_of_isBundleMap_zero (hs : s = 0) {t : ℝ} (ht : t ∈ O) :
    timePart k B t = 0 ∧ slicePart k B t = B' := by
  obtain ⟨C', s', h1, h2⟩ := h.exists_eq_of_notMem hPQ ho hA ho' hA' hB hB' hO hOT hC hV
  have h3 (m : Bifold A') (hm : m ∉ K') : toSection (timePart k B t) m = 0 ∧
      toForm g' hA' (slicePart k B t - B') m = 0 := by
    have h4 := h.shift_eq ho hA ho' hA' hB hB' h1 hPQ (q := (t, m)) (hOT ht) hm
    rw [← (h2 (t, m) ht hm).2, hs] at h4
    have h5 := (consForm 3 ℍ[ℝ]).injective ((map_zero (consForm 3 ℍ[ℝ])).trans h4)
    exact ⟨(congrArg WithLp.fst h5).symm, (congrArg WithLp.snd h5).symm⟩
  have h4 := h.isConnection_slicePart hPQ (hOT ht) hB
  exact ⟨eq_zero_of_toSection h4.1 fun m hm => (h3 m hm).1, sub_eq_zero.1 (eq_zero_of_toForm
    g' hA' (GaugeAnalysis.isOneForm_sub h4.2 hB') fun m hm => (h3 m hm).2)⟩

end FurtherProofs.Orbifold.Official.IsPiece
