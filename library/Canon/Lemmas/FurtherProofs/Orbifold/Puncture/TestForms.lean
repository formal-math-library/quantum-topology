/-
Smooth one-forms with compact support on a four-orbifold without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinSet
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement.FinitePoints

/-!
# Test forms without finitely many points

Points are thin, so the smooth one-forms with compact support off finitely many points are dense in
those of class `L²_1`.  They are the smooth one-forms with compact support on the orbifold without
these points.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsSameJet`: smooth one-forms which are
  the same without the points.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.isSmooth_indicator_of_tsupport`: sections with
  compact support are carried over open embeddings.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.dense_isSameJet_left` and
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.dense_isSameJet_right`: **density** on
  both orbifolds.
-/

open scoped Manifold Quaternion
open Set Filter
open FurtherProofs.InstantonKnot (ImaginaryForm formMap formMap_apply_eq formMap_formMap
  formMap_one_id imaginaryPart re_apply_of_map_mul toForm toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Carry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] [T2Space X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- **Smooth sections with compact support** in the target of an open embedding are carried to such
sections. -/
theorem MetricBundle.IsFibreMap.isSmooth_indicator_of_tsupport {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {F' : MetricBundle T' V'}
    {F : MetricBundle T V} {P : X' → V →L[ℝ] V'} (h : F'.IsFibreMap F j P) {s : X → V}
    (hs : F.IsSmooth s) (hc : HasCompactSupport s) (ht : tsupport s ⊆ j.target) :
    F'.IsSmooth (j.source.indicator fun y => P y (s (j y))) ∧
      HasCompactSupport (j.source.indicator fun y => P y (s (j y))) := by
  have hK : IsCompact (j.symm '' tsupport s) :=
    hc.image_of_continuousOn (j.continuousOn_symm.mono ht)
  have h0 {y : X'} (hy : y ∉ j.symm '' tsupport s) :
      j.source.indicator (fun y => P y (s (j y))) y = 0 := by
    refine indicator_apply_eq_zero.2 fun hy' => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h1 => hy ⟨_, h1, j.left_inv hy'⟩, map_zero]
  refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, HasCompactSupport.intro hK fun y hy => h0 hy⟩
  by_cases hy : y ∈ j.symm '' tsupport s
  · obtain ⟨x, hx, rfl⟩ := hy
    have h1 : j.symm x ∈ j.source := j.map_target (ht hx)
    exact (h.isSmoothAt h1 (hs.isSmoothAt _)).congr_of_eventuallyEq <|
      mem_of_superset (j.open_source.mem_nhds h1) fun z hz => indicator_of_mem hz _
  · exact (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq <|
      mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hy) fun z hz => h0 hz

/-- **Imaginary one-forms with compact support** are carried over. -/
private theorem exists_isJet [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X']
    [BorelSpace X'] {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
    {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
    {w : X → ImaginaryForm n} (hw : F.imaginaryForms.IsSmooth w) (hc : HasCompactSupport w)
    (ht : tsupport w ⊆ j.target) : ∃ (K : F'.imaginaryForms.jets) (v : X' → ImaginaryForm n),
      F'.imaginaryForms.IsJet K.1 v ∧
        ∀ y ∈ j.source, toForm (v y) = formMap (B y) (U y).symm (toForm (w (j y))) := by
  have h0 : tsupport (fun x => toForm (w x)) ⊆ tsupport w :=
    closure_mono fun x hx hx' => hx (by simp [hx'])
  obtain ⟨h1, h2⟩ := h.isFibreMap_forms.isSmooth_indicator_of_tsupport
    (QuaternionBundle.isConnection_toForm hw).1 (hc.comp_left (map_zero toForm)) (h0.trans ht)
  have h3 (y : X') (i : Fin n) :
      (j.source.indicator (fun y => formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (toForm (w (j y)))) y i).re = 0 := by
    by_cases hy : y ∈ j.source
    · rw [indicator_of_mem hy, formMap_apply_eq, re_apply_of_map_mul fun a b => ?_]
      · exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp
      · exact (U y).injective (by simp [h.map_mul])
    · simp [indicator_of_notMem hy]
  have h4 : F'.IsConnection
      (j.source.indicator fun y => formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (toForm (w (j y)))) := ⟨h1, h3⟩
  obtain ⟨K, hK⟩ := h4.isSmooth_imaginaryPart.exists_isJet (h2.comp_left (map_zero imaginaryPart))
  refine ⟨K, _, hK, fun y hy => ?_⟩
  rw [toForm_imaginaryPart (h3 y), indicator_of_mem hy]

end Carry

namespace QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ ι : Type*}
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4}
  {T' : MetricFrame I M' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)
  [I.Boundaryless]

/-- The matrices between the frames are invertible. -/
private theorem isUnit_det (y : M') : IsUnit (p.matrix y).det :=
  (p.isBundleMap.det_pos p.isPositive (p.source_eq ▸ mem_univ y)).ne'.isUnit

/-- One-forms are determined by those without the points. -/
theorem injective_formMap (y : M') :
    Function.Injective (formMap (p.matrix y) ((p.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) := by
  refine Function.LeftInverse.injective
    (g := formMap (p.matrix y)⁻¹ (p.turn y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) fun a => ?_
  rw [formMap_formMap, Matrix.nonsing_inv_mul _ (p.isUnit_det y)]
  refine (congrArg (fun L => formMap 1 L a) ?_).trans (DFunLike.congr_fun formMap_one_id _)
  ext1 a
  simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
  [BorelSpace M']

/-- The smooth one-forms `G'` and `G` are the same without the points. -/
def IsSameJet (G' : F'.imaginaryForms.jets) (G : F.imaginaryForms.jets) : Prop :=
  ∃ w' w, F'.imaginaryForms.IsJet G'.1 w' ∧ F.imaginaryForms.IsJet G.1 w ∧
    ∀ y, toForm (w' y) = formMap (p.matrix y) (p.turn y).symm (toForm (w (j y)))

variable [T2Space M]

/-- **Density** on the orbifold without the points. -/
theorem dense_isSameJet_left : Dense {G' | ∃ G, p.IsSameJet G' G} := by
  refine dense_iff_closure_eq.2 (eq_univ_of_forall fun G' => ?_)
  refine MetricBundle.jets_induction isClosed_closure (fun G' w' hc hw' => subset_closure ?_) G'
  obtain ⟨G, w, hw, h1⟩ := exists_isJet (p.isBundleMap.symm p.isPositive) hw'.isSmooth hc
    (by simp [p.source_eq])
  refine ⟨G, w', w, hw', hw, fun y => ?_⟩
  rw [h1 (j y) (j.map_source (p.source_eq ▸ mem_univ y)), p.symm_apply_apply, formMap_formMap,
    Matrix.mul_nonsing_inv _ (p.isUnit_det y)]
  refine (congrArg (fun L => formMap 1 L (toForm (w' y))) ?_).trans
    (DFunLike.congr_fun formMap_one_id _) |>.symm
  ext1 a
  simp

/-- **Density** on the orbifold with the points: points are thin. -/
theorem dense_isSameJet_right [T2Space M'] [Finite ι] : Dense {G | ∃ G', p.IsSameJet G' G} := by
  refine (F.imaginaryForms.dense_isJet_of_isCompact fun _ =>
    T.isThin_of_finite (by norm_num) ((finite_range q).inter_of_right _)).mono ?_
  rintro G ⟨w, hw, hc, ht⟩
  obtain ⟨G', w', hw', h2⟩ := exists_isJet p.isBundleMap hw.isSmooth hc (by rwa [p.target_eq])
  exact ⟨G', w', w, hw', hw, fun y => h2 y (p.source_eq ▸ mem_univ y)⟩

end QuaternionBundle.Ends.Puncture

end FurtherProofs.Orbifold
