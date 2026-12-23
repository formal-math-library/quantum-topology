/-
Orienting two-forms of almost complex structures of bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldDual
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsForm

/-!
# Almost complex structures as parts of two-forms with ends

An almost complex structure of a bifold of dimension four with cylindrical ends, which is given by
unit vector fields on the ends, is the self-dual part of an orienting two-form.  Far out on the ends
this is the two-form of the vector fields.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_isFieldFrom`: **the two-form.**
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set InstantonWeb
open FarTopology.Excision (ComplexField OrbifoldField)
open FurtherProofs.InstantonKnot (fieldForm formMap formMap_formMap formProduct productMatrix)
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 (𝓡 4) W R} {g : BifoldMetric A}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {J : ComplexField g} {κ : Type*}
  {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} {m : D.Model ho hA S δ}
  {ξ : ∀ e, OrbifoldField (N e).metric}

/-- Two-forms whose self-dual part is the two-form of an almost complex structure. -/
theorem BifoldEnds.Model.IsFormOf.isFieldFrom [MeasurableSpace W] [BorelSpace W]
    {w : m.bundle.TwoForm} (h : m.IsFormOf J ξ w) {a : Bifold A → Matrix (Fin 4) (Fin 4) ℝ}
    (ha : ∀ x, (a x)ᵀ = -a x) (haw : ∀ x i, selfDual (a x) i = w.toFun x i) :
    IsFieldFrom ho hA J m.frame (.refl (Bifold A)) a := by
  intro x _
  have h0 := m.isIsometry.isPositive
  obtain ⟨f, V, C, c, hf⟩ := (m.isBundleMap.symm h0).exists_lift (mem_univ x)
  have hM := m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)
  have hM' := inv_mem_specialOrthogonalGroup hM
  set M := m.matrix x
  refine ⟨M⁻¹ * a x * M⁻¹ᵀ, ⟨f, hf.toIsLift, 1, one_pos, ?_⟩, fun u => ?_⟩
  · rw [one_smul, hf.derivMatrix_eq]
    rfl
  have h1 : M⁻¹ * productMatrix (fieldForm (w.toFun x)) = productMatrix (fieldForm
      (WithLp.toLp 2 (selfDual (M⁻¹ * a x * M⁻¹ᵀ)))) * M⁻¹ := by
    rw [← mul_productMatrix_selfDual hM' (ha x), funext (haw x)]
  have h2 (u : FrameOneForm A) : formMap M⁻¹ (m.turn x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (m.read u x) =
      toForm g hA u x := by
    rw [BifoldEnds.Model.read, formMap_formMap, Matrix.nonsing_inv_mul _
      ((Matrix.mem_specialOrthogonalGroup_iff.1 hM).2 ▸ isUnit_one)]
    simp
  rw [← h2, h.read_oneFormI, formMap_formProduct h1, h2]

/-- **The two-form of an almost complex structure** which does not contain the time far out on the
ends. -/
theorem BifoldEnds.exists_isFieldFrom [Finite κ] (h : D.HasFields J ξ) {B : FrameOneForm A}
    (hB : P.IsConnection B) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) :
    ∃ a, (metricFrame g ho hA).IsOrientingForm a ∧
      IsFieldFrom ho hA J (metricFrame g ho hA) (.refl (Bifold A)) a ∧
        ∃ r, ∀ e (p : ℝ × (N e).Slice), r < ε e * p.1 → IsPulledBackAt (N e).frame.cylinder
          (metricFrame g ho hA) (D.isPiece e).map a p (fieldDual (N e).convex_domain (ξ e) p) := by
  borelize W
  obtain ⟨m, hm⟩ := exists_isStandard (D := D) (ho := ho) (hA := hA) (S := fun _ => 0) hB one_pos
  obtain ⟨w, hw⟩ := m.exists_isFormOf h
  obtain ⟨b, hb, hbw, hb0⟩ := m.ends.exists_isOrientingForm hw.isSmooth fun x hx => by
    simpa [hx] using w.norm_eq_one x
  obtain ⟨r, hr⟩ := hw.isAtEnds
  have hp : (metricFrame g ho hA).IsPositive m.frame (.refl (Bifold A)) :=
    m.isIsometry.isPositive.symm
  obtain ⟨a, ha, hab⟩ := hp.exists_isPulledBackAt rfl hb
  have hba (x : Bifold A) :
      IsPulledBackAt m.frame (metricFrame g ho hA) (.refl (Bifold A)) a x (b x) :=
    (hab x).symm (mem_univ x) hp hb
  obtain ⟨M, hM⟩ := (finite_range ρ).bddAbove
  refine ⟨a, ha, ?_, M + 1 + max r 2, fun e p hp => ?_⟩
  · have h1 := (hw.isFieldFrom hb.transpose_eq hbw).trans fun x _ => hba x
    rwa [OpenPartialHomeomorph.refl_trans] at h1
  obtain ⟨t, ht, ht'⟩ := D.exists_time_eq 1 e p.1
  have h1 : ρ e ≤ M := hM (mem_range_self e)
  obtain ⟨h2, h3⟩ : r < ε e * t ∧ 2 < ε e * t := max_lt_iff.1 (by linarith)
  have h4 : (m.ends.endAt e).map (t, p.2) = (D.isPiece e).map p :=
    (m.map_eq e (t, p.2) (two_pos.trans h3)).trans (congrArg (fun s => D.collar e (s, p.2)) ht)
  have h5 : p ∈ (D.isPiece e).map.source := ⟨show ρ e < ε e * p.1 by linarith, trivial⟩
  have h6 : b ((D.isPiece e).map p) = fieldDual (N e).convex_domain (ξ e) p := by
    rw [← h4]
    refine (eq_dualForm (hb.transpose_eq _) (hb0 _ ?_)).trans
      (congrArg dualForm (funext fun i => ?_))
    · exact h3.le.trans_eq (m.ends.isEndSystem.apply_map e (t, p.2)
        (((m.ends.endAt e).mem_source_map (t, p.2)).2 (two_pos.trans h3))).symm
    · rw [hbw, hr e (t, p.2) h2, BifoldSlice.toFun_unitForm]
      rfl
  have h7 := ((hm.isIdentification_frame e).isPulledBackAt (a := b) h5).trans (hba _)
  rwa [OpenPartialHomeomorph.trans_refl, h6] at h7

end FurtherProofs.Orbifold.Official
