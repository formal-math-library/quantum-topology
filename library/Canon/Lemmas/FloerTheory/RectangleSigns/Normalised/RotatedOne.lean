/-
The rotation sign of the normalised system is one.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnHomotopy
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndFactors
import Canon.Lemmas.FloerTheory.RectangleSigns.PushAppend
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.GluedPotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedNeck
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.RotationSign

/-!
# The rotation of normalised systems

Whole turns across the strip shift the two ends of a rectangle.  On a long rectangle glued from two
triangles they are whole turns across each triangle, which shift its two ends and are homotopic to
the turn at the sides.  So a family of systems with the sign one at the neck, over orientations of
the triangles that the turn at the sides keeps, is kept by the rotation at every height (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, §8.4.3, with
signs).

## Main results

* `FloerTheory.RectangleSigns.sgn_phase_fst`: turns across a triangle keep its orientations.
* `FloerTheory.RectangleSigns.isGluedPotential_rotated`: rotated glued potentials.
* `FloerTheory.RectangleSigns.sgn_rotated_eq`: **the rotation sign is one**.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (TriangleW TriangleE IsTrianglePotential IsTriangleFraming SignFunction
  IsTriangleSignSystem IsTurnPhase phaseField phasePotential phaseRate triangleModelMap
  triangleSpaces triangleSectionSubmodule triangleEval isTurnPhase_sidePhase)
open FarFloer.ContactIndependence (triangleStrip)
open scoped ENNReal ContDiff Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {n : ℤ} {a b m c e : Fin d → ℝ}
  {S S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The abscissa is a turn: it is zero at the middle corner. -/
theorem isTurnPhase_fst : IsTurnPhase Prod.fst (1, 0) (0, 0) (1, 0) := by
  refine ⟨contDiff_fst.contDiffOn, fun p _ he => ?_, ?_, ?_, ?_⟩
  · rcases he with he | he
    exacts [⟨0, by simp [he]⟩, ⟨1, by simp [he]⟩]
  · exact ((EndLimit.of_fst contDiffOn_id _).congr (T₀ := 0) fun _ _ _ => rfl).congr_limit
      fun s _ => by simp
  · exact (FarFloer.Signs.endLimit_cornerPoint.comp_contDiff contDiff_fst).congr_limit
      fun s _ => by simp
  · exact ((EndLimit.of_fst contDiffOn_id _).congr (T₀ := 0) fun _ _ _ => rfl).congr_limit
      fun s _ => by simp

/-- **Turns across the triangle keep the orientations** of a system. -/
theorem sgn_phase_fst {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (ht : IsTriangleSignSystem s t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m) (hS : IsTrianglePotential a b m S)
    {f : StripBorder d} (hf : IsTriangleFraming f S) (k : ℤ) :
    t (shiftEnd k a) b (shiftEnd k m) (phasePotential Prod.fst k S)
        (f.transport (fieldMul (phaseField Prod.fst (-k))) (fieldMul (phaseField Prod.fst k))) =
      t a b m S f := by
  refine (isTurnPhase_sidePhase.sign_eq isTurnPhase_fst (k := k) ha hb hm ?_ hS hf).trans
    (ht.turn_sides a b m ha hb hm S f k hS hf)
  simpa [shiftEnd_zero] using ht.isModelSign _ _ _ (ha.shiftEnd k) hb (hm.shiftEnd k)

/-- The rate of the abscissa is one. -/
theorem phaseRate_fst {p : ℝ × ℝ} (hp : p ∈ strip) : phaseRate Prod.fst p = 1 := by
  simp [phaseRate, hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin
    (TR.uniqueDiffOn_strip p hp), Complex.ext_iff]

/-- **The turned normal form is the normal form read in the rotation.** -/
theorem triangleModelMap_rotated (hS : IsTrianglePotential a b m S)
    {u : TriangleW d ≃L[ℝ] TriangleW d} {v : TriangleE d ≃L[ℝ] TriangleE d}
    (huv : IsRotationPair n u v) :
    triangleModelMap d (phasePotential Prod.fst (-n) S) =
      conjOperator u.symm v.symm (triangleModelMap d S) := by
  refine ContinuousLinearMap.ext fun ξ => v.injective ?_
  rw [conjOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, v.apply_symm_apply,
    ContinuousLinearEquiv.symm_symm]
  refine Lp.ext ?_
  filter_upwards [huv.2 (triangleModelMap d (phasePotential Prod.fst (-n) S) ξ),
    FarFloer.Signs.coeFn_triangleModelMap (isTurnPhase_fst.isTrianglePotential hS) ξ,
    FarFloer.Signs.coeFn_triangleModelMap hS (u ξ), huv.1 ξ,
    ae_mem_interior ({0} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  rw [h₁, h₂, h₃, h₄, gaugeField_rotationField _ n (interior_subset hx).1,
    FarFloer.Signs.phasePotential_eq isTurnPhase_fst.contDiffOn _
      (FarFloer.Signs.interior_strip_subset_triangleStrip hx),
    phaseRate_fst (interior_subset hx)]
  have hcancel := fun w => DFunLike.congr_fun (zeroRotation_neg_mul (d := d) n x.1).2 w
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hcancel
  have hI : ∀ w, zeroRotation d n x.1 (Complex.I • w) = Complex.I • zeroRotation d n x.1 w :=
    TR.endRotation_smul_I _ _
  simp only [phaseField, rotationField, neg_neg, map_add, map_smul, add_apply,
    ContinuousLinearMap.comp_apply, FarFloer.Signs.scaleBy_mulI_apply, one_smul, smul_add,
    Gauge.mulI_apply, hI]
  rw [show ∀ w, TR.endRotation (shiftEnd n (0 : Fin d → ℝ)) x.1 w = zeroRotation d (-n) x.1 w
    from fun w => by rw [zeroRotation, neg_neg]]
  simp only [hcancel]
  abel

/-- **A rotated border of the triangle** in vectors and forms on its spaces. -/
theorem rotated_pieces {u : TriangleW d ≃L[ℝ] TriangleW d} {v : TriangleE d ≃L[ℝ] TriangleE d}
    (huv : IsRotationPair n u v) {f : StripBorder d}
    (hQ : ∀ i, (fun w => f.Q w i) ∈ FarFloer.ContactIndependence.triangleForms d) :
    ∃ (w : ℝ) (ℓ : Fin f.n → TriangleW d →L[ℝ] ℝ),
      (∀ i, ∀ z : triangleSectionSubmodule d, f.Q z i = ℓ i ((triangleSpaces d).emb z)) ∧
      (∀ i, IsSeenWithin w (ℓ i)) ∧
      (∀ i : Fin f.n, ∀ z : triangleSectionSubmodule d,
        (f.transport (fieldMul (phaseField Prod.fst (-(-n))))
          (fieldMul (phaseField Prod.fst (-n)))).Q z i =
            (ℓ i).comp (u : TriangleW d →L[ℝ] TriangleW d) ((triangleSpaces d).emb z)) ∧
      ∀ i, IsSeenWithin w ((ℓ i).comp (u : TriangleW d →L[ℝ] TriangleW d)) := by
  choose x l hx hl using hQ
  have hx0 : ∀ i, x i ∈ puncturedStrip ({0} : Finset ℝ) := fun i => by
    rw [puncturedStrip_zero]; exact hx i
  have hw : ∀ i, |(x i).2| ≤ ∑ j, |(x j).2| := fun i => Finset.single_le_sum
    (f := fun j => |(x j).2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hrep : ∀ (i) (z : TriangleW d),
      ((l i).comp (triangleEval two_lt_four four_ne_top (x i))).comp
      (u : TriangleW d →L[ℝ] TriangleW d) z =
        l i (rotationField d n (x i) (rep z (x i))) := fun i z =>
    congrArg (l i) (rep_rotationPair huv z (hx0 i))
  refine ⟨∑ i, |(x i).2|, fun i => (l i).comp (triangleEval two_lt_four four_ne_top (x i)),
    fun i z => ?_, fun i => isSeenWithin_of_eq (hx0 i) (hw i) (l i) fun _ => rfl, fun i z => ?_,
    fun i => isSeenWithin_of_eq (hx0 i) (hw i) ((l i).comp (rotationField d n (x i)))
      (hrep i)⟩
  · exact (congrFun (hl i) z).trans (congrArg (l i)
      (congrFun (FarFloer.Signs.rep_triangleSectionEmb two_lt_four four_ne_top z) (x i)).symm)
  · refine (congrFun (hl i) _).trans ((congrArg (fun y => l i (rotationField d n (x i) y))
      (congrFun (FarFloer.Signs.rep_triangleSectionEmb two_lt_four four_ne_top z) (x i))).symm.trans
        (hrep i _).symm)

/-- **The rotated vectors of a border of the triangle.** -/
theorem tgt_rotated {u : TriangleW d ≃L[ℝ] TriangleW d} {v : TriangleE d ≃L[ℝ] TriangleE d}
    (huv : IsRotationPair n u v) {g : ℝ × ℝ → Fin d → ℂ}
    (hg : g ∈ FarFloer.Signs.triangleTargetSubmodule d)
    (hg' : fieldMul (phaseField Prod.fst (-(-n))) g ∈ FarFloer.Signs.triangleTargetSubmodule d) :
    (triangleSpaces d).tgt ⟨_, hg'⟩ = v.symm ((triangleSpaces d).tgt ⟨g, hg⟩) := by
  refine Lp.ext ?_
  filter_upwards [FarFloer.Signs.triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨_, hg'⟩,
    FarFloer.Signs.triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨g, hg⟩,
    coeFn_rotationPair_symm huv ((triangleSpaces d).tgt ⟨g, hg⟩)] with x h₁ h₂ h₃
  rw [h₃]
  refine h₁.trans ?_
  rw [show (((triangleSpaces d).tgt ⟨g, hg⟩ : TriangleE d) : ℝ × ℝ → Fin d → ℂ) x = _ from h₂,
    map_smul]
  refine congrArg _ ?_
  simp only [fieldMul_apply, phaseField, neg_neg, rotationField, zeroRotation]

/-- **Glued potentials stay glued when rotated.** -/
theorem isGluedPotential_rotated {B : NeckLength → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (hB : IsGluedPotential a b c e S₁ S₂ B) (n : ℤ) :
    IsGluedPotential (shiftEnd (-n) a) b c (shiftEnd (-n) e) (phasePotential Prod.fst (-n) S₁)
      (phasePotential Prod.fst (-n) S₂) fun T => rotatedTerm n (B T) := by
  obtain ⟨hP, C, hC⟩ := hB
  obtain ⟨K, hK, hle⟩ := exists_norm_rotationPair_le d (4 : ℝ≥0∞) n
  obtain ⟨u₁, v₁, huv⟩ := exists_isRotationPair (d := d) (p := 4) isSpaced_zero n
  refine ⟨hP.mono fun T h => ?_, C, fun ε hε => ?_⟩
  · have := isRectanglePotential_rotated (ne_of_gt (by linarith [show (4 : ℝ) < T from T.2])) n h
    simpa [rotatedEnds] using this
  · filter_upwards [hP, hC (ε / (K * K + 1)) (by positivity)] with T hT h
    have hh := neckHeight_le T
    have hpair := isRotationPair_gauge (d := d) hh n
    obtain ⟨bu, bv⟩ := hle _ _ hpair
    obtain ⟨bu₁, bv₁⟩ := hle _ _ huv
    rw [triangleModelMap_rotated hS₁ huv, triangleModelMap_rotated hS₂ huv,
      ← gaugeOperator_rotation_model hh n hT]
    have hN := isLongNeck_neckLength T
    have hi := isShiftCut_neckIns hN (gluePunctures_triangles (T : ℝ))
    have hr := isShiftCut_neckRes hN (gluePunctures_triangles (T : ℝ))
    refine (isPatched_conj h (by positivity) _ _ u₁ v₁ u₁ v₁
      (shiftSections_rotation huv (hi false) hpair) (shiftSections_rotation huv (hi true) hpair)
      (shiftValue_rotation huv (hi false) hpair) (shiftValue_rotation huv (hi true) hpair)
      (shiftSections_rotation hpair (hr false) huv) (shiftSections_rotation hpair (hr true) huv)
      (shiftValue_rotation hpair (hr false) huv) (shiftValue_rotation hpair (hr true) huv)
      bu bu₁ bu₁ bv bv₁ bv₁).mono ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **The rotation sign of a normalised system is one.**  Systems with the sign one at the neck
for all generic ends keep their values when the rectangle is rotated by whole turns. -/
theorem sgn_rotated_eq (ht : IsTriangleSignSystem s t)
    (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
    (hneck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
      IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
        (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    {φ : Fin 4 → Fin d → ℝ} (hφ : IsGenericEnds φ) (n : ℤ) {H : ℝ} (hH : 1 / 5 ≤ H)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsRectanglePotential H φ B)
    {f : RectangleBorder d hH} (hf : IsRectangleFraming f (rectangleModelMap hH B)) :
    sgn (rotatedEnds n φ) H hH (rotatedTerm n B)
        (gaugeBorder hH (isInvertibleGauge_rotationField H d n) f) = sgn φ H hH B f := by
  have hφn := isGenericEnds_rotatedEnds n hφ
  obtain ⟨η, -, hη⟩ := exists_rotation_sign hφ (hsys φ hφ) (hsys _ hφn)
  rw [hη H hH B f hB hf]
  suffices η = 1 by rw [this, one_mul]
  obtain ⟨a, b, c, e, ha, hb, hc, he, rfl⟩ : ∃ a b c e : Fin d → ℝ, IsGeneric a ∧ IsGeneric b ∧
      IsGeneric c ∧ IsGeneric e ∧ φ = ![a, b, c, e] :=
    ⟨φ 0, φ 1, φ 2, φ 3, hφ 0, hφ 1, hφ 2, hφ 3, by funext k; fin_cases k <;> rfl⟩
  have hm := isGeneric_halfPi (d := d)
  set m : Fin d → ℝ := fun _ => π / 2
  have hm' := isGeneric_shiftEnd (-n) hm
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential a b m
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m c e
  have hG := isGluedPotential_gluedPotential hS₁ hS₂ (k₁.mono (le_max_left R₁ R₂))
    (k₂.mono (le_max_right R₁ R₂))
  have hG' := isGluedPotential_rotated hS₁ hS₂ hG n
  obtain ⟨g₁, hg₁⟩ := FarFloer.Signs.exists_isTriangleFraming ha hb hm hS₁
  obtain ⟨g₂, hg₂⟩ := FarFloer.Signs.exists_isTriangleFraming hm hc he hS₂
  obtain ⟨u₁, v₁, huv⟩ := exists_isRotationPair (d := d) (p := 4) isSpaced_zero n
  obtain ⟨w₁, ℓ₁, hℓ₁, hw₁, hℓ₁', hw₁'⟩ := rotated_pieces huv hg₁.2.1
  obtain ⟨w₂, ℓ₂, hℓ₂, hw₂, hℓ₂', hw₂'⟩ := rotated_pieces huv hg₂.2.1
  have hP₁ : IsTrianglePotential (shiftEnd (-n) a) b (shiftEnd (-n) m)
      (phasePotential Prod.fst (-n) S₁) := by
    simpa [shiftEnd_zero] using isTurnPhase_fst.isTrianglePotential (k := -n) hS₁
  have hP₂ : IsTrianglePotential (shiftEnd (-n) m) c (shiftEnd (-n) e)
      (phasePotential Prod.fst (-n) S₂) := by
    simpa [shiftEnd_zero] using isTurnPhase_fst.isTrianglePotential (k := -n) hS₂
  have hF₁ : IsTriangleFraming (g₁.transport (fieldMul (phaseField Prod.fst (-(-n))))
      (fieldMul (phaseField Prod.fst (-n)))) (phasePotential Prod.fst (-n) S₁) :=
    (isTurnPhase_fst.change (-n)).isFraming (isTurnPhase_fst.intertwines hS₁ ha hb hm) hg₁
  have hF₂ : IsTriangleFraming (g₂.transport (fieldMul (phaseField Prod.fst (-(-n))))
      (fieldMul (phaseField Prod.fst (-n)))) (phasePotential Prod.fst (-n) S₂) :=
    (isTurnPhase_fst.change (-n)).isFraming (isTurnPhase_fst.intertwines hS₂ hm hc he) hg₂
  set w := max w₁ w₂
  obtain ⟨T, ⟨hT, hfr⟩, e₀, e₁⟩ :=
    ((eventually_isRectangleFraming_neck ha hb hm hc he hS₁ hS₂ hG hg₁ hg₂ hℓ₁ hℓ₂ (w := w)
        (fun i => (hw₁ i).mono (le_max_left _ _))
        fun i => (hw₂ i).mono (le_max_right _ _)).and
      ((hneck a b m c e ha hb hm hc he S₁ S₂ _ hS₁ hS₂ hG g₁ g₂ hg₁ hg₂ ℓ₁ ℓ₂ w hℓ₁ hℓ₂
          (fun i => (hw₁ i).mono (le_max_left _ _))
          fun i => (hw₂ i).mono (le_max_right _ _)).and
        (hneck _ b _ c _ (isGeneric_shiftEnd (-n) ha) hb hm' hc (isGeneric_shiftEnd (-n) he)
          _ _ _ hP₁ hP₂ hG' _ _ hF₁ hF₂
          (fun i => (ℓ₁ i).comp (u₁ : TriangleW d →L[ℝ] TriangleW d))
          (fun i => (ℓ₂ i).comp (u₁ : TriangleW d →L[ℝ] TriangleW d)) w hℓ₁' hℓ₂'
          (fun i => (hw₁' i).mono (le_max_left _ _))
          fun i => (hw₂' i).mono (le_max_right _ _)))).exists
  have hh := neckHeight_le T
  have hpair := isRotationPair_gauge (d := d) hh n
  have hi := isShiftCut_neckIns (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ))
  have hr := isShiftCut_neckRes (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ))
  set P := trianglePatching d T
  have hR := hη _ hh _ _ hT hfr
  rw [neckValue] at e₀ e₁
  have hb₁ : ∀ j, (triangleSpaces d).tgt ⟨_, hF₁.1 j⟩ =
      v₁.symm ((triangleSpaces d).tgt ⟨g₁.ψ j, hg₁.1 j⟩) := fun j => tgt_rotated huv _ (hF₁.1 j)
  have hb₂ : ∀ j, (triangleSpaces d).tgt ⟨_, hF₂.1 j⟩ =
      v₁.symm ((triangleSpaces d).tgt ⟨g₂.ψ j, hg₂.1 j⟩) := fun j => tgt_rotated huv _ (hF₂.1 j)
  have hpush : gaugeBorder hh (isInvertibleGauge_rotationField (2 * (T : ℝ)) d n)
      ((pushBorder P.cutE P.resW (fun j => (triangleSpaces d).tgt ⟨g₁.ψ j, hg₁.1 j⟩) ℓ₁ g₁.M).append
        (pushBorder P.cutE' P.resW' (fun j => (triangleSpaces d).tgt ⟨g₂.ψ j, hg₂.1 j⟩) ℓ₂ g₂.M)) =
      (pushBorder P.cutE P.resW (fun j => (triangleSpaces d).tgt ⟨_, hF₁.1 j⟩)
          (fun i => (ℓ₁ i).comp (u₁ : TriangleW d →L[ℝ] TriangleW d)) g₁.M).append
        (pushBorder P.cutE' P.resW' (fun j => (triangleSpaces d).tgt ⟨_, hF₂.1 j⟩)
          (fun i => (ℓ₂ i).comp (u₁ : TriangleW d →L[ℝ] TriangleW d)) g₂.M) := by
    rw [funext hb₁, funext hb₂]
    refine (borderEquiv_push_append
      (conjBorderEquiv (gaugeSections hh _).symm (gaugeFields hh _).symm) _ _).trans
      (congrArg₂ Border.append ?_ ?_)
    · exact push_pushBorder _ _ u₁ v₁ (shiftValue_rotation huv (hi false) hpair)
        (shiftSections_rotation hpair (hr false) huv) _ _ _
    · exact push_pushBorder _ _ u₁ v₁ (shiftValue_rotation huv (hi true) hpair)
        (shiftSections_rotation hpair (hr true) huv) _ _ _
  rw [hpush] at hR
  have ev : (![shiftEnd (-n) a, b, c, shiftEnd (-n) e] : Fin 4 → Fin d → ℝ) =
      rotatedEnds n ![a, b, c, e] := rfl
  simp only [pieceValue, ev, sgn_phase_fst ht ha hb hm hS₁ hg₁ (-n),
    sgn_phase_fst ht hm hc he hS₂ hg₂ (-n)] at e₁
  simp only [pieceValue] at e₀
  have key : ∀ {r x k : ℤ}, r = η * x → x * k = 1 → r * k = 1 → η = 1 := by
    rintro r x k rfl h h'
    rwa [mul_assoc, h, mul_one] at h'
  exact key hR e₀ e₁

end FloerTheory.RectangleSigns

end
