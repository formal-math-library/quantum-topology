/-
Rotations by whole turns across the strip commute with the moves of the neck.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NormalSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.PushTransport
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Rotation
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Rotated necks

The rotation by whole turns across the strip depends on the abscissa alone, so read on stored jets
it commutes with moving sections up and cutting them off, and it is bounded alike on all punctured
strips.  So operators patched from two pieces stay patched when all three are read in it, and the
borders pushed from rotated pieces are the rotated pushed borders.

## Main definitions

* `FloerTheory.RectangleSigns.IsRotationPair`: the rotation of sections and of right-hand sides.

## Main results

* `FloerTheory.RectangleSigns.shiftSections_rotation`, `FloerTheory.RectangleSigns.shiftValue_rotation`:
  **rotation and moving commute**.
* `FloerTheory.RectangleSigns.exists_norm_rotationPair_le`: one bound for all strips.
* `FloerTheory.RectangleSigns.isPatched_conj`: patched operators read in commuting isomorphisms.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {n : ℤ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C C' : Finset ℝ} {hC : IsSpaced C}
  {hC' : IsSpaced C'} {χ : ℝ → ℝ} {τ : ℝ}

/-- The isomorphisms of sections and of right-hand sides that multiply by the rotation. -/
def IsRotationPair (n : ℤ) (u : PuncturedSections d hC p ≃L[ℝ] PuncturedSections d hC p)
    (v : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    Prop :=
  (∀ η : PuncturedSections d hC p,
    ⇑(u η : Lp (TR.Jet d) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C] fun x =>
      gaugeField C (rotationField d n) x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x)) ∧
    ∀ f, v f =ᵐ[puncturedMeasure C] fun x => rotationField d n x (f x)

/-- Every punctured strip has the two isomorphisms. -/
theorem exists_isRotationPair (hC : IsSpaced C) (n : ℤ) :
    ∃ (u : PuncturedSections d hC p ≃L[ℝ] PuncturedSections d hC p)
      (v : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)),
      IsRotationPair n u v :=
  exists_gaugeEquiv (isScaledGauge_rotationField C d n) (isScaledGauge_rotationField C d (-n))
    fun x _ w => ⟨DFunLike.congr_fun (zeroRotation_neg_mul n x.1).1 w,
      DFunLike.congr_fun (zeroRotation_neg_mul n x.1).2 w⟩

/-- The gauges of the rectangles are the two isomorphisms. -/
theorem isRotationPair_gauge {h : ℝ} (hh : 1 / 5 ≤ h) (n : ℤ) :
    IsRotationPair (p := 4) n (gaugeSections hh (isInvertibleGauge_rotationField h d n))
      (gaugeFields hh (isInvertibleGauge_rotationField h d n)) :=
  ⟨coeFn_gaugeSections hh _, coeFn_gaugeFields hh _⟩

/-- The rotation on stored jets. -/
theorem gaugeField_rotationField (C : Finset ℝ) (n : ℤ) {x : ℝ × ℝ}
    (hx : x.1 ∈ Icc (0 : ℝ) 1) (q : TR.Jet d) :
    gaugeField C (rotationField d n) x q =
      (zeroRotation d n x.1 q.1, zeroRotation d n x.1 q.2.1 + scale C x •
        zeroRotation d n x.1 (diagI (shiftEnd (-n) (0 : Fin d → ℝ)) q.1),
        zeroRotation d n x.1 q.2.2) := by
  obtain ⟨e₁, e₂⟩ := fderiv_rotationField (d := d) (n := n) hx
  simp [gaugeField, CR.gaugeJet_apply, e₁, e₂, rotationField]

section Pair

variable {u : PuncturedSections d hC p ≃L[ℝ] PuncturedSections d hC p}
  {v : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
  (huv : IsRotationPair n u v)
include huv

/-- The inverse on right-hand sides is the opposite rotation. -/
theorem coeFn_rotationPair_symm (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    v.symm f =ᵐ[puncturedMeasure C] fun x => rotationField d (-n) x (f x) := by
  filter_upwards [huv.2 (v.symm f)] with x hx
  rw [v.apply_symm_apply] at hx
  rw [hx]
  exact (DFunLike.congr_fun (zeroRotation_neg_mul (d := d) n x.1).1 _).symm

/-- The representative of a rotated section. -/
theorem rep_rotationPair (ξ : PuncturedSections d hC p) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) : rep (u ξ) x = rotationField d n x (rep ξ x) := by
  refine eqOn_puncturedStrip_of_ae (f := rep (u ξ)) (g := fun x => rotationField d n x (rep ξ x))
    ?_ (continuousOn_rep _)
    ((contDiff_rotationField d n).continuous.continuousOn.clm_apply (continuousOn_rep ξ)) hx
  filter_upwards [rep_ae_eq (u ξ), rep_ae_eq ξ, huv.1 ξ, ae_mem_interior C] with y h₁ h₂ h₃ hy
  rw [← h₁, ← h₂, h₃, gaugeField_rotationField C n (interior_subset hy).1]
  rfl

/-- **Rotation commutes with moving sections.** -/
theorem shiftSections_rotation (h : IsShiftCut C C' χ τ)
    {u' : PuncturedSections d hC' p ≃L[ℝ] PuncturedSections d hC' p}
    {v' : Lp (Fin d → ℂ) p (puncturedMeasure C') ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C')}
    (huv' : IsRotationPair n u' v') (ξ : PuncturedSections d hC p) :
    u' (shiftSections h ξ) = shiftSections h (u ξ) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [huv'.1 (shiftSections h ξ),
    coeFn_shiftJets h (ξ : Lp (TR.Jet d) p (puncturedMeasure C)),
    coeFn_shiftJets h (u ξ : Lp (TR.Jet d) p (puncturedMeasure C)),
    ae_moveTime (huv.1 ξ) C' τ, ae_mem_interior C'] with x h₁ h₂ h₃ h₄ hx
  rw [h₁, coe_shiftSections, coe_shiftSections, h₂, h₃, h₄,
    gaugeField_rotationField C' n (interior_subset hx).1,
    gaugeField_rotationField C n (x := moveTime τ x) (interior_subset hx).1]
  have hs : scale C' x * unscale C (moveTime τ x) * scale C (moveTime τ x) = scale C' x := by
    rw [mul_assoc, mul_comm (unscale C _), (scale_spec C (moveTime τ x)).2.2, mul_one]
  simp only [shiftField, jetPull_apply, moveTime, map_add, map_smul, smul_add, smul_smul,
    smul_apply, ContinuousLinearMap.coe_snd', Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_smul, neg_zero,
    zero_add, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [moveTime] at hs
  rw [mul_comm (scale C' x) (χ x.2), mul_assoc (χ x.2), hs]

/-- **Rotation commutes with moving right-hand sides.** -/
theorem shiftValue_rotation (h : IsShiftCut C C' χ τ)
    {u' : PuncturedSections d hC' p ≃L[ℝ] PuncturedSections d hC' p}
    {v' : Lp (Fin d → ℂ) p (puncturedMeasure C') ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C')}
    (huv' : IsRotationPair n u' v') (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    v' (shiftValue h f) = shiftValue h (v f) := by
  refine Lp.ext ?_
  filter_upwards [huv'.2 (shiftValue h f), coeFn_shiftValue h f, coeFn_shiftValue h (v f),
    ae_moveTime (huv.2 f) C' τ] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp [shiftValueField, rotationField, moveTime]

end Pair

variable (d p) in
/-- **One bound for all punctured strips.** -/
theorem exists_norm_rotationPair_le (n : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {C : Finset ℝ} {hC : IsSpaced C}
      (u : PuncturedSections d hC p ≃L[ℝ] PuncturedSections d hC p)
      (v : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)),
      IsRotationPair n u v →
        ‖(u : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC p)‖ ≤ K ∧
          ‖(v.symm : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
            Lp (Fin d → ℂ) p (puncturedMeasure C))‖ ≤ K := by
  obtain ⟨B, hB, hle⟩ := exists_norm_zeroRotation_le d n
  set A := ‖diagI (shiftEnd (-n) (0 : Fin d → ℝ))‖
  have hA : 0 ≤ A := norm_nonneg _
  refine ⟨B * (1 + A), by positivity, fun {C hC} u v huv => ⟨?_, ?_⟩⟩ <;>
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  · rw [ContinuousLinearEquiv.coe_coe, Submodule.coe_norm, Submodule.coe_norm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [huv.1 η, ae_mem_interior C] with x h₁ hx
    rw [h₁, gaugeField_rotationField C n (interior_subset hx).1]
    set q := ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x)
    obtain ⟨hR, -⟩ := hle x.1 (interior_subset hx).1
    obtain ⟨hs0, hs1, -⟩ := scale_spec C x
    have hq := (zeroRotation d n x.1).le_of_opNorm_le hR
    have hbase : ∀ y : Fin d → ℂ, ‖y‖ ≤ ‖q‖ →
        ‖zeroRotation d n x.1 y‖ ≤ B * ‖q‖ := fun y hy =>
      (hq y).trans (mul_le_mul_of_nonneg_left hy hB)
    have hBA : B * ‖q‖ ≤ B * (1 + A) * ‖q‖ := by
      nlinarith [mul_nonneg (mul_nonneg hB hA) (norm_nonneg q)]
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ((hbase _ (norm_fst_le q)).trans hBA) (max_le ?_
      ((hbase _ ((norm_snd_le q.2).trans (norm_snd_le q))).trans hBA))
    refine (norm_add_le _ _).trans ((add_le_add
      (hbase _ ((norm_fst_le q.2).trans (norm_snd_le q))) ?_).trans_eq
        (show B * ‖q‖ + B * (A * ‖q‖) = B * (1 + A) * ‖q‖ by ring))
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans ((hq _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le q) hA)) hB))
  · rw [ContinuousLinearEquiv.coe_coe]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_rotationPair_symm huv η, ae_mem_interior C] with x h₁ hx
    rw [h₁]
    refine ((rotationField d (-n) x).le_of_opNorm_le (hle x.1 (interior_subset hx).1).2 _).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (by linarith)) (norm_nonneg _)

section Conj

variable {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Patching X X' W Y Y' E}

/-- An error read in two bounded isomorphisms. -/
theorem norm_conj_sub_le {V Z V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {u : V →L[ℝ] V'} {w : Z →L[ℝ] Z} {A B : V' → Z} {η K : ℝ} (hu : ‖u‖ ≤ K) (hw : ‖w‖ ≤ K)
    (hη : 0 ≤ η) (h : ∀ x, ‖A x - B x‖ ≤ η * ‖x‖) (x : V) :
    ‖w (A (u x)) - w (B (u x))‖ ≤ K * K * η * ‖x‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hu
  rw [← map_sub]
  refine (w.le_of_opNorm_le hw _).trans ((mul_le_mul_of_nonneg_left ((h _).trans
    (mul_le_mul_of_nonneg_left (u.le_of_opNorm_le hu x) hη)) hK).trans_eq ?_)
  ring

/-- **Patched operators read in commuting isomorphisms are patched.** -/
theorem isPatched_conj {L : W →L[ℝ] E} {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c η K : ℝ}
    (h : P.IsPatched L L₁ L₂ c η) (hη : 0 ≤ η) (u : W ≃L[ℝ] W) (v : E ≃L[ℝ] E)
    (u₁ : X ≃L[ℝ] X) (v₁ : Y ≃L[ℝ] Y) (u₂ : X' ≃L[ℝ] X') (v₂ : Y' ≃L[ℝ] Y')
    (hW : ∀ x, u (P.cutW x) = P.cutW (u₁ x)) (hW' : ∀ x, u (P.cutW' x) = P.cutW' (u₂ x))
    (hE : ∀ y, v (P.cutE y) = P.cutE (v₁ y)) (hE' : ∀ y, v (P.cutE' y) = P.cutE' (v₂ y))
    (hr : ∀ w, u₁ (P.resW w) = P.resW (u w)) (hr' : ∀ w, u₂ (P.resW' w) = P.resW' (u w))
    (hs : ∀ e, v₁ (P.resE e) = P.resE (v e)) (hs' : ∀ e, v₂ (P.resE' e) = P.resE' (v e))
    (bu : ‖(u : W →L[ℝ] W)‖ ≤ K) (bu₁ : ‖(u₁ : X →L[ℝ] X)‖ ≤ K)
    (bu₂ : ‖(u₂ : X' →L[ℝ] X')‖ ≤ K) (bv : ‖(v.symm : E →L[ℝ] E)‖ ≤ K)
    (bv₁ : ‖(v₁.symm : Y →L[ℝ] Y)‖ ≤ K) (bv₂ : ‖(v₂.symm : Y' →L[ℝ] Y')‖ ≤ K) :
    P.IsPatched (conjOperator u.symm v.symm L) (conjOperator u₁.symm v₁.symm L₁)
      (conjOperator u₂.symm v₂.symm L₂) c (K * K * η) := by
  refine ⟨h.one_le, h.cutW_le, h.resW_le, h.resE_le, fun x => ?_, fun x => ?_, fun w => ?_,
    fun w => ?_⟩
  · convert norm_conj_sub_le (A := fun z => L (P.cutW z)) (B := fun z => P.cutE (L₁ z))
      bu₁ bv hη h.ins x using 2
    refine congrArg₂ (· - ·) (congrArg (fun z => v.symm (L z)) (hW x)) (v.injective ?_)
    simp [conjOperator, hE]
  · convert norm_conj_sub_le (A := fun z => L (P.cutW' z)) (B := fun z => P.cutE' (L₂ z))
      bu₂ bv hη h.ins' x using 2
    refine congrArg₂ (· - ·) (congrArg (fun z => v.symm (L z)) (hW' x)) (v.injective ?_)
    simp [conjOperator, hE']
  · convert norm_conj_sub_le (A := fun z => P.resE (L z)) (B := fun z => L₁ (P.resW z))
      bu bv₁ hη h.res w using 2
    refine congrArg₂ (· - ·) (v₁.injective ?_) (congrArg (fun z => v₁.symm (L₁ z)) (hr w))
    simp [conjOperator, hs]
  · convert norm_conj_sub_le (A := fun z => P.resE' (L z)) (B := fun z => L₂ (P.resW' z))
      bu bv₂ hη h.res' w using 2
    refine congrArg₂ (· - ·) (v₂.injective ?_) (congrArg (fun z => v₂.symm (L₂ z)) (hr' w))
    simp [conjOperator, hs']

/-- A pushed border read in commuting isomorphisms is pushed from the read vectors and forms. -/
theorem push_pushBorder {cut : Y →L[ℝ] E} {res : W →L[ℝ] X} (u : W ≃L[ℝ] W) (v : E ≃L[ℝ] E)
    (u₁ : X ≃L[ℝ] X) (v₁ : Y ≃L[ℝ] Y) (hcut : ∀ y, v (cut y) = cut (v₁ y))
    (hres : ∀ w, u₁ (res w) = res (u w)) {i k : ℕ} (e : Fin i → Y) (ℓ : Fin k → X →L[ℝ] ℝ)
    (M : Matrix (Fin k) (Fin i) ℝ) :
    (conjBorderEquiv u.symm v.symm).push (pushBorder cut res e ℓ M) =
      pushBorder cut res (fun j => v₁.symm (e j)) (fun j => (ℓ j).comp (u₁ : X →L[ℝ] X)) M := by
  refine congrArg₂ (fun a b => (⟨i, k, a, b, M⟩ : Border W E)) (funext fun j => ?_)
    (funext fun w => funext fun j => ?_)
  · refine v.injective ?_
    show v (v.symm (cut (e j))) = v (cut (v₁.symm (e j)))
    rw [hcut, v.apply_symm_apply, v₁.apply_symm_apply]
  · show ℓ j (res (u w)) = ℓ j (u₁ (res w))
    rw [hres]

end Conj

end FloerTheory.RectangleSigns

end
