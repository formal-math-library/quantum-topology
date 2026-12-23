/-
Approximate solutions near a connection for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Rebase
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SlowCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.WeakTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Unique

/-!
# Slices for another metric

Let a Riemannian metric be changed on a compact set.  The constants of the estimates for the new
metric and the comparison of the two metrics determine a radius.  Within this radius approximate
solutions of the equation for the new metric are carried by gauge transformations to the sum of a
given connection and a small form which is coclosed for the new metric, and this form is unique.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.eq_of_isGaugeEquivalent_of_stretch`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.eq_of_isJet_of_stretch`: uniqueness.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSliceBound.exists_isGaugeEquivalent_of_stretch`:
  existence.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace IsExhaustion selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B b : M → FormSpace} {u : M → ℍ[ℝ]}
  {G : T.Stretch} {K : Set M} {D : ℝ≥0} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
  (hY : MetricBundle.IsJetField F.forms (F.stretch G).forms (G.componentMap ℍ[ℝ]) D)
  (hZ : MetricBundle.IsJetField (F.stretch G).forms F.forms (G.inv.componentMap ℍ[ℝ]) D)

include hK h hY hZ in
/-- The terms at a weak gauge transform. -/
private theorem eLpNorm_sub_le_of_stretch {Q : Perturbation F} {L : ℝ≥0}
    (hQ : Q.IntertwinesUpTo L) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) (hA : F.IsConnection A)
    (hB : F.IsConnection B)
    (hu : (F.stretch G).IsWeakTransform (G.components B) (G.components A) b u) :
    eLpNorm (fun x => (WithLp.toLp 2 fun i => star (u x) * Q.toFun B x i * u x) - Q.toFun A x) 2
      (T.stretch G).volume ≤
        (D * (L * (D * D)) : ℝ≥0) * eLpNorm b 2 (T.stretch G).volume := by
  have h1 : eLpNorm (G.inv.components b) 2 T.volume ≤
      D * (D * eLpNorm b 2 (T.stretch G).volume) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := b) (c := D)
      (ae_of_all _ fun x => ?_) 2).trans ?_
    · rw [← G.inv.componentMap_apply]
      exact (G.inv.componentMap ℍ[ℝ] x).le_of_opNorm_le (hZ.norm_le x) _
    · rw [ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul hZ.volume_le hZ.one_le
        one_le_two _) _
  refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le one_le_two _).trans
    ((mul_le_mul_right (((Perturbation.isTerm_toFun hB).eLpNorm_sub_le hQ hχ hA
      (hu.of_stretch hK h)).trans (mul_le_mul_right h1 _)) _).trans_eq ?_)
  push_cast
  ring

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hY in
/-- The norms of the components. -/
theorem eLpNorm_components_le (a : M → FormSpace) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (G.components a) p (T.stretch G).volume ≤ D * (D * eLpNorm a p T.volume) := by
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := a) (c := D)
    (ae_of_all _ fun x => ?_) p).trans ?_
  · rw [← G.componentMap_apply]
    exact (G.componentMap ℍ[ℝ] x).le_of_opNorm_le (hY.norm_le x) _
  · rw [ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le hp _) _

namespace QuaternionBundle

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The gauge fixing term at a point. -/
private theorem fixing_apply_eq_zero_iff {a : M → FormSpace} {x : M} : F.theory.fixing G A a x = 0 ↔
    (F.stretch G).deformation (G.components A) (G.components a) x 0 = 0 := by
  rw [deformation_apply_zero]
  refine ⟨fun h => congrArg (fun a : FormSpace => a 0) h, fun h => ?_⟩
  refine (congrArg (fun q : ℍ[ℝ] => (WithLp.toLp 2 (Fin.cons q 0) : FormSpace)) h).trans ?_
  ext i : 1
  exact Fin.cases rfl (fun i => rfl) i

/-- The gauge fixing term vanishes on coclosed forms. -/
private theorem fixing_eq_zero_iff {a : M → FormSpace} (hA : F.IsConnection A)
    (ha : F.IsConnection a) : F.theory.fixing G A a = 0 ↔
      (F.stretch G).IsCoclosed (G.components A) (G.components a) := by
  rw [isCoclosed_iff ((F.isConnection_components G).2 hA) ((F.isConnection_components G).2 ha),
    funext_iff]
  exact forall_congr' fun x => fixing_apply_eq_zero_iff

omit [SigmaCompactSpace M] [T2Space M] in
/-- The gauge fixing term vanishes if it does so almost everywhere. -/
theorem fixing_eq_zero_of_ae {a : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h : ∀ᵐ x ∂T.volume, F.theory.fixing G A a x = 0) : F.theory.fixing G A a = 0 := by
  have h1 : (F.stretch G).IsSmooth fun x =>
      (F.stretch G).deformation (G.components A) (G.components a) x 0 :=
    (F.stretch G).isParallel_values_proj.isSmooth (MetricBundle.isSmooth_iff.2 fun x =>
      isSmoothAt_deformation (((F.isConnection_components G).2 hA).1.isSmoothAt x)
        (((F.isConnection_components G).2 ha).1.isSmoothAt x))
  have h2 := (h1.continuous_norm.ae_eq_iff_eq (g := fun _ => 0) T.volume continuous_const).1
    (h.mono fun x hx => norm_eq_zero.2 (fixing_apply_eq_zero_iff.1 hx))
  exact funext fun x => fixing_apply_eq_zero_iff.2 (norm_eq_zero.1 (congrFun h2 x))

include hK h hY hZ in
/-- **Uniqueness in the slice for another metric.** -/
theorem eq_of_isGaugeEquivalent_of_stretch {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {S : ℝ≥0}
    (hS : ∀ φ : M → ℍ[ℝ], F.IsTest φ →
      eLpNorm φ 4 T.volume ≤ S * eLpNorm (F.covForm A φ) 2 T.volume)
    {a b : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a) (hb : F.IsConnection b)
    (ha2 : MemLp a 2 T.volume) (hb2 : MemLp b 2 T.volume) (haf : F.theory.fixing G A a = 0)
    (hbf : F.theory.fixing G A b = 0)
    (hab : 2 * (D * (S * (D * D)) : ℝ≥0) * (D * (D * eLpNorm a 4 T.volume) +
      D * (D * eLpNorm b 4 T.volume)) ≤ 1)
    (he : F.IsGaugeEquivalent (A + a) (A + b)) : a = b := by
  have hA' := (F.isConnection_components G).2 hA
  have ha' := (F.isConnection_components G).2 ha
  have hb' := (F.isConnection_components G).2 hb
  have hm {a : M → FormSpace} (ha : F.IsConnection (T := T) a) (h2 : MemLp a 2 T.volume) :
      MemLp (G.components a) 2 (T.stretch G).volume :=
    ⟨((F.isConnection_components G).2 ha).1.stronglyMeasurable.aestronglyMeasurable,
      (eLpNorm_components_le hY a one_le_two).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top h2.2))⟩
  have h1 := eq_of_isGaugeEquivalent (F := F.stretch G) (hχ.stretch hK h)
    hA'.1.stronglyMeasurable.aestronglyMeasurable (C := D * (S * (D * D))) (fun φ hφ => ?_)
    ha'.2 hb'.2 (hm ha ha2) (hm hb hb2) ((fixing_eq_zero_iff hA ha).1 haf)
    ((fixing_eq_zero_iff hA hb).1 hbf) ?_ ?_
  · have h2 := congrArg G.inv.components h1
    rwa [G.components_inv, G.components_inv] at h2
  · refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le (by norm_num) _).trans
      ((mul_le_mul_right ((hS φ ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩).trans
        (mul_le_mul_right (eLpNorm_covForm_le_of_stretch hZ φ) _)) _).trans_eq ?_)
    push_cast
    ring
  · exact (mul_le_mul_right (add_le_add (eLpNorm_components_le hY a (by norm_num))
      (eLpNorm_components_le hY b (by norm_num))) _).trans hab
  · rw [← G.components_add, ← G.components_add]
    exact (isGaugeEquivalent_components G).2 he

/-- The radius in which forms of class `L²_1` in the slice for another metric are unique.  The
constants are those of the metric, of the inequality of Sobolev for the covariant derivative, and of
the embedding in `L⁴`. -/
def uniqueRadius (D S C : ℝ≥0) : ℝ≥0 := 1 / (4 * (D * (S * (D * D)) * (D * (D * C)) + 1))

theorem uniqueRadius_pos (D S C : ℝ≥0) : 0 < uniqueRadius D S C := by
  rw [uniqueRadius]
  positivity

include hK h hY hZ in
/-- **Small forms in the slice for another metric** are determined by the class of the sum. -/
theorem eq_of_isJet_of_stretch {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {S C : ℝ≥0}
    (hS : ∀ φ : M → ℍ[ℝ], F.IsTest φ →
      eLpNorm φ 4 T.volume ≤ S * eLpNorm (F.covForm A φ) 2 T.volume)
    (hC : F.imaginaryForms.IsEmbedded C) (hA : F.IsConnection A) {J J' : F.imaginaryForms.jets}
    {w w' : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w)
    (hw' : F.imaginaryForms.IsJet J'.1 w') (hJ : ‖J‖ ≤ uniqueRadius D S C)
    (hJ' : ‖J'‖ ≤ uniqueRadius D S C) (h2 : F.theory.fixing G A (fun x => toForm (w x)) = 0)
    (h3 : F.theory.fixing G A (fun x => toForm (w' x)) = 0)
    (h4 : F.IsGaugeEquivalent (A + fun x => toForm (w x)) (A + fun x => toForm (w' x))) :
    J = J' := by
  have h5 {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
      (hw : F.imaginaryForms.IsJet J.1 w) : MemLp (fun x => toForm (w x)) 2 T.volume :=
    toForm.toContinuousLinearMap.comp_memLp' ((memLp_congr_ae hw.fst_ae_eq).1 (Lp.memLp J.1.fst))
  have h7 {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w)
      (hJ : ‖J‖ ≤ uniqueRadius D S C) : eLpNorm (fun x => toForm (w x)) 4 T.volume ≤
        (C * uniqueRadius D S C : ℝ≥0) := by
    have h8 : eLpNorm (fun x => toForm (w x)) 4 T.volume = eLpNorm (F.imaginaryForms.jetValue J) 4
        T.volume := eLpNorm_congr_norm_ae (hw.fst_ae_eq.mono fun x hx => by
      rw [toForm.norm_map, ← hx]
      rfl)
    rw [h8, ENNReal.coe_mul]
    exact (hC J).trans (mul_le_mul_right (enorm_le_coe.2 hJ) _)
  have h6 := eq_of_isGaugeEquivalent_of_stretch hK h hY hZ hχ hS hA
    (isConnection_toForm hw.isSmooth) (isConnection_toForm hw'.isSmooth) (h5 hw) (h5 hw') h2 h3 ?_
      h4
  · obtain rfl : w = w' := funext fun x => toForm.injective (congrFun h6 x)
    exact Subtype.ext (hw.eq hw')
  · refine (mul_le_mul_right (add_le_add (mul_le_mul_right (mul_le_mul_right (h7 hw hJ) _) _)
      (mul_le_mul_right (mul_le_mul_right (h7 hw' hJ') _) _)) _).trans ?_
    have h8 : 2 * (D * (S * (D * D))) * (D * (D * (C * uniqueRadius D S C)) +
        D * (D * (C * uniqueRadius D S C))) ≤ 1 := by
      set N := D * (S * (D * D)) * (D * (D * C)) with hN
      calc _ = N / (N + 1) := by
            rw [uniqueRadius, ← hN, hN]
            field_simp
            ring
        _ ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
    exact_mod_cast h8

variable {C : ℝ≥0} (hC : (F.stretch G).IsSliceBound (G.components A) C)
include hK h hY hZ hC

/-- **Approximate solutions near `A` for another metric** are carried by gauge transformations to
the sum of `A` and a small form in the slice for this metric. -/
theorem IsSliceBound.exists_isGaugeEquivalent_of_stretch {Q : Perturbation F} {L : ℝ≥0}
    (hQ : Q.IntertwinesUpTo L) (hL : D * (L * (D * D)) ≤ C) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)
    {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (hA : F.IsConnection A) (hB : F.IsConnection B)
    {η r : ℝ≥0} (hη : 0 < η) (hr : D * (D * r) ≤ sliceRadius C η)
    (hQA : eLpNorm (fun x => F.theory.equation G A x + Q.toFun A x) 2 T.volume ≤ r)
    (hQB : eLpNorm (fun x => F.theory.equation G B x + Q.toFun B x) 2 T.volume ≤ r)
    (h2 : eLpNorm (B - A) 2 T.volume ≤ r) (h4 : eLpNorm (B - A) 4 T.volume ≤ r) :
    ∃ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), ‖J‖ ≤ 4 * D ^ 2 * η ∧
      F.imaginaryForms.IsJet J.1 w ∧ F.IsGaugeEquivalent B (A + fun x => toForm (w x)) ∧
        F.theory.fixing G A (fun x => toForm (w x)) = 0 := by
  obtain _ | _ := isEmpty_or_nonempty M
  · exact ⟨0, 0, by rw [norm_zero]; positivity, .zero, (funext isEmptyElim : B = _) ▸ .refl _,
      funext isEmptyElim⟩
  have hA' := (F.isConnection_components G).2 hA
  have hB' := (F.isConnection_components G).2 hB
  have hr' {f : M → FormSpace} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : eLpNorm f p T.volume ≤ r) :
      D * (D * eLpNorm f p T.volume) ≤ sliceRadius C η :=
    (mul_le_mul_right (mul_le_mul_right hf _) _).trans (by exact_mod_cast hr)
  have heq {f : M → FormSpace} (hf : eLpNorm f 2 T.volume ≤ r) :
      eLpNorm f 2 (T.stretch G).volume ≤ sliceRadius C η :=
    (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le one_le_two _).trans
      (le_trans (mul_le_mul_right (le_mul_of_one_le_left' (by exact_mod_cast hY.one_le)) _)
        (hr' one_le_two hf))
  have hsub : G.components B - G.components A = G.components (B - A) := funext fun x => by
    rw [Pi.sub_apply, ← G.componentMap_apply, ← G.componentMap_apply, ← G.componentMap_apply,
      ← map_sub]
    rfl
  obtain ⟨J, w, hJ, hw, hBw, hc⟩ := hC.exists_isGaugeEquivalent T.finrank_eq (hτ.stretch hK h) hA'
    hB' (Q := Q.toFun A) (Q₀ := Q.toFun B) (Q.isSmooth hA) (Q.isSmooth hB)
    (fun b u hu => (eLpNorm_sub_le_of_stretch hK h hY hZ hQ hχ hA hB hu).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 hL) _)) hη (heq hQA) (heq hQB)
    (by rw [hsub]; exact (eLpNorm_components_le hY _ one_le_two).trans (hr' one_le_two h2))
    (by rw [hsub]; exact (eLpNorm_components_le hY _ (by norm_num)).trans (hr' (by norm_num) h4))
  obtain ⟨Φ, hΦ, hΦw, -⟩ := (hZ.imaginaryForms (F := F.stretch G) (F' := F)
    G.inv.toForm_formMap).exists_jetMap
  have hcomp : (G.components fun x => toForm (G.inv.formMap x (w x))) = fun x => toForm (w x) :=
    funext fun x => by rw [← G.componentMap_apply, ← G.toForm_formMap, G.formMap_formMap_inv]
  have hJ' := hΦw J w hw
  refine ⟨Φ J, fun x => G.inv.formMap x (w x), (hΦ J).trans (by gcongr), hJ', ?_, ?_⟩
  · rw [← isGaugeEquivalent_components G, G.components_add, hcomp]
    exact hBw
  · rw [fixing_eq_zero_iff hA (isConnection_toForm hJ'.isSmooth), hcomp]
    exact hc

end QuaternionBundle

end FurtherProofs.InstantonKnot
