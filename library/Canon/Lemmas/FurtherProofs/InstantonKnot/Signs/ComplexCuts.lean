/-
Cutting and glueing respect the complex structures on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutField
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairsGlued

/-!
# Cuts and complex structures

A self-dual two-form of length one on the ends of a four-manifold gives a complex structure of pairs
of sections.  Far out on an end, cutting and glueing are complex linear.

## Main result

* `FurtherProofs.InstantonKnot.IsEndField.eventually_isComplex`
-/

open scoped Manifold ContDiff ENNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP
open FurtherProofs.InstantonKnot.MetricBundle (pairJets trivial jetValue_pairJets)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {E F E₃ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F₃]
  [NormedSpace ℝ F₃] {cut : E →L[ℝ] E × E₃} {glue : E × E₃ →L[ℝ] E} {A s : E →L[ℝ] E}
  {A₃ : E₃ →L[ℝ] E₃} {cut' : F →L[ℝ] F × F₃} {glue' : F × F₃ →L[ℝ] F} {A' s' : F →L[ℝ] F}
  {A₃' : F₃ →L[ℝ] F₃}

/-- Cutting and glueing commute with `A`, and `s` lives off the cut. -/
structure Respects (cut : E →L[ℝ] E × E₃) (glue : E × E₃ →L[ℝ] E) (A s : E →L[ℝ] E)
    (A₃ : E₃ →L[ℝ] E₃) : Prop where
  cut_comm (u : E) : cut (A u) = (A (cut u).1, A₃ (cut u).2)
  cut_apply (u : E) : cut (s u) = (s u, 0)
  apply_cut (u : E) : s (cut u).1 = s u
  glue_comm (v : E × E₃) : glue (A v.1, A₃ v.2) = A (glue v)
  glue_apply (u : E) : glue (s u, 0) = s u
  apply_glue (v : E × E₃) : s (glue v) = s v.1

theorem Respects.cut_pair (h : Respects cut glue A s A₃) (u : E × E) :
    ((pairStructure A s u).1, cut (pairStructure A s u).2) =
      assocI (pairStructure A s) (-A₃) (u.1, cut u.2) := by
  rw [assocI_apply, pairStructure_apply, pairStructure_apply]
  dsimp only
  rw [map_sub, h.cut_apply, h.cut_comm, h.apply_cut]
  simp

theorem Respects.glue_pair (h : Respects cut glue A s A₃) (u : E × E × E₃) :
    ((assocI (pairStructure A s) (-A₃) u).1, glue (assocI (pairStructure A s) (-A₃) u).2) =
      pairStructure A s (u.1, glue u.2) := by
  rw [assocI_apply, pairStructure_apply, pairStructure_apply]
  dsimp only
  have h3 : (s u.1 - A u.2.1, (-A₃) u.2.2) = (s u.1, (0 : E₃)) - (A u.2.1, A₃ u.2.2) := by simp
  rw [h3, map_sub, h.glue_apply, h.glue_comm, h.apply_glue]

/-- A subspace inherits the property. -/
theorem Respects.of_injective {v : E →L[ℝ] F} {v₃ : E₃ →L[ℝ] F₃}
    (h : Respects cut' glue' A' s' A₃') (hv : Function.Injective v) (hv₃ : Function.Injective v₃)
    (h₁ : ∀ u, cut' (v u) = (v (cut u).1, v₃ (cut u).2))
    (h₂ : ∀ u : E × E₃, glue' (v u.1, v₃ u.2) = v (glue u)) (hA : ∀ u, v (A u) = A' (v u))
    (hs : ∀ u, v (s u) = s' (v u)) (hA₃ : ∀ u, v₃ (A₃ u) = A₃' (v₃ u)) :
    Respects cut glue A s A₃ where
  cut_comm u := by
    have h3 := h.cut_comm (v u)
    rw [← hA, h₁, h₁, ← hA, ← hA₃] at h3
    exact Prod.ext (hv (congrArg Prod.fst h3)) (hv₃ (congrArg Prod.snd h3))
  cut_apply u := by
    have h3 := h.cut_apply (v u)
    rw [← hs, h₁] at h3
    exact Prod.ext (hv (congrArg Prod.fst h3))
      (hv₃ ((congrArg Prod.snd h3).trans (map_zero v₃).symm))
  apply_cut u := hv <| by
    have h3 := h.apply_cut (v u)
    rwa [h₁, ← hs, ← hs] at h3
  glue_comm u := hv <| by
    have h3 := h.glue_comm (v u.1, v₃ u.2)
    dsimp only at h3
    rwa [← hA, ← hA₃, h₂ (A u.1, A₃ u.2), h₂, ← hA] at h3
  glue_apply u := hv <| by
    have h3 := h.glue_apply (v u)
    rwa [← hs, ← map_zero v₃, h₂ (s u, 0)] at h3
  apply_glue u := hv <| by
    have h3 := h.apply_glue (v u.1, v₃ u.2)
    dsimp only at h3
    rwa [h₂, ← hs, ← hs] at h3

end Algebra

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

variable [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ} {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
  {σ : M → ℝ} (hw : IsEndField Φ v w σ)
include h

omit [T2Space M] in
private theorem respects_lp {k : κ} {r : ℝ} (hr : 0 < r)
    (hσ : ∀ x, σ x ≠ 0 → lateTimeOn τ Φ {k} x ≤ r / 2)
    (hwv : ∀ p : ℝ × (Φ k).Slice, r / 2 < (Φ k).sign * p.1 → w ((Φ k).map p) = fieldForm (v k p.2))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {B : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] V →ₗ[ℝ] V}
    (hV : IsEndStructure (trivial T ℝ).values B w σ)
    (hv : (trivial (Φ k).frame.cylinder ℝ).values.IsBounded fun p => fieldForm (v k p.2)) :
    Respects (((h.neck k hr).isSharedCutoff.cutLp V).prod
        ((h.neck k hr).swap.isSharedCutoff.cutLp V))
      (((h.neck k hr).isSharedCutoff.symm.cutLp V).coprod
        ((h.neck k hr).swap.isSharedCutoff.symm.cutLp V))
      (fieldMulL T.volume _ (hV.isBounded.memLp B)) (lpSmul V hV.isBoundedCutoff)
      (fieldMulL _ _ (hv.memLp B)) := by
  set X := h.neck k hr
  have h1 {x : M} (hx : σ x ≠ 0) : neckLeft (lateTimeOn τ Φ {k} x / r - 1) = 1 := by
    have h5 : lateTimeOn τ Φ {k} x / r ≤ 1 / 2 := (div_le_iff₀ hr).2 (by linarith [hσ x hx])
    exact neckLeft_eq_one (by linarith)
  have h2 {x : M} (hx : σ x ≠ 0) : neckLeft ((lateTimeOn τ Φ {k} x - r) / r) = 1 :=
    neckLeft_eq_one ((div_le_iff₀ hr).2 (by linarith [hσ x hx]))
  have h3 {x : M} (hx : σ x ≠ 0) : neckLeft (-(lateTimeOn τ Φ {k} x - r) / r) = 0 :=
    neckLeft_eq_zero ((le_div_iff₀ hr).2 (by linarith [hσ x hx]))
  have h4 {p : ℝ × (Φ k).Slice} (hp : neckLeft (-(Φ k).sign * p.1 / r - 1) ≠ 0) :
      w (X.right p) = fieldForm (v k p.2) := by
    refine hwv (p.1 + (Φ k).sign * (2 * r + 3), p.2) ?_
    have h5 : -(Φ k).sign * p.1 / r < 3 / 2 := by
      by_contra h6
      exact hp (neckLeft_eq_zero (by linarith))
    have h6 := (div_lt_iff₀ hr).1 h5
    have h7 := (Φ k).sign_mul_self
    change r / 2 < (Φ k).sign * (p.1 + (Φ k).sign * (2 * r + 3))
    rw [mul_add, ← mul_assoc, h7]
    linarith
  have hs (u : Lp V 2 T.volume) := coeFn_lpSmul hV.isBoundedCutoff u
  refine ⟨fun u => Prod.ext ?_ ?_, fun u => Prod.ext ?_ ?_, fun u => ?_, fun u => ?_, fun u => ?_,
    fun u => ?_⟩
  · exact X.isSharedCutoff.cutLp_fieldMulL _ _ (fun x _ _ => rfl) u
  · exact X.swap.isSharedCutoff.cutLp_fieldMulL _ _ (fun p _ hp => by rw [← h4 hp]; rfl) u
  · refine Lp.ext ?_
    filter_upwards [X.isSharedCutoff.coeFn_cutLp (lpSmul V hV.isBoundedCutoff u), hs u] with x h5 h6
    refine h5.trans ?_
    change _ • lpSmul V hV.isBoundedCutoff u x = _
    rw [h6]
    by_cases hx : σ x = 0
    · rw [hx, zero_smul, smul_zero]
    · rw [h1 hx, one_smul]
  · refine Lp.ext ?_
    filter_upwards [X.swap.isSharedCutoff.coeFn_cutLp (lpSmul V hV.isBoundedCutoff u),
      X.swap.isSharedCutoff.toIsIdentification.ae_comp (hs u), Lp.coeFn_zero V 2 _] with p h5 h6 h7
    refine h5.trans (Eq.trans ?_ h7.symm)
    by_cases hp : p ∈ X.right.source
    · rw [h6 hp]
      by_cases hx : σ (X.right p) = 0
      · exact (congrArg (_ • ·) (hx ▸ zero_smul ℝ _)).trans (smul_zero _)
      · rw [← X.swap.isSharedCutoff.apply_eq p hp]
        exact (congrArg (· • _) (h3 hx)).trans (zero_smul _ _)
    · exact (congrArg (· • _) (X.swap.isSharedCutoff.eq_zero hp)).trans (zero_smul _ _)
  · refine Lp.ext ?_
    filter_upwards [X.isSharedCutoff.coeFn_cutLp u, hs (X.isSharedCutoff.cutLp V u), hs u]
      with x h5 h6 h7
    refine h6.trans (Eq.trans ?_ h7.symm)
    rw [h5]
    by_cases hx : σ x = 0
    · rw [hx, zero_smul, zero_smul]
    · rw [h1 hx, one_smul]
      rfl
  · rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact X.isSharedCutoff.symm.cutLp_fieldMulL _ _ (fun x _ _ => rfl) u.1
    · refine X.swap.isSharedCutoff.symm.cutLp_fieldMulL _ _ (fun y hy h5 => ?_) u.2
      have h6 := X.swap.isSharedCutoff.apply_eq _ (X.right.map_target hy)
      have h7 : X.right (X.right.symm y) = y := X.right.right_inv hy
      have h8 := h4 (p := X.right.symm y) (by rw [← h6]; exact h7.symm ▸ h5)
      rw [h7] at h8
      exact congrArg B.toContinuousBilinearMap h8
  · rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero]
    refine Lp.ext ?_
    filter_upwards [X.isSharedCutoff.symm.coeFn_cutLp (lpSmul V hV.isBoundedCutoff u), hs u]
      with x h5 h6
    refine h5.trans ?_
    change _ • lpSmul V hV.isBoundedCutoff u x = _
    rw [h6]
    by_cases hx : σ x = 0
    · rw [hx, zero_smul, smul_zero]
    · exact (congrArg (· • _) (h2 hx)).trans (one_smul _ _)
  · refine Lp.ext ?_
    filter_upwards [X.isSharedCutoff.symm.coeFn_cutLp u.1,
      X.swap.isSharedCutoff.symm.coeFn_cutLp u.2, hs u.1,
      hs (X.isSharedCutoff.symm.cutLp V u.1 + X.swap.isSharedCutoff.symm.cutLp V u.2),
      Lp.coeFn_add (X.isSharedCutoff.symm.cutLp V u.1) (X.swap.isSharedCutoff.symm.cutLp V u.2)]
      with x h5 h6 h7 h8 h9
    refine h8.trans (Eq.trans ?_ h7.symm)
    rw [h9, Pi.add_apply, h5, h6]
    by_cases hx : σ x = 0
    · rw [hx, zero_smul, zero_smul]
    · exact congrArg (σ x • ·) ((congrArg₂ (· + ·)
        ((congrArg (· • _) (h2 hx)).trans (one_smul _ _))
        ((congrArg (· • _) (h3 hx)).trans (zero_smul _ _))).trans (add_zero _))

include hw

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [J.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] in
/-- Far out on the ends the form is that of the slices, and the cut-off is zero. -/
private theorem eventually_eq (k : κ) : ∀ᶠ r : Ioi (0 : ℝ) in atTop,
    (∀ x, σ x ≠ 0 → lateTimeOn τ Φ {k} x ≤ r / 2) ∧ ∀ p : ℝ × (Φ k).Slice,
      r / 2 < (Φ k).sign * p.1 → w ((Φ k).map p) = fieldForm (v k p.2) := by
  obtain ⟨R, hR⟩ := hw.exists_eq
  obtain ⟨S, hS⟩ := hw.hasCompactSupport.isCompact.bddAbove_image
    (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.continuousOn
  filter_upwards [eventually_ge_atTop (⟨max (max (2 * R) (2 * S)) 1, by simp⟩ : Ioi (0 : ℝ))]
    with r hr
  obtain ⟨h1, -⟩ := max_le_iff.1 (show max (max (2 * R) (2 * S)) 1 ≤ r.1 from hr)
  obtain ⟨h1, h2⟩ := max_le_iff.1 h1
  exact ⟨fun x hx => (hS (mem_image_of_mem _ (subset_tsupport σ hx))).trans (by linarith),
    fun p hp => hR k p (by linarith)⟩

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
  (hF : ∀ k, (F' k).IsIdentification F (Φ k).map)
  {B : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] V →ₗ[ℝ] V}
  {B' : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] W →ₗ[ℝ] W}
  (hB : IsParallelPairing (trivial T ℝ).values F F B)
  (hB₃ : ∀ k, IsParallelPairing (trivial (Φ k).frame.cylinder ℝ).values (F' k) (F' k) B)
  (hv : ∀ k, (trivial (Φ k).frame.cylinder ℝ).values.IsBounded fun p => fieldForm (v k p.2))

/-- **Far out cutting and glueing respect the complex structures** of pairs and, with the opposite
sign, over the cylinder. -/
theorem IsEndField.eventually_isComplex (hV : IsEndStructure (trivial T ℝ).values B w σ)
    (hW : IsEndStructure (trivial T ℝ).values B' w σ) (k : κ) :
    ∀ᶠ r in atTop, ((h.pieces k W (hF' k) (hF k) r).after F.jets (Lp W 2 T.volume)).IsComplex
      (hV.pairJ hB) hW.pairLp (assocI (hV.pairJ hB) (-pairJets (hB₃ k) (hv k)))
      (assocI hW.pairLp (-fieldMulL _ _ ((hv k).memLp B'))) := by
  refine (eventually_eq h hw k).mono fun r hr => ?_
  have h3 := respects_lp h r.2 hr.1 hr.2 hW (hv k)
  have h4 := (respects_lp h r.2 hr.1 hr.2 hV (hv k)).of_injective
    (cut := (h.pieces k W (hF' k) (hF k) r).cut)
    (glue := (h.pieces k W (hF' k) (hF k) r).glue) (A := pairJets hB hV.isBounded)
    (s := F.jetSmul hV.isBoundedCutoff) (A₃ := pairJets (hB₃ k) (hv k))
    F.injective_jetValue (F' k).injective_jetValue ?_ ?_ ?_ ?_ ?_
  · exact ⟨h4.cut_pair, h3.cut_pair, h4.glue_pair, h3.glue_pair⟩
  · exact fun u => Prod.ext
      ((h.neck k r.2).isSharedCutoff.jetValue_cutJets (h.isIdentification_neck_left k r.2 F) u).symm
      ((h.neck k r.2).swap.isSharedCutoff.jetValue_cutJets
        (h.isIdentification_neck_right k r.2 (hF' k) (hF k)) u).symm
  · intro u
    have h5 := (h.neck k r.2).isSharedCutoff.symm.jetValue_cutJets
      (h.isIdentification_neck_left k r.2 F).symm u.1
    have h6 := (h.neck k r.2).swap.isSharedCutoff.symm.jetValue_cutJets
      (h.isIdentification_neck_right k r.2 (hF' k) (hF k)).symm u.2
    exact (congrArg₂ (· + ·) h5 h6).symm.trans (map_add F.jetValue _ _).symm
  · exact fun u => jetValue_pairJets hB hV.isBounded u
  · exact fun u => MetricBundle.jetValue_jetSmul hV.isBoundedCutoff u
  · exact fun u => jetValue_pairJets (hB₃ k) (hv k) u

end FurtherProofs.InstantonKnot
