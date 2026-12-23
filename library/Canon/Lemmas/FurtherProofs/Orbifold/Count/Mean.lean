/-
Means of functions of the slices of an end are conditions, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Condition
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceMean
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutJets
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Embedding
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Means of functions of the slices over orbifolds

The slices of an end carry bounded invariant functions of the connections.  Their means over the
times are conditions on the connections of the orbifold: they are invariant, depend only on a
compact part of the end and are of class `C²` on the variations of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.exists_isSharedCutoff`: cut-offs on the times of an
  end.
* `FurtherProofs.Orbifold.QuaternionBundle.End.isCondition_mean`: means are conditions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- **Cut-offs on the times of an end.** -/
theorem MetricFrame.End.exists_isSharedCutoff [I.Boundaryless] [T2Space M] (e : T.End J)
    {K : Set ℝ} (hK : IsCompact K) (h0 : ∀ t ∈ K, 0 < e.sign * t) :
    ∃ (χ : ℝ → ℝ) (δ : ℝ) (χ' : M → ℝ), (∀ t ∈ K, χ t = 1) ∧
      e.frame.cylinder.IsSharedCutoff T e.map δ (fun p : ℝ × e.Slice => χ p.1) χ' := by
  obtain ⟨L, hL, hKL, hLs⟩ := exists_compact_between hK
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)) h0
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℝ)
    hK.isClosed hKL
  have hs : tsupport (fun p : ℝ × e.Slice => χ p.1) ⊆ L ×ˢ univ :=
    closure_minimal (fun p hp => ⟨by_contra fun h => hp (h2 _ h), mem_univ _⟩)
      (hL.isClosed.prod isClosed_univ)
  obtain ⟨δ, χ', h⟩ := e.isIdentification.exists_isSharedCutoff (χ := fun p : ℝ × e.Slice => χ p.1)
    (χ.contMDiff.comp contMDiff_fst)
    ((hL.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans fun p hp => (e.mem_source_map p).2 (hLs hp.1)) fun p => by
      rw [abs_of_nonneg (h3 _).1]
      exact (h3 _).2
  exact ⟨χ, δ, χ', fun t ht => h1.self_of_nhdsSet t ht, h⟩

variable [MeasurableSpace E'] [BorelSpace E']

/-- Sections of class `L²_1`, cut off and carried to the cylinder, are bounded in `L²` and `L⁴`. -/
private theorem exists_eLpNorm_smul_comp_le [I.Boundaryless] [J.Boundaryless] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {e : T.End J} {G : MetricBundle e.frame.cylinder V} (hG : G.IsIdentification F e.map)
    {χ : ℝ × e.Slice → ℝ} {δ : ℝ} {χ' : M → ℝ}
    (h : e.frame.cylinder.IsSharedCutoff T e.map δ χ χ') :
    ∃ C : ℝ≥0, ∀ (K : F.jets) (w : M → V), F.IsJet K.1 w → ∀ p : ℝ≥0∞, p = 2 ∨ p = 4 →
      eLpNorm (fun q => χ q • w (e.map q)) p e.frame.cylinder.volume ≤ C * ‖K‖ₑ := by
  obtain ⟨C, hC⟩ := e.frame.exists_isSobolevPiece_cylinder
  refine ⟨(C + 1) * (1 + δ).toNNReal, fun K w hK p hp => ?_⟩
  set K' := h.cutJets hG K
  have h2 : ‖K'‖ₑ ≤ (1 + δ).toNNReal * ‖K‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (h.norm_cutJets_le hG K)).trans_eq
      (ENNReal.ofReal_mul (by linarith [h.nonneg]))
  have h3 : eLpNorm (G.jetValue K') p e.frame.cylinder.volume ≤ (C + 1 : ℝ≥0) * ‖K'‖ₑ := by
    rcases hp with rfl | rfl
    · rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (MetricBundle.norm_jetValue_le K')).trans
        (le_mul_of_one_le_left' ?_)
      exact_mod_cast le_add_self
    · exact G.isEmbedded hC K'
  rw [← eLpNorm_congr_ae (h.isJet_cutJets hG hK).fst_ae_eq]
  refine h3.trans ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [ENNReal.coe_mul, mul_assoc]

namespace QuaternionBundle.End

variable {F : QuaternionBundle T} {e : F.End J} {χ : ℝ → ℝ} {δ : ℝ} {χ' : M → ℝ} {A : M → FormSpace}
  {t : ℝ}

/-- The slices of a form are not larger than the form. -/
private theorem norm_slice_le (A : M → FormSpace) (t : ℝ) (y : e.toEnd.Slice) :
    ‖e.slice A t y‖ ≤ ‖A (e.toEnd.map (t, y))‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem slice_add (A B : M → FormSpace) (t : ℝ) :
    e.slice (A + B) t = e.slice A t + e.slice B t := rfl

/-- The slices of a variation, cut off. -/
private def variationPath (e : F.End J) (χ : ℝ → ℝ) : (M → ImaginaryForm 4) →ₗ[ℝ]
    ℝ → e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] where
  toFun w t := χ t • e.slice (fun x => toForm (w x)) t
  map_add' w v := funext fun t => by
    rw [Pi.add_apply, ← smul_add, ← slice_add]
    exact congrArg (χ t • e.slice · t) (funext fun x => map_add toForm _ _)
  map_smul' c w := funext fun t => by
    rw [RingHom.id_apply, Pi.smul_apply, smul_comm]
    rfl

private theorem slice_add_toForm (w : M → ImaginaryForm 4) (ht : χ t = 1) :
    e.slice (A + fun x => toForm (w x)) t = χ t • e.slice A t + variationPath e χ w t := by
  change _ = _ + χ t • e.slice (fun x => toForm (w x)) t
  rw [ht, one_smul, one_smul, slice_add]

private theorem norm_variationPath_le (w : M → ImaginaryForm 4) (q : ℝ × e.toEnd.Slice) :
    ‖variationPath e χ w q.1 q.2‖ ≤ ‖χ q.1 • w (e.toEnd.map q)‖ := by
  change ‖χ q.1 • e.slice _ q.1 q.2‖ ≤ _
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_slice_le _ _ _).trans_eq (toForm.norm_map _))
    (norm_nonneg _)

section Path

variable (h : e.toEnd.frame.cylinder.IsSharedCutoff T e.toEnd.map δ
  (fun p : ℝ × e.toEnd.Slice => χ p.1) χ')
include h

/-- The slices of a gauge transformation. -/
private theorem mem_gaugeGroup_slice [J.Boundaryless] [I.Boundaryless] {u : M → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup)
    (ht : χ t = 1) :
    (fun y => u (e.toEnd.map (t, y))) ∈ e.bundle.gaugeGroup := by
  have h1 := (h.isSmooth_smul_comp e.isIdentification hu.1).slice t
  simp only [ht, one_smul] at h1
  exact ⟨h1, fun y => hu.2 _⟩

/-- The slices of the transform of a connection. -/
private theorem slice_gaugeTransform [I.Boundaryless] [J.Boundaryless] {u : M → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup)
    (ht : χ t = 1) :
    e.slice (F.gaugeTransform u A) t =
      e.bundle.gaugeTransform (fun y => u (e.toEnd.map (t, y))) (e.slice A t) := by
  funext y
  have hy : (t, y) ∈ e.toEnd.map.source := by_contra fun hy => by
    have h1 := h.eq_zero hy
    simp [ht] at h1
  have h1 (i : Fin 3) : e.bundle.deriv i (fun y => u (e.toEnd.map (t, y))) y =
      F.deriv i.succ u (e.toEnd.map (t, y)) :=
    (MetricBundle.cylinder_deriv_succ (f := u ∘ e.toEnd.map) (p := (t, y))
      ((e.isIdentification.isDiffAt_comp_iff hy).2 (hu.1.isDiffAt _)) i).symm.trans
        (e.isIdentification.deriv_comp hy (hu.1.isDiffAt _) i.succ)
  refine PiLp.ext fun i => ?_
  rw [QuaternionBundle.gaugeTransform_apply, h1]
  rfl

/-- The slices of a connection, cut off, are a smooth path. -/
private theorem isConnectionPath_slice [I.Boundaryless] [J.Boundaryless] (hA : F.IsConnection A) :
    e.bundle.IsConnectionPath fun t => χ t • e.slice A t :=
  ⟨(MetricBundle.isSmooth_forms_cylinder_iff.1
    (h.isSmooth_smul_comp e.isIdentification.forms hA.1)).2, fun t y i => by
      simp [slice, hA.2]⟩

private theorem isConnection_slice [J.Boundaryless] [I.Boundaryless] (hA : F.IsConnection A)
    (ht : χ t = 1) :
    e.bundle.IsConnection (e.slice A t) := by
  have h1 := (isConnectionPath_slice h hA).isConnection t
  rwa [ht, one_smul] at h1

end Path

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Means of functions of the slices are conditions.** -/
theorem isCondition_mean [J.Boundaryless] [I.Boundaryless] [T2Space M] (e : F.End J)
    (S : SliceTerm e.bundle) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : ∀ t ∈ tsupport ρ, 0 < e.toEnd.sign * t) (Λ : Type*) [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] : F.theory.IsCondition fun (_ : Λ) A => e.mean S ρ A := by
  obtain ⟨χ, δ, χ', h1, h⟩ := e.toEnd.exists_isSharedCutoff hc h0
  have key {f g : ℝ → ℝ} (hfg : ∀ t, χ t = 1 → f t = g t) : ∫ t, ρ t * f t = ∫ t, ρ t * g t := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ tsupport ρ
    · exact congrArg (ρ t * ·) (hfg t (h1 t ht))
    · simp [image_eq_zero_of_notMem_tsupport ht]
  refine ⟨fun {A B} _ hA ⟨u, hu, hB⟩ => ?_, fun {A} hA => ?_, ?_⟩
  · subst hB
    refine key fun t ht => ?_
    rw [slice_gaugeTransform h hu ht]
    exact (S.function_gaugeTransform (isConnection_slice h hA.1 ht)
      (mem_gaugeGroup_slice h hu ht)).symm
  · have hG : e.bundle.cylinder.imaginaryForms.IsIdentification F.imaginaryForms e.toEnd.map :=
      e.isIdentification.forms.restrict _ _
    obtain ⟨C, hC⟩ := exists_eLpNorm_smul_comp_le hG h
    obtain ⟨c, hc2, hce⟩ := S.exists_contDiff_mean
      (MetricBundle.denseRange_smoothJet (F := F.imaginaryForms))
      (P := variationPath e χ ∘ₗ F.imaginaryForms.smoothSections.subtype)
      (fun w => isConnectionPath_slice h
        (QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet w).isSmooth))
      (fun w => (eLpNorm_mono (norm_variationPath_le w.1)).trans
        (hC _ _ (MetricBundle.isJet_smoothJet w) 2 (.inl rfl)))
      (fun w => (eLpNorm_mono (norm_variationPath_le w.1)).trans
        (hC _ _ (MetricBundle.isJet_smoothJet w) 4 (.inr rfl)))
      (isConnectionPath_slice h hA.1) hρ.continuous hc
    refine ⟨fun y => c y.2, hc2.comp contDiff_snd, fun l K w hK => ?_⟩
    have h2 : F.imaginaryForms.smoothJet ⟨w, K, hK⟩ = K :=
      Subtype.ext ((MetricBundle.isJet_smoothJet ⟨w, K, hK⟩).eq hK)
    exact (key fun t ht => congrArg S.function (slice_add_toForm w ht)).trans
      ((hce ⟨w, K, hK⟩).symm.trans (congrArg c h2))
  · have hm {A : M → FormSpace} : e.mean S ρ A = ∫ t, ρ t * S.function (χ t • e.slice A t) :=
      key fun t ht => by rw [ht, one_smul]
    have hi {A : M → FormSpace} (hA : F.IsConnection A) :=
      SliceTerm.integrable_function (S := S) hρ.continuous hc (isConnectionPath_slice h hA)
    refine ⟨e.toEnd.map '' (tsupport ρ ×ˢ univ),
      (hc.isCompact.prod isCompact_univ).image_of_continuousOn (e.toEnd.map.continuousOn.mono
        fun p hp => (e.toEnd.mem_source_map p).2 (h0 _ hp.1)), fun l A hA ε hε => ?_⟩
    set D := S.bound * e.toEnd.frame.volume.real univ
    set R := ∫ t, |ρ t|
    have hR : 0 ≤ R := integral_nonneg fun t => abs_nonneg _
    set d := ε / (R * D + 1)
    refine ⟨d, by positivity, fun l' A' hA' _ hx => ?_⟩
    have hC : F.IsConnection (A' + (-1 : ℝ) • A) := hA'.1.add (hA.1.const_smul _)
    have h2 (t : ℝ) : ‖ρ t * S.function (χ t • e.slice A' t) -
        ρ t * S.function (χ t • e.slice A t)‖ ≤ |ρ t| * (D * d) := by
      by_cases ht : t ∈ tsupport ρ
      · have h3 : A' = A + (A' + (-1 : ℝ) • A) := by simp
        rw [← mul_sub, norm_mul, h3, slice_add, smul_add]
        refine mul_le_mul_of_nonneg_left ((SliceTerm.abs_function_sub_le (d := d)
          ((isConnectionPath_slice h hA.1).isConnection t)
          ((isConnectionPath_slice h hC).isConnection t) fun y => ?_).trans_eq ?_) (abs_nonneg _)
        · rw [h1 t ht, one_smul]
          refine (norm_slice_le _ _ _).trans (le_trans (le_of_eq (congrArg norm ?_))
            (hx (e.toEnd.map (t, y)) ⟨(t, y), ⟨ht, mem_univ y⟩, rfl⟩).le)
          simp [sub_eq_add_neg]
        · ring
      · simp [image_eq_zero_of_notMem_tsupport ht]
    rw [hm, hm, ← integral_sub (hi hA'.1) (hi hA.1)]
    refine (norm_integral_le_of_norm_le ((hρ.continuous.abs.integrable_of_hasCompactSupport
      hc.abs).mul_const _) (ae_of_all _ h2)).trans_lt ?_
    rw [integral_mul_const, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε

end QuaternionBundle.End

end FurtherProofs.Orbifold
