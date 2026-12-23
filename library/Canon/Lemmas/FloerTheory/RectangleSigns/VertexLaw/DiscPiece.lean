/-
The gauge of a disc cut off late, in the fields of its chart family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.DiscCut
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscData
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedGauge
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists

/-!
# A disc cut off late as a piece

The static representative of a section of a disc that vanishes late has a gauge for the angles
shifted by the turns of the rectangle that stands still late.  In the chart family of the disc it is
a field of frames of the section with the frames of the two edges, and late at the two ends it is
the frame of the vertex rotated.  The fields of the chart family in it are those of the operators
of the disc in the gauge.

## Main results

* `FloerTheory.RectangleSigns.exists_toriPiece`, `FloerTheory.RectangleSigns.exists_discPiece`: the
  gauge.
* `FloerTheory.RectangleSigns.discPiece_fields`: the fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Continuation FloerAnalysis.IndexBridge
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Ta Tb Tc Td : Set X}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {x y z v w : X} {ρ R R₀ R' S : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {φ : WhitneyClass Ta Td v w} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {f : ℝ × ℝ → Fin d → ℂ} (hc : TR.IsDiscChart Ta Td v w Φ Ψ V W ρ R)
  (hL : IsStraightJoining Ta Td (fun _ => J) S)
  (hr : (memberRep Φ (fun _ => J) f).IsOver φ)
  (hf : ∀ q ∈ strip, R₀ ≤ |q.2| → f q = 0) (h₀ : R₀ < R') (hR : R + 1 ≤ R')
include hc hL hr hf h₀ hR

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr in
/-- The static representative agrees on the strip with that of the section. -/
theorem agreeAt_stillRep_memberRep {p : ℝ × ℝ} (hp : p ∈ strip) :
    AgreeAt (stillRep (memberRep Φ (fun _ => J) f) R') (memberRep Φ (fun _ => J) f) p p :=
  agreeAt_stillRep (fun q hq hqR => agreeAt_memberRep_clamp (isStraightJoining_const_zero hL) hc hf
    h₀ hR (by linarith [hc.time_nonneg]) hq hqR) hp

/-- **The gauge of a disc cut off late** in framed tori of its two subsets. -/
theorem exists_toriPiece {F₀ : FramedTori (d := d) Ta Td} (hF₀ : F₀.ExtendsLocally) (k₁ : ℤ) :
    ∃ (k₂ : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (M : ℝ),
      IsGauge (shiftAngle F₀ k₁) (stillRep (memberRep Φ (fun _ => J) f) R') v w k₂ G ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → G (s, t) = G (s, t')) ∧
      R' ≤ M ∧ ContDiffOn ℝ ∞ G strip ∧
      (∀ p ∈ strip, IsUnit (G p) ∧ G p * Gauge.mulI d = chartI Φ (p, f p) * G p) ∧
      (∀ t, GLUB.fibreDeriv Φ ((0, t), f (0, t)) * G (0, t) =
        (F₀.frameβ (Φ ((0, t), f (0, t)))).restrictScalars ℝ) ∧
      (∀ t, GLUB.fibreDeriv Φ ((1, t), f (1, t)) * G (1, t) =
        (F₀.frameα (Φ ((1, t), f (1, t)))).restrictScalars ℝ) ∧
      (∀ p ∈ strip, M ≤ p.2 → GLUB.fibreDeriv Φ (p, 0) * G p =
        (F₀.frameβ w).restrictScalars ℝ *
          TR.endRotation (shiftEnd (k₁ + k₂) (F₀.angle w)) p.1) ∧
      ∀ p ∈ strip, p.2 ≤ -M → GLUB.fibreDeriv Φ (p, 0) * G p =
        (F₀.frameβ v).restrictScalars ℝ * TR.endRotation (shiftEnd k₁ (F₀.angle v)) p.1 := by
  set r := stillRep (memberRep Φ (fun _ => J) f) R'
  have hR0 : 0 < R' := by linarith [hc.time_nonneg]
  have hag : ∀ p ∈ strip, AgreeAt r (memberRep Φ (fun _ => J) f) p p :=
    fun p hp => agreeAt_stillRep_memberRep hc hL hf h₀ hR hp
  have hover := isOver_congr_strip hr hag
  obtain ⟨k₂, G, M₀, hG, hGs⟩ :=
    exists_static_turned_gauge k₁ (F := F₀) hF₀ hover (isStaticBeyond_stillRep hR0)
  have hframe : ∀ p ∈ strip, r.map p = Φ (p, f p) ∧ r.frame p = GLUB.fibreDeriv Φ (p, f p) :=
    fun p hp => ⟨(hag p hp).1, (hag p hp).2.1⟩
  set M := max M₀ R'
  have hM : M₀ ≤ M ∧ R' ≤ M := ⟨le_max_left _ _, le_max_right _ _⟩
  have hsta : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ |t'| → 0 ≤ t * t' → M ≤ |t| →
      r.map (s, t') = r.map (s, t) ∧ r.frame (s, t') = r.frame (s, t) ∧ G (s, t') = G (s, t) :=
    fun s hs t t' ht' h0 ht => by
      have h := isStaticBeyond_stillRep (r := memberRep Φ (fun _ => J) f) hR0 s t' t
        (by rwa [mul_comm]) (hM.2.trans ht') (hM.2.trans ht)
      exact ⟨h.1, h.2.1, hGs s hs t' t (by rwa [mul_comm]) (hM.1.trans ht') (hM.1.trans ht)⟩
  refine ⟨k₂, G, M, hG, fun s hs t t' h ht ht' => hGs s hs t t' h (hM.1.trans ht) (hM.1.trans ht'),
    hM.2, hG.contDiffOn, fun p hp => ⟨hG.isUnit hp, ?_⟩, fun t => ?_, fun t => ?_,
    fun p hp hpM => ?_, fun p hp hpM => ?_⟩
  · have hfu : IsUnit (r.frame p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
      ⟨⟨r.frame p, r.coframe p, (hover.2.1 p hp).1, (hover.2.1 p hp).2⟩, rfl⟩
    refine hfu.mul_left_cancel ?_
    rw [chartI_eq, ← (hframe p hp).2, ← mul_assoc, ← mul_assoc (r.frame p) (Ring.inverse _ * _),
      ← mul_assoc (r.frame p) (Ring.inverse _), Ring.mul_inverse_cancel _ hfu, one_mul]
    refine ContinuousLinearMap.ext fun u => ?_
    have h := hG.map_smul_I p hp u
    simp only [mul_apply_eq_comp, Gauge.mulI_apply]
    exact h
  · have hp : ((0 : ℝ), t) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
    rw [← (hframe _ hp).2, ← (hframe _ hp).1]
    exact ContinuousLinearMap.ext fun u => hG.edge_zero t u
  · have hp : ((1 : ℝ), t) ∈ strip := ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
    rw [← (hframe _ hp).2, ← (hframe _ hp).1]
    exact ContinuousLinearMap.ext fun u => hG.edge_one t u
  all_goals obtain ⟨s, t⟩ := p
  · simp only at hpM
    have ht : M ≤ |t| := hpM.trans (le_abs_self t)
    obtain ⟨hmap, hval⟩ := IsGauge.mul_eq_of_static (σ := 1) hover.2.2.2.2.2.2 hG.right hp.1
      (R := M) (t := t) (by simpa using hpM) fun t' ht' => hsta s hp.1 t t'
        ((show M ≤ t' by simpa using ht').trans (le_abs_self t'))
        (mul_nonneg (by linarith) (by simp at ht'; linarith)) ht
    have hz : f (s, t) = 0 := hf _ hp (by linarith)
    rw [frameInChart_eq, hmap, chartDeriv_self] at hval
    rw [← hz, ← (hframe _ hp).2]
    refine hval.trans ?_
    show ((F₀.frameβ w).restrictScalars ℝ).comp
      (TR.endRotation (shiftEnd k₂ (shiftEnd k₁ (F₀.angle w))) s) = _
    rw [shiftEnd_add, add_comm k₂]
    rfl
  · simp only at hpM
    have ht : M ≤ |t| := le_trans (by linarith) (neg_le_abs t)
    obtain ⟨hmap, hval⟩ := IsGauge.mul_eq_of_static (σ := -1) hover.2.2.2.2.2.1 hG.left hp.1
      (R := M) (t := t) (by simp; linarith) fun t' ht' => hsta s hp.1 t t'
        (le_trans (show M ≤ -t' by simpa using ht') (neg_le_abs t'))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by simp at ht'; linarith)) ht
    have hz : f (s, t) = 0 := hf _ hp (by linarith)
    rw [frameInChart_eq, hmap, chartDeriv_self] at hval
    rw [← hz, ← (hframe _ hp).2]
    exact hval

/-- **The gauge of a disc cut off late** after the last end of a rectangle. -/
theorem exists_discPiece (hF : F.ExtendsLocally) (k₁ : ℤ) :
    ∃ (k₂ : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (M : ℝ),
      IsGauge (shiftAngle F.acd.ac k₁) (stillRep (memberRep Φ (fun _ => J) f) R') v w k₂ G ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → G (s, t) = G (s, t')) ∧
      R' ≤ M ∧ ContDiffOn ℝ ∞ G strip ∧
      (∀ p ∈ strip, IsUnit (G p) ∧ G p * Gauge.mulI d = chartI Φ (p, f p) * G p) ∧
      (∀ t, GLUB.fibreDeriv Φ ((0, t), f (0, t)) * G (0, t) =
        (F.edgeFrame 3 (Φ ((0, t), f (0, t)))).restrictScalars ℝ) ∧
      (∀ t, GLUB.fibreDeriv Φ ((1, t), f (1, t)) * G (1, t) =
        (F.edgeFrame 0 (Φ ((1, t), f (1, t)))).restrictScalars ℝ) ∧
      (∀ p ∈ strip, M ≤ p.2 → GLUB.fibreDeriv Φ (p, 0) * G p =
        F.endFrames x y z w 3 * TR.endRotation (F.angles x y z w (k₁ + k₂) 3) p.1) ∧
      ∀ p ∈ strip, p.2 ≤ -M → GLUB.fibreDeriv Φ (p, 0) * G p =
        F.endFrames x y z v 3 * TR.endRotation (F.angles x y z v k₁ 3) p.1 := by
  obtain ⟨k₂, G, M, hG, hst, hM, hsm, hu, he₀, he₁, hend, hend'⟩ :=
    exists_toriPiece hc hL hr hf h₀ hR (F₀ := F.acd.ac) hF.2.1.2.2 k₁
  refine ⟨k₂, G, M, hG, hst, hM, hsm, hu, he₀, fun t => (he₁ t).trans ?_, hend, hend'⟩
  have hTa : Φ ((1, t), f (1, t)) ∈ Ta := (map_edge_mem hr t).1
  refine ContinuousLinearMap.ext fun u => ?_
  show F.acd.ac.frameα (Φ ((1, t), f (1, t))) u = F.abc.ab.frameα (Φ ((1, t), f (1, t))) u
  rw [F.acd.frame_α _ hTa, F.ac_eq, F.abc.frame_α _ hTa]

omit hc hL hr hf h₀ hR [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The structures of a path in a gauge of a representative. -/
theorem lead_gaugedRep (r : StripRep d X) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ × ℝ) :
    lead (gaugedRep r J G) P p = Ring.inverse (G p) * lead r P p * G p := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [lead, gaugedRep, StripRep.coframe, StripRep.frame, StripRep.map,
    ContinuousLinearMap.comp_apply, mul_apply_eq_comp]

omit hc hL hr hf h₀ hR [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The coefficient of a scaled path at a point is that of the scaled structure there. -/
theorem chartA_scaledPath_const (τ : ℝ) (a : ℝ × ℝ) (v : Fin d → ℂ) :
    GLUB.chartA Φ (Scaling.scaledPath (fun _ _ => τ) fun _ => J a.1) (a, v) =
      GLUB.chartA Φ (Scaling.scaledPath (fun _ _ => τ) J) (a, v) := by
  simp only [GLUB.chartA, GLUB.flatPath, Scaling.scaledPath]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr in
/-- **The fields in the gauge** of the chart family along the section are those of the operators of
the disc in the gauge. -/
theorem discPiece_fields {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : ℝ × ℝ}
    (hp : p ∈ interior strip) (τ : ℝ) :
    stripStructure strip Φ (fun q => G q.1) (fun a => J a.1) f (τ, p) =
        lead (gaugedRep (stillRep (memberRep Φ (fun _ => J) f) R') J G)
          (Scaling.scaledPath (fun _ _ => τ) J) p ∧
      stripTerm Φ (fun q => G q.1) (fun a => J a.1) f p =
        (gaugedRep (stillRep (memberRep Φ (fun _ => J) f) R') J G).potential p := by
  set r := stillRep (memberRep Φ (fun _ => J) f) R'
  obtain ⟨h₁, h₂, h₃, h₄⟩ := agreeAt_stillRep_memberRep hc hL hf h₀ hR (interior_subset hp)
  have hne : p ≠ (0, 0) := IsGluedChart.ne_of_mem_interior hp 0
  have hmem : triangleStrip ∈ 𝓝 p := mem_of_superset
    (inter_mem (isOpen_interior.mem_nhds hp) (isOpen_compl_singleton.mem_nhds hne))
    fun y hy => ⟨interior_subset hy.1, hy.2⟩
  have hstrip : strip ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
  have hlead : ∀ P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      lead r P p = GLUB.chartA Φ P (p, f p) := fun P => by
    rw [lead, h₁, h₂, h₃]
    rfl
  constructor
  · rw [stripStructure, if_pos (interior_subset hp)]
    refine Eq.trans ?_ (lead_gaugedRep (J := J) r G _ p).symm
    refine Eq.trans ?_ (congrArg (fun A => Ring.inverse (G p) * A * G p)
      (hlead (Scaling.scaledPath (fun _ _ => τ) J))).symm
    rw [scaledFrame]
    exact congrArg (fun A => Ring.inverse (G p) * A * G p) (chartA_scaledPath_const τ p (f p))
  · show _ = Ring.inverse (G p) * (fderivWithin ℝ G strip p (1, 0) +
      lead r J p * fderivWithin ℝ G strip p (0, 1) + r.potential p * G p)
    have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℝ × ℝ → V),
        fderivWithin ℝ g triangleStrip p = fderivWithin ℝ g strip p := fun g => by
      rw [fderivWithin_of_mem_nhds hmem, fderivWithin_of_mem_nhds hstrip]
    rw [hlead J, h₄, potential_memberRep]
    simp only [stripTerm, frameTerm, sectionTerm, hd]
    rfl

end FloerTheory.RectangleSigns

end
