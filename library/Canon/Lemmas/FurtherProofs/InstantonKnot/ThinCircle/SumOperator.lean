/-
The index of the linearised equation if one side of the manifold is that of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.ClosedSides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Conjugated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumTerm

/-!
# The index if one side is that of a cylinder

Four manifolds with bundles consist of the same parts.  Two of them are closed, and the third one
is a cylinder with a constant critical connection which is non-degenerate.  The linearised equation
over the cylinder is an isomorphism, so the index over the first manifold and the second one is that
over the fourth one.

## Main result

* `FurtherProofs.InstantonKnot.IsBundlePasting.index_sliceDeriv_add_index`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : SliceDatum (𝓡 3)} {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Invertible operators have the index zero. -/
private theorem isFredholm_of_isInvertible {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : X →L[ℝ] Y} (h : u.IsInvertible) :
    u.IsFredholm ∧ u.toLinearMap.index = 0 := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨FloerAnalysis.isFredholm_equiv e, LinearEquiv.index_eq_zero (e := e.toLinearEquiv)⟩

/-- **The linearised equation on the cylinder** at a constant connection. -/
private theorem exists_cylinderTerm (hN : N.term.IsRegular) (hB : N.term.IsCritical B)
    {F' : QuaternionBundle N.frame.cylinder}
    (hs : ∀ a : ℝ × N.Slice → FormSpace, F'.forms.IsSmooth a ↔ N.bundle.cylinder.forms.IsSmooth a)
    (hd : ∀ a : ℝ × N.Slice → FormSpace, N.bundle.cylinder.forms.IsSmooth a → ∀ i q,
      F'.forms.deriv i a q = (N.bundle.cylinder.recentre
        hB.1.path.isConnection_pathForm.1).forms.deriv i a q) {C₀ : ℝ≥0}
    (hC₀ : N.bundle.cylinder.imaginaryForms.IsEmbedded C₀) :
    ∃ C : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume →L[ℝ]
        Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume,
      (F'.imaginaryForms.diracOperator imaginarySymbol C).IsFredholm ∧
      (F'.imaginaryForms.diracOperator imaginarySymbol C).toLinearMap.index = 0 ∧
      ∀ (J : F'.imaginaryForms.jets) (w : ℝ × N.Slice → ImaginaryForm 4),
        F'.imaginaryForms.IsJet J.1 w →
          ∀ᵐ q ∂N.frame.cylinder.volume, toForm (C (F'.imaginaryForms.jetValue J) q) =
              N.perturbation.deriv (pathForm fun _ => B) (fun q => toForm (w q)) q := by
  have h0 (q : ℝ × N.Slice) (a : FormSpace) : twistForm (fun _ => 1) q a = a :=
    PiLp.ext fun i => by simp [PropertyP.twistForm_apply]
  have hf := SliceDatum.isField_constant hB.1
  have h1 := isFredholm_of_isInvertible (SliceDatum.isInvertible_sliceDeriv hB.1 (hN _ hB) hf.1 hf.2
    (fun _ => rfl) hC₀)
  have h2 := N.perturbation.exists_diracOperator (F' := F') hf.1 (v := fun _ => 1)
    (fun _ => norm_one) (fun a => by simpa only [h0] using hs a)
    (fun a ha i q => by simpa only [h0] using hd a ha i q) stronglyMeasurable_const hf.2 hC₀
  obtain ⟨C, hC, hCv⟩ := h2
  have h3 := hC h1.1
  refine ⟨C, h3.1, h3.2.trans h1.2, fun J w hJ => ?_⟩
  have h4 := hCv J w hJ
  obtain ⟨a, -, haw, h5⟩ := h4
  have h6 : a = fun q => toForm (w q) := funext fun q => ((haw q).trans (h0 q _)).symm
  subst h6
  exact h5.mono fun q hq => hq.2.trans (h0 q _)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Z]
  [IsManifold (𝓡 4) ∞ Z] [T2Space Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {T₂ : MetricFrame (𝓡 4) Z 4} {F₂ : QuaternionBundle T₂}
  {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [IsManifold (𝓡 4) ∞ L] [T2Space L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
  {T₄ : MetricFrame (𝓡 4) L 4} {F₄ : QuaternionBundle T₄}
  {h₁ : M → ℝ} {h₂ : Z → ℝ} {h₃ : ℝ × N.Slice → ℝ} {h₄ : L → ℝ}
  {lower₁₃ : OpenPartialHomeomorph M (ℝ × N.Slice)} {lower₂₄ : OpenPartialHomeomorph Z L}
  {upper₁₄ : OpenPartialHomeomorph M L} {upper₂₃ : OpenPartialHomeomorph Z (ℝ × N.Slice)}
  {F F₁ : QuaternionBundle T} {A : M → FormSpace} {v : M → ℍ[ℝ]}

/-- **The index of the linearised equation** -/
theorem IsBundlePasting.index_sliceDeriv_add_index (hB : N.term.IsCritical B)
    (Q : IsBundlePasting F₁.toMetricBundle F₂.toMetricBundle
      (N.bundle.recentre hB.1.1).cylinder.toMetricBundle F₄.toMetricBundle
      h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃)
    (hN : N.term.IsRegular)
    (hA : F.IsConnection A) (hv : ∀ x, ‖v x‖ = 1)
    (hs : ∀ a : M → FormSpace,
      F₁.forms.IsSmooth (fun x => twistForm v x (a x)) ↔ F.forms.IsSmooth a)
    (hd : ∀ a : M → FormSpace, F.forms.IsSmooth a → ∀ i x, F₁.forms.deriv i
      (fun y => twistForm v y (a y)) x = twistForm v x ((F.recentre hA.1).forms.deriv i a x))
    (hm : StronglyMeasurable v) (P : Perturbation F) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (hf : (P.sliceDeriv hA hb hC 0).IsFredholm)
    (hP : ∃ K, IsCompact K ∧ ∀ (a : M → FormSpace) (b : ℝ × N.Slice → FormSpace),
      F.IsConnection a → N.bundle.cylinder.IsConnection b → (∀ x ∈ K, a x = 0) →
        (∀ q, b q = neckLeft (h₃ q) • twistForm v (lower₁₃.symm q) (a (lower₁₃.symm q))) →
        ∀ q, (q ∈ lower₁₃.target → P.majorant.toFun (fun y => ‖a y‖ₑ) (lower₁₃.symm q) ≠ ⊤) →
          N.perturbation.deriv (pathForm fun _ => B) b q =
            neckLeft (h₃ q) • twistForm v (lower₁₃.symm q) (P.deriv A a (lower₁₃.symm q))) :
    (P.sliceDeriv hA hb hC 0).toLinearMap.index +
      (F₂.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index =
        (F₄.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index := by
  have h0 {x : M} {a : FormSpace} {w : ImaginaryForm 4} (h : toForm w = twistForm v x a)
      (hw : w = 0) : a = 0 := by
    rw [hw, map_zero] at h
    rw [← PropertyP.twistForm_inv_twistForm (u := v)
      (fun x => norm_ne_zero_iff.1 ((hv x).trans_ne one_ne_zero)) x a, ← h, map_zero]
  obtain ⟨C₁, hC₁, hC₁v⟩ := P.exists_diracOperator hA hv hs hd hm hb hC
  have h1 := hC₁ hf
  have h2 := N.frame.exists_isSobolevPiece_cylinder
  obtain ⟨C₀, hC₀⟩ := h2
  have h3 := exists_cylinderTerm hN hB (F' := (N.bundle.recentre hB.1.1).cylinder) (fun _ => .rfl)
    (fun a ha i q => ((isIdentification_cylinder_recentre hB.1).forms.deriv_comp (mem_univ q)
      (ha.isDiffAt q) i).symm) (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀)
  obtain ⟨C₃, hC₃, hC₃i, hC₃v⟩ := h3
  have h4 : IsBundlePasting F₁.imaginaryForms F₂.imaginaryForms 
      (N.bundle.recentre hB.1.1).cylinder.imaginaryForms F₄.imaginaryForms
      h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃ :=
    { Q with
      isIdentification₁₃ := Q.isIdentification₁₃.forms.restrict _ _
      isIdentification₂₄ := Q.isIdentification₂₄.forms.restrict _ _
      isIdentification₁₄ := Q.isIdentification₁₄.forms.restrict _ _
      isIdentification₂₃ := Q.isIdentification₂₃.forms.restrict _ _ }
  have h5 := h4.index_add_index_of_compactSpace (γ := imaginarySymbol) (C₁ := C₁) (C₃ := C₃)
    ?_ ?_ h1.1 ?_ hC₃ ?_
  · exact (congrArg (· + _) h1.2).symm.trans (h5.trans ((congrArg (· + _) hC₃i).trans (zero_add _)))
  · intro K hK
    obtain ⟨K', hK', hPK⟩ := P.exists_isCompact_deriv_eq_zero hK
    refine ⟨K', hK', fun J w hJ hw => ?_⟩
    obtain ⟨a, ha, haw, h6⟩ := hC₁v J w hJ
    filter_upwards [h6] with x hx hxK
    refine toForm.injective ?_
    rw [hx.2, hPK A a hA ha (fun y hy => h0 (haw y) (hw y hy)) x hxK, map_zero, map_zero]
  · intro δ s
    obtain ⟨K, hK, hPK⟩ := hP
    refine ⟨K, hK, fun J w hJ hw => ?_⟩
    obtain ⟨a, ha, haw, h6⟩ := hC₁v J w hJ
    have h7 := s.isJet_cutJets h4.isIdentification₁₃.symm hJ
    have h8 := hC₃v _ _ h7
    refine (congrArg C₃ (s.jetValue_cutJets h4.isIdentification₁₃.symm J).symm).trans (Lp.ext ?_)
    filter_upwards [h8, s.coeFn_cutLp (C₁ (F₁.imaginaryForms.jetValue J)),
      s.toIsIdentification.ae_comp h6] with q h9 h10 h11
    refine toForm.injective ?_
    have h12 := QuaternionBundle.isConnection_toForm h7.isSmooth
    refine (h9.trans (hPK a _ ha h12 (fun x hx => h0 (haw x) (hw x hx))
      (fun q => ?_) q fun hq => (h11 hq).1)).trans (Eq.trans ?_ (congrArg toForm h10).symm)
    · rw [← haw]
      exact map_smul toForm _ _
    · refine Eq.trans ?_ (map_smul toForm _ _).symm
      by_cases hq : q ∈ lower₁₃.target
      · exact congrArg (_ • ·) (h11 hq).2.symm
      · have h13 : neckLeft (h₃ q) = 0 := s.eq_zero hq
        exact (congrArg (· • _) h13).trans ((zero_smul ℝ _).trans
          ((congrArg (· • _) h13).trans (zero_smul ℝ _)).symm)
  · exact (QuaternionBundle.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
      isDiracSymbol_imaginarySymbol 0).1
  · exact (QuaternionBundle.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
      isDiracSymbol_imaginarySymbol 0).1

end FurtherProofs.InstantonKnot
