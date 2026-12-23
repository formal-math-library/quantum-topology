/-
Solutions near the first connection on the cylinder are regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverEndomorphism
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverPull
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverStart
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CoverLine
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.FormEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SignedCokernel

/-!
# Solutions near the first connection are regular

The product of the plane and a covering of the curve of genus two covers the cylinder, such that the
translation by `i` belongs to a half turn.  For an anti-self-dual connection which approaches the
first connection at both ends, no twisted self-dual form perpendicular to the Kähler form solves the
adjoint equation and grows slowly.

The quotient of such a form by a twisted holomorphic form has square one.  So it has eigenlines on
the lines of the covering, with sections which are unique.  Their limits are holomorphic functions
on the covering, and the translation changes their signs, which is impossible.

## Main results

* `FurtherProofs.PropertyP.IsCoverField.eq_zero`: the forms on the covering.
* `FurtherProofs.PropertyP.eq_zero_of_norm_sub_curveStart_le`: the forms on the cylinder.
* `FurtherProofs.PropertyP.eq_zero_of_norm_sub_signedTransform_le`: the same near the transforms
  of the first connection.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {a : Fin 2 → ℤˣ}

/-- **The cokernel on the covering vanishes.** -/
theorem IsCoverField.eq_zero {hn : IsStableFrame 𝓘(ℝ, ℂ) n u}
    {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]} {w : ℂ × curveRoots.Cover → FormSpace}
    (h : IsCoverField hn a A w) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (ha : a ≠ 1) {K δ : ℝ} (hA : HasFlatEnds n u a K δ A) (hδ : 0 < δ) {C b : ℝ}
    (hb : b < Real.pi) (hC : ∀ z, ‖w z‖ ≤ C * Real.exp (b * |z.1.re|)) : w = 0 := by
  by_contra hw
  obtain ⟨l, σ, κ, ε, hε, hal, hE⟩ := h.exists_ends hu ha hA hδ hw hb hC
  exact ha (h.isCoverLineField hu hA hδ hε hal hE).eq_one

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction (Fin 2 → ℤˣ) M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {P : ℂ × curveRoots.Cover → M} {s : M → ℍ[ℝ]}

/-- **Solutions near the first connection are regular**: the solutions of the adjoint equation
which grow slowly vanish. -/
theorem eq_zero_of_norm_sub_curveStart_le (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hP : IsStripCover a (coverFrame n u) e τ P) (ha : a ≠ 1) (he : IsLocalFrameOn I E ∞ e univ)
    (hsP : ∀ z, s (P z) = normalField n (curveRoots.proj z.2)) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I pairTwist A) (hF : ∀ j x, selfDualCurvature he A j x = 0) {K m : ℝ}
    (hm : 0 < m) (hK : ∀ x, ‖toForm (A - curveStart hP) x‖ ≤ K * Real.exp (-(m * |τ x|)))
    {w : M → FormSpace} (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : IsCarried (twistForm pairTwist) imaginaryForms w)
    (hD : ∀ x, deformationAdjointAt he A w x = 0) (hw0 : ∀ x, w x 0 = 0)
    (hw1 : ∀ x, formLeft (s x) (w x) 0 = 0) {C b : ℝ} (hb : b < Real.pi)
    (hC : ∀ x, ‖w x‖ ≤ C * Real.exp (b * |τ x|)) : w = 0 := by
  obtain ⟨K', hK'⟩ := exists_hasFlatEnds hn hP hm.le hK
  have h1 := (isCoverField_comp hn hP he hsP hA hF hw hwc hD hw0 hw1).eq_zero hu ha hK' hm hb
    fun z => (hC (P z)).trans_eq (by rw [hP.height])
  funext x
  obtain ⟨z, -, rfl⟩ := hP.exists_eq x
  exact congrFun h1 z

/-- **Solutions near the transforms of the first connection are regular** as well. -/
theorem eq_zero_of_norm_sub_signedTransform_le [BoundarylessManifold I M]
    [SigmaCompactSpace M] [T2Space M]
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hP : IsStripCover a (coverFrame n u) e τ P) (ha : a ≠ 1) (he : IsLocalFrameOn I E ∞ e univ)
    (hsP : ∀ z, s (P z) = normalField n (curveRoots.proj z.2)) (ht : IsTwist e pairTwist)
    {v : M → ℍ[ℝ]} (hv : IsSignedField I pairTwist univ v) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I pairTwist A) (hF : ∀ j x, selfDualCurvature he A j x = 0) {K m : ℝ}
    (hm : 0 < m) (hK : ∀ x, ‖toForm (A - signedTransform e v (curveStart hP)) x‖ ≤
      K * Real.exp (-(m * |τ x|))) {w : M → FormSpace} (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : IsCarried (twistForm pairTwist) imaginaryForms w)
    (hD : ∀ x, deformationAdjointAt he A w x = 0) (hw0 : ∀ x, w x 0 = 0)
    (hw1 : ∀ x, formLeft (s x) (w x) 0 = 0) {C b : ℝ} (hb : b < Real.pi)
    (hC : ∀ x, ‖w x‖ ≤ C * Real.exp (b * |τ x|)) : w = 0 := by
  set B := signedTransform e (fun x => (v x)⁻¹) A
  have hBA : signedTransform e v B = A := by
    simpa only [inv_inv] using hv.inv.signedTransform_inv (e := e) A
  have hB : IsConnection I pairTwist B := hv.inv.isConnection ht he hA
  have hd := hv.isDoubleGauge (e := e) B
  rw [hBA] at hd
  have hd' := hd.isTwistedField fun g => norm_ne_zero_iff.1 (by simp [norm_pairTwist])
  have h1 := eq_zero_of_norm_sub_curveStart_le hn hu hP ha he hsP hB (fun j x => by
      rw [hv.inv.selfDualCurvature_signedTransform he fun i => (hA i).1, hF, mul_zero, zero_mul])
    hm (fun x => by
      rw [← hv.norm_toForm_signedTransform_sub (e := e), hBA]
      exact hK x) (hd.contMDiff_twistForm.clm_apply hw)
    ⟨fun x => hd'.mem x _ (hwc.mem x), fun g x => by rw [hwc.smul, hd'.smul]⟩ (fun x => by
      rw [hd.deformationAdjointAt_twistForm (fun k => (hB k).2.1 x) (fun k => (hA k).2.1 x)
        ((hw x).mdifferentiableAt (by simp)), hD, map_zero])
    (fun x => by rw [twistForm_apply, hw0, mul_zero, zero_mul])
    (fun x => by rw [twistForm, ← mapForm_formLeft, mapForm_apply, hw1, map_zero]) hb
    fun x => (norm_twistForm_apply (hv.norm_eq_one x) _).trans_le (hC x)
  refine funext fun x => norm_eq_zero.1 ?_
  rw [← norm_twistForm_apply (hv.norm_eq_one x), congrFun h1 x, Pi.zero_apply, norm_zero]

end FurtherProofs.PropertyP
