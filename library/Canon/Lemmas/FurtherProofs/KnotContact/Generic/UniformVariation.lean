/-
The coefficients of the varied equation are uniformly smooth.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformTerms
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFields

/-!
# The coefficients of the varied equation

The equation of the maps near a given one, for the almost complex structures of a family, is affine
in the derivatives of the section.  Where the covector has a size near one its coefficients have
uniformly bounded derivatives, in the point, the derivatives of the given map, the complex structure
of the domain and the section, for all structures and at all scales.

## Main definition

* `KnotContact.variedTerms N J' J W`: the coefficients.

## Main results

* `KnotContact.variedEquation_eq`: the equation.
* `KnotContact.IsVariedFamily.hasUniformDerivBounds`: bounds for the fields of a family.
* `KnotContact.IsRetraction.exists_hasUniformDerivBounds_variedTerms`: bounds for the coefficients.
-/

open Set Metric Topology
open scoped ContDiff
open FloerAnalysis (HasUniformDerivBounds)

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily fibreScaling relDist)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J' J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase}

/-- The fields of a varied family have uniform bounds at all scales. -/
theorem IsVariedFamily.hasUniformDerivBounds (h : IsVariedFamily J W μ) (r : ℝ) :
    HasUniformDerivBounds ⊤ (fun a : closedBall (0 : Parameters) r × Ioi (0 : ℝ) =>
      rescale a.2 (W + combine μ a.1)) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
  have h1 (k : ℕ) := exists_forall_norm_iteratedFDerivWithin_tsum_le
    (μ := fun (c : Ioi (0 : ℝ)) (i : ℕ) => rescale c (μ i))
    (h.bound.comp_index fun a : Ioi (0 : ℝ) × ℕ => (some a.2, a.1)) isOpen_shell k
  have h2 : HasUniformDerivBounds ⊤ (fun a : closedBall (0 : Parameters) r × Ioi (0 : ℝ) =>
      rescale a.2 (combine μ a.1)) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
    refine .congr (f := fun a x => ∑' i, (a.1 : Parameters) i • rescale a.2 (μ i) x)
      ⟨fun a => ?_, fun k _ => ?_⟩ fun a x _ => rescale_combine (ne_of_gt a.2.2) _ x
    · obtain ⟨C, hC⟩ := h1 0
      exact (hC a.2 a.1).1
    · obtain ⟨C, hC⟩ := h1 k
      exact ⟨|C| * r, fun a x hx => ((hC a.2 a.1).2 x hx).trans (mul_le_mul (le_abs_self C)
        (mem_closedBall_zero_iff.1 a.1.2) (norm_nonneg _) (abs_nonneg C))⟩
  refine ((h.bound.comp_index fun a => (none, a.2)).add h2 isOpen_shell.uniqueDiffOn).congr
    fun a x _ => ?_
  simp only [rescale, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    Option.elim_none]

/-- The coefficients of the partial derivatives of the section in the varied equation, and the term
without them. -/
def variedTerms (N : Phase → Phase) (J' J W : Phase → Phase →L[ℝ] Phase)
    (a : (Phase × Phase × Phase) × ℂ × Vec) : (Vec →L[ℝ] Vec) × (Vec →L[ℝ] Vec) × Vec :=
  let E := fderiv ℝ (nearby N J' a.1.1) a.2.2
  let D := fderiv ℝ (fun y => nearby N J' y a.2.2) a.1.1
  let y := nearby N J' a.1.1 a.2.2
  let P := ContinuousLinearMap.id ℝ Phase - W y
  let Q := a.2.1.re • P + a.2.1.im • (ContinuousLinearMap.id ℝ Phase + W y).comp (J y)
  (E.inverse.comp (P.comp E), E.inverse.comp (Q.comp E), E.inverse (P (D a.1.2.1) + Q (D a.1.2.2)))

/-- The equation is affine in the derivatives of the section. -/
theorem variedEquation_eq (x X Y : Phase) (τ : ℂ) (v V V' : Vec) :
    variedEquation N J' J W x X Y τ v V V' = (variedTerms N J' J W ((x, X, Y), τ, v)).1 V +
      (variedTerms N J' J W ((x, X, Y), τ, v)).2.1 V' +
        (variedTerms N J' J W ((x, X, Y), τ, v)).2.2 := by
  simp only [variedEquation, variedTerms, nearbyVelocity, ContinuousLinearMap.comp_apply, ← map_add]
  congr 1
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_add, map_sub, map_smul]
  module

/-- The arguments near which the coefficients are uniformly smooth. -/
def variedDomain (R ρ : ℝ) : Set ((Phase × Phase × Phase) × ℂ × Vec) :=
  (shell (3 / 4) (4 / 3) R ×ˢ ball 0 R ×ˢ ball 0 R) ×ˢ ball 0 R ×ˢ ball 0 ρ

theorem isOpen_variedDomain (R ρ : ℝ) : IsOpen (variedDomain R ρ) :=
  ((isOpen_shell _ _ _).prod (isOpen_ball.prod isOpen_ball)).prod (isOpen_ball.prod isOpen_ball)

/-- **The coefficients are uniformly smooth** where the covector has a size near one. -/
theorem IsRetraction.exists_hasUniformDerivBounds_variedTerms (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (R : ℝ) :
    ∃ ρ > 0, ∀ {ι : Type*} (T : ι → 𝒯) (W : ι → Phase → Phase →L[ℝ] Phase),
      HasUniformDerivBounds ⊤ W {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} →
      HasUniformDerivBounds ⊤ (fun i => variedTerms N (T i).1.acs J (W i)) (variedDomain R ρ) := by
  obtain ⟨ρ, hρ, M, h⟩ := hN.exists_domain h𝒯 R
  refine ⟨ρ, hρ, fun {ι} T W hW => ?_⟩
  have hD : UniqueDiffOn ℝ (variedDomain R ρ) := (isOpen_variedDomain R ρ).uniqueDiffOn
  have hU : UniqueDiffOn ℝ (shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ) :=
    ((isOpen_shell _ _ _).prod isOpen_ball).uniqueDiffOn
  have hb : Bornology.IsBounded (variedDomain R ρ) := ((isBounded_shell _ _ _).prod
    (isBounded_ball.prod isBounded_ball)).prod (isBounded_ball.prod isBounded_ball)
  have hL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A : (Phase × Phase × Phase) × ℂ × Vec →L[ℝ] F) :
      HasUniformDerivBounds ⊤ (fun _ : ι => (A : _ → F)) (variedDomain R ρ) := .of_clm A hb hD
  have h' : ∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R, ∀ v ∈ ball (0 : Vec) ρ,
      x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1) := fun T hT x hx v hv =>
    (h T hT x hx v hv).1
  have hsh : ∀ a ∈ variedDomain R ρ, a.1.1 ∈ shell (1 / 3) 3 R := fun a ha =>
    ⟨by linarith [ha.1.1.1], by linarith [ha.1.1.2.1], ha.1.1.2.2⟩
  have hp := hL (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hm : MapsTo (fun a : (Phase × Phase × Phase) × ℂ × Vec => (a.1.1, a.2.2))
      (variedDomain R ρ) (shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ) := fun a ha =>
    ⟨hsh a ha, ha.2.2⟩
  have h1 := ((hN.hasUniformDerivBounds_fderiv_nearby h𝒯 h').comp_index T).comp hp hU hD
    fun _ => hm
  have h2 := ((hN.hasUniformDerivBounds_nearby h𝒯 h').comp_index T).comp hp hU hD fun _ => hm
  have hy (i : ι) : ∀ a ∈ variedDomain R ρ, relDist (nearby N (T i).1.acs a.1.1 a.2.2) a.1.1 ≤
      1 / 12 := fun a ha => (h _ (T i).2 _ (hsh a ha) _ ha.2.2).2.1
  have hJy := (HasUniformDerivBounds.of_contDiffOn_isCompact (ι := ι) (n := ⊤)
    (s := shell (1 / 4) 4 (R + 1)) hJ isOpen_fibre_ne_zero.uniqueDiffOn
      (isCompact_shell (1 / 4) 4 (R + 1)) (fun x hx => norm_pos_iff.1 (lt_of_lt_of_le (by norm_num)
        hx.1)) (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) (isOpen_shell _ _ _).uniqueDiffOn).comp
          h2 (isOpen_shell _ _ _).uniqueDiffOn hD fun i a ha =>
            mem_shell_of_relDist_le (hsh a ha) (hy i a ha)
  have hWy := hW.comp h2 IsVariedFamily.isOpen_shell.uniqueDiffOn hD fun i a ha => by
    have h3 : ‖(nearby N (T i).1.acs a.1.1 a.2.2).2 - a.1.1.2‖ ≤ ‖a.1.1.2‖ * (1 / 12) := by
      rw [← inv_mul_le_iff₀ (by linarith [ha.1.1.1])]
      exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hy i a ha)
    have h4 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans h3)
    have h5 : 1 / 2 < ‖(nearby N (T i).1.acs a.1.1 a.2.2).2‖ ∧
        ‖(nearby N (T i).1.acs a.1.1 a.2.2).2‖ < 2 :=
      ⟨by linarith [ha.1.1.1], by linarith [ha.1.1.2.1]⟩
    exact h5
  have hE := h1.clm_comp (ContinuousLinearMap.fst ℝ (Vec →L[ℝ] Phase) (Phase →L[ℝ] Phase)) hD
  have hDx := h1.clm_comp (ContinuousLinearMap.snd ℝ (Vec →L[ℝ] Phase) (Phase →L[ℝ] Phase)) hD
  have hI := hE.inverse hD (c := (max M 1)⁻¹) (by positivity) fun i a ha => by
    have h3 := (h _ (T i).2 _ (hsh a ha) _ ha.2.2).2.2
    refine ⟨isInvertible_of_forall_eq_zero fun u hu => ?_, fun u => ?_⟩
    · have h4 : fderiv ℝ (nearby N (T i).1.acs a.1.1) a.2.2 u = 0 := hu
      simpa [h4] using h3 u
    · rw [inv_mul_le_iff₀ (by positivity)]
      exact (h3 u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hid : HasUniformDerivBounds ⊤ (fun (_ : ι) (_ : (Phase × Phase × Phase) × ℂ × Vec) =>
    ContinuousLinearMap.id ℝ Phase) (variedDomain R ρ) := .of_const fun _ => le_rfl
  have hP := hid.sub hWy hD
  have hre := hL (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ Vec).comp
    (ContinuousLinearMap.snd ℝ (Phase × Phase × Phase) (ℂ × Vec))))
  have him := hL (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ Vec).comp
    (ContinuousLinearMap.snd ℝ (Phase × Phase × Phase) (ℂ × Vec))))
  have hQ := (hre.bilinear hP (ContinuousLinearMap.lsmul ℝ ℝ) hD).add (him.bilinear
    ((hid.add hWy hD).bilinear hJy (ContinuousLinearMap.compL ℝ Phase Phase Phase) hD)
      (ContinuousLinearMap.lsmul ℝ ℝ) hD) hD
  have hX := hL ((ContinuousLinearMap.fst ℝ Phase Phase).comp ((ContinuousLinearMap.snd ℝ Phase
    (Phase × Phase)).comp (ContinuousLinearMap.fst ℝ (Phase × Phase × Phase) (ℂ × Vec))))
  have hY := hL ((ContinuousLinearMap.snd ℝ Phase Phase).comp ((ContinuousLinearMap.snd ℝ Phase
    (Phase × Phase)).comp (ContinuousLinearMap.fst ℝ (Phase × Phase × Phase) (ℂ × Vec))))
  have hcomp {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
      {A : ι → (Phase × Phase × Phase) × ℂ × Vec → G →L[ℝ] H}
      {B : ι → (Phase × Phase × Phase) × ℂ × Vec → F →L[ℝ] G}
      (hA : HasUniformDerivBounds ⊤ A (variedDomain R ρ))
      (hB : HasUniformDerivBounds ⊤ B (variedDomain R ρ)) :
      HasUniformDerivBounds ⊤ (fun i a => (A i a).comp (B i a)) (variedDomain R ρ) :=
    hA.bilinear hB (ContinuousLinearMap.compL ℝ F G H) hD
  exact (hcomp hI (hcomp hP hE)).prodMk ((hcomp hI (hcomp hQ hE)).prodMk (hI.clm_apply
    ((hP.clm_apply (hDx.clm_apply hX hD) hD).add (hQ.clm_apply (hDx.clm_apply hY hD) hD) hD) hD)
      hD) hD

end KnotContact

end
