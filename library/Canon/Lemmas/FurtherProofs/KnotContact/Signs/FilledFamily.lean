/-
Families of problems with pieces put in at moving scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Filled
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus

/-!
# Families of filled problems

When the pieces that are put in at the punctures of a problem belong to families, and the scale
moves, the problems with these pieces are a family.

## Main results

* `KnotContact.DiscProblem.exists_filledFamily`: the family.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Equations that read values off the punctures. -/
theorem discForms_subset {k : ℕ} (x : Fin k → ℝ) :
    discForms x ⊆ discForms (Fin.elim0 : Fin 0 → ℝ) :=
  Submodule.span_mono fun _ ⟨z, hz, ℓ, h⟩ => ⟨z, ⟨hz.1, fun i => i.elim0⟩, ℓ, h⟩

/-- Forms at moving points of the half plane. -/
theorem IsContinuousForm.comp_insertedPoint {q : ℝ → (ℂ → Vec) → ℝ} (hq : IsContinuousForm q)
    (x : ℝ) {e : ℝ → ℝ} (he : Continuous e) :
    IsContinuousForm fun t ξ => q t fun ζ => ξ (insertedPoint x (e t) ζ) := by
  obtain ⟨N, z, l, h₁, h₂⟩ := hq
  refine ⟨N, fun k t => insertedPoint x (e t) (z k t), l, fun k =>
    ⟨?_, (h₁ k).2.1, fun t => insertedPoint_mem ((h₁ k).2.2 t)⟩, fun t ξ => h₂ t _⟩
  have := (h₁ k).1
  simp only [insertedPoint]
  fun_prop

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator} {C : Fin P.arity → EndOperator} {r : Vec} {n : ℕ}
  {Q : Fin n → (ℂ → Vec) → ℝ}

section

variable (Z : Fin P.arity → EndProblem) (ε : ℝ)

theorem filled_image_left (j : Fin P.unknowns) :
    (P.filled top Q Z ε).image (Fin.castAdd _ j) = P.image j := by
  simp only [filled, Fin.append_left]

theorem filled_image_right (j : Fin (∑ i, (Z i).unknowns)) :
    (P.filled top Q Z ε).image (Fin.natAdd _ j) = fun z => (ε ^ 2)⁻¹ •
      (Z (finSigmaFinEquiv.symm j).1).image (finSigmaFinEquiv.symm j).2
        (insertedCoord (P.puncture (finSigmaFinEquiv.symm j).1) ε z) := by
  simp only [filled, Fin.append_right]

theorem filled_form_left (i : Fin n) : (P.filled top Q Z ε).form (Fin.castAdd _ i) = Q i := by
  simp only [filled, Fin.append_left]

theorem filled_form_right (j : Fin (∑ i, (Z i).equations)) :
    (P.filled top Q Z ε).form (Fin.natAdd _ j) = fun ξ =>
      (Z (finSigmaFinEquiv.symm j).1).form (finSigmaFinEquiv.symm j).2 fun ζ =>
        ξ (insertedPoint (P.puncture (finSigmaFinEquiv.symm j).1) ε ζ) := by
  simp only [filled, Fin.append_right]

end

/-- **Families of filled problems.** -/
theorem exists_filledFamily (hends : P.HasEnds top C)
    (hB : ContDiffOn ℝ ∞ P.potential (puncturedHalf P.puncture))
    (hi : ∀ j, P.image j ∈ discTargets P.puncture) (htop : top.IsFramed r)
    (hQ : ∀ i, Q i ∈ discForms P.puncture) (Z : ∀ i, EndFamily (C i)) {e : ℝ → ℝ}
    (he : ContDiff ℝ ∞ e) {ε : ℝ} (hε : 0 < ε) (hle : ∀ t, ε ≤ e t)
    (hsep : ∀ t, IsApart P.puncture (fun _ => e t) (e t))
    (hreal : ∀ t s, LinearIndependent ℂ fun i =>
      (P.filled top Q (fun i => (Z i).at t) (e t)).frame s (Pi.single i 1)) :
    ∃ Y : EndFamily top, ∀ t, Y.at t = P.filled top Q (fun i => (Z i).at t) (e t) := by
  obtain ⟨η, hη, h0⟩ := hends.image_eq_zero
  have hpos t : 0 < e t := hε.trans_le (hle t)
  let ρ (i : Fin P.arity) : ℝ := |P.puncture i| + |(Z i).radius|
  have hρ i : 0 ≤ ρ i := by positivity
  have hρ' : 0 ≤ ∑ i, ρ i := Finset.sum_nonneg fun i _ => hρ i
  refine ⟨{
    unknowns := P.unknowns + ∑ i, (Z i).unknowns
    equations := n + ∑ i, (Z i).equations
    frame t := (P.filled top Q (fun i => (Z i).at t) (e t)).frame
    potential t := (P.filled top Q (fun i => (Z i).at t) (e t)).potential
    image t := (P.filled top Q (fun i => (Z i).at t) (e t)).image
    form t := (P.filled top Q (fun i => (Z i).at t) (e t)).form
    radius := ε⁻¹ + η⁻¹ + ∑ i, ρ i
    contDiff_frame := contDiff_cappedFrame he hsep hpos hends.contDiffOn_frame htop.1
    totallyReal := hreal
    contDiffOn_potential := contDiffOn_cappedPotential he hsep hpos hB htop.2.2.1
    continuousOn_image := fun j => ?_
    isContinuousForm := fun i => ?_
    frame_far := fun t s hs => ?_
    potential_far := fun t z _ hz => ?_
    image_far := fun t j z hz h => ?_ }, fun t => rfl⟩
  · induction j using Fin.addCases with
    | left j =>
      have h1 : ContinuousOn (P.image j) upperHalf :=
        puncturedHalf_elim0 ▸ (hends.image_mem (hi j)).2.1.continuousOn
      exact (h1.comp (s := univ ×ˢ upperHalf) continuousOn_snd fun y hy => hy.2).congr fun y _ =>
        congrFun (filled_image_left (fun i => (Z i).at y.1) (e y.1) j) y.2
    | right j =>
      have h1 : Continuous fun y : ℝ × ℂ => (e y.1 ^ 2)⁻¹ := ((he.continuous.comp
        continuous_fst).pow 2).inv₀ fun y => pow_ne_zero 2 (hpos y.1).ne'
      let x := finSigmaFinEquiv.symm j
      exact (h1.continuousOn.smul (((Z x.1).continuousOn_image x.2).comp (s := univ ×ˢ upperHalf)
        (continuous_fst.prodMk (h1.smul (continuous_snd.sub (continuous_const
          (y := (P.puncture x.1 : ℂ)))))).continuousOn
          fun y hy => ⟨mem_univ _, insertedCoord_mem hy.2⟩)).congr fun y _ =>
            congrFun (filled_image_right (fun i => (Z i).at y.1) (e y.1) j) y.2
  · induction i using Fin.addCases with
    | left i =>
      convert isContinuousForm_const (discForms_subset _ (hQ i)) using 2 with t
      exact filled_form_left (fun i => (Z i).at t) (e t) i
    | right i =>
      let x := finSigmaFinEquiv.symm i
      convert ((Z x.1).isContinuousForm x.2).comp_insertedPoint (P.puncture x.1) he.continuous
        using 2 with t
      exact filled_form_right (fun i => (Z i).at t) (e t) i
  · refine (congrFun (cappedFrame_eq_patched _ _) s).trans ((hsep t).patched_eq_top ?_)
    have h1 : ε⁻¹ ≤ ‖s‖ := by
      rw [Real.norm_eq_abs]
      linarith [inv_pos.2 hη]
    exact (inv_mul_cancel₀ hε.ne').symm.trans_le (mul_le_mul h1 (hle t) hε.le (norm_nonneg _))
  · refine (congrFun (cappedPotential_eq_patched _ _) z).trans ((hsep t).ofReal.patched_eq_top ?_)
    have h1 : ε⁻¹ ≤ ‖z‖ := by linarith [inv_pos.2 hη]
    exact (inv_mul_cancel₀ hε.ne').symm.trans_le (mul_le_mul h1 (hle t) hε.le (norm_nonneg _))
  · induction j using Fin.addCases with
    | left j =>
      refine (congrFun (filled_image_left (fun i => (Z i).at t) (e t) j) z).trans
        (h0 j z (.inl ?_))
      rw [← div_le_iff₀' hη, one_div]
      linarith [inv_pos.2 hε]
    | right j =>
      refine (congrFun (filled_image_right (fun i => (Z i).at t) (e t) j) z).trans ?_
      set i := (finSigmaFinEquiv.symm j).1
      refine smul_eq_zero_of_right _ ((Z i).image_far t _ _ (insertedCoord_mem hz) ?_)
      have h1 : ‖(P.puncture i : ℂ)‖ + |(Z i).radius| ≤ ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have := Finset.single_le_sum (fun i _ => hρ i) (Finset.mem_univ i)
        linarith [inv_pos.2 hε, inv_pos.2 hη]
      have h2 : e t ^ 2 ≤ 1 := by
        nlinarith [(hsep t).outer i, mul_nonneg (norm_nonneg (P.puncture i)) (hpos t).le]
      rw [insertedCoord, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _)
        ((one_le_inv₀ (pow_pos (hpos t) 2)).2 h2))
      change (Z i).radius ≤ ‖z - P.puncture i‖
      linarith [norm_sub_norm_le z (P.puncture i), le_abs_self (Z i).radius]

end DiscProblem

end KnotContact

end
