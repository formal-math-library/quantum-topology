/-
Isometries carry converging almost complex structures, and their capping operators.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CutoffLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ScaledDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Signs

/-!
# Converging structures and isometries

An isometry carries structures that converge to such structures.  If it keeps the limit, and capping
operators for the limit serve a structure, then they serve the carried structure, too.

## Main results

* `KnotContact.StructureTendsto.carry`: carried structures converge.
* `KnotContact.KnotIsometry.exists_framedCapping_carry`: capping operators for carried structures.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness (punctured isOpen_punctured)

variable {K K' : SpaceKnot} (σ : KnotIsometry K K')

/-- **Carried structures converge.** -/
theorem StructureTendsto.carry {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (h : StructureTendsto R J J₀) :
    StructureTendsto R (fun n => σ.carry (J n)) (σ.carry J₀) where
  tendsto m C hC hC0 := by
    have h1 := h.tendstoSmoothlyOn.comp_equiv σ.lift.symm (σ.lift.arrowCongr σ.lift) m
    have h0 : σ.lift.symm ⁻¹' punctured = punctured := Set.ext fun x => σ.symm.lift_snd_ne_zero
    rw [h0, inter_univ] at h1
    simp only [iteratedFDerivWithin_univ] at h1
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_punctured).1
      ((h1.congr fun n => ?_).congr_right ?_) C hC0 hC
    · exact (iteratedFDerivWithin_of_isOpen m isOpen_punctured).symm
    · exact (iteratedFDerivWithin_of_isOpen m isOpen_punctured).symm
  far n x hx hn := by
    have h1 : ‖(σ.lift.symm x).1‖ = ‖x.1‖ := σ.map.symm.norm_map x.1
    have h2 := h.far n (σ.lift.symm x) (σ.symm.lift_snd_ne_zero.2 hx) (h1 ▸ hn)
    rw [KnotIsometry.carry, KnotIsometry.carry, h2]

/-- Operators with one end in the frames of an isometry and of its inverse. -/
theorem KnotIsometry.conj_symm_conj (C : EndOperator) :
    (C.conj σ.symm.coordinates σ.symm.frameSigns).conj σ.coordinates σ.frameSigns = C := by
  have h0 : complexAction (.refl ℝ Space) = .refl ℂ Vec := by
    ext v i
    simp [complexAction_apply, apply_ite Complex.ofReal]
  have h1 (v : Vec) : σ.coordinates (σ.symm.coordinates v) = v := by
    have h := complexAction_comp (f := σ.symm.map) (g := σ.map) (h := .refl ℝ Space)
      fun v => (σ.map.apply_symm_apply v).symm
    exact (congrArg (fun R : Vec ≃L[ℂ] Vec => R v) h).symm.trans (by rw [h0]; rfl)
  have h2 (v : Vec) : σ.coordinates.symm v = σ.symm.coordinates v := by
    rw [ContinuousLinearEquiv.symm_apply_eq, h1]
  have h3 (v : Fin 3 → ℝ) : σ.symm.frameSigns (σ.frameSigns v) = v := by
    have h4 := σ.slope_mul_slope
    have h5 : (σ.sign : ℝ) * σ.sign = 1 := by rw [← Units.val_mul, σ.sign_mul_self, Units.val_one]
    funext i
    rw [frameSigns_apply, frameSigns_apply, mul_assoc]
    fin_cases i
    · exact (congrArg (v 0 * ·) h4).trans (mul_one _)
    · refine (congrArg (v 1 * ·) ?_).trans (mul_one _)
      change (σ.slope * σ.sign : ℝ) * (σ.slope * σ.sign) = 1
      linear_combination σ.sign * σ.sign * h4 + h5
    · simp
  have h6 (v : Vec) : σ.symm.coordinates.symm (σ.coordinates.symm v) = v := by
    rw [h2, ContinuousLinearEquiv.symm_apply_apply]
  refine Prod.ext (funext fun s => ContinuousLinearMap.ext fun v => ?_)
    (Prod.ext (funext fun z => ContinuousLinearMap.ext fun v => ?_) ?_)
  · exact (h1 _).trans (congrArg (C.frame s) (h3 v))
  · exact (h1 _).trans (congrArg (C.potential z) (h6 v))
  · exact congrArg (Sigma.mk C.index) (funext fun i => funext fun ξ =>
      congrArg (C.forms i) (funext fun z => h6 (ξ z)))

/-- **Capping operators for a structure that an isometry keeps** serve the carried structure, if
they serve the given one. -/
theorem KnotIsometry.exists_framedCapping_carry {J J₀ : Phase → Phase →L[ℝ] Phase}
    (h₀ : σ.carry J₀ = J₀)
    (h : ∀ {c : ReebChord K} (C : FramedCapping J₀ c),
      ∃ C' : FramedCapping J c, C'.toEndOperator = C.toEndOperator)
    {c : ReebChord K'} (C : FramedCapping J₀ c) :
    ∃ C' : FramedCapping (σ.carry J) c, C'.toEndOperator = C.toEndOperator := by
  have h1 : σ.symm.carry J₀ = J₀ := by
    conv_lhs => rw [← h₀]
    exact σ.carry_symm_carry
  have h2 := σ.symm.exists_framedCapping C
  rw [h1] at h2
  obtain ⟨C₁, h3⟩ := h2
  obtain ⟨C₂, h4⟩ := h C₁
  obtain ⟨C₃, h5⟩ := σ.exists_framedCapping C₂
  have h6 : σ.chord (σ.symm.chord c) = c := ReebChord.ext (σ.lift.apply_symm_apply c.start) rfl
  have key : ∃ C' : FramedCapping (σ.carry J) (σ.chord (σ.symm.chord c)),
      C'.toEndOperator = C.toEndOperator := by
    exact ⟨C₃, by rw [h5, h4, h3, σ.conj_symm_conj]⟩
  rwa [h6] at key

end KnotContact

end
