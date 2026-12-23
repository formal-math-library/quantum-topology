/-
Smooth functions of decaying functions with expansions at the boundary, and derivatives of such.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.WindowExpansion

/-!
# Smooth functions of decaying expansions

Let `ψ` be conormal of a positive order, with expansions to every order and values in a compact
subset of an open set `U`.  A smooth function `f` on `U` composed with `ψ` is conormal of order
zero, and as `y ∂_y (f ∘ ψ)` is linear in the decaying function `y ∂_y ψ` with coefficients of the
same kind, it has expansions to every order.

## Main results

* `FurtherNotions.NahmPole.isConormal_comp`: conormality of the composition.
* `FurtherNotions.NahmPole.hasFullExpansion_comp`: its expansions.
* `FurtherNotions.NahmPole.hasFullExpansion_fderiv`: expansions of derivatives.
-/

open Set Filter Topology KapustinWitten
open scoped ContDiff

noncomputable section

namespace FurtherNotions.NahmPole

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set Coord} {ψ : Coord → E} {U K₀ : Set E}

/-- The conormal derivatives of a composition, in a basis of the middle space. -/
theorem conormalDeriv_comp (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) {z : Coord}
    (hψ : DifferentiableAt ℝ ψ z) (hz : ψ z ∈ U) (μ : Fin 4) :
    conormalDeriv [μ] (fun w => f (ψ w)) z =
      ∑ i, (Module.finBasis ℝ E).coord i (conormalDeriv [μ] ψ z) •
        fderiv ℝ f (ψ z) (Module.finBasis ℝ E i) := by
  have hd := (((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
    hψ.hasFDerivAt).fderiv
  simp only [conormalDeriv]
  rw [show fderiv ℝ (fun w => f (ψ w)) z = _ from hd, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr (fderiv ℝ ψ z (Pi.single μ 1))]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, Module.Basis.coord_apply, smul_eq_mul]

/-- **Smooth functions of conormal functions** that stay in a compact set are conormal. -/
theorem isConormal_comp (hW : IsOpen W) (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hψ : IsConormal 0 W ψ) (hm : MapsTo ψ (W ∩ upperPart) K₀) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) : IsConormal 0 W fun z => f (ψ z) := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨fun z hz => (hf.contDiffAt (hU.mem_nhds (hKU (hm hz)))).comp z ((hψ 0).1 z hz),
      fun l hl K _ hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨C, hC⟩ := hK₀.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
    exact ⟨C, fun z hz => by simpa [conormalDeriv] using hC _ (hm ⟨hKW hz.1, hz.2⟩)⟩
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨(ih hf).of_le (Nat.zero_le _), fun μ => ?_⟩
    have h1 : IsConormalUpTo n (0 + 0) W fun z => ∑ i,
        (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i))
          (conormalDeriv [μ] ψ z) • fderiv ℝ f (ψ z) (Module.finBasis ℝ E i) :=
      IsConormalUpTo.sum hW _ fun i _ => IsConormalUpTo.bilinear hW (ContinuousLinearMap.lsmul ℝ ℝ)
        (((hψ.deriv μ) n).clm hW _)
        (ih ((hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const))
    rw [add_zero] at h1
    exact h1.congr hW fun z hz => (conormalDeriv_comp hU hf
      (((hψ 0).1 z hz).differentiableAt (by simp)) (hKU (hm hz)) μ).symm

/-- **Smooth functions of decaying functions with expansions** have expansions. -/
theorem hasFullExpansion_comp (hW : IsOpen W) (hU : IsOpen U) (hK₀ : IsCompact K₀)
    (hKU : K₀ ⊆ U) {δ : ℝ} (hδ : 0 < δ) (hψ : IsConormal δ W ψ) (hψe : HasFullExpansion W ψ)
    (hm : MapsTo ψ (W ∩ upperPart) K₀) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    HasFullExpansion W fun z => f (ψ z) := by
  suffices hnat : ∀ (n : ℕ) (f : E → ℂ), ContDiffOn ℝ ∞ f U →
      HasExpansionTo W (n * δ) fun z => f (ψ z) by
    intro L N
    obtain ⟨n, hn⟩ := exists_nat_gt (N / δ)
    exact (hnat n _ ((Complex.ofRealCLM.comp L).contDiff.comp_contDiffOn hf)).mono
      ((div_lt_iff₀ hδ).1 hn).le
  have hc : ∀ f : E → ℂ, ContDiffOn ℝ ∞ f U → IsConormalNear W 0 fun z => f (ψ z) := fun f hf =>
    .of_isConormal (isConormal_comp hW hU hK₀ hKU (hψ.mono hδ.le) hm hf)
  intro n
  induction n with
  | zero => exact fun f hf => by simpa using HasExpansionTo.of_isConormalNear (hc f hf)
  | succ n ih =>
    intro f hf
    set p := fun i => LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)
    have hk : ∀ i N, HasExpansionTo W N fun z => ((p i (conormalDeriv [3] ψ z) : ℝ) : ℂ) :=
      fun i N => ((hψe (p i) N).deriv hW 3).congr fun z hz =>
        conormalDeriv_clm (hW.inter isOpen_upperPart) (hψ 0).1 (Complex.ofRealCLM.comp (p i)) [3]
          ⟨hz.1.1, hz.2⟩
    have hg : HasExpansionTo W (n * δ + δ) fun z => ∑ i,
        ((p i (conormalDeriv [3] ψ z) : ℝ) : ℂ) * fderiv ℝ f (ψ z) (Module.finBasis ℝ E i) :=
      HasExpansionTo.sum _ fun i _ =>
        (ih _ ((hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const)).mul hW (hk i)
          (.of_isConormal ((hψ.deriv 3).clm hW (Complex.ofRealCLM.comp (p i))))
    rw [Nat.cast_succ, add_one_mul]
    refine hasExpansionTo_of_equation hW (r := 0) (hc f hf) (fun z hz => ?_) hg (by positivity)
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [conormalDeriv_comp hU hf (((hψ 0).1 z hz).differentiableAt (by simp)) (hKU (hm hz))]
    simp [p, Complex.real_smul]

/-- The derivatives of a function with expansions have expansions. -/
theorem hasFullExpansion_fderiv (hW : IsOpen W) (hs : ContDiffOn ℝ ∞ ψ (W ∩ upperPart))
    (hψ : HasFullExpansion W ψ) (μ : Fin 4) :
    HasFullExpansion W fun z => fderiv ℝ ψ z (Pi.single μ 1) := by
  have hd : HasFullExpansion W (conormalDeriv [μ] ψ) :=
    hasFullExpansion_iff.2 fun M => HasVectorExpansionTo.deriv hW
      (fun z hz => hs.contDiffAt ((hW.inter isOpen_upperPart).mem_nhds hz))
      (hasFullExpansion_iff.1 hψ M) μ
  by_cases hμ : μ = 3
  · refine (HasFullExpansion.bilinear hW (ContinuousLinearMap.lsmul ℝ ℝ)
      (hasFullExpansion_inv_height W) hd).congr fun z hz => ?_
    have hz3 : z 3 ≠ 0 := (show 0 < z 3 from hz.2).ne'
    simp [conormalDeriv, hμ, smul_smul, mul_inv_cancel₀ hz3]
  · exact hd.congr fun z hz => by simp [conormalDeriv, hμ]

end FurtherNotions.NahmPole

end
