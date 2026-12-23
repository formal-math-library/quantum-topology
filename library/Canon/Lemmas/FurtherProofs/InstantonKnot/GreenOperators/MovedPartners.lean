/-
Operators over a line beside partners, while the spaces of values move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairedSpaces

/-!
# Partners whose spaces of values move

The limits of two operators over a line move side by side, and then they become complex linear.  If
the spaces of values depend on a parameter, then so do these paths of limits.

## Main results

* `FurtherProofs.InstantonKnot.arrowCongr_besidePath`: the paths of limits in other spaces.
* `FurtherProofs.InstantonKnot.continuous_besidePath_family`: **they depend continuously** on a
  parameter.
* `FurtherProofs.InstantonKnot.continuous_coupledPath_family`: the limits of coupled operators.
-/

open MeasureTheory WithLp
open AffineMap (lineMap lineMap_apply_module')
open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Beside

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup K']
  [InnerProductSpace ℝ K']

private theorem arrowCongr_linearTerm (A : H ≃L[ℝ] K) (J C β : H →L[ℝ] H) (z : unitInterval) :
    A.arrowCongr A (linearTerm J C z β) =
      linearTerm (A.arrowCongr A J) (A.arrowCongr A C) z (A.arrowCongr A β) := by
  ext x
  simp [linearTerm, lineMap_apply_module', conjugateTerm]

private theorem arrowCongr_termSum (A : H ≃L[ℝ] K) (A' : H' ≃L[ℝ] K') (β : H →L[ℝ] H)
    (β' : H' →L[ℝ] H') : (pairEquiv A A').arrowCongr (pairEquiv A A') (termSum β β') =
      termSum (A.arrowCongr A β) (A'.arrowCongr A' β') := rfl

/-- The paths of limits in other spaces. -/
theorem arrowCongr_besidePath (A : H ≃L[ℝ] K) (A' : H' ≃L[ℝ] K')
    (J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) (p : unitInterval → H →L[ℝ] H)
    (q : unitInterval → H' →L[ℝ] H') (z : unitInterval) :
    (pairEquiv A A').arrowCongr (pairEquiv A A') (besidePath J C p q z) =
      besidePath ((pairEquiv A A').arrowCongr (pairEquiv A A') J)
        ((pairEquiv A A').arrowCongr (pairEquiv A A') C) (fun z => A.arrowCongr A (p z))
          (fun z => A'.arrowCongr A' (q z)) z :=
  arrowCongr_linearTerm _ _ _ _ _

variable {W : Type*} [TopologicalSpace W]

/-- The paths of limits depend continuously on the complex structures and the limits. -/
private theorem continuous_besidePath_of_continuous
    {J C : W → WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} (hJ : Continuous J) (hC : Continuous C)
    {p : W → unitInterval → H →L[ℝ] H} (hp : Continuous fun y : W × unitInterval => p y.1 y.2)
    {q : W → unitInterval → H' →L[ℝ] H'} (hq : Continuous fun y : W × unitInterval => q y.1 y.2) :
    Continuous fun y : W × unitInterval => besidePath (J y.1) (C y.1) (p y.1) (q y.1) y.2 := by
  have h1 {a : unitInterval → ℝ} (ha : Continuous a) :
      Continuous fun y : W × unitInterval => Set.projIcc 0 1 zero_le_one (a y.2) :=
    continuous_projIcc.comp (ha.comp continuous_snd)
  have h2 := h1 (a := fun z => 2 * z) (by fun_prop)
  have h3 := h1 (a := fun z => 2 * z - 1) (by fun_prop)
  have h4 := continuous_termSum (hp.comp (continuous_fst.prodMk h2))
    (hq.comp (continuous_fst.prodMk h2))
  have h5 := hJ.comp (continuous_fst (X := W) (Y := unitInterval))
  have h6 := hC.comp (continuous_fst (X := W) (Y := unitInterval))
  exact h4.lineMap ((h5.clm_comp (h4.clm_comp h5)).add (h5.clm_comp h6)).neg
    ((continuous_subtype_val.comp h3).div_const 2)

variable {S S' : W → Type*} [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)]
  [∀ w, NormedAddCommGroup (S' w)] [∀ w, InnerProductSpace ℝ (S' w)]

/-- **The paths of limits depend continuously** on a parameter if this is so for the complex
structures and the limits. -/
theorem continuous_besidePath_family {A : ∀ w, S w ≃L[ℝ] K} {A' : ∀ w, S' w ≃L[ℝ] K'}
    {J C : ∀ w, WithLp 2 (S w × S' w) →L[ℝ] WithLp 2 (S w × S' w)}
    (hJ : Continuous fun w => (pairEquiv (A w) (A' w)).arrowCongr (pairEquiv (A w) (A' w)) (J w))
    (hC : Continuous fun w => (pairEquiv (A w) (A' w)).arrowCongr (pairEquiv (A w) (A' w)) (C w))
    {p : ∀ w, unitInterval → S w →L[ℝ] S w}
    (hp : Continuous fun y : W × unitInterval => (A y.1).arrowCongr (A y.1) (p y.1 y.2))
    {q : ∀ w, unitInterval → S' w →L[ℝ] S' w}
    (hq : Continuous fun y : W × unitInterval => (A' y.1).arrowCongr (A' y.1) (q y.1 y.2)) :
    Continuous fun y : W × unitInterval => (pairEquiv (A y.1) (A' y.1)).arrowCongr
      (pairEquiv (A y.1) (A' y.1)) (besidePath (J y.1) (C y.1) (p y.1) (q y.1) y.2) := by
  have h1 := continuous_besidePath_of_continuous hJ hC
    (p := fun w z => (A w).arrowCongr (A w) (p w z)) hp
    (q := fun w z => (A' w).arrowCongr (A' w) (q w z)) hq
  exact h1.congr fun y =>
    (arrowCongr_besidePath (A y.1) (A' y.1) (J y.1) (C y.1) (p y.1) (q y.1) y.2).symm

end Beside

section Coupled

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {W : Type*} [TopologicalSpace W] {S : W → Type u}
  [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)]

/-- **The limits of coupled operators depend continuously** on a parameter if this is so for the
second operator, and if the first one and the couplings do not change. -/
theorem continuous_coupledPath_family {A : ∀ w, S w ≃L[ℝ] K} {s : ∀ w, CoupledEnd H (S w)}
    {β : H →L[ℝ] H} {n : H →L[ℝ] K} {n' : K →L[ℝ] H} (h₁ : ∀ w, (s w).β₁ = β)
    (h₂ : Continuous fun w => (A w).arrowCongr (A w) (adjoint (s w).β₂))
    (hn : ∀ w, A w ∘L (s w).n = n) (hn' : ∀ w, n' ∘L A w = adjoint (s w).n') (κ : ℝ) :
    Continuous fun y : W × unitInterval => (pairEquiv (.refl ℝ H) (A y.1)).arrowCongr
      (pairEquiv (.refl ℝ H) (A y.1)) ((s y.1).path κ y.2) := by
  have h3 (w : W) (z : unitInterval) : (pairEquiv (.refl ℝ H) (A w)).arrowCongr
      (pairEquiv (.refl ℝ H) (A w)) ((s w).path κ z) = termSum β ((A w).arrowCongr (A w)
        (adjoint (s w).β₂)) + (z * κ : ℝ) • blockTerm 0 (-n') n 0 := by
    refine ContinuousLinearMap.ext fun x => ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (s w).β₁ x.fst + (z * κ : ℝ) • -adjoint (s w).n' ((A w).symm x.snd) =
        β x.fst + (z * κ : ℝ) • (0 + -n' x.snd)
      rw [h₁, zero_add, ← hn']
      simp
    · change A w (adjoint (s w).β₂ ((A w).symm x.snd) + (z * κ : ℝ) • (s w).n x.fst) =
        A w (adjoint (s w).β₂ ((A w).symm x.snd)) + (z * κ : ℝ) • (n x.fst + 0)
      rw [map_add, map_smul, add_zero, ← hn]
      rfl
  simp only [h3]
  exact (continuous_termSum continuous_const (h₂.comp continuous_fst)).add
    (((continuous_subtype_val.comp continuous_snd).mul continuous_const).smul continuous_const)

/-- The couplings of `s`, followed by the map `Z`, with another term of the second operator. -/
def CoupledEnd.changed {S K : Type u} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (s : CoupledEnd H S) (Z : S →L[ℝ] K)
    (γ : K →L[ℝ] K) : CoupledEnd H K where
  β₁ := s.β₁
  β₂ := γ
  n := Z ∘L s.n
  n' := Z ∘L s.n'

end Coupled

end FurtherProofs.InstantonKnot
