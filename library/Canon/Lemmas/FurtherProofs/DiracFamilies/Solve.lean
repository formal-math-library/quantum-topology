/-
Equations of Dirac type without kernel are solved in smooth families.
-/
import Canon.Lemmas.FurtherProofs.DiracFamilies.Inverse
import Canon.Lemmas.FurtherProofs.DiracFamilies.Operator
import Canon.Lemmas.FurtherProofs.DiracFamilies.Square
import Canon.Lemmas.SpectralFlow.RegularScale.PartialInverse

/-!
# Solving in families

Let the coefficients of a family of operators of Dirac type be jointly smooth in a parameter and in
the point.  If the operators have no kernel, a family of sections is jointly smooth as soon as the
family of its images is.  The same holds for the compression of their squares to the image of a
projection, when the squares keep it up to terms of order zero.

## Main results

* `DiracSystem.Readings.IsDirac.isScaleBounded_of_isDirac`: two operators of Dirac type have the
  same bounded maps.
* `DiracSystem.Readings.contDiffOn_read_of_isDirac`: families of equations of first order.
* `DiracSystem.Readings.contDiffOn_read_of_square`: families of equations of second order.
-/

open MeasureTheory Module Set Filter UniformSpace
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem.Readings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {bas : Basis ι ℝ E}

/-- Maps that are bounded on the scale of one operator of Dirac type are bounded on that of every
other one. -/
theorem IsDirac.isScaleBounded_of_isDirac {T T' : End ℝ S} {a a' : κ → ι → E → F →L[ℝ] F}
    {b b' : κ → E → F →L[ℝ] F} (h : X.IsDirac bas T a b) (h' : X.IsDirac bas T' a' b') {k l : ℕ}
    {R : S →ₗ[ℝ] S} (hR : h'.solvableOperator.IsScaleBounded k l R) :
    h.solvableOperator.IsScaleBounded k l R := by
  obtain ⟨C, hC⟩ := hR
  refine h.isScaleBounded_of_read R fun q hq c => ?_
  obtain ⟨D, hD⟩ := h'.exists_norm_pow_le_of_read fun c => h.isBddSobolev_unitBall k c
  refine h'.isBddSobolev_read ⟨|C| * D, fun n => ?_⟩ c
  rw [hq]
  exact (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hD n) (abs_nonneg C)))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Set P}
  {T : P → End ℝ S} {a : κ → ι → P × E → F →L[ℝ] F} {b : κ → P × E → F →L[ℝ] F} (hV : IsOpen V)
  (hT : X.IsOperatorFamily bas V T a b)
  (hD : ∀ p ∈ V, X.IsDirac bas (T p) (fun c i x => a c i (p, x)) fun c x => b c (p, x))

include hV hT hD

/-- **Equations of Dirac type without kernel are solved in smooth families.** -/
theorem contDiffOn_read_of_isDirac (hker : ∀ p ∈ V, ∀ u, T p u = 0 → u = 0) {σ : P → S}
    (hσ : ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (T z.1 (σ z.1)) z.2) (V ×ˢ X.domain c))
    (c : κ) : ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c) := by
  rintro z hz
  have h := hD z.1 hz.1
  choose L hL using fun m => h.exists_extension_of_isOperatorFamily hT m
  refine h.contDiffOn_read_of_embed (h.solvableOperator.contDiffOn_embed_of_apply hV (r := 1)
    (P := LinearMap.id) (fun m => h.solvableOperator.isScaleBounded_id le_rfl) (L := T)
    (fun m => h.contDiffOn_of_isOperatorFamily hV hT m (hL m)) hL (fun p hp => ?_)
    (fun _ _ => rfl) fun m => h.contDiffOn_embed_of_read hV (σ := fun q => T q (σ q)) hσ m) c z hz
  obtain ⟨G, -, hG, -, hGb⟩ := (hD p hp).solvableOperator.exists_partialInverse
  refine ⟨G, fun u => ?_, fun m => h.isScaleBounded_of_isDirac (hD p hp) (hGb m)⟩
  refine sub_eq_zero.mp (hker p hp _ ?_)
  rw [map_sub, LinearMap.id_apply, hG _ fun w hw => by rw [hker p hp w hw, inner_zero_right],
    sub_self]

/-- **Equations of second order are solved in smooth families.**  The squares of the operators keep
the image of a projection `Z` up to terms of order zero, and the operators have no kernel there. -/
theorem contDiffOn_read_of_square {Z : End ℝ S} (hZZ : ∀ u, Z (Z u) = Z u) (hZ : Z.IsSymmetric)
    {ζ : κ → E → F →L[ℝ] F} (hζ : ∀ c, ContDiffOn ℝ ∞ (ζ c) (X.domain c))
    (hZζ : ∀ c u, ∀ x ∈ X.domain c, X.read c (Z u) x = ζ c x (X.read c u x)) {R : P → End ℝ S}
    (hR : ∀ p ∈ V, ∀ u, T p (T p (Z u)) = Z (T p (T p (Z u))) + R p (Z u))
    {ρ : P → κ → E → F →L[ℝ] F} (hρ : ∀ p ∈ V, ∀ c, ContDiffOn ℝ ∞ (ρ p c) (X.domain c))
    (hRρ : ∀ p ∈ V, ∀ c u, ∀ x ∈ X.domain c, X.read c (R p u) x = ρ p c x (X.read c u x))
    (hker : ∀ p ∈ V, ∀ u, T p (Z u) = 0 → Z u = 0) {σ : P → S} (hσZ : ∀ p ∈ V, Z (σ p) = σ p)
    (hσ : ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (Z (T z.1 (T z.1 (σ z.1)))) z.2)
      (V ×ˢ X.domain c)) (c : κ) :
    ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c) := by
  rintro z hz
  have h := hD z.1 hz.1
  choose L hL using fun m => h.exists_extension_of_isOperatorFamily hT m
  have hLs := fun m => h.contDiffOn_of_isOperatorFamily hV hT m (hL m)
  have hZb := h.isScaleBounded_of_zeroOrder Z hζ hZζ
  refine h.contDiffOn_read_of_embed (h.solvableOperator.contDiffOn_embed_of_apply hV (r := 2)
    (P := Z) hZb (L := fun p => Z ∘ₗ T p ∘ₗ T p)
    (E := fun m p => (SpectralFlow.SolvableOperator.scaleMap (hZb m)).comp
      ((L m p).comp (L (m + 1) p)))
    (fun m => contDiffOn_const.clm_comp ((hLs m).clm_comp (hLs (m + 1)))) (fun m p hp u => ?_)
    (fun p hp => ?_) hσZ fun m =>
      h.contDiffOn_embed_of_read hV (σ := fun q => Z (T q (T q (σ q)))) hσ m) c z hz
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL (m + 1) p hp,
      hL m p hp, SpectralFlow.SolvableOperator.scaleMap_embed]
    rfl
  · obtain ⟨G, -, -, hG, hGb⟩ := SpectralFlow.SolvableOperator.exists_inverse_square
      (hT := (hD p hp).solvableOperator)
      (fun m x hx => (hD p hp).exists_embed_eq_of_mem_range m hx) hZZ hZ
      ((hD p hp).isScaleBounded_of_zeroOrder Z hζ hZζ) (hR p hp)
      ((hD p hp).isScaleBounded_of_zeroOrder (R p) (hρ p hp) (hRρ p hp)) (hker p hp)
    exact ⟨G, fun u => hG _ (hZZ u), fun m => h.isScaleBounded_of_isDirac (hD p hp) (hGb m)⟩

end DiracSystem.Readings
