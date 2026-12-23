/-
The change of the fibre part with the fibre components.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Parts

/-!
# The change of the fibre part

If the right configurations differ in the fibre components only, the Lie derivatives differ on
each entry by `I` times their difference, so the fibre parts differ by the symbol times this. On a
pair in one column with `h = σ I f` and `v = σ I u` this is `σ` times the difference in that
column.

* `Gauge.SeifertFlow.frameEntry_chartDeriv_sub`: the difference of the derivatives.
* `Gauge.SeifertFlow.frameEntry_liePair_sub`: that of the Lie derivatives.
* `Gauge.SeifertFlow.symbol_eq_smul`, `Gauge.SeifertFlow.symbol_liePair_sub_eq`: the eigenvalue.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b} (hβ : ∀ i, 0 < β i)
  {n n' : Fin 3 → Fin 2 → ℤ} {c c₀ c₁ : Fin 2 → ℝ} {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
  {f e₀ e₁ : skewHermitianForms (𝓡 3) M} (hf : HasReading B G (lineForm α β n c) f.1)
  (he₀ : HasReading B G' (lineForm α β n' c₀) e₀.1)
  (he₁ : HasReading B G' (lineForm α β n' c₁) e₁.1)

include hG hG' hf he₀ he₁ in
/-- The twisted derivatives along the fibre differ on each entry by the difference of the fibre
components. -/
theorem frameEntry_chartDeriv_sub {s : ℝ × ℂ → MatrixValues} {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (hs : DifferentiableAt ℝ s p) (i l : Fin 2) :
    frameEntry (G p) (G' p) i l (chartDeriv B (matrixPair (𝓡 3) M (f, e₁)).1 s p ((1 : ℝ), 0)) -
        frameEntry (G p) (G' p) i l (chartDeriv B (matrixPair (𝓡 3) M (f, e₀)).1 s p ((1 : ℝ), 0)) =
      ((c₀ l - c₁ l : ℝ) : ℂ) * Complex.I * frameEntry (G p) (G' p) i l (s p) := by
  rw [frameEntry_chartDeriv hG hG' hf he₁ hp hs, frameEntry_chartDeriv hG hG' hf he₀ hp hs]
  simp [entryForm]
  ring

section General

variable {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues)}
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature Φ x ((B.fibreData hβ).field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The real eigen relations of a column, with `h = σ I f` and `v = σ I u`. -/
theorem rotate_eigen {σ : ℝ} (hσ : σ * σ = 1) {τ : ℝ} {F H U V : ℂ}
    (e1 : H = σ * Complex.I * F) (e2 : V = σ * Complex.I * U) :
    -(τ * Complex.I * H) = σ * τ * F ∧ τ * Complex.I * F = σ * τ * H ∧
      -(τ * Complex.I * V) = σ * τ * U ∧ τ * Complex.I * U = σ * τ * V := by
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  subst e1 e2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -(τ : ℂ) * σ * F * Complex.I_mul_I
  · linear_combination -(τ : ℂ) * Complex.I * F * hσ'
  · linear_combination -(τ : ℂ) * σ * U * Complex.I_mul_I
  · linear_combination -(τ : ℂ) * Complex.I * U * hσ'

/-- The entries of the symbol of a pair. -/
theorem frameEntry_symbol
    (w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (g g' : Matrix (Fin 2) (Fin 2) ℂ) (i l : Fin 2) :
    (frameEntry g g' i l
        (chartValue B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 ((1 : ℝ), 0) p) =
      -frameEntry g g' i l (densityReading B hβ w.2 p)) ∧
    (frameEntry g g' i l
        (chartLift B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 1 p) =
      -frameEntry g g' i l (chartLift B w.1.1 Complex.I p)) ∧
    frameEntry g g' i l
        (chartLift B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 Complex.I p) =
      frameEntry g g' i l (chartLift B w.1.1 1 p) := by
  have h := chartValue_symbol hβ hF hΦ w hp
  have h0 : chartValue B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 ((1 : ℝ), 0) p =
      -densityReading B hβ w.2 p := by simp [h, chartForm]
  have hl : ∀ x : ℂ, chartLift B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 x p =
      -(x.re • chartLift B w.1.1 Complex.I p - x.im • chartLift B w.1.1 1 p) := fun x => by
    rw [show chartLift B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 x p =
      chartValue B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 ((0 : ℝ), x) p -
        connectionForm α β p.2 x •
          chartValue B (((B.fibreData hβ).circleCalculus hF hΦ).symbol w).1.1 ((1 : ℝ), 0) p
      from rfl, h, h0]
    simp [chartForm]
  refine ⟨by rw [h0, map_neg], by rw [hl]; simp, by rw [hl]; simp⟩

include hG hG' in
/-- A pair with the entries of the multiple `σ δ j` of a pair in the column `j` with `h = σ I f`
and `v = σ I u`. -/
theorem eq_smul_of_entries {δ : Fin 2 → ℝ} {j : Fin 2} {σ : ℝ} (hσ : σ * σ = 1)
    {v s : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hs : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
      frameEntry (G p) (G' p) i l (chartValue B s.1.1 ((1 : ℝ), 0) p) =
          -((δ l : ℂ) * Complex.I * frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p)) ∧
        frameEntry (G p) (G' p) i l (chartLift B s.1.1 1 p) =
          -((δ l : ℂ) * Complex.I *
            frameEntry (G p) (G' p) i l (chartLift B v.1.1 Complex.I p)) ∧
        frameEntry (G p) (G' p) i l (chartLift B s.1.1 Complex.I p) =
          (δ l : ℂ) * Complex.I * frameEntry (G p) (G' p) i l (chartLift B v.1.1 1 p) ∧
        frameEntry (G p) (G' p) i l (densityReading B hβ s.2 p) =
          (δ l : ℂ) * Complex.I *
            frameEntry (G p) (G' p) i l (chartValue B v.1.1 ((1 : ℝ), 0) p))
    (hcol : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2, l ≠ j →
      frameEntry (G p) (G' p) i l (chartValue B v.1.1 ((1 : ℝ), 0) p) = 0 ∧
        frameEntry (G p) (G' p) i l (chartLift B v.1.1 1 p) = 0 ∧
        frameEntry (G p) (G' p) i l (chartLift B v.1.1 Complex.I p) = 0 ∧
        frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p) = 0)
    (hv : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i : Fin 2,
      frameEntry (G p) (G' p) i j (densityReading B hβ v.2 p) =
          (σ : ℂ) * Complex.I * frameEntry (G p) (G' p) i j (chartValue B v.1.1 ((1 : ℝ), 0) p) ∧
        frameEntry (G p) (G' p) i j (chartLift B v.1.1 Complex.I p) =
          (σ : ℂ) * Complex.I * frameEntry (G p) (G' p) i j (chartLift B v.1.1 1 p)) :
    s = (σ * δ j) • v := by
  refine eq_of_frameEntry_eq_chart (B := B) hβ hG hG' fun p hp i l => ?_
  obtain ⟨e1, e2, e3, e4⟩ := hs p hp i l
  have hsm : ∀ {X Y : MatrixValues} {u : ℂ}, Y = (σ * δ j) • X →
      u = (σ : ℂ) * δ j * frameEntry (G p) (G' p) i l X → u = frameEntry (G p) (G' p) i l Y :=
    fun {X Y u} hY hu => by rw [hu, hY, map_smul, Complex.real_smul, Complex.ofReal_mul]
  have key : ∀ H F U V : ℂ, (l = j → H = σ * Complex.I * F ∧ V = σ * Complex.I * U) →
      (l ≠ j → F = 0 ∧ U = 0 ∧ V = 0 ∧ H = 0) →
      -((δ l : ℂ) * Complex.I * H) = σ * δ j * F ∧ -((δ l : ℂ) * Complex.I * V) = σ * δ j * U ∧
        (δ l : ℂ) * Complex.I * U = σ * δ j * V ∧ (δ l : ℂ) * Complex.I * F = σ * δ j * H :=
    fun H F U V h h' => by
      by_cases hl : l = j
      · obtain ⟨r1, r2, r3, r4⟩ := rotate_eigen hσ (τ := δ j) (h hl).1 (h hl).2
        rw [hl]
        exact ⟨r1, r3, r4, r2⟩
      · obtain ⟨z1, z2, z3, z4⟩ := h' hl
        simp [z1, z2, z3, z4]
  obtain ⟨k1, k2, k3, k4⟩ := key _ _ _ _ (fun h => h.symm ▸ hv p hp i) (hcol p hp i l)
  exact ⟨hsm (congrFun (map_smul (valueReading B ((1 : ℝ), 0)) (σ * δ j) v.1) p) (e1.trans k1),
    hsm (congrFun (map_smul (liftReading B 1) (σ * δ j) v.1) p) (e2.trans k2),
    hsm (congrFun (map_smul (liftReading B Complex.I) (σ * δ j) v.1) p) (e3.trans k3),
    hsm (congrFun (map_smul (densityReading B hβ) (σ * δ j) v.2) p) (e4.trans k4)⟩

include hG hG' in
/-- A pair in the column `j` with `h = σ I f` and `v = σ I u` is an eigenvector of the symbol of
the multiplication by `δ l I` on the entries of the columns `l`. -/
theorem symbol_eq_smul {δ : Fin 2 → ℝ} {j : Fin 2} {σ : ℝ} (hσ : σ * σ = 1)
    {v w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (w1 : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ (i l : Fin 2) (u : ℝ × ℂ),
      frameEntry (G p) (G' p) i l (chartValue B w.1.1 u p) =
        (δ l : ℂ) * Complex.I * frameEntry (G p) (G' p) i l (chartValue B v.1.1 u p))
    (w2 : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
      frameEntry (G p) (G' p) i l (densityReading B hβ w.2 p) =
        (δ l : ℂ) * Complex.I * frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p))
    (hcol : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2, l ≠ j →
      frameEntry (G p) (G' p) i l (chartValue B v.1.1 ((1 : ℝ), 0) p) = 0 ∧
        frameEntry (G p) (G' p) i l (chartLift B v.1.1 1 p) = 0 ∧
        frameEntry (G p) (G' p) i l (chartLift B v.1.1 Complex.I p) = 0 ∧
        frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p) = 0)
    (hv : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i : Fin 2,
      frameEntry (G p) (G' p) i j (densityReading B hβ v.2 p) =
          (σ : ℂ) * Complex.I * frameEntry (G p) (G' p) i j (chartValue B v.1.1 ((1 : ℝ), 0) p) ∧
        frameEntry (G p) (G' p) i j (chartLift B v.1.1 Complex.I p) =
          (σ : ℂ) * Complex.I * frameEntry (G p) (G' p) i j (chartLift B v.1.1 1 p)) :
    ((B.fibreData hβ).circleCalculus hF hΦ).symbol w = (σ * δ j) • v := by
  refine eq_smul_of_entries hβ hG hG' hσ (fun p hp i l => ?_) hcol hv
  obtain ⟨s1, s2, s3⟩ := frameEntry_symbol hβ hF hΦ w hp (G p) (G' p) i l
  have wl : ∀ x : ℂ, frameEntry (G p) (G' p) i l (chartLift B w.1.1 x p) =
      (δ l : ℂ) * Complex.I * frameEntry (G p) (G' p) i l (chartLift B v.1.1 x p) := fun x => by
    simp only [chartLift, map_sub, map_smul, w1 p hp, Complex.real_smul]
    ring
  exact ⟨s1.trans (congrArg Neg.neg (w2 p hp i l)), s2.trans (congrArg Neg.neg (wl _)),
    s3.trans (wl _), (congrArg (frameEntry (G p) (G' p) i l)
      (chartFunction_symbol hβ hF hΦ w hp)).trans (w1 p hp i l _)⟩

end General

section Forms

variable (hF₀ : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature (matrixPair (𝓡 3) M (f, e₀)).1 x ((B.fibreData hβ).field x) v = 0)
  (hΦ₀ : Manifold.IsSmoothForm (𝓡 3) (matrixPair (𝓡 3) M (f, e₀)).1)
  (hF₁ : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature (matrixPair (𝓡 3) M (f, e₁)).1 x ((B.fibreData hβ).field x) v = 0)
  (hΦ₁ : Manifold.IsSmoothForm (𝓡 3) (matrixPair (𝓡 3) M (f, e₁)).1)

include hG hG' hf he₀ he₁ in
/-- **The difference of the Lie derivatives.** -/
theorem frameEntry_liePair_sub
    (v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (i l : Fin 2) :
    (∀ u : ℝ × ℂ, frameEntry (G p) (G' p) i l
        (chartValue B (((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair v -
          ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair v).1.1 u p) =
      ((c₀ l - c₁ l : ℝ) : ℂ) * Complex.I *
        frameEntry (G p) (G' p) i l (chartValue B v.1.1 u p)) ∧
    frameEntry (G p) (G' p) i l
        (densityReading B hβ (((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair v -
          ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair v).2 p) =
      ((c₀ l - c₁ l : ℝ) : ℂ) * Complex.I *
        frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p) := by
  refine ⟨fun u => ?_, ?_⟩
  · refine ((congrArg (frameEntry (G p) (G' p) i l)
      (congrArg₂ (· - ·) (lie_chart hβ hF₁ hΦ₁ v.1 hp u) (lie_chart hβ hF₀ hΦ₀ v.1 hp u))).trans
        (map_sub _ _ _)).trans ?_
    exact frameEntry_chartDeriv_sub hG hG' hf he₀ he₁ hp
      ((contDiffAt_chartValue hβ v.1.2 u hp).differentiableAt (by simp)) i l
  · have h₁ := (congrArg (fun η : valuedForms (𝓡 3) M MatrixValues 0 => chartFunction B η.1 p)
      ((B.isStarInvariant_fibreData hβ hF₁ hΦ₁).lieZero_star v.2).symm).trans
        (lieZero_chart hβ hF₁ hΦ₁ _ hp)
    have h₀ := (congrArg (fun η : valuedForms (𝓡 3) M MatrixValues 0 => chartFunction B η.1 p)
      ((B.isStarInvariant_fibreData hβ hF₀ hΦ₀).lieZero_star v.2).symm).trans
        (lieZero_chart hβ hF₀ hΦ₀ _ hp)
    refine ((congrArg (frameEntry (G p) (G' p) i l) ((congrFun (map_sub (densityReading B hβ) _ _)
      p).trans (congrArg₂ (· - ·) h₁ h₀))).trans (map_sub _ _ _)).trans ?_
    exact frameEntry_chartDeriv_sub hG hG' hf he₀ he₁ hp
      ((contDiffAt_chartFunction hβ
        (((B.fibreData hβ).circleCalculus hF₀ hΦ₀).star 3 0 v.2).2 hp).differentiableAt
          (by simp)) i l

include hG hG' hf he₀ he₁ in
/-- **The eigenvalue.** On a pair in the column `j` with `h = σ I f` and `v = σ I u` the fibre
parts differ by `σ` times the difference of the fibre components in this column. -/
theorem symbol_liePair_sub_eq {j : Fin 2} {σ : ℝ} (hσ : σ * σ = 1)
    {v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hcol : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2, l ≠ j →
      frameEntry (G p) (G' p) i l (chartValue B v.1.1 ((1 : ℝ), 0) p) = 0 ∧
        frameEntry (G p) (G' p) i l (chartLift B v.1.1 1 p) = 0 ∧
        frameEntry (G p) (G' p) i l (chartLift B v.1.1 Complex.I p) = 0 ∧
        frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p) = 0)
    (hv : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i : Fin 2,
      frameEntry (G p) (G' p) i j (densityReading B hβ v.2 p) =
          (σ : ℂ) * Complex.I * frameEntry (G p) (G' p) i j (chartValue B v.1.1 ((1 : ℝ), 0) p) ∧
        frameEntry (G p) (G' p) i j (chartLift B v.1.1 Complex.I p) =
          (σ : ℂ) * Complex.I * frameEntry (G p) (G' p) i j (chartLift B v.1.1 1 p)) :
    ((B.fibreData hβ).circleCalculus hF₁ hΦ₁).symbol
        (((B.fibreData hβ).circleCalculus hF₁ hΦ₁).liePair v -
          ((B.fibreData hβ).circleCalculus hF₀ hΦ₀).liePair v) =
      (σ * (c₀ j - c₁ j)) • v :=
  symbol_eq_smul hβ hG hG' hF₁ hΦ₁ (δ := fun l => c₀ l - c₁ l) hσ
    (fun _ hp i l => (frameEntry_liePair_sub hβ hG hG' hf he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ v hp i l).1)
    (fun _ hp i l => (frameEntry_liePair_sub hβ hG hG' hf he₀ he₁ hF₀ hΦ₀ hF₁ hΦ₁ v hp i l).2)
    hcol hv

end Forms

end Gauge.SeifertFlow

end
