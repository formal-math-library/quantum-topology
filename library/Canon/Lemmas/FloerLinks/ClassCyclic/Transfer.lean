/-
Passing generators of lattices on classes along matrices both ways.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Basic

/-!
# One step

Matrices that carry lattices both ways pass a generator to a class each of whose colourings has
one partner in the class of the other web, if the round trip is a unit along the diagonal.  When a
partner serves two colourings, told apart by one coordinate, two matrices back are needed, whose
difference is `x_a - x_b` times a third.

## Main results

* `FloerLinks.ClassCyclic.HasGeneratorOn.transfer`: one partner each.
* `FloerLinks.ClassCyclic.HasGeneratorOn.transfer_pair`: two colourings to a partner.
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {Γ Δ : PlaneWeb} {a b : Fin N} {𝓐 : FunctionRing N}
  {S : Set (Fin Γ.numEdges → Finset (Fin N))} {T : Set (Fin Δ.numEdges → Finset (Fin N))}

/-- A function of the algebra stays in it along a map that keeps the coordinates in it. -/
theorem comp_mem_classAlgebra {π : S → T}
    (hπ : ∀ e, (fun γ => swapCoordinate a b T e (π γ)) ∈ classAlgebra 𝓐 a b S)
    {f : T → RatFunInt N} (hf : f ∈ classAlgebra 𝓐 a b T) :
    (fun γ => f (π γ)) ∈ classAlgebra 𝓐 a b S := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    exact hπ e
  | algebraMap c => exact (classAlgebra 𝓐 a b S).algebraMap_mem c
  | add f g _ _ hf hg => exact add_mem hf hg
  | mul f g _ _ hf hg => exact mul_mem hf hg

/-- The selection of a class, applied first, leaves one entry of a column. -/
theorem vecMul_select_eq {γ₀ : Fin Γ.numEdges → Finset (Fin N)} {g : ColourFunction N Γ}
    (hg : ∀ γ, Γ.IsColouring γ → γ ∉ classOf a b γ₀ → g γ = 0)
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N))
      (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N)}
    {x : ColourFunction N Γ} (hx : x ∈ colourSpan 𝓐 Γ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    (h : ∀ γ' ∈ classOf a b γ₀, γ' ≠ γ → M γ' δ = 0) :
    Matrix.vecMul x (Matrix.diagonal g * M) δ = x γ * (g γ * M γ δ) := by
  rw [← Matrix.diagonal_mul g M γ δ]
  refine Finset.sum_eq_single γ (fun γ' _ hne => ?_) fun hn => absurd (Finset.mem_univ _) hn
  show x γ' * (Matrix.diagonal g * M) γ' δ = 0
  rw [Matrix.diagonal_mul]
  by_cases hγ' : Γ.IsColouring γ'
  · by_cases hm : γ' ∈ classOf a b γ₀
    · rw [h γ' hm hne, mul_zero, mul_zero]
    · rw [hg γ' hγ' hm, zero_mul, mul_zero]
  · rw [eq_zero_of_mem hx hγ', zero_mul]

variable {γ₀ : Fin Γ.numEdges → Finset (Fin N)} {δ₀ : Fin Δ.numEdges → Finset (Fin N)}

/-- **One partner each.** -/
theorem HasGeneratorOn.transfer [IsClassRing a b 𝓐] (h : HasGeneratorOn 𝓐 a b (classOf a b δ₀))
    (π : classOf (Γ := Γ) a b γ₀ → classOf (Γ := Δ) a b δ₀)
    (hπ : ∀ e, (fun γ => swapCoordinate a b _ e (π γ)) ∈ classAlgebra 𝓐 a b (classOf a b γ₀))
    {A : Matrix (Fin Δ.numEdges → Finset (Fin N))
      (Fin Γ.numEdges → Finset (Fin N)) (RatFunInt N)}
    {B : Matrix (Fin Γ.numEdges → Finset (Fin N))
      (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N)}
    (hA : CarriesSpan 𝓐 A) (hB : CarriesSpan 𝓐 B)
    (hAcol : ∀ γ, ∀ δ ∈ classOf a b δ₀, δ ≠ (π γ).1 → A δ γ.1 = 0)
    (hBcol : ∀ γ, ∀ γ' ∈ classOf a b γ₀, γ' ≠ γ.1 → B γ' (π γ).1 = 0)
    (hne : ∀ γ, A (π γ).1 γ.1 * B γ.1 (π γ).1 ≠ 0)
    (hunit : ∀ γ, (A (π γ).1 γ.1 * B γ.1 (π γ).1)⁻¹ ∈ 𝓐) :
    HasGeneratorOn 𝓐 a b (classOf a b γ₀) := by
  obtain ⟨ω, hω, hω₀, hωv⟩ := h
  obtain ⟨g, hg, hg0, hg1⟩ := exists_classSelection (𝓐 := 𝓐) (a := a) (b := b) γ₀
  obtain ⟨g', hg', hg0', hg1'⟩ := exists_classSelection (𝓐 := 𝓐) (a := a) (b := b) δ₀
  set u := Matrix.vecMul ω (Matrix.diagonal g' * A)
  have hu : u ∈ colourSpan 𝓐 Γ := (hg'.mul hA).vecMul_mem hω
  have eu : ∀ γ, u γ.1 = ω (π γ).1 * (g' (π γ).1 * A (π γ).1 γ.1) := fun γ =>
    vecMul_select_eq hg0' hω (hAcol γ)
  have hu0 : ∀ γ : classOf a b γ₀, u γ.1 ≠ 0 := fun γ => by
    rw [eu]
    exact mul_ne_zero (hω₀ _ (π γ).2)
      (mul_ne_zero (hg1' _ (π γ).2).1 (left_ne_zero_of_mul (hne γ)))
  set k : classOf a b γ₀ → RatFunInt N := fun γ =>
    g' (π γ).1 * A (π γ).1 γ.1 * (g γ.1 * B γ.1 (π γ).1)
  have back : ∀ y ∈ colourSpan 𝓐 Γ,
      (fun γ : classOf a b γ₀ => y γ.1 * (g γ.1 * B γ.1 (π γ).1) / ω (π γ).1) ∈
        classAlgebra 𝓐 a b (classOf a b γ₀) := fun y hy => by
    have := comp_mem_classAlgebra hπ (hωv _ ((hg.mul hB).vecMul_mem hy))
    convert this using 2 with γ
    rw [vecMul_select_eq hg0 hy (hBcol γ)]
  have hk : k ∈ classAlgebra 𝓐 a b (classOf a b γ₀) := by
    convert back u hu using 1
    funext γ
    have := hω₀ _ (π γ).2
    rw [eu]
    field_simp
    ring
  have hk0 : ∀ γ, k γ ≠ 0 := fun γ => mul_ne_zero
    (mul_ne_zero (hg1' _ (π γ).2).1 (left_ne_zero_of_mul (hne γ)))
    (mul_ne_zero (hg1 _ γ.2).1 (right_ne_zero_of_mul (hne γ)))
  have hk1 : ∀ γ, (k γ)⁻¹ ∈ 𝓐 := fun γ => by
    rw [show (k γ)⁻¹ = (g' (π γ).1)⁻¹ * (g γ.1)⁻¹ * (A (π γ).1 γ.1 * B γ.1 (π γ).1)⁻¹ by
      simp only [k, mul_inv]; exact mul_mul_mul_comm _ _ _ _]
    exact mul_mem (mul_mem (hg1' _ (π γ).2).2 (hg1 _ γ.2).2) (hunit γ)
  refine ⟨u, hu, fun γ hγ => hu0 ⟨γ, hγ⟩, fun v hv => ?_⟩
  convert mul_mem (back v hv) (inv_mem_classAlgebra hk hk0 hk1) using 1
  funext γ
  have := hω₀ _ (π γ).2
  have := left_ne_zero_of_mul (hne γ)
  have := right_ne_zero_of_mul (hne γ)
  have := (hg1' _ (π γ).2).1
  have := (hg1 _ γ.2).1
  simp only [Pi.mul_apply, k, eu]
  field_simp

/-- **Two colourings to a partner.**  The coordinate `χ` tells them apart; back one matrix sees
those where it is `x_a - x_b`, the other those where it is zero. -/
theorem HasGeneratorOn.transfer_pair [IsClassRing a b 𝓐] (h : HasGeneratorOn 𝓐 a b (classOf a b δ₀))
    (π : classOf (Γ := Γ) a b γ₀ → classOf (Γ := Δ) a b δ₀)
    (hπ : ∀ e, (fun γ => swapCoordinate a b _ e (π γ)) ∈ classAlgebra 𝓐 a b (classOf a b γ₀))
    (hab : a ≠ b) {χ : classOf (Γ := Γ) a b γ₀ → RatFunInt N}
    (hχ : χ ∈ classAlgebra 𝓐 a b (classOf a b γ₀))
    (hχ01 : ∀ γ, χ γ = diagonal ℤ a b ∨ χ γ = 0)
    (hpair : ∀ γ, ∃ γ', π γ' = π γ ∧ χ γ' ≠ χ γ)
    {A : Matrix (Fin Δ.numEdges → Finset (Fin N))
      (Fin Γ.numEdges → Finset (Fin N)) (RatFunInt N)}
    {B₀ B₁ B₂ : Matrix (Fin Γ.numEdges → Finset (Fin N))
      (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N)}
    (hA : CarriesSpan 𝓐 A) (h₀ : CarriesSpan 𝓐 B₀) (h₁ : CarriesSpan 𝓐 B₁)
    (h₂ : CarriesSpan 𝓐 B₂) (hB : B₁ - B₂ = diagonal ℤ a b • B₀)
    (hAcol : ∀ γ, ∀ δ ∈ classOf a b δ₀, δ ≠ (π γ).1 → A δ γ.1 = 0)
    (h₁col : ∀ γ, χ γ ≠ 0 → ∀ γ' ∈ classOf a b γ₀, γ' ≠ γ.1 → B₁ γ' (π γ).1 = 0)
    (h₂col : ∀ γ, χ γ = 0 → ∀ γ' ∈ classOf a b γ₀, γ' ≠ γ.1 → B₂ γ' (π γ).1 = 0)
    (h₁unit : ∀ γ, χ γ ≠ 0 → A (π γ).1 γ.1 * B₁ γ.1 (π γ).1 ≠ 0 ∧
      (A (π γ).1 γ.1 * B₁ γ.1 (π γ).1)⁻¹ ∈ 𝓐)
    (h₂unit : ∀ γ, χ γ = 0 → A (π γ).1 γ.1 * B₂ γ.1 (π γ).1 ≠ 0 ∧
      (A (π γ).1 γ.1 * B₂ γ.1 (π γ).1)⁻¹ ∈ 𝓐) :
    HasGeneratorOn 𝓐 a b (classOf a b γ₀) := by
  classical
  obtain ⟨ω, hω, hω₀, hωv⟩ := h
  obtain ⟨g, hg, hg0, hg1⟩ := exists_classSelection (𝓐 := 𝓐) (a := a) (b := b) γ₀
  obtain ⟨g', hg', hg0', hg1'⟩ := exists_classSelection (𝓐 := 𝓐) (a := a) (b := b) δ₀
  set u := Matrix.vecMul ω (Matrix.diagonal g' * A)
  have hu : u ∈ colourSpan 𝓐 Γ := (hg'.mul hA).vecMul_mem hω
  have eu : ∀ γ, u γ.1 = ω (π γ).1 * (g' (π γ).1 * A (π γ).1 γ.1) := fun γ =>
    vecMul_select_eq hg0' hω (hAcol γ)
  have hA0 : ∀ γ, g' (π γ).1 * A (π γ).1 γ.1 ≠ 0 := fun γ => mul_ne_zero (hg1' _ (π γ).2).1 (by
    by_cases hc : χ γ = 0
    exacts [left_ne_zero_of_mul (h₂unit γ hc).1, left_ne_zero_of_mul (h₁unit γ hc).1])
  -- the values back, as functions on the class
  set back : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Δ.numEdges → Finset (Fin N))
      (RatFunInt N) → ColourFunction N Γ → classOf a b γ₀ → RatFunInt N := fun M y γ =>
    Matrix.vecMul y (Matrix.diagonal g * M) (π γ).1 / ω (π γ).1
  have hback : ∀ M, CarriesSpan 𝓐 M → ∀ y ∈ colourSpan 𝓐 Γ,
      back M y ∈ classAlgebra 𝓐 a b (classOf a b γ₀) := fun M hM y hy =>
    comp_mem_classAlgebra hπ (hωv _ ((hg.mul hM).vecMul_mem hy))
  have hdiff : ∀ y, back B₁ y - back B₂ y = fun γ => diagonal ℤ a b * back B₀ y γ := fun y => by
    funext γ
    show Matrix.vecMul y (Matrix.diagonal g * B₁) (π γ).1 / ω (π γ).1 -
      Matrix.vecMul y (Matrix.diagonal g * B₂) (π γ).1 / ω (π γ).1 = diagonal ℤ a b *
        (Matrix.vecMul y (Matrix.diagonal g * B₀) (π γ).1 / ω (π γ).1)
    rw [← sub_div, ← Pi.sub_apply, ← Matrix.vecMul_sub, ← Matrix.mul_sub, hB, Matrix.mul_smul,
      Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  have eval : ∀ y ∈ colourSpan 𝓐 Γ, ∀ γ,
      (χ γ ≠ 0 → back B₁ y γ = y γ.1 * (g γ.1 * B₁ γ.1 (π γ).1) / ω (π γ).1) ∧
      (χ γ = 0 → back B₂ y γ = y γ.1 * (g γ.1 * B₂ γ.1 (π γ).1) / ω (π γ).1) := fun y hy γ =>
    ⟨fun hc => by simp only [back]; rw [vecMul_select_eq hg0 hy (h₁col γ hc)],
      fun hc => by simp only [back]; rw [vecMul_select_eq hg0 hy (h₂col γ hc)]⟩
  have ratio : ∀ y ∈ colourSpan 𝓐 Γ, ∀ γ,
      (χ γ ≠ 0 → back B₁ y γ / back B₁ u γ = y γ.1 / u γ.1) ∧
      (χ γ = 0 → back B₂ y γ / back B₂ u γ = y γ.1 / u γ.1) := fun y hy γ => by
    have := hω₀ _ (π γ).2
    have := (hg1 _ γ.2).1
    constructor <;> intro hc
    · rw [(eval y hy γ).1 hc, (eval u hu γ).1 hc]
      have := right_ne_zero_of_mul (h₁unit γ hc).1
      field_simp
    · rw [(eval y hy γ).2 hc, (eval u hu γ).2 hc]
      have := right_ne_zero_of_mul (h₂unit γ hc).1
      field_simp
  have unit : ∀ γ,
      (χ γ ≠ 0 → back B₁ u γ ≠ 0 ∧ (back B₁ u γ)⁻¹ ∈ 𝓐) ∧
      (χ γ = 0 → back B₂ u γ ≠ 0 ∧ (back B₂ u γ)⁻¹ ∈ 𝓐) := fun γ => by
    have := hω₀ _ (π γ).2
    have key : ∀ M : Matrix (Fin Γ.numEdges → Finset (Fin N))
        (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N),
        A (π γ).1 γ.1 * M γ.1 (π γ).1 ≠ 0 →
        (A (π γ).1 γ.1 * M γ.1 (π γ).1)⁻¹ ∈ 𝓐 →
        u γ.1 * (g γ.1 * M γ.1 (π γ).1) / ω (π γ).1 ≠ 0 ∧
          (u γ.1 * (g γ.1 * M γ.1 (π γ).1) / ω (π γ).1)⁻¹ ∈ 𝓐 := by
      intro M hM hM'
      rw [show u γ.1 * (g γ.1 * M γ.1 (π γ).1) / ω (π γ).1 =
        g' (π γ).1 * g γ.1 * (A (π γ).1 γ.1 * M γ.1 (π γ).1) by rw [eu]; field_simp]
      refine ⟨mul_ne_zero (mul_ne_zero (hg1' _ (π γ).2).1 (hg1 _ γ.2).1) hM, ?_⟩
      rw [mul_inv, mul_inv]
      exact mul_mem (mul_mem (hg1' _ (π γ).2).2 (hg1 _ γ.2).2) hM'
    exact ⟨fun hc => (eval u hu γ).1 hc ▸ key B₁ (h₁unit γ hc).1 (h₁unit γ hc).2,
      fun hc => (eval u hu γ).2 hc ▸ key B₂ (h₂unit γ hc).1 (h₂unit γ hc).2⟩
  -- the values back only depend on the partner, and each partner has one colouring of either kind
  have hdep : ∀ M y γ γ', π γ = π γ' → back M y γ = back M y γ' := fun M y γ γ' e => by
    simp only [back, e]
  have both : ∀ γ, (back B₁ u γ ≠ 0 ∧ (back B₁ u γ)⁻¹ ∈ 𝓐) ∧
      (back B₂ u γ ≠ 0 ∧ (back B₂ u γ)⁻¹ ∈ 𝓐) := fun γ => by
    obtain ⟨γ', he, hne⟩ := hpair γ
    by_cases hc : χ γ = 0
    · refine ⟨?_, (unit γ).2 hc⟩
      rw [← hdep _ _ _ _ he]
      exact (unit γ').1 fun h0 => hne (h0.trans hc.symm)
    · refine ⟨(unit γ).1 hc, ?_⟩
      rw [← hdep _ _ _ _ he]
      exact (unit γ').2 ((hχ01 γ').resolve_left fun h0 =>
        hne (h0.trans ((hχ01 γ).resolve_right hc).symm))
  have i₁ := inv_mem_classAlgebra (hback B₁ h₁ u hu) (fun γ => (both γ).1.1) fun γ => (both γ).1.2
  have i₂ := inv_mem_classAlgebra (hback B₂ h₂ u hu) (fun γ => (both γ).2.1) fun γ => (both γ).2.2
  refine ⟨u, hu, fun γ hγ => ?_, fun v hv => ?_⟩
  · rw [eu ⟨γ, hγ⟩]
    exact mul_ne_zero (hω₀ _ (π ⟨γ, hγ⟩).2) (hA0 ⟨γ, hγ⟩)
  convert add_mem (mul_mem (hback B₂ h₂ v hv) i₂) (mul_mem hχ
    (mul_mem (mul_mem (sub_mem (mul_mem (hback B₀ h₀ v hv) (hback B₂ h₂ u hu))
      (mul_mem (hback B₂ h₂ v hv) (hback B₀ h₀ u hu))) i₁) i₂)) using 1
  funext γ
  have d := diagonal_ne_zero (R := ℤ) hab
  have e₁ := congrFun (hdiff v) γ
  have e₂ := congrFun (hdiff u) γ
  simp only [Pi.sub_apply] at e₁ e₂
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  rcases hχ01 γ with hc | hc
  · rw [← (ratio v hv γ).1 (hc ▸ d), hc]
    have := (both γ).1.1
    have := (both γ).2.1
    field_simp
    linear_combination back B₂ u γ * e₁ - back B₂ v γ * e₂
  · rw [← (ratio v hv γ).2 hc, hc, zero_mul, add_zero, div_eq_mul_inv]

end FloerLinks.ClassCyclic
