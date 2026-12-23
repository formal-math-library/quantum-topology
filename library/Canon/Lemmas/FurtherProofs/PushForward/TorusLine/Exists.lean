/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Bott

/-!
# The line of degree one exists

The two theta functions of degree one without common zeros give a line on the product of two
circles.  Its transitions along the fibres of the covering by the plane determine the class of
every line built from it, and so the properties of `KTheory.SpaceK.IsTorusLine`.

## Main results

* `KTheory.SpaceK.exists_isTorusLine`: there is a class with these properties.
-/

noncomputable section

open Matrix Topology
open scoped ComplexOrder FourierTransform OnePoint

namespace KTheory.SpaceK

variable {G : Type*} [Group G] [TopologicalSpace G]

variable (G) in
/-- The line with the section `(θ, θ')`. -/
theorem exists_hasSection_torus : ∃ ℓ : SpaceK G (Circle × Circle),
    HasSection (Prod.map 𝐞 𝐞) (fun P Q : ℝ × ℝ => 𝐞 (P.1 * (Q.2 - P.2))) ℓ := by
  refine exists_hasSection
    (isOpenQuotientMap_fourierChar.prodMap isOpenQuotientMap_fourierChar).isQuotientMap
    (s := fun P => ![theta P.1 P.2, theta' P.1 P.2]) ?_ (fun P h => ?_) fun P Q h => ?_
  · exact continuous_pi (Fin.forall_fin_two.2 ⟨continuous_theta, continuous_theta'⟩)
  · have h1 := (theta_eq_zero (congrFun h 0)).symm.trans (theta'_eq_zero (congrFun h 1))
    norm_num at h1
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact funext (Fin.forall_fin_two.2 ⟨theta_eq h1 h2, theta'_eq h1 h2⟩)

section

variable {ℓ : SpaceK G (Circle × Circle)}
  (hℓ : HasSection (Prod.map 𝐞 𝐞) (fun P Q : ℝ × ℝ => 𝐞 (P.1 * (Q.2 - P.2))) ℓ)

include hℓ

/-- The transitions of a pull-back. -/
theorem HasSection.pull_torus {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {p : P → X}
    (f : C(X, Circle × Circle)) (g : P → ℝ × ℝ) (hg : Continuous g)
    (h : ∀ x, Prod.map 𝐞 𝐞 (g x) = f (p x)) :
    HasSection p (fun x y => 𝐞 ((g x).1 * ((g y).2 - (g x).2))) (pull f ℓ) :=
  HasFrame.pull hℓ f hg h

/-- Trivial where the second variable is one. -/
theorem pull_one_torus :
    pull ⟨fun p : Circle => (p, (1 : Circle)), by fun_prop⟩ ℓ = one G _ :=
  HasFrame.unique isOpenQuotientMap_fourierChar.isQuotientMap
    ((hℓ.pull_torus _ (fun x => (x, 0)) (by fun_prop) fun x => by simp).congr fun x y _ => by simp)
    (hasSection_one G Real.continuous_fourierChar)

/-- Multiplicative in the first variable. -/
theorem pull_mul_left_torus :
    pull ⟨fun p : Circle × Circle × Circle => (p.1 * p.2.1, p.2.2), by fun_prop⟩ ℓ =
      mul (pull ⟨fun p => (p.1, p.2.2), by fun_prop⟩ ℓ)
        (pull ⟨fun p => (p.2.1, p.2.2), by fun_prop⟩ ℓ) := by
  have hq := isOpenQuotientMap_fourierChar
  refine HasFrame.unique (hq.prodMap (hq.prodMap hq)).isQuotientMap
    (hℓ.pull_torus _ (fun x => (x.1 + x.2.1, x.2.2)) (by fun_prop) fun x => by
      simp [AddChar.map_add_eq_mul])
    (((hℓ.pull_torus _ (fun x => (x.1, x.2.2)) (by fun_prop) fun x => rfl).mul
      (hℓ.pull_torus _ (fun x => (x.2.1, x.2.2)) (by fun_prop) fun x => rfl)).congr
      fun x y _ => ?_)
  simp [add_mul, AddChar.map_add_eq_mul]

/-- Additive in the second variable, up to the trivial line. -/
theorem pull_mul_right_torus :
    pull ⟨fun p : Circle × Circle × Circle => (p.1, p.2.1 * p.2.2), by fun_prop⟩ ℓ + one G _ =
      pull ⟨fun p => (p.1, p.2.1), by fun_prop⟩ ℓ +
        pull ⟨fun p => (p.1, p.2.2), by fun_prop⟩ ℓ := by
  have hq := isOpenQuotientMap_fourierChar
  have hq' := (hq.prodMap (hq.prodMap hq)).isQuotientMap
  let α (x : ℝ × ℝ × ℝ) : ℂ := theta x.1 x.2.1
  let β (x : ℝ × ℝ × ℝ) : ℂ := theta' x.1 x.2.2
  have hα : Continuous α := continuous_theta.comp (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1))
    (by fun_prop)
  have hβ : Continuous β := continuous_theta'.comp (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.2))
    (by fun_prop)
  let d (x : ℝ × ℝ × ℝ) : ℂ := star (α x) * α x + star (β x) * β x
  have hd (x : ℝ × ℝ × ℝ) : d x ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (star_mul_self_nonneg _)
      (star_mul_self_nonneg _)).1 h
    have h3 := (theta_eq_zero ((mul_eq_zero.1 h1).elim star_eq_zero.1 id)).symm.trans
      (theta'_eq_zero ((mul_eq_zero.1 h2).elim star_eq_zero.1 id))
    norm_num at h3
  have h1 : Continuous fun _ : ℝ × ℝ × ℝ => (1 : Matrix Unit Unit ℂ) := continuous_const
  refine (HasFrame.unique hq' (HasFrame.change (HasFrame.add
    (hℓ.pull_torus _ (fun x => (x.1, x.2.1)) (by fun_prop) fun x => rfl)
    (hℓ.pull_torus _ (fun x => (x.1, x.2.2)) (by fun_prop) fun x => rfl))
    (B := fun x => fromBlocks (β x • 1) (-star (α x) • 1) (α x • 1) (star (β x) • 1))
    (B' := fun x => (d x)⁻¹ •
      fromBlocks (star (β x) • 1) (star (α x) • 1) (-α x • 1) (β x • 1))
    ?_ ?_ (fun x => ?_) fun x y h => ?_) (HasFrame.add (hℓ.pull_torus _
      (fun x => (x.1, x.2.1 + x.2.2)) (by fun_prop) fun x => by
      simp [AddChar.map_add_eq_mul]) (hasSection_one G hq'.continuous))).symm
  · exact (hβ.smul h1).matrix_fromBlocks (hα.star.neg.smul h1) (hα.smul h1) (hβ.star.smul h1)
  · exact (((hα.star.mul hα).add (hβ.star.mul hβ)).inv₀ hd).smul
      ((hβ.star.smul h1).matrix_fromBlocks (hα.star.smul h1) (hα.neg.smul h1) (hβ.smul h1))
  · rw [Matrix.smul_mul, fromBlocks_multiply, inv_smul_eq_iff₀ (hd x), ← fromBlocks_one,
      fromBlocks_smul, fromBlocks_inj]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul, smul_zero]
    refine ⟨congrArg (· • 1) ?_, ?_, ?_, congrArg (· • 1) ?_⟩
    · simp only [d]; ring
    · exact (congrArg (· • 1) (by ring)).trans (zero_smul _ _)
    · exact (congrArg (· • 1) (by ring)).trans (zero_smul _ _)
    · simp only [d]; ring
  · have h2 := (Prod.ext_iff.1 h).1
    have h3 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
    have h4 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
    have h5 : α y = 𝐞 (x.1 * (y.2.1 - x.2.1)) * α x := theta_eq h2 h3
    have h6 : β y = 𝐞 (x.1 * (y.2.2 - x.2.2)) * β x := theta'_eq h2 h4
    have h7 : 𝐞 (x.1 * (y.2.1 + y.2.2 - (x.2.1 + x.2.2))) =
        𝐞 (x.1 * (y.2.1 - x.2.1)) * 𝐞 (x.1 * (y.2.2 - x.2.2)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    have h8 (u : Circle) : star (u : ℂ) * u = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.zero_mul, smul_smul, smul_zero, add_zero, zero_add, h5, h6, h7,
      star_mul, Circle.coe_mul]
    refine ⟨congrArg (· • 1) ?_, congrArg (· • 1) ?_, congrArg (· • 1) ?_, congrArg (· • 1) ?_⟩
    · ring
    · linear_combination -star (α x) * h8 (𝐞 (x.1 * (y.2.1 - x.2.1)))
    · ring
    · linear_combination star (β x) * h8 (𝐞 (x.1 * (y.2.2 - x.2.2)))

/-- The class of every line with theta functions of type `B`. -/
theorem ofIdem_eq_torus {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {κ : Type} [Fintype κ]
    [DecidableEq κ] (e : Matrix κ κ C(Torus n, ℂ)) (he : IsIdempotentElem e)
    (s : (Fin n → ℝ) × (Fin n → ℝ) → κ → ℂ) (hs : Continuous s) (h0 : ∀ p, s p ≠ 0)
    (h1 : ∀ p v, (e.map fun f => f (fun i => Circle.exp (2 * Real.pi * p.1 i),
        fun i => Circle.exp (2 * Real.pi * p.2 i))) *ᵥ v = v ↔ ∃ c : ℂ, v = c • s p)
    (h2 : ∀ p (a b : Fin n → ℤ), s (p.1 + (fun i => (a i : ℝ)), p.2 + fun i => (b i : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, ∑ j, (p.1 i * B i j * b j : ℝ)) • s p) :
    ofIdem e he = thetaClass ℓ B := by
  let q : (Fin n → ℝ) → Fin n → Circle := Pi.map fun _ => 𝐞
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.piMap fun _ => isOpenQuotientMap_fourierChar
  have hp := hq.prodMap hq
  have h3 (x : (Fin n → ℝ) × (Fin n → ℝ)) (v : κ → ℂ) :
      e.map (eval (Prod.map q q x)) *ᵥ v = v ↔ ∃ c : ℂ, v = c • s x := h1 x v
  let c (x y : (Fin n → ℝ) × (Fin n → ℝ)) : ℂ :=
    ∏ i, (𝐞 (x.1 i * (∑ j, B i j * y.2 j - ∑ j, B i j * x.2 j)) : ℂ)
  have h4 : HasSection (Prod.map q q) c (thetaClass ℓ B) :=
    HasSection.prod hp.continuous fun i => hℓ.pull_torus _
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => (x.1 i, ∑ j, B i j * x.2 j)) (by fun_prop) fun x =>
      Prod.ext rfl ((fourierChar_sum ..).trans (Finset.prod_congr rfl fun j _ => by
        rw [← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]; rfl))
  refine HasFrame.unique hp.isQuotientMap (hasSection_ofIdem hp.continuous he hs h0
    (fun x => (h3 x _).2 ⟨1, (one_smul _ _).symm⟩) (fun x v => (h3 x _).1 ?_) fun x y h => ?_) h4
  · rw [mulVec_mulVec, ← Matrix.map_mul, he.eq]
  · obtain ⟨y₁, y₂⟩ := y
    choose a ha using fun i => fourierChar_eq_iff.1 (congrFun (Prod.ext_iff.1 h).1 i)
    choose b hb using fun i => fourierChar_eq_iff.1 (congrFun (Prod.ext_iff.1 h).2 i)
    obtain rfl : y₁ = x.1 + fun i => (a i : ℝ) := funext ha
    obtain rfl : y₂ = x.2 + fun i => (b i : ℝ) := funext hb
    refine (h2 x a b).trans (congrArg (· • s x) ?_)
    have h5 : c x (x.1 + fun i => (a i : ℝ), x.2 + fun i => (b i : ℝ)) =
        𝐞 (∑ i, ∑ j, x.1 i * B i j * b j) := by
      rw [coe_fourierChar_sum]
      refine Finset.prod_congr rfl fun i _ => congrArg (fun t => (𝐞 t : ℂ)) ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]
      ring
    rw [h5, Real.fourierChar_apply]
    push_cast
    ring_nf

end

variable (G) in
/-- **The line of degree one on the product of two circles exists.** -/
theorem exists_isTorusLine : ∃ ℓ : SpaceK G (Circle × Circle), IsTorusLine ℓ := by
  obtain ⟨ℓ, hℓ⟩ := exists_hasSection_torus G
  exact ⟨ℓ, pull_mul_right_torus hℓ, pull_mul_left_torus hℓ, pull_one_torus hℓ,
    ofIdem_eq_torus hℓ, 1, fun r _ hr hb c h1 h2 => by
      rw [Units.val_one, one_smul]
      exact eq_one_add_bott hℓ hr hb c h1 h2⟩

end KTheory.SpaceK
