/-
The almost complex structure of a cylinder over a 3-dimensional space, on 1-forms and 2-forms.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderDolbeault

/-!
# Linear algebra of the almost complex structure of a cylinder

At a point of `ℝ × ℝ³` let `J` be the almost complex structure that carries `∂/∂t` to a vector `f`
of length one.  A self-dual 2-form is given by its part `dt ∧ b`, and the action of `J` on 2-forms
is expressed by `f` and the vector product.

## Main definitions

* `InstantonWeb.Dolbeault.crossForm`: the form `*(f♭ ∧ b)` of a 1-form `b`.
* `InstantonWeb.Dolbeault.timePart`: the part `dt ∧ b` of twice the self-dual part of a 2-form.

## Main results

* `InstantonWeb.Dolbeault.crossForm_crossForm`: the double vector product with `f`.
* `InstantonWeb.Dolbeault.sub_sum_fieldStructure`, `sum_fieldStructure_add`: the 2-forms
  `p - p (J ·, J ·)` and `p (J ·, ·) + p (·, J ·)`.
-/

open scoped Matrix

noncomputable section

namespace InstantonWeb.Dolbeault

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Matrix (Fin 3) (Fin 3) ℝ} {f : Fin 3 → ℝ}

theorem fieldStructure_zero_zero : fieldStructure G f 0 0 = 0 := rfl

theorem fieldStructure_zero_succ (k : Fin 3) : fieldStructure G f 0 k.succ = -(G *ᵥ f) k := rfl

theorem fieldStructure_succ_zero (k : Fin 3) : fieldStructure G f k.succ 0 = f k := rfl

theorem fieldStructure_succ_succ (k l : Fin 3) :
    fieldStructure G f k.succ l.succ = (√G.det)⁻¹ * ((G *ᵥ f) ⨯₃ (G l)) k :=
  rfl

/-- The 1-form `*(f♭ ∧ b)` of a 1-form `b` and a vector `f`, for the metric `G`. -/
def crossForm (G : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → ℝ) (b : Fin 3 → V) (k : Fin 3) : V :=
  (√G.det)⁻¹ • ∑ d, G k d • ((G *ᵥ f) (d + 1) • b (d + 2) - (G *ᵥ f) (d + 2) • b (d + 1))

/-- The components with one index in time of twice the self-dual part of a 2-form `p`, for the
metric `dt² + G`. -/
def timePart (G : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 4 → Fin 4 → V) (k : Fin 3) : V :=
  p 0 k.succ + (√G.det)⁻¹ • ∑ d, G k d • p (d + 1).succ (d + 2).succ

theorem crossForm_add (b b' : Fin 3 → V) (k : Fin 3) :
    crossForm G f (b + b') k = crossForm G f b k + crossForm G f b' k := by
  simp only [crossForm, Fin.sum_univ_three, Pi.add_apply]
  module

theorem crossForm_smul (c : ℝ) (b : Fin 3 → V) (k : Fin 3) :
    crossForm G f (c • b) k = c • crossForm G f b k := by
  simp only [crossForm, Fin.sum_univ_three, Pi.smul_apply]
  module

theorem crossForm_flat (v : V) (k : Fin 3) : crossForm G f (fun l => (G *ᵥ f) l • v) k = 0 := by
  have h (d : Fin 3) : (G *ᵥ f) (d + 1) • (G *ᵥ f) (d + 2) • v -
      (G *ᵥ f) (d + 2) • (G *ᵥ f) (d + 1) • v = 0 := by module
  simp [crossForm, h]

private theorem inv_sqrt_det (hG : G.PosDef) : (√G.det)⁻¹ * (√G.det)⁻¹ * G.det = 1 := by
  have h := hG.det_pos
  rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

private theorem fin_three_add :
    (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The vector product with a vector is orthogonal to it. -/
theorem sum_crossForm (hG : Gᵀ = G) (b : Fin 3 → V) : ∑ ν, f ν • crossForm G f b ν = 0 := by
  have h10 : G 1 0 = G 0 1 := congrFun₂ hG 0 1
  have h20 : G 2 0 = G 0 2 := congrFun₂ hG 0 2
  have h21 : G 2 1 = G 1 2 := congrFun₂ hG 1 2
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_add
  simp only [crossForm, Fin.sum_univ_three, Matrix.mulVec, dotProduct, zero_add, h10, h20, h21, e1,
    e2, e3, e4]
  module

private theorem self_eq_zero {p : Fin 4 → Fin 4 → V} (hp : ∀ μ ν, p ν μ = -p μ ν) (μ : Fin 4) :
    p μ μ = 0 := by
  have h : (2 : ℝ) • p μ μ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hp μ μ]
    exact neg_add_cancel _
  exact (smul_eq_zero_iff_right two_ne_zero).1 h

/-- The double vector product with a vector of length one. -/
theorem crossForm_crossForm (hG : G.PosDef) (hf : f ⬝ᵥ G *ᵥ f = 1) (b : Fin 3 → V) (k : Fin 3) :
    crossForm G f (crossForm G f b) k = (G *ᵥ f) k • ∑ ν, f ν • b ν - b k := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h10 : G 1 0 = G 0 1 := congrFun₂ hs 0 1
  have h20 : G 2 0 = G 0 2 := congrFun₂ hs 0 2
  have h21 : G 2 1 = G 1 2 := congrFun₂ hs 1 2
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_add
  have key : (G *ᵥ f) k • ∑ ν, f ν • b ν - b k = ((√G.det)⁻¹ * (√G.det)⁻¹ * G.det) •
      ((G *ᵥ f) k • ∑ ν, f ν • b ν - (f ⬝ᵥ G *ᵥ f) • b k) := by
    rw [inv_sqrt_det hG, one_smul, hf, one_smul]
  rw [key]
  simp only [crossForm, Fin.sum_univ_three, Matrix.mulVec, dotProduct, zero_add, e1, e2, e3, e4]
  generalize (√G.det)⁻¹ = c
  rw [Matrix.det_fin_three]
  fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h10, h20, h21]
    <;> module

/-- The time part of the 2-form `p - p (J ·, J ·)`. -/
theorem sub_sum_fieldStructure (hG : G.PosDef) (hf : f ⬝ᵥ G *ᵥ f = 1) {p : Fin 4 → Fin 4 → V}
    (hp : ∀ μ ν, p ν μ = -p μ ν) (k : Fin 3) :
    p 0 k.succ - ∑ β, fieldStructure G f β k.succ • ∑ α, fieldStructure G f α 0 • p α β =
      timePart G p k - (G *ᵥ f) k • ∑ ν, f ν • timePart G p ν := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h10 : G 1 0 = G 0 1 := congrFun₂ hs 0 1
  have h20 : G 2 0 = G 0 2 := congrFun₂ hs 0 2
  have h21 : G 2 1 = G 1 2 := congrFun₂ hs 1 2
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_add
  have h0 := self_eq_zero hp
  have key : timePart G p k = p 0 k.succ +
      (f ⬝ᵥ G *ᵥ f) • (√G.det)⁻¹ • ∑ d, G k d • p (d + 1).succ (d + 2).succ := by
    rw [hf, one_smul, timePart]
  rw [key, Fin.sum_univ_succ, fieldStructure_zero_succ]
  simp only [Fin.sum_univ_succ (n := 3), fieldStructure_zero_zero, fieldStructure_succ_zero,
    fieldStructure_succ_succ, timePart, Fin.sum_univ_three, h0, hp 0 (Fin.succ _),
    hp (Fin.succ 0) (Fin.succ 1), hp (Fin.succ 0) (Fin.succ 2), hp (Fin.succ 1) (Fin.succ 2),
    zero_add, e1, e2, e3, e4, Matrix.mulVec, dotProduct, cross_apply]
  generalize (√G.det)⁻¹ = c
  fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h10, h20, h21] <;> module

/-- The time part of the 2-form `p (J ·, ·) + p (·, J ·)`. -/
theorem sum_fieldStructure_add (hG : G.PosDef) {p : Fin 4 → Fin 4 → V}
    (hp : ∀ μ ν, p ν μ = -p μ ν) (k : Fin 3) :
    ∑ α, fieldStructure G f α 0 • p α k.succ + ∑ β, fieldStructure G f β k.succ • p 0 β =
      -crossForm G f (timePart G p) k := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h10 : G 1 0 = G 0 1 := congrFun₂ hs 0 1
  have h20 : G 2 0 = G 0 2 := congrFun₂ hs 0 2
  have h21 : G 2 1 = G 1 2 := congrFun₂ hs 1 2
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_add
  have h0 := self_eq_zero hp
  have key : ∑ α, fieldStructure G f α 0 • p α k.succ =
      ((√G.det)⁻¹ * (√G.det)⁻¹ * G.det) • ∑ α, fieldStructure G f α 0 • p α k.succ := by
    rw [inv_sqrt_det hG, one_smul]
  rw [key]
  simp only [Fin.sum_univ_succ (n := 3), fieldStructure_zero_zero, fieldStructure_succ_zero,
    fieldStructure_zero_succ, fieldStructure_succ_succ, crossForm, timePart, Fin.sum_univ_three, h0,
    hp (Fin.succ 0) (Fin.succ 2), zero_add, e1, e2, e3, e4, Matrix.mulVec, dotProduct, cross_apply]
  generalize (√G.det)⁻¹ = c
  rw [Matrix.det_fin_three]
  fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h0,
    hp (Fin.succ 0) (Fin.succ 1), hp (Fin.succ 0) (Fin.succ 2), hp (Fin.succ 1) (Fin.succ 2),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h10, h20, h21] <;> module

end InstantonWeb.Dolbeault
