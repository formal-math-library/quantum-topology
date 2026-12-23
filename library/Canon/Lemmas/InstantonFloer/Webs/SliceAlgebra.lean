/-
The symbol of the extended Hessian and the complex structure of a vector of length one.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderAlgebra

/-!
# The symbol of the extended Hessian

At a point of a 3-dimensional space with the metric `G` a vector `f` gives the complex structure `I`
of pairs `(h, b)` whose matrix is `-Jᵀ`, where `J` is `InstantonWeb.Dolbeault.fieldStructure G f`.
The symbol of the extended Hessian commutes with it.

## Main definitions

* `InstantonWeb.Dolbeault.symbolMatrix`: the symbol of the extended Hessian.
* `InstantonWeb.Dolbeault.normalMatrix`: the map `(h, b) ↦ (h, -b(f) f♭)`.

## Main results

* `InstantonWeb.Dolbeault.symbolMatrix_mul`: the symbol commutes with the complex structure.
* `InstantonWeb.Dolbeault.fieldStructure_mul_self`: the square of the complex structure.
* `InstantonWeb.Dolbeault.normalMatrix_mul`: `(h, b) ↦ (h, -b(f) f♭)` anticommutes with it.
-/

open scoped Matrix

noncomputable section

namespace InstantonWeb.Dolbeault

variable (G : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → ℝ)

/-- The symbol of the extended Hessian at the covector `dx_μ`, on pairs `(h, b)`. -/
def symbolMatrix (μ : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 0 (G⁻¹ μ)) fun k =>
    Fin.cons (-(Pi.single μ 1 : Fin 3 → ℝ) k) fun ν => (√G.det)⁻¹ * (G k ⨯₃ Pi.single μ 1) ν)

/-- The map `(h, b) ↦ (h, -b(f) f♭)` of pairs. -/
def normalMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun k => Fin.cons 0 fun ν => -((G *ᵥ f) k * f ν))

variable {G f}

/-- The entries of a metric. -/
private theorem exists_entries (hG : G.PosDef) : ∃ a b c d e k : ℝ,
    G = !![a, b, c; b, d, e; c, e, k] ∧ (√G.det)⁻¹ * (√G.det)⁻¹ *
      (a * d * k - a * e * e - b * b * k + b * e * c + c * b * e - c * d * c) = 1 := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h10 : G 1 0 = G 0 1 := congrFun₂ hs 0 1
  have h20 : G 2 0 = G 0 2 := congrFun₂ hs 0 2
  have h21 : G 2 1 = G 1 2 := congrFun₂ hs 1 2
  have h := Matrix.det_fin_three G
  rw [h10, h20, h21] at h
  refine ⟨G 0 0, G 0 1, G 0 2, G 1 1, G 1 2, G 2 2, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h20, h21]
  · rw [← h, ← mul_inv, Real.mul_self_sqrt hG.det_pos.le, inv_mul_cancel₀ hG.det_pos.ne']

/-- The symbol of the extended Hessian commutes with the complex structure of a vector. -/
theorem symbolMatrix_mul (hG : G.PosDef) (μ : Fin 3) :
    symbolMatrix G μ * (fieldStructure G f)ᵀ = (fieldStructure G f)ᵀ * symbolMatrix G μ := by
  have hi : G⁻¹ = ((√G.det)⁻¹ * (√G.det)⁻¹) • G.adjugate := by
    rw [Matrix.inv_def, ← mul_inv, Real.mul_self_sqrt hG.det_pos.le, Ring.inverse_eq_inv']
  obtain ⟨a, b, c, d, e, k, h, hc⟩ := exists_entries hG
  unfold symbolMatrix fieldStructure
  rw [hi]
  generalize (√G.det)⁻¹ = s at hc ⊢
  subst h
  rw [Matrix.adjugate_fin_three]
  ext ρ σ
  simp only [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), Fin.sum_univ_three]
  refine Fin.cases ?_ (fun i => ?_) ρ <;> refine Fin.cases ?_ (fun j => ?_) σ <;>
    simp only [Matrix.of_apply, Matrix.transpose_apply, Fin.cons_zero, Fin.cons_succ, cross_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, Pi.neg_apply]
  · fin_cases μ <;> simp <;> grind
  · fin_cases μ <;> fin_cases j <;> simp <;> grind
  · fin_cases μ <;> fin_cases i <;> simp <;> grind
  · fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp <;> grind

private theorem sum_mul_cross (hG : Gᵀ = G) (l : Fin 3) :
    ∑ k, f k * ((G *ᵥ f) ⨯₃ G k) l = 0 := by
  have h : ∑ k, f k • G k = G *ᵥ f := by
    ext l
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans
      (congrArg (· * f k) (congrFun₂ hG l k))
  have h' : ∑ k, f k • ((G *ᵥ f) ⨯₃ G k) = 0 := by
    simp only [← map_smul, ← map_sum, h, cross_self]
  simpa using congrFun h' l

private theorem sum_cross_mul (v w : Fin 3 → ℝ) : ∑ k, (v ⨯₃ w) k * v k = 0 :=
  (dotProduct_comm _ _).trans (dot_self_cross v w)

/-- The complex structure of a vector of length one has the square `-1`. -/
theorem fieldStructure_mul_self (hG : G.PosDef) (hf : f ⬝ᵥ G *ᵥ f = 1) :
    fieldStructure G f * fieldStructure G f = -1 := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h1 := sum_mul_cross (f := f) hs
  have h2 (l : Fin 3) := sum_cross_mul (G *ᵥ f) (G l)
  have h3 (b : Fin 3 → ℝ) (k : Fin 3) : crossForm G f b k =
      -∑ ν, fieldStructure G f ν.succ k.succ * b ν := by
    simp only [crossForm, fieldStructure_succ_succ, Fin.sum_univ_three, smul_eq_mul, cross_apply]
    simp
    ring
  ext ρ σ
  rw [Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]
  refine Fin.cases ?_ (fun k => ?_) ρ <;> refine Fin.cases ?_ (fun l => ?_) σ
  · have h4 : ∑ k : Fin 3, fieldStructure G f 0 k.succ * fieldStructure G f k.succ 0 =
        -(f ⬝ᵥ G *ᵥ f) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [fieldStructure_zero_succ, fieldStructure_succ_zero]
        ring
    rw [h4, hf, fieldStructure_zero_zero]
    simp
  · have h4 : ∑ k : Fin 3, fieldStructure G f 0 k.succ * fieldStructure G f k.succ l.succ =
        -(√G.det)⁻¹ * ∑ k, ((G *ᵥ f) ⨯₃ G l) k * (G *ᵥ f) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [fieldStructure_zero_succ, fieldStructure_succ_succ]
        ring
    rw [h4, h2, fieldStructure_zero_zero, Matrix.neg_apply,
      Matrix.one_apply_ne (Fin.succ_ne_zero l).symm]
    simp
  · have h4 : ∑ l : Fin 3, fieldStructure G f k.succ l.succ * fieldStructure G f l.succ 0 =
        (√G.det)⁻¹ * ∑ l, f l * ((G *ᵥ f) ⨯₃ G l) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [fieldStructure_succ_succ, fieldStructure_succ_zero]
        ring
    rw [h4, h1, fieldStructure_zero_zero, Matrix.neg_apply,
      Matrix.one_apply_ne (Fin.succ_ne_zero k)]
    simp
  · have h4 := crossForm_crossForm hG hf (Pi.single k 1 : Fin 3 → ℝ) l
    simp only [h3, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_neg, Finset.sum_neg_distrib, neg_neg] at h4
    have h5 : ∑ m : Fin 3, fieldStructure G f k.succ m.succ * fieldStructure G f m.succ l.succ =
        ∑ m : Fin 3, fieldStructure G f m.succ l.succ * fieldStructure G f k.succ m.succ :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [h5, h4, fieldStructure_succ_zero, fieldStructure_zero_succ, Matrix.neg_apply,
      Matrix.one_apply]
    simp only [Fin.succ_inj, eq_comm (a := l)]
    ring

/-- The map `(h, b) ↦ (h, -b(f) f♭)` anticommutes with the complex structure. -/
theorem normalMatrix_mul (hG : G.PosDef) (hf : f ⬝ᵥ G *ᵥ f = 1) :
    normalMatrix G f * (fieldStructure G f)ᵀ = -((fieldStructure G f)ᵀ * normalMatrix G f) := by
  have hs : Gᵀ = G := hG.isHermitian.eq
  have h1 := sum_mul_cross (f := f) hs
  have h2 (l : Fin 3) := sum_cross_mul (G *ᵥ f) (G l)
  have hf' : ∑ k, f k * (G *ᵥ f) k = 1 := hf
  ext ρ σ
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 3),
    Fin.sum_univ_succ (n := 3)]
  refine Fin.cases ?_ (fun k => ?_) ρ <;> refine Fin.cases ?_ (fun l => ?_) σ <;>
    simp only [normalMatrix, fieldStructure, Matrix.of_apply, Matrix.transpose_apply, Fin.cons_zero,
      Fin.cons_succ, Pi.zero_apply, Pi.neg_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, neg_zero, one_mul, mul_one, neg_neg, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
  · simp only [← mul_assoc, ← Finset.sum_mul, hf', one_mul]
  · simp only [mul_assoc, ← Finset.mul_sum, hf', mul_one]
  · have h3 : ∑ i, (G *ᵥ f) k * f i * ((√G.det)⁻¹ * ((G *ᵥ f) ⨯₃ G i) l) =
        (G *ᵥ f) k * (√G.det)⁻¹ * ∑ i, f i * ((G *ᵥ f) ⨯₃ G i) l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ i, (√G.det)⁻¹ * ((G *ᵥ f) ⨯₃ G k) i * ((G *ᵥ f) i * f l) =
        (√G.det)⁻¹ * f l * ∑ i, ((G *ᵥ f) ⨯₃ G k) i * (G *ᵥ f) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h3, h4, h1, h2]
    simp

end InstantonWeb.Dolbeault
