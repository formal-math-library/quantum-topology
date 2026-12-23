/-
Levi-Civita data over an algebra of functions, and metrics in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Tensor.Quadratic
import Canon.Lemmas.Riemannian.Tensor.SmoothAlgebra

/-!
# Levi-Civita data and metrics in coordinates

`TensorCalc.LeviCivita ι A` is an abstract form of a metric with its Christoffel symbols, over a
commutative algebra `A` with commuting derivations.  The derivations and the metric determine the
rest.  Over the smooth functions on an open set of `ℝⁿ`, with the partial derivatives, the data are
those of a metric in coordinates.

## Main statements

* `Published2.Links.TensorCalculus.leviCivita_ext`: uniqueness.
* `Published2.Links.TensorCalculus.coordinateData`: the data of a metric in coordinates; their
  symbols are those of `Riemannian.christoffel`.
* `Published2.Links.TensorCalculus.evalAt_ric`: their Ricci tensor is `Riemannian.ricci`.
* `Published2.Links.TensorCalculus.curvNorm_zero`: their curvature norm is that of
  `Riemannian.curvatureNormSq`.
-/

open scoped ContDiff
open Finset TensorCalc Riemannian Riemannian.Coord

namespace Published2.Links.TensorCalculus

section Uniqueness

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]

/-- The symbols with the index lowered, by the derivatives of the metric. -/
theorem two_mul_sum_Γ_mul_g (C : LeviCivita ι A) (i a b : ι) :
    2 * ∑ l, C.Γ i a l * C.g l b = C.d i (C.g a b) + C.d a (C.g i b) - C.d b (C.g i a) := by
  have h : ∀ i a b, C.d i (C.g a b) = ∑ l, C.Γ i a l * C.g l b + ∑ l, C.Γ i b l * C.g l a :=
    fun i a b => by
      rw [C.compat, sum_add_distrib]
      exact congrArg _ (sum_congr rfl fun l _ => by rw [C.g_symm a l])
  have hs : ∀ i a b, ∑ l, C.Γ i a l * C.g l b = ∑ l, C.Γ a i l * C.g l b := fun i a b =>
    sum_congr rfl fun l _ => by rw [C.Γ_symm]
  rw [h i a b, h a i b, h b i a, hs a i b, hs b i a, hs b a i]
  ring

/-- Levi-Civita data are determined by their derivations and their metric. -/
theorem leviCivita_ext {C C' : LeviCivita ι A} (hd : C.d = C'.d) (hg : C.g = C'.g) : C = C' := by
  have hG : C.G = C'.G := by
    funext a c
    symm
    calc C'.G a c = ∑ q, (∑ b, C.G a b * C.g b q) * C'.G q c := by simp [C.G_mul_g]
      _ = ∑ b, C.G a b * ∑ q, C'.g b q * C'.G q c := by
          simp only [sum_mul, mul_sum, mul_assoc, hg]
          exact sum_comm
      _ = C.G a c := by simp [C'.g_mul_G]
  have hL : ∀ i a b, ∑ l, C.Γ i a l * C.g l b = ∑ l, C'.Γ i a l * C'.g l b := fun i a b => by
    have h : (2 : A) * ∑ l, C.Γ i a l * C.g l b = 2 * ∑ l, C'.Γ i a l * C'.g l b := by
      rw [two_mul_sum_Γ_mul_g, two_mul_sum_Γ_mul_g, hd, hg]
    have h2 : ∀ x : A, (1 / 2 : ℝ) • ((2 : A) * x) = x := fun x => by
      rw [two_mul, ← two_smul ℝ, smul_smul]
      norm_num
    rw [← h2 (∑ l, C.Γ i a l * C.g l b), h, h2]
  have hΓ : C.Γ = C'.Γ := by
    funext i a l
    rw [← C.sum_G_mul_lower (C.Γ i a) l, ← C'.sum_G_mul_lower (C'.Γ i a) l, hG]
    exact sum_congr rfl fun b _ => by rw [hL]
  cases C
  cases C'
  subst hd hg hG hΓ
  rfl

end Uniqueness

variable {n : ℕ} {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}

/-- The derivation in the direction of a basis vector is the partial derivative. -/
theorem evalAt_dirDeriv_vec (hU : IsOpen U) {f : smoothAlgebra U} {F : Space n → ℝ}
    (hF : ∀ w : U, evalAt w f = F w) (i : Fin n) (z : U) :
    evalAt z (dirDeriv hU.uniqueDiffOn (vec i) f) = pd i F z := by
  rw [evalAt_dirDeriv, fderivWithin_of_isOpen hU z.2]
  exact pd_congr (Filter.eventually_of_mem (hU.mem_nhds z.2) fun w hw =>
    (extendZero_of_mem f.1 hw).trans (hF ⟨w, hw⟩)) i

/-- The Levi-Civita data of a metric in coordinates on `U`, over the smooth functions on `U`: the
derivations are the partial derivatives, the symbols those of `Riemannian.christoffel`. -/
noncomputable def coordinateData (hm : IsMetricOn m U) :
    LeviCivita (Fin n) (smoothAlgebra U) where
  d i := dirDeriv hm.isOpen.uniqueDiffOn (vec i)
  g a b := smoothFun (fun z => m z (vec a) (vec b)) (contDiffOn_gram hm a b)
  G a b := smoothFun (ginv m a b) (contDiffOn_ginv hm a b)
  Γ i j l := smoothFun (fun z => christoffel m z (vec i) (vec j) l) (contDiffOn_gamma hm l i j)
  d_comm i j f := dirDeriv_comm _ (by rw [hm.isOpen.interior_eq]; exact subset_closure) _ _ f
  g_symm a b := smoothAlgebra_ext fun z => gram_symm hm z a b
  g_mul_G a c := smoothAlgebra_ext fun z => by
    rw [map_sum, apply_ite (evalAt z), map_one, map_zero]
    simp only [map_mul]
    exact sum_gram_mul_ginv hm z.2 a c
  Γ_symm i j l := smoothAlgebra_ext fun z => gamma_symm hm z l i j
  compat i a b := smoothAlgebra_ext fun z => by
    rw [evalAt_dirDeriv_vec hm.isOpen (F := fun z => gram m z a b) fun _ => rfl]
    simp only [map_sum, map_add, map_mul, sum_add_distrib]
    exact pd_gram hm z.2 i a b

/-- Data over the smooth functions on an open set, with the partial derivatives and the components
of a metric, are the data of that metric. -/
theorem eq_coordinateData (hm : IsMetricOn m U) {C : LeviCivita (Fin n) (smoothAlgebra U)}
    (hd : ∀ i f (z : U), evalAt z (C.d i f) = fderiv ℝ (extendZero f.1) z (vec i))
    (hg : ∀ a b (z : U), evalAt z (C.g a b) = m z (vec a) (vec b)) : C = coordinateData hm := by
  refine leviCivita_ext (funext fun i => Derivation.ext fun f => smoothAlgebra_ext fun z => ?_)
    (funext fun a => funext fun b => smoothAlgebra_ext fun z => hg a b z)
  rw [hd]
  exact (evalAt_dirDeriv_vec hm.isOpen (fun w => (extendZero_coe f.1 w).symm) i z).symm

section Values

variable (hm : IsMetricOn m U) (z : U)

/-- The derivations of the data are the partial derivatives. -/
theorem evalAt_d {f : smoothAlgebra U} {F : Space n → ℝ} (hF : ∀ w : U, evalAt w f = F w)
    (i : Fin n) : evalAt z ((coordinateData hm).d i f) = pd i F z :=
  evalAt_dirDeriv_vec hm.isOpen hF i z

/-- The curvature of the data is that of the metric. -/
theorem evalAt_R (i j k l : Fin n) :
    evalAt z ((coordinateData hm).R i j k l) = curvature m z (vec i) (vec j) (vec k) l := by
  refine Eq.trans ?_ (riem_eq hm z.2 i j k l).symm
  simp only [LeviCivita.R, map_add, map_sub, map_sum, map_mul, sum_sub_distrib]
  rw [evalAt_d hm z (F := gamma m l j k) fun _ => rfl,
    evalAt_d hm z (F := gamma m l i k) fun _ => rfl, ← add_sub_assoc]
  rfl

/-- **The Ricci tensor of the data is the Ricci tensor of the metric**, on all pairs of vectors. -/
theorem evalAt_ric (v w : Space n) :
    ricci m z v w = ∑ j, ∑ k, v j * w k * evalAt z ((coordinateData hm).ric j k) := by
  rw [ricci_eq_sum_ric hm z.2]
  simp only [LeviCivita.ric, map_sum, evalAt_R]
  rfl

/-- The lowered curvature of the data. -/
theorem evalAt_curvDeriv_zero (a : Fin 4 → Fin n) :
    evalAt z ((coordinateData hm).curvDeriv 0 a) = rmComp m a z := by
  simp only [LeviCivita.curvDeriv, TensorCalc.reindex, LeviCivita.rm, LeviCivita.rmLow, map_sum,
    map_mul, evalAt_R]
  rfl

/-- **The curvature norm of the data is the norm of the curvature tensor.** -/
theorem curvNorm_zero :
    (coordinateData hm).curvNorm (evalAt z) 0 = Real.sqrt (curvatureNormSq m z) := by
  rw [LeviCivita.curvNorm_eq_sqrt, LeviCivita.curvSq, map_inner (evalAt z),
    curvatureNormSq_eq_derivSq_zero hm z.2]
  simp only [evalAt_curvDeriv_zero]
  rfl

end Values

end Published2.Links.TensorCalculus
