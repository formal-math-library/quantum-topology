import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Lemmas.Riemannian.Tensor.Connection
import Canon.Lemmas.Riemannian.Tensor.SmoothAlgebra
import Canon.Published3.Riemannian.Laplacian
import Canon.Riemannian.Witnesses

/-!
# The Laplacian of Levi-Civita data and the Laplace–Beltrami operator

`TensorCalc.LeviCivita ι A` is the data of a metric in coordinates, read in any algebra `A` of
functions with commuting derivations, and `TensorCalc.LeviCivita.lapFun` is its Laplacian of
functions.  `Published3.Riemannian.laplacian` is the Laplace–Beltrami operator of a metric
written in coordinates on `ℝⁿ`.  The second is the first for the algebra of the smooth functions on
an open set of `ℝⁿ` with the partial derivatives.  Every Riemannian metric on an open set gives such
data, and only one.

## Main results

* `Published.Links.LaplaceBeltrami.IsLeviCivitaOf.lapFun_eq`: the two operators agree.
* `Published.Links.LaplaceBeltrami.ofMetric`: the Levi-Civita data of a Riemannian metric.
* `Published.Links.LaplaceBeltrami.IsLeviCivitaOf.eq_ofMetric`: they are the only ones.
* `Published.Links.LaplaceBeltrami.laplaceBeltrami_eq_lapFun`: the agreement for Riemannian metrics.
-/

open Set TensorCalc Riemannian.Coord
open scoped ContDiff Topology

noncomputable section

namespace Published.Links.LaplaceBeltrami

variable {n : ℕ} {U : Set (Space n)}

/-- The derivation in a direction is the derivative in this direction. -/
theorem evalAt_dirDeriv (hU : IsOpen U) {f : smoothAlgebra U} {F : Space n → ℝ}
    (hf : ∀ p : U, evalAt p f = F p) (v : Space n) (p : U) :
    evalAt p (dirDeriv hU.uniqueDiffOn v f) = fderiv ℝ F p v := by
  rw [TensorCalc.evalAt_dirDeriv, fderivWithin_of_isOpen hU p.2]
  refine congrArg (fun L : Space n →L[ℝ] ℝ => L v) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [hU.mem_nhds p.2] with q hq
  exact (extendZero_of_mem f.1 hq).trans (hf ⟨q, hq⟩)

/-- A function with the values of an element of the algebra is smooth. -/
theorem contDiffOn_of_evalAt {f : smoothAlgebra U} {F : Space n → ℝ}
    (hf : ∀ p : U, evalAt p f = F p) : ContDiffOn ℝ ∞ F U :=
  (contDiffOn_extendZero f).congr fun q hq => ((extendZero_of_mem f.1 hq).trans (hf ⟨q, hq⟩)).symm

/-- Two derivations in a row give the second derivative. -/
theorem evalAt_dirDeriv_dirDeriv (hU : IsOpen U) {f : smoothAlgebra U} {F : Space n → ℝ}
    (hf : ∀ p : U, evalAt p f = F p) (v w : Space n) (p : U) :
    evalAt p (dirDeriv hU.uniqueDiffOn v (dirDeriv hU.uniqueDiffOn w f)) =
      fderiv ℝ (fderiv ℝ F) p v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (((contDiffOn_of_evalAt hf).contDiffAt (hU.mem_nhds p.2)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
  rw [evalAt_dirDeriv hU (F := fun q => fderiv ℝ F q w) (fun q => evalAt_dirDeriv hU hf w q),
    fderiv_clm_apply hd (differentiableAt_const w)]
  simp

/-- The Levi-Civita data `C` over the smooth functions on the open set `U` are those of the metric
`g`: the derivations are the partial derivatives and the matrix is that of `g` in the standard
basis. -/
structure IsLeviCivitaOf (hU : IsOpen U) (C : LeviCivita (Fin n) (smoothAlgebra U))
    (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) : Prop where
  /-- The derivations are the partial derivatives. -/
  d_eq : ∀ i, C.d i = dirDeriv hU.uniqueDiffOn (vec i)
  /-- The matrix is that of the metric. -/
  g_eq : ∀ (p : U) a b, evalAt p (C.g a b) =
    g p (vec a) (vec b)

variable {hU : IsOpen U} {C : LeviCivita (Fin n) (smoothAlgebra U)}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- The second matrix is the inverse of that of the metric. -/
theorem IsLeviCivitaOf.gram_mul (h : IsLeviCivitaOf hU C g) (p : U) : (Matrix.of fun a b =>
      g p (vec a) (vec b)) *
    (Matrix.of fun a b => evalAt p (C.G a b)) = 1 := by
  ext a c
  have h' := congrArg (evalAt p) (C.g_mul_G a c)
  rw [map_sum, apply_ite (evalAt p), map_one, map_zero] at h'
  simp only [Matrix.mul_apply, Matrix.of_apply, ← h.g_eq, ← map_mul, Matrix.one_apply]
  exact h'

/-- The metric is smooth. -/
theorem IsLeviCivitaOf.contDiffOn (h : IsLeviCivitaOf hU C g) : ContDiffOn ℝ ∞ g U := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  have hs : ∀ z, g z v w = ∑ a, ∑ b, v a * (w b * g z (vec a) (vec b)) := fun z => by
    conv_lhs => rw [← sum_smul_vec v, ← sum_smul_vec w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [hs]
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => contDiffOn_const.mul
    (contDiffOn_const.mul (contDiffOn_of_evalAt fun p => h.g_eq p a b))

/-- The derivatives of the metric in terms of the symbols. -/
theorem IsLeviCivitaOf.fderiv_eq (h : IsLeviCivitaOf hU C g) (p : U) (i a b : Fin n) :
    fderiv ℝ (fun z => g z (vec a) (vec b)) p (vec i) =
      ∑ l, (evalAt p (C.Γ i a l) * g p (vec l) (vec b) +
        evalAt p (C.Γ i b l) * g p (vec a) (vec l)) := by
  rw [← evalAt_dirDeriv hU (fun q => h.g_eq q a b), ← h.d_eq, C.compat]
  simp only [map_sum, map_add, map_mul, h.g_eq]

/-- The symbols are the Christoffel symbols of the metric. -/
theorem IsLeviCivitaOf.christoffel_apply (h : IsLeviCivitaOf hU C g) (p : U) (a b l : Fin n) :
    Riemannian.christoffel g p (vec a) (vec b) l = evalAt p (C.Γ a b l) := by
  have hdet := Matrix.isUnit_det_of_right_inverse (h.gram_mul p)
  have hsymm : ∀ i j, g p (vec i) (vec j) = g p (vec j) (vec i) := fun i j => by
    rw [← h.g_eq, ← h.g_eq, C.g_symm]
  rw [Riemannian.LeviCivita.christoffel_single_apply
    ((h.contDiffOn.contDiffAt (hU.mem_nhds p.2)).differentiableAt (by simp)) hdet.ne_zero,
    Matrix.inv_eq_right_inv (h.gram_mul p)]
  have key : ∀ c, (1 / 2 : ℝ) * (fderiv ℝ (fun z => g z (vec b) (vec c)) p (vec a) +
      fderiv ℝ (fun z => g z (vec a) (vec c)) p (vec b) -
      fderiv ℝ (fun z => g z (vec a) (vec b)) p (vec c)) =
      ∑ m, evalAt p (C.Γ a b m) * g p (vec m) (vec c) := fun c => by
    rw [h.fderiv_eq, h.fderiv_eq, h.fderiv_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C.Γ_symm b a, C.Γ_symm c a, C.Γ_symm c b, hsymm b m]
    ring
  simp only [key, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hone : ∀ m, ∑ c, g p (vec m) (vec c) * evalAt p (C.G c l) = (1 : Matrix _ _ ℝ) m l :=
    fun m => congrFun (congrFun (h.gram_mul p) m) l
  simp only [← Finset.mul_sum, hone, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The two Laplacians agree.**  For all Levi-Civita data over the smooth functions on an open set
of `ℝⁿ` with the partial derivatives as derivations, the Laplacian `TensorCalc.LeviCivita.lapFun` of
a function is the function to which `Published3.Riemannian.laplacian` takes it. -/
theorem IsLeviCivitaOf.lapFun_eq (h : IsLeviCivitaOf hU C g) {f : smoothAlgebra U}
    {F : Space n → ℝ} (hf : ∀ p : U, evalAt p f = F p) (p : U) :
    evalAt p (C.lapFun f) = Published3.Riemannian.laplacian g F p := by
  have hinv := Matrix.inv_eq_right_inv (h.gram_mul p)
  rw [LeviCivita.lapFun, Published3.Riemannian.laplacian, hinv]
  simp only [map_sum, map_mul, map_sub, Matrix.of_apply, Published3.Riemannian.hessian]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.d_eq, h.d_eq, evalAt_dirDeriv_dirDeriv hU hf,
    ← Riemannian.LeviCivita.sum_smul_single (Riemannian.christoffel g p _ _), map_sum]
  simp only [map_smul, smul_eq_mul, h.christoffel_apply, h.d_eq, evalAt_dirDeriv hU hf]

/-- The Levi-Civita data of a Riemannian metric on an open set. -/
def ofMetric (h : Riemannian.IsMetricOn g U) : LeviCivita (Fin n) (smoothAlgebra U) where
  d i := dirDeriv h.isOpen.uniqueDiffOn (vec i)
  g a b := smoothFun (fun z => gram g z a b) (contDiffOn_gram h a b)
  G a b := smoothFun (ginv g a b) (contDiffOn_ginv h a b)
  Γ i j l := smoothFun (gamma g l i j) (contDiffOn_gamma h l i j)
  d_comm i j f := dirDeriv_comm h.isOpen.uniqueDiffOn
    (h.isOpen.interior_eq.symm ▸ subset_closure) (vec i) (vec j) f
  g_symm a b := smoothAlgebra_ext fun p => gram_symm h p a b
  g_mul_G a c := smoothAlgebra_ext fun p => by
    rw [map_sum, apply_ite (evalAt p), map_one, map_zero]
    exact sum_gram_mul_ginv h p.2 a c
  Γ_symm i j l := smoothAlgebra_ext fun p => gamma_symm h p l i j
  compat i a b := smoothAlgebra_ext fun p => by
    rw [evalAt_dirDeriv h.isOpen (F := fun z => gram g z a b) fun _ => rfl]
    simp only [map_sum, map_add, map_mul, Finset.sum_add_distrib]
    exact pd_gram h p.2 i a b

/-- The data of a metric are its Levi-Civita data. -/
theorem isLeviCivitaOf_ofMetric (h : Riemannian.IsMetricOn g U) :
    IsLeviCivitaOf h.isOpen (ofMetric h) g :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- The Levi-Civita data of a Riemannian metric are unique. -/
theorem IsLeviCivitaOf.eq_ofMetric (h : Riemannian.IsMetricOn g U)
    (hC : IsLeviCivitaOf h.isOpen C g) : C = ofMetric h := by
  have h' := isLeviCivitaOf_ofMetric h
  have h1 : C.d = (ofMetric h).d := funext fun i => (hC.d_eq i).trans (h'.d_eq i).symm
  have h2 : C.g = (ofMetric h).g := funext₂ fun a b => smoothAlgebra_ext fun p => hC.g_eq p a b
  have h3 : C.G = (ofMetric h).G := funext₂ fun a b => smoothAlgebra_ext fun p =>
    (congrFun (congrFun ((Matrix.inv_eq_right_inv (hC.gram_mul p)).symm.trans
      (Matrix.inv_eq_right_inv (h'.gram_mul p))) a) b)
  have h4 : C.Γ = (ofMetric h).Γ := funext₃ fun a b l => smoothAlgebra_ext fun p =>
    (hC.christoffel_apply p a b l).symm.trans (h'.christoffel_apply p a b l)
  cases C
  simp only [ofMetric] at h1 h2 h3 h4 ⊢
  subst h1 h2 h3 h4
  rfl

/-- For every Riemannian metric on an open set of `ℝⁿ` and every smooth function on it,
`Published3.Riemannian.laplacian` is the Laplacian `TensorCalc.LeviCivita.lapFun` of the
Levi-Civita data of the metric. -/
theorem laplaceBeltrami_eq_lapFun (h : Riemannian.IsMetricOn g U) {F : Space n → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (p : U) :
    Published3.Riemannian.laplacian g F p =
      evalAt p ((ofMetric h).lapFun (smoothFun F hF)) :=
  ((isLeviCivitaOf_ofMetric h).lapFun_eq (fun _ => rfl) p).symm

end Published.Links.LaplaceBeltrami
