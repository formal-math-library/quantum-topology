/-
The Ricci flow of Levi-Civita data, and Ricci flows of manifolds.
-/
import Canon.Lemmas.Links2.Proofs.TensorCalculus.CoordinateData
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.Tensor.Evolution

/-!
# The Ricci flow of Levi-Civita data

A smooth family of metrics in coordinates gives `TensorCalc.LeviCivita` data over the functions
that are smooth in time and space, with a further derivation, that of the time.  These data evolve
by the flow of Ricci in the sense of `TensorCalc.LeviCivita.IsFlow` exactly when the family is a
Ricci flow.

## Main statements

* `Published2.Links.TensorCalculus.familyData`, `timeDeriv`: the data and the time derivation.
* `Published2.Links.TensorCalculus.isFlow_familyData_iff`: the flow equation in coordinates.
* `Published2.Links.TensorCalculus.isRicciFlowOn_iff`: `Riemannian.IsRicciFlowOn` by the data in
  the charts of the atlas.

By `Published2.Links.TensorCalculus.leviCivita_ext` there are no other data with these derivations
and these components of the metric.
-/

open scoped ContDiff Manifold
open Bundle Finset Set TensorCalc Riemannian Riemannian.Coord
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Published2.Links.TensorCalculus

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {U : Set (Space n)}

/-- Times and positions have unique derivatives. -/
theorem uniqueDiffOn_family (hG : IsMetricFamilyOn G I U) : UniqueDiffOn ℝ (I ×ˢ U) :=
  uniqueDiffOn_interval_prod hG.ordConnected hG.nontrivial hG.isOpen

/-- Every time and position is a limit of interior ones. -/
theorem subset_closure_family (hG : IsMetricFamilyOn G I U) :
    I ×ˢ U ⊆ closure (interior (I ×ˢ U)) :=
  interval_prod_subset_closure_interior hG.ordConnected hG.nontrivial hG.isOpen

section Values

variable {f : smoothAlgebra (I ×ˢ U)} {F : ℝ → Space n → ℝ}

/-- A function that agrees with an element of the algebra is smooth. -/
theorem contDiffOn_of_evalAt (hF : ∀ q : ↥(I ×ˢ U), evalAt q f = F q.1.1 q.1.2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U) :=
  (contDiffOn_extendZero f).congr fun p hp => by
    rw [extendZero_of_mem _ hp]
    exact (hF ⟨p, hp⟩).symm

/-- The derivation in a direction of time and space, on such a function. -/
theorem evalAt_dirDeriv_family (hG : IsMetricFamilyOn G I U)
    (hF : ∀ q : ↥(I ×ˢ U), evalAt q f = F q.1.1 q.1.2) (v : ℝ × Space n) (p : ↥(I ×ˢ U)) :
    evalAt p (dirDeriv (uniqueDiffOn_family hG) v f) =
      fderivWithin ℝ (fun q : ℝ × Space n => F q.1 q.2) (I ×ˢ U) p v := by
  rw [evalAt_dirDeriv]
  exact congrArg (fun L : ℝ × Space n →L[ℝ] ℝ => L v) (fderivWithin_congr'
    (fun q hq => (extendZero_of_mem f.1 hq).trans (hF ⟨q, hq⟩)) p.2)

/-- The derivation in the direction of a basis vector is the partial derivative. -/
theorem evalAt_dirDeriv_space (hG : IsMetricFamilyOn G I U)
    (hF : ∀ q : ↥(I ×ˢ U), evalAt q f = F q.1.1 q.1.2) (i : Fin n) (p : ↥(I ×ˢ U)) :
    evalAt p (dirDeriv (uniqueDiffOn_family hG) (0, vec i) f) = pd i (F p.1.1) p.1.2 := by
  rw [evalAt_dirDeriv_family hG hF]
  exact (pd_eq_fderivWithin hG.isOpen (contDiffOn_of_evalAt hF) p.2.1 p.2.2 i).symm

/-- The derivation in the direction of time is the derivative in time. -/
theorem hasDerivWithinAt_dirDeriv (hG : IsMetricFamilyOn G I U)
    (hF : ∀ q : ↥(I ×ˢ U), evalAt q f = F q.1.1 q.1.2) (p : ↥(I ×ˢ U)) :
    HasDerivWithinAt (fun s => F s p.1.2)
      (evalAt p (dirDeriv (uniqueDiffOn_family hG) (1, 0) f)) I p.1.1 := by
  rw [evalAt_dirDeriv_family hG hF]
  exact ((contDiffOn_of_evalAt hF).differentiableOn (by simp) _ p.2).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt (f := fun s : ℝ => (s, p.1.2)) p.1.1
      ((hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)) fun _ hs => ⟨hs, p.2.2⟩

end Values

/-- The Levi-Civita data of a smooth family of metrics in coordinates, over the functions smooth in
time and space: at each time those of the metric at that time. -/
def familyData (hG : IsMetricFamilyOn G I U) : LeviCivita (Fin n) (smoothAlgebra (I ×ˢ U)) where
  d i := dirDeriv (uniqueDiffOn_family hG) (0, vec i)
  g a b := smoothFun (fun p => G p.1 p.2 (vec a) (vec b)) (hG.contDiffOn_gram a b)
  G a b := smoothFun (fun p => ginv (G p.1) a b p.2) (hG.contDiffOn_ginv a b)
  Γ i j l := smoothFun (fun p => christoffel (G p.1) p.2 (vec i) (vec j) l)
    (hG.contDiffOn_gamma l i j)
  d_comm i j f := dirDeriv_comm _ (subset_closure_family hG) _ _ f
  g_symm a b := smoothAlgebra_ext fun p => gram_symm (hG.isMetricOn _ p.2.1) p.1.2 a b
  g_mul_G a c := smoothAlgebra_ext fun p => by
    rw [map_sum, apply_ite (evalAt p), map_one, map_zero]
    simp only [map_mul]
    exact sum_gram_mul_ginv (hG.isMetricOn _ p.2.1) p.2.2 a c
  Γ_symm i j l := smoothAlgebra_ext fun p => gamma_symm (hG.isMetricOn _ p.2.1) p.1.2 l i j
  compat i a b := smoothAlgebra_ext fun p => by
    rw [evalAt_dirDeriv_space hG (F := fun t z => gram (G t) z a b) fun _ => rfl]
    simp only [map_sum, map_add, map_mul, sum_add_distrib]
    exact pd_gram (hG.isMetricOn _ p.2.1) p.2.2 i a b

/-- The derivation in time. -/
def timeDeriv (hG : IsMetricFamilyOn G I U) :
    Derivation ℝ (smoothAlgebra (I ×ˢ U)) (smoothAlgebra (I ×ˢ U)) :=
  dirDeriv (uniqueDiffOn_family hG) (1, 0)

/-- The Ricci tensor of the data at a time is that of the metric at that time. -/
theorem evalAt_ric_family (hG : IsMetricFamilyOn G I U) (p : ↥(I ×ˢ U)) (j k : Fin n) :
    evalAt p ((familyData hG).ric j k) = ricci (G p.1.1) p.1.2 (vec j) (vec k) := by
  refine Eq.trans ?_ (show ric (G p.1.1) j k p.1.2 = _ from rfl)
  rw [LeviCivita.ric, map_sum, ric]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [riem_eq (hG.isMetricOn _ p.2.1) p.2.2]
  simp only [LeviCivita.R, map_add, map_sub, map_sum, map_mul, Finset.sum_sub_distrib]
  have h := fun (a b c d : Fin n) => evalAt_dirDeriv_space hG
    (f := (familyData hG).Γ b c d) (F := fun t => gamma (G t) d b c) (fun _ => rfl) a p
  rw [show (familyData hG).d = fun i => dirDeriv (uniqueDiffOn_family hG) (0, vec i) from rfl,
    h i j k i, h j i k i, ← add_sub_assoc]
  rfl

/-- **The flow equation**: the data of a smooth family of metrics in coordinates evolve by the flow
of Ricci exactly when `∂g/∂t = -2 Ric(g)`. -/
theorem isFlow_familyData_iff (hG : IsMetricFamilyOn G I U) :
    (familyData hG).IsFlow (timeDeriv hG) ↔ ∀ t ∈ I, ∀ y ∈ U, ∀ a b, HasDerivWithinAt
      (fun s => G s y (vec a) (vec b)) (-2 * ricci (G t) y (vec a) (vec b)) I t := by
  have hd := fun (a b : Fin n) (p : ↥(I ×ˢ U)) => hasDerivWithinAt_dirDeriv hG
    (f := (familyData hG).g a b) (F := fun t y => G t y (vec a) (vec b)) (fun _ => rfl) p
  constructor
  · intro h t ht y hy a b
    have h1 := hd a b ⟨(t, y), ht, hy⟩
    rw [show dirDeriv (uniqueDiffOn_family hG) (1, 0) = timeDeriv hG from rfl, h.metric, map_neg,
      map_mul, map_ofNat, evalAt_ric_family, ← neg_mul] at h1
    exact h1
  · refine fun h => ⟨fun i f => dirDeriv_comm _ (subset_closure_family hG) _ _ f, fun a b =>
      smoothAlgebra_ext fun p => ?_⟩
    rw [map_neg, map_mul, map_ofNat, evalAt_ric_family, ← neg_mul]
    exact (hG.uniqueDiffWithinAt p.2.1).eq_deriv _ (hd a b p) (h _ p.2.1 _ p.2.2 a b)

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- In a chart a family of Riemannian metrics that is smooth in time and space is a smooth family
of metrics in coordinates. -/
theorem isMetricFamilyOn_chart (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hs : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g p.1).inner e p.2) (I ×ˢ e.target))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    IsMetricFamilyOn (fun t => chartMetric (g t).inner e) I e.target :=
  ⟨hI, hI', fun t _ => isMetricOn_chartMetric (g t) he, hs e he⟩

/-- **Ricci flows of manifolds by the data**: a family of Riemannian metrics over an interval of
times that is smooth in time and space is a Ricci flow exactly when its data in every chart of the
atlas evolve by the flow of Ricci. -/
theorem isRicciFlowOn_iff (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hs : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g p.1).inner e p.2)
        (I ×ˢ e.target)) :
    IsRicciFlowOn g I ↔ ∀ e (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M),
      (familyData (isMetricFamilyOn_chart hI hI' hs e he)).IsFlow
        (timeDeriv (isMetricFamilyOn_chart hI hI' hs e he)) := by
  have hG := isMetricFamilyOn_chart hI hI' hs
  constructor
  · intro h e he
    exact (isFlow_familyData_iff _).2 fun t ht y hy a b =>
      (h.isFlowOn_chart he).hasDerivWithinAt t ht y hy a b
  · intro h
    refine IsRicciFlowOn.of_hasDerivWithinAt hI hI' (fun e he => (hG e he).contDiffOn)
      fun t ht x v w => ?_
    set e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
    have hx : x ∈ e.source := mem_chart_source _ x
    set v' : Space n := mfderiv (𝓡 n) (𝓡 n) e x v
    set w' : Space n := mfderiv (𝓡 n) (𝓡 n) e x w
    have hd := (isFlow_familyData_iff (hG e he)).1 (h e he) t ht _ (e.map_source hx)
    have e1 : ∀ s, (g s).inner x v w = ∑ a, ∑ b, v' a * w' b *
        chartMetric (g s).inner e (e x) (vec a) (vec b) := fun s => by
      refine (chartMetric_apply_mfderiv (g s) he hx v w).symm.trans ?_
      refine (bilin_eq_sum _ v' w').trans (Finset.sum_congr rfl fun a _ => ?_)
      conv_lhs => rw [← sum_smul_vec w', map_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, mul_assoc]
    have e2 : -2 * ricciTensor (g t) x v w = ∑ a, ∑ b, v' a * w' b *
        (-2 * ricci (chartMetric (g t).inner e) (e x) (vec a) (vec b)) := by
      have hr : ricciTensor (g t) x v w = _ := (ricciTensor_eq_ricci (g t) he hx v w).trans
        (ricci_eq_sum_ric (isMetricOn_chartMetric (g t) he) (e.map_source hx) v' w')
      rw [hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
    simp only [e1, e2]
    exact HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b _ =>
      (hd a b).const_mul _

end Manifold

end Published2.Links.TensorCalculus
