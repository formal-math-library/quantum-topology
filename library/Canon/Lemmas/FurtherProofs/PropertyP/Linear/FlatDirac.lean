/-
The Weitzenböck formula for operators of Dirac type of a connection on Euclidean space.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol

/-!
# The Weitzenböck formula in coordinates

A symbol of Dirac type which commutes with the values of a connection form on an open subset of
`ℝⁿ` gives the operator `∑ k, γ k ∇ k`.  The square of its norm is that of all covariant
derivatives, up to a divergence and a term with the curvature.

## Main definitions

* `FurtherProofs.PropertyP.covDirac β a γ`: the operator.
* `FurtherProofs.PropertyP.diracFlux β a γ`: the field in the divergence.

## Main results

* `FurtherProofs.PropertyP.sum_pd_diracFlux`: the Weitzenböck formula.
* `FurtherProofs.PropertyP.sum_pd_inner_symbol`: the formal adjoint.
-/

open scoped ContDiff RealInnerProductSpace
open Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {β : InvariantBracket V} {a : Fin n → Space n → V} {U : Set (Space n)} {γ : Fin n → V →L[ℝ] V}
  {v : Space n → V} {x : Space n}

/-- The operator of Dirac type with the symbol `γ` of the connection `a`. -/
def covDirac (β : InvariantBracket V) (a : Fin n → Space n → V) (γ : Fin n → V →L[ℝ] V)
    (v : Space n → V) (x : Space n) : V :=
  ∑ k, γ k (covD β a k v x)

/-- The field whose divergence compares the operator with the covariant derivative. -/
def diracFlux (β : InvariantBracket V) (a : Fin n → Space n → V) (γ : Fin n → V →L[ℝ] V)
    (v : Space n → V) (j : Fin n) (x : Space n) : ℝ :=
  ⟪γ j (v x), covDirac β a γ v x⟫ - ⟪v x, covD β a j v x⟫

/-- The operator preserves smooth functions. -/
theorem contDiffOn_covDirac (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (covDirac β a γ v) U :=
  ContDiffOn.sum fun k _ => (γ k).contDiff.comp_contDiffOn (contDiffOn_covD hU ha hv k)

/-- The field in the divergence is smooth. -/
theorem contDiffOn_diracFlux (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hv : ContDiffOn ℝ ∞ v U) (j : Fin n) : ContDiffOn ℝ ∞ (diracFlux β a γ v j) U :=
  (((γ j).contDiff.comp_contDiffOn hv).inner ℝ (contDiffOn_covDirac hU ha hv)).sub
    (hv.inner ℝ (contDiffOn_covD hU ha hv j))

/-- Linear maps which commute with the connection commute with covariant derivatives. -/
theorem covD_clm_apply {L : V →L[ℝ] V} {i : Fin n}
    (hL : ∀ p, L (β.toCLM (a i x) p) = β.toCLM (a i x) (L p)) {f : Space n → V}
    (hf : DifferentiableAt ℝ f x) : covD β a i (fun y => L (f y)) x = L (covD β a i f x) := by
  have h : HasFDerivAt (fun y => L (f y)) (L ∘L fderiv ℝ f x) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [covD, covD, pd, h.fderiv, map_add, hL]
  rfl

/-- **The Weitzenböck formula.** -/
theorem sum_pd_diracFlux (hγ : IsDiracSymbol γ) (hU : IsOpen U)
    (hc : ∀ x ∈ U, ∀ j k p, γ k (β.toCLM (a j x) p) = β.toCLM (a j x) (γ k p))
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    ∑ j, pd j (diracFlux β a γ v j) x =
      ‖covDirac β a γ v x‖ ^ 2 - ∑ j, ‖covD β a j v x‖ ^ 2 +
        2⁻¹ * ∑ j, ∑ k, ⟪γ j (v x), γ k (β.toCLM (curv β a j k x) (v x))⟫ := by
  have hd {f : Space n → V} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
    differentiableAt_of_contDiffOn hU hf hx
  have hD := hd (contDiffOn_covDirac (β := β) (γ := γ) hU ha hv)
  have hg (j : Fin n) : DifferentiableAt ℝ (fun y => γ j (v y)) x :=
    (γ j).differentiableAt.comp x (hd hv)
  have h1 (j : Fin n) : covD β a j (covDirac β a γ v) x =
      ∑ k, γ k (covD β a j (covD β a k v) x) := by
    refine (covD_sum (f := fun k y => γ k (covD β a k v y)) Finset.univ (fun k _ =>
      (γ k).differentiableAt.comp x (hd (contDiffOn_covD hU ha hv k))) j).trans ?_
    exact Finset.sum_congr rfl fun k _ =>
      covD_clm_apply (hc x hx j k) (hd (contDiffOn_covD hU ha hv k))
  have h2 (j : Fin n) : pd j (diracFlux β a γ v j) x =
      ⟪γ j (covD β a j v x), covDirac β a γ v x⟫ +
        ∑ k, ⟪γ j (v x), γ k (covD β a j (covD β a k v) x)⟫ -
      (‖covD β a j v x‖ ^ 2 + ⟪v x, covD β a j (covD β a j v) x⟫) := by
    refine (pd_sub ((hg j).inner ℝ hD) ((hd hv).inner ℝ (hd (contDiffOn_covD hU ha hv j)))
      j).trans ?_
    rw [pd_inner (β := β) (a := a) (hg j) hD, pd_inner (β := β) (a := a) (hd hv)
      (hd (contDiffOn_covD hU ha hv j)), covD_clm_apply (hc x hx j j) (hd hv), h1, inner_sum,
      real_inner_self_eq_norm_sq]
  have h3 : ∑ j, ⟪γ j (covD β a j v x), covDirac β a γ v x⟫ = ‖covDirac β a γ v x‖ ^ 2 := by
    rw [← sum_inner, ← real_inner_self_eq_norm_sq]
    rfl
  set P := fun j k => covD β a j (covD β a k v) x with hP
  set F := fun j k => β.toCLM (curv β a j k x) (v x) with hF
  have h4 (j k : Fin n) : ⟪γ j (v x), γ k (P j k)⟫ + ⟪γ k (v x), γ j (P k j)⟫ =
      (if j = k then 2 * ⟪v x, P j k⟫ else 0) + ⟪γ k (v x), γ j (F k j)⟫ := by
    rw [show P k j = P j k + F k j from covD_comm hU ha hv hx k j, map_add, inner_add_right,
      ← add_assoc, hγ.inner_add_inner]
  have h5 : ∑ j, ∑ k, ⟪γ k (v x), γ j (P k j)⟫ = ∑ j, ∑ k, ⟪γ j (v x), γ k (P j k)⟫ :=
    Finset.sum_comm
  have h6 : ∑ j, ∑ k, ⟪γ k (v x), γ j (F k j)⟫ = ∑ j, ∑ k, ⟪γ j (v x), γ k (F j k)⟫ :=
    Finset.sum_comm
  have h7 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => h4 j k
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, h5, h6,
    ← Finset.mul_sum] at h7
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3]
  linarith

/-- **The formal adjoint** of the operator. -/
theorem sum_pd_inner_symbol [CompleteSpace V] {w : Space n → V}
    (hc : ∀ k p, γ k (β.toCLM (a k x) p) = β.toCLM (a k x) (γ k p))
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    ∑ k, pd k (fun z => ⟪γ k (v z), w z⟫) x = ⟪covDirac β a γ v x, w x⟫ -
      ⟪v x, covDirac β a (fun k => -ContinuousLinearMap.adjoint (γ k)) w x⟫ := by
  have h (k : Fin n) : pd k (fun z => ⟪γ k (v z), w z⟫) x =
      ⟪γ k (covD β a k v x), w x⟫ + ⟪v x, ContinuousLinearMap.adjoint (γ k) (covD β a k w x)⟫ := by
    have hg : DifferentiableAt ℝ (fun z => γ k (v z)) x := (γ k).differentiableAt.comp x hv
    rw [pd_inner (β := β) (a := a) hg hw, covD_clm_apply (hc k) hv,
      ContinuousLinearMap.adjoint_inner_right]
  simp only [h, covDirac, Finset.sum_add_distrib, sum_inner, inner_sum, _root_.neg_apply,
    inner_neg_right, Finset.sum_neg_distrib, sub_neg_eq_add]

end FurtherProofs.PropertyP
