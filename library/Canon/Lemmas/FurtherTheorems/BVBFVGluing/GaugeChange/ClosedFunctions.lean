/-
Closed smooth functions on the pairs of points of a manifold of dimension one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Existence

/-!
# Closed functions on pairs of points

A closed form on pairs with the conditions, of the degree of the propagators, is a sum of products
of closed forms up to a coboundary.  On a manifold of dimension one this form is a function, and the
only coboundary is zero; so the function is a sum of products of primitives, which change no
representative, with the dual representatives.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_closedPrimitives_eq_of_points`
-/

open Set Module
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

/-- **A closed form is a sum of products up to a coboundary**, against representatives of dual
bases. -/
theorem exists_sub_firstPrimitive_mem_coboundariesOn {n : ℕ} {P : PolarisedManifold n}
    {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    {r : Fin (n + 2) → ℕ}
    (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p)))
    (hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    {σ : P.PairForm n} (hσ : σ ∈ pairForms P n)
    (hσd : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) σ = 0) :
    ∃ γ : ∀ p : Fin (n + 1), Fin (r p.succ) → P.closedA p,
      σ - firstPrimitive (fun p i => (γ p i).1) (fun p i => repB _ (eB p i)) ∈
        coboundariesOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart)) univ n := by
  have hσc : σ ∈ cocyclesOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart)) univ
      n := ⟨hσ, fun z _ => congrFun hσd z⟩
  choose Φ hΦ using fun p : Fin (n + 1) =>
    exists_periodPairing hσc (i := n + 1 - (p.castSucc : ℕ)) (j := (p.succ : ℕ))
      (by simp; omega)
  let c : Fin (n + 1) → ℝ := fun p =>
    (-1 : ℝ) ^ (n + (n + 1) * (p.succ : ℕ)) *
      (-1 : ℝ) ^ ((n + 1 - (p.succ : ℕ)) * (n + 1 - (p.castSucc : ℕ)) +
        (p : ℕ) * (n + 1 - (p.castSucc : ℕ)))
  let γ : ∀ p : Fin (n + 1), Fin (r p.succ) → P.closedA p := fun p i =>
    ∑ s, (c p * Φ p (eB p.castSucc s) (eA p.succ i)) • repA _ (eA p.castSucc s)
  let B : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p) := fun p i =>
    repB _ (eB p i)
  have hL : firstPrimitive (fun p i => (γ p i).1) B ∈
      cocyclesOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart)) univ n :=
    ⟨firstPrimitive_mem _ B, fun z _ => congrFun (extDeriv_firstPrimitive_closed γ B) z⟩
  obtain ⟨hcA, hcB, hd, hb⟩ :=
    isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 P.aPart P.isClopen_aPart
  refine ⟨γ, mem_coboundariesOn_productTangentialZero_of_periods_eq_zero
    P.orientation P.orientation hcA hcB hd hb hcB hcA hd.symm (hb.trans (union_comm _ _))
    (Submodule.sub_mem _ hσc hL) fun i j hij θ hθ φ hφ => by
      obtain ⟨θ', rfl⟩ : ∃ θ' : P.closedB i, θ'.1.1 = θ :=
        ⟨⟨⟨θ, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).2
          hθ.1⟩, LinearMap.mem_ker.2 (funext fun x => hθ.2 x (mem_univ x))⟩, rfl⟩
      obtain ⟨φ', rfl⟩ : ∃ φ' : P.closedA j, φ'.1.1 = φ :=
        ⟨⟨⟨φ, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).2
          hφ.1⟩, LinearMap.mem_ker.2 (funext fun x => hφ.2 x (mem_univ x))⟩, rfl⟩
      obtain ⟨Ψ, hΨ⟩ := exists_periodPairing hσc hij
      have hdim : n + (i + j) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [finrank_prod, finrank_euclideanSpace_fin]; omega
      have hW := (isExternalPair_parts P).mem_compactFormsIn
        (mem_compactCocyclesIn_univ (P.closedB_mem_cocyclesOn θ')).1
        (mem_cocyclesOn_of_mem_ker P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 _ φ').1
      rw [pairing_sub_left _ hdim (isOpen_univ.prod isOpen_univ)
        (by rw [univ_prod_univ]; exact hσ) (by rw [univ_prod_univ]; exact hL.1) hW,
        sub_eq_zero, ← hΨ]
      refine (pairing_firstPrimitive_eq hA hB eA eB hdual (c := c) (fun _ => rfl) Φ hij θ' φ'
        (fun hj => ?_) fun p hi hj => ?_).symm
      · rcases not_and_or.1 hj with h | h
        · have h0 : P.classB i θ' = 0 := P.cohomologyB_eq_zero (by omega) _
          exact (congrArg (fun y => Ψ y (P.classA j φ')) h0).trans (LinearMap.map_zero₂ Ψ _)
        · have h0 : P.classA j φ' = 0 := P.cohomologyA_eq_zero (by omega) _
          exact (congrArg (Ψ (P.classB i θ')) h0).trans (LinearMap.map_zero _)
      · subst hi hj
        exact (hΨ θ' φ').trans (hΦ p θ' φ').symm⟩

/-- **A closed smooth function on pairs with the conditions is a sum of products** of primitives
that change no representative. -/
theorem exists_closedPrimitives_eq_of_points {P : PolarisedManifold 0} (W : ResidualSpace P)
    {σ : P.PairForm 0} (hσ : σ ∈ pairForms P 0)
    (hσd : Manifold.extDeriv ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) σ = 0) :
    ∃ a₁ : PrimitivesA W, (∀ r, changeFormA a₁ r = 0) ∧ σ = firstSum W a₁ W.chiDual := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨repB, hrepB, hcoef⟩ := exists_cocycleSections W
  have hdual : ∀ (p : Fin (0 + 2)) (i j : Fin (c.rank p)),
      P.wedgeIntegral (repB _ (c.basisB p i)).1.1 (gf.repA _ (c.basisA p j)).1.1 =
        if i = j then 1 else 0 := fun p i j => by
    obtain ⟨D, hD⟩ := P.exists_cohomologyPairing (p : ℕ) (0 + 1 - p)
    refine ((hD (repB _ (c.basisB p i)) (gf.repA _ (c.basisA p j))).symm.trans
      (Eq.trans ?_ (hD (gf.repB _ (c.basisB p i)) (gf.repA _ (c.basisA p j))))).trans
      (c.duality p i j)
    exact congrArg (fun y => D y _) ((hrepB _ _).trans (gf.classB_repB _ _).symm)
  obtain ⟨γ, hσν⟩ := exists_sub_firstPrimitive_mem_coboundariesOn gf.classA_repA hrepB
    c.basisA c.basisB hdual hσ hσd
  choose coef hcoef₀ hcoef₁ using fun (p : Fin (0 + 2)) (i : Fin (c.rank p)) =>
    hcoef _ (c.basisB p i)
  refine ⟨closedPrimitives W γ coef, changeFormA_closedPrimitives W γ coef hcoef₀, ?_⟩
  rw [← firstPrimitive_eq_firstSum W γ coef (fun p i => repB _ (c.basisB p i)) hcoef₁]
  exact sub_eq_zero.1 (funext fun z => hσν z (mem_univ z))

end FurtherTheorems.BVBFVGluing

end
