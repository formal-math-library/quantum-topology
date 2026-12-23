/-
The equivariant cohomology rings of a point and of the projective line as graded rings.
-/
import Canon.Khovanov.RankTwoGrading
import Canon.Lemmas.FurtherTheory.FibreIntegration.UnitaryLine
import Canon.Lemmas.Khovanov.RankTwoGradedIso

/-!
# The ring isomorphisms with equivariant cohomology

From a polynomial presentation of the cohomology of `BU(2)` on `c`, `d` and of the projective
bundle on `c`, `q`, with `d = (c - q) q`, the graded isomorphisms `h ↦ c`, `t ↦ -d`, `X ↦ q` with
the universal rank two system, under which the counit is integration along the fibre.

## Main results

* `FurtherTheory.bijective_pullback_add_mul`: freeness on `1` and `q`.
* `FurtherTheory.exists_equivariant_ringEquiv`: the isomorphisms.
-/

open AlgebraicTopology KhovanovB MulAction Topology DirectSum MvPolynomial
open scoped LinearAlgebra.Projectivization QuadraticAlgebra

namespace FurtherTheory

/-- A change of variables by an involution keeps polynomiality. -/
theorem bijective_evenEval_of_involutive {X : Type} [TopologicalSpace X] {w w' : Fin 2 → ℕ}
    {hw : ∀ i, Even (w i)} {hw' : ∀ i, Even (w' i)}
    {v : ∀ i, singularCohomologyB ℤ X ℤ (w i)} {v' : ∀ i, singularCohomologyB ℤ X ℤ (w' i)}
    (P : Fin 2 → MvPolynomial (Fin 2) ℤ) (hP : ∀ i, aeval P (P i) = MvPolynomial.X i)
    (hv : ∀ i, evenEval ℤ w hw v (P i) =
      DirectSum.of (fun n => singularCohomologyB ℤ X ℤ n) (w' i) (v' i))
    (h : Function.Bijective (evenEval ℤ w hw v)) : Function.Bijective (evenEval ℤ w' hw' v') := by
  have e : (aeval P).comp (aeval P) = AlgHom.id ℤ (MvPolynomial (Fin 2) ℤ) :=
    MvPolynomial.algHom_ext fun i => by rw [AlgHom.comp_apply, aeval_X, hP, AlgHom.id_apply]
  rw [show evenEval ℤ w' hw' v' = (evenEval ℤ w hw v).comp (aeval P) from
    MvPolynomial.algHom_ext fun i => by simp [evenEval_X, hv], AlgHom.coe_comp]
  exact h.comp (AlgEquiv.ofAlgHom _ _ e e).bijective

/-- The parts of `ℤ[h, t]` of natural degree are the weighted homogeneous parts. -/
theorem mem_universalGrading_nat_iff {r : MvPolynomial (Fin 2) ℤ} (n : ℕ) :
    r ∈ universalGrading n ↔ r.IsWeightedHomogeneous ![2, 4] n := by
  have e : ∀ d : Fin 2 →₀ ℕ,
      Finsupp.weight ![(2 : ℤ), 4] d = (Finsupp.weight ![2, 4] d : ℕ) := fun d => by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).trans ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (e d).symm.trans (h hd)
  · rw [e, h hd]

variable {c : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2}
  {d : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4}
  {q : singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
  (hB : Function.Bijective
    (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ c d)))
  (hP : Function.Bijective (evenEval ℤ ![2, 2] (even_pair even_two even_two)
    (classPair ℤ (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c) q)))
  (hrel : singularCohomologyB.map ℤ ℤ 4 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) d =
    cupProductB (LinearMap.mul ℤ ℤ)
      (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c - q) q)

include hB hP hrel

/-- The two isomorphisms, before their degrees are read. -/
theorem exists_equivariant_algEquiv :
    ∃ (φ : MvPolynomial (Fin 2) ℤ ≃ₐ[ℤ]
        ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n)
      (ψ : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0) ≃ₐ[ℤ]
        ⨁ n, singularCohomologyB ℤ
          (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n),
      (∀ r, φ r =
        evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ c (-d)) r) ∧
      (∀ a, ψ a = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) (φ a.re) +
        equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) (φ a.im) *
          DirectSum.of (fun k => singularCohomologyB ℤ
            (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q) ∧
      ∀ a k, ψ.symm (DirectSum.of (fun k => singularCohomologyB ℤ
          (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) k (ψ a k)) =
        ⟨weightedHomogeneousComponent ![2, 4] k a.re,
          if 2 ≤ k then weightedHomogeneousComponent ![2, 4] (k - 2) a.im else 0⟩ := by
  set cP := singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c with hcP
  have hφ : Function.Bijective
      (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ c (-d))) := by
    refine bijective_evenEval_of_involutive ![MvPolynomial.X 0, -MvPolynomial.X 1]
      (fun i => by fin_cases i <;> simp) (fun i => ?_) hB
    fin_cases i
    · exact evenEval_X ℤ _ _ 0
    · exact ((map_neg _ _).trans (congrArg Neg.neg (evenEval_X ℤ _ _ 1))).trans
        (map_neg _ _).symm
  have hP' : Function.Bijective
      (evenEval ℤ ![2, 2] (even_pair even_two even_two) (classPair ℤ cP (cP - q))) := by
    refine bijective_evenEval_of_involutive
      ![MvPolynomial.X 0, MvPolynomial.X 0 - MvPolynomial.X 1]
      (fun i => by fin_cases i <;> simp) (fun i => ?_) hP
    fin_cases i
    · exact evenEval_X ℤ _ _ 0
    · refine ((map_sub _ _ _).trans ?_).trans (map_sub _ _ _).symm
      exact congrArg₂ (· - ·) (evenEval_X ℤ _ _ 0) (evenEval_X ℤ _ _ 1)
  obtain ⟨Φ, hΦ, hcomp⟩ := exists_quadraticAlgEquiv (R := ℤ) (c := cP) (e := cP - q) (q := q)
    (sub_sub_cancel cP q).symm hP'
  refine ⟨AlgEquiv.ofBijective _ hφ, Φ, fun r => rfl, fun a => ?_, hcomp⟩
  have hπ : ∀ r, evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩)
      (classPair ℤ cP (-(cupProductB (LinearMap.mul ℤ ℤ) (cP - q) q))) r =
      equivariantPullback (ℙ ℂ (Fin 2 → ℂ))
        (evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) (classPair ℤ c (-d)) r) := fun r => by
    refine Eq.trans ?_ (map_evenEval ℤ _ _ (borelProjection (ℙ ℂ (Fin 2 → ℂ))) r).symm
    refine congrArg (fun v => evenEval ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩) v r)
      (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact (congrArg Neg.neg hrel.symm).trans (map_neg _ _).symm
  rw [hΦ, hπ, hπ]
  rfl

/-- **The cohomology of the projective bundle is free on `1` and `q`.** -/
theorem bijective_pullback_add_mul :
    Function.Bijective fun p : (⨁ n, singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) × (⨁ n, singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) =>
      equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) p.1 + equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) p.2 *
        DirectSum.of (fun k => singularCohomologyB ℤ
          (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q := by
  obtain ⟨φ, ψ, -, hψ, -⟩ := exists_equivariant_algEquiv hB hP hrel
  refine (Function.Bijective.of_comp_iff _
    ((QuadraticAlgebra.equivProd (MvPolynomial.X 1) (MvPolynomial.X 0)).trans
      (φ.toEquiv.prodCongr φ.toEquiv)).bijective).1 ?_
  convert ψ.bijective using 1
  funext a
  exact (hψ a).symm

/-- **The isomorphisms of graded rings with equivariant cohomology**, which carry the inclusion
to the pull-back and the counit to integration along the fibre. -/
theorem exists_equivariant_ringEquiv :
    ∃ (φ : MvPolynomial (Fin 2) ℤ ≃+*
        ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n)
      (ψ : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0) ≃+*
        ⨁ n, singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
          (ℙ ℂ (Fin 2 → ℂ))) ℤ n),
      φ (MvPolynomial.X 0) = DirectSum.of (fun k => singularCohomologyB ℤ
          (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 2 c ∧
      φ (MvPolynomial.X 1) = -DirectSum.of (fun k => singularCohomologyB ℤ
          (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 4 d ∧
      ψ ω = DirectSum.of (fun k => singularCohomologyB ℤ
          (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q ∧
      (∀ (n : ℕ) r, r ∈ universalGrading n ↔ ∃ y, φ r = DirectSum.of (fun k =>
          singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n y) ∧
      (∀ (n : ℕ) a, a ∈ (id (universalAlgebraGrading n) : Submodule ℤ (QuadraticAlgebra
          (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0))) ↔
          ∃ y, ψ a = DirectSum.of (fun k =>
          singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
            (ℙ ℂ (Fin 2 → ℂ))) ℤ k) n y) ∧
      (∀ r, ψ (algebraMap _ _ r) = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) (φ r)) ∧
      ∀ f, IsQuotientChernClass q → IsFibreIntegration f →
        ∀ a, f (ψ a) = φ (rankTwoCounit (MvPolynomial.X 0) (MvPolynomial.X 1) a) := by
  obtain ⟨φ, ψ, hφ, hψ, hcomp⟩ := exists_equivariant_algEquiv hB hP hrel
  refine ⟨φ.toRingEquiv, ψ.toRingEquiv, (hφ _).trans (evenEval_X ℤ _ _ 0),
    ((hφ _).trans (evenEval_X ℤ _ _ 1)).trans (map_neg _ _), ?_, fun n r => ?_, fun n a => ?_,
    fun r => ?_, fun f hq hf a => ?_⟩
  · refine (hψ _).trans ?_
    rw [QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im, map_zero, map_zero, map_one, map_one,
      zero_add, one_mul]
  · rw [mem_universalGrading_nat_iff]
    refine ⟨fun h => ⟨_, (hφ r).trans (evenEval_eq_of ℤ _ _ h)⟩, fun ⟨y, hy⟩ => ?_⟩
    have h := of_evenEval_apply ℤ ![2, 4] (even_pair even_two ⟨2, rfl⟩)
      (v := classPair ℤ c (-d)) r n
    rw [← hφ, show φ r = _ from hy, DirectSum.of_eq_same, ← show φ r = _ from hy, ← hφ] at h
    rw [φ.injective h]
    exact weightedHomogeneousComponent_isWeightedHomogeneous n r
  · have key : (∃ y, ψ a = DirectSum.of (fun k => singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) n y) ↔
        weightedHomogeneousComponent ![2, 4] n a.re = a.re ∧
          (if 2 ≤ n then weightedHomogeneousComponent ![2, 4] (n - 2) a.im else 0) = a.im := by
      refine Iff.trans ?_ (QuadraticAlgebra.ext_iff (x := ψ.symm (DirectSum.of (fun k =>
        singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
          (ℙ ℂ (Fin 2 → ℂ))) ℤ k) n (ψ a n))) (y := a)) |>.trans (by rw [hcomp])
      refine ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨ψ a n, ?_⟩⟩
      · rw [hy, DirectSum.of_eq_same, ← hy, ψ.symm_apply_apply]
      · exact (congrArg ψ h).symm.trans (ψ.apply_symm_apply _)
    refine Iff.trans ?_ key.symm
    change a.re ∈ universalGrading n ∧ a.im ∈ universalGrading ((n : ℤ) - 2) ↔ _
    refine and_congr ((mem_universalGrading_nat_iff n).trans ⟨fun h => ?_, fun h => ?_⟩) ?_
    · exact (weightedHomogeneousComponent_of_mem (n := n) h).trans (if_pos rfl)
    · exact h ▸ weightedHomogeneousComponent_isWeightedHomogeneous n a.re
    split_ifs with hn
    · rw [show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, mem_universalGrading_nat_iff]
      exact ⟨fun h => (weightedHomogeneousComponent_of_mem (n := n - 2) h).trans (if_pos rfl),
        fun h => h ▸ weightedHomogeneousComponent_isWeightedHomogeneous (n - 2) a.im⟩
    · exact ⟨fun h => (RankTwo.eq_zero_of_mem_universalGrading (by omega) h).symm,
        fun h => h ▸ zero_mem _⟩
  · refine (hψ _).trans ?_
    rw [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, map_zero, map_zero,
      zero_mul, add_zero]
    rfl
  · exact (congrArg f (hψ a)).trans (apply_add hf hq _ _)

end FurtherTheory
