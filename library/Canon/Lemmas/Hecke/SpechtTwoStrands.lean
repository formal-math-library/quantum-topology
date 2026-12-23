/-
One-dimensional modules of the Hecke algebra and the Specht module of one row.
-/
import Canon.Hecke.Algebra
import Canon.Hopf.FDRep
import Canon.Hopf.Irreducible
import Canon.Lemmas.Hecke.Basic
import Canon.RepresentationTheory.Modular.SymmetricGroup
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic.LinearCombination

/-!
# One-dimensional modules of the Hecke algebra

The modules on which every generator acts as one root of the quadratic relation, the two roots at
the generic parameter, injectivity of the evaluation at the indeterminate and the character of the
Specht module of one row.
-/

namespace LaurentPolynomial

/-- Evaluation at the indeterminate of `ℚ(X)` is injective on integral Laurent polynomials. -/
theorem eval₂_indeterminate_injective :
    Function.Injective (eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  rw [injective_iff_map_eq_zero]
  intro P h
  obtain ⟨m, p, hp⟩ := P.exists_T_pow
  have h2 := congrArg (eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) hp
  rw [map_mul, h, zero_mul, eval₂_toLaurent, Units.val_mk0] at h2
  have key : algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) = 0 := by
    rw [← h2, Polynomial.map, Polynomial.hom_eval₂, RatFunc.algebraMap_X]
    congr 1
    exact RingHom.ext_int _ _
  have hp0 : p = 0 := Polynomial.map_injective _ Int.cast_injective (by
    simpa using key)
  rw [hp0, map_zero] at hp
  exact (LaurentPolynomial.isUnit_T (R := ℤ) m).mul_left_eq_zero.1 hp.symm

end LaurentPolynomial

/-- The trace of a scalar on a one-dimensional space. -/
theorem LinearMap.trace_smul_one_of_finrank_eq_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (h : Module.finrank K V = 1) (c : K) : LinearMap.trace K V (c • 1) = c := by
  have : FiniteDimensional K V := .of_finrank_eq_succ h
  rw [map_smul, LinearMap.trace_one, h, Nat.cast_one, smul_eq_mul, mul_one]

namespace HeckeAlgebraB

/-- The algebra map from the Hecke algebra that sends every generator to a root `c` of its
quadratic relation. -/
noncomputable def scalarHom {K : Type} [Field K] (a c : K) (hc : c * c = a * c + 1) (n : ℕ) :
    HeckeAlgebraB K a 1 n →ₐ[K] Module.End K K :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K fun _ => c • 1, by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩)
      · simp [smul_smul, hc, add_smul, Algebra.algebraMap_eq_smul_one]
      · simp
      · simp⟩

/-- The one-dimensional module on which every generator acts as `c`. -/
noncomputable def scalarModule {K : Type} [Field K] (a c : K) (hc : c * c = a * c + 1) (n : ℕ) :
    Hopf.FDRep K (HeckeAlgebraB K a 1 n) where
  V := K
  ρ := scalarHom a c hc n

/-- A product of `m` generators acts as `c ^ m` on the one-dimensional module. -/
theorem scalarModule_word {K : Type} [Field K] (a c : K) (hc : c * c = a * c + 1) {n : ℕ}
    (w : List (Fin (n - 1))) :
    (scalarModule a c hc n).ρ (w.map (T _ _)).prod = c ^ w.length • 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi : (scalarModule a c hc n).ρ (T a 1 i) = c • 1 := by
      show scalarHom a c hc n (T a 1 i) = c • 1
      exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    rw [List.map_cons, List.prod_cons, map_mul, hi, ih, List.length_cons, smul_mul_smul_comm,
      one_mul, pow_succ']

/-- The one-dimensional module is irreducible. -/
theorem scalarModule_irreducible {K : Type} [Field K] (a c : K) (hc : c * c = a * c + 1)
    (n : ℕ) : Hopf.IsIrreducibleRep (scalarModule a c hc n).ρ :=
  ⟨inferInstanceAs (Nontrivial K), fun W _ => Ideal.eq_bot_or_top W⟩

/-- On a one-dimensional module a generator acts by a scalar whose square obeys the quadratic
relation. -/
theorem exists_root_of_finrank_eq_one {K : Type} [Field K] {a : K} {n : ℕ}
    (M : Hopf.FDRep K (HeckeAlgebraB K a 1 n)) (hd : Module.finrank K M.V = 1) (i : Fin (n - 1)) :
    ∃ c : K, M.ρ (T a 1 i) = c • 1 ∧ c * c = a * c + 1 := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hd
  obtain ⟨c, hc⟩ := hspan (M.ρ (T a 1 i) v)
  have hf : M.ρ (T a 1 i) = c • 1 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨d, rfl⟩ := hspan x
    rw [LinearMap.map_smul, ← hc, smul_comm]
    rfl
  refine ⟨c, hf, ?_⟩
  have h := congrArg M.ρ (T_mul_self a 1 i)
  rw [map_mul, map_add, map_smul, AlgHom.commutes] at h
  rw [hf, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, one_mul, smul_smul, ← add_smul] at h
  exact smul_left_injective _ hv (by simpa using LinearMap.congr_fun h v)

/-- At the generic parameter the eigenvalue is `X` or `-X⁻¹`. -/
theorem trace_generic_generator {n : ℕ}
    (M : Hopf.FDRep (RatFunc ℚ) (HeckeAlgebraB (RatFunc ℚ) (RatFunc.X - RatFunc.X⁻¹) 1 n))
    (hd : Module.finrank (RatFunc ℚ) M.V = 1) (i : Fin (n - 1)) :
    LinearMap.trace (RatFunc ℚ) M.V (M.ρ (T _ _ i)) = RatFunc.X ∨
      LinearMap.trace (RatFunc ℚ) M.V (M.ρ (T _ _ i)) = -RatFunc.X⁻¹ := by
  obtain ⟨c, hf, hquad⟩ := exists_root_of_finrank_eq_one M hd i
  rw [hf, LinearMap.trace_smul_one_of_finrank_eq_one hd]
  have hfac : (c - RatFunc.X) * (c + RatFunc.X⁻¹) = 0 := by
    linear_combination hquad - inv_mul_cancel₀ (RatFunc.X_ne_zero (K := ℚ))
  exact (mul_eq_zero.1 hfac).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

end HeckeAlgebraB

open Equiv MonoidAlgebra in
/-- The Specht module of a diagram whose cells lie in one row has the trivial character. -/
theorem YoungDiagram.character_spechtSubrep_of_row (μ : YoungDiagram)
    (hrow : ∀ c ∈ μ.cells, c.1 = 0) (σ : Perm (Fin μ.card)) :
    (μ.spechtSubrep ℚ).toRepresentation.character σ = 1 := by
  let v : ℚ[Fin μ.cells.card → ℕ] := single (fun _ => 0) 1
  have hpoly : ∀ t, YoungDiagram.polytabloid ℚ μ t = v := by
    intro t
    have hfil : (Finset.univ.filter fun π : Perm (Fin μ.cells.card) =>
        ∀ a, (t.symm (π a)).1.2 = (t.symm a).1.2) = {1} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => Equiv.ext fun a => t.symm.injective (Subtype.ext (Prod.ext ?_ (h a))), ?_⟩
      · rw [hrow _ (t.symm (π a)).2, hrow _ (t.symm ((1 : Perm (Fin μ.cells.card)) a)).2]
      · rintro rfl a
        rfl
    have htab : μ.tabloid (t.trans (1 : Perm (Fin μ.cells.card))) = fun _ => 0 :=
      funext fun a => hrow _ ((t.trans (1 : Perm (Fin μ.cells.card))).symm a).2
    rw [YoungDiagram.polytabloid, hfil, Finset.sum_singleton, htab]
    simp [v]
  obtain ⟨t⟩ : Nonempty (μ.cells ≃ Fin μ.cells.card) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have hS : (μ.spechtSubrep ℚ).toSubmodule = ℚ ∙ v := by
    change Submodule.span ℚ (Set.range (YoungDiagram.polytabloid ℚ μ)) = _
    rw [show Set.range (YoungDiagram.polytabloid ℚ μ) = {v} from Set.eq_singleton_iff_unique_mem.2
      ⟨⟨t, hpoly t⟩, by rintro _ ⟨s, rfl⟩; exact hpoly s⟩]
  have h1 : Module.finrank ℚ (μ.spechtSubrep ℚ).toSubmodule = 1 := by
    rw [hS, finrank_span_singleton (by simp [v])]
  have hσ : (μ.spechtSubrep ℚ).toRepresentation σ = (1 : ℚ) • 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hS.le x.2)
    have hv : Representation.placePermutationFun ℚ _ ℕ σ v = v := by
      simp only [v, Representation.placePermutationFun, Representation.ofMulAction_single]
      rfl
    show Representation.placePermutationFun ℚ _ ℕ σ x.1 = _
    rw [← hc, map_smul, hv]
    simp [hc]
  rw [Representation.character, hσ]
  exact LinearMap.trace_smul_one_of_finrank_eq_one h1 _
