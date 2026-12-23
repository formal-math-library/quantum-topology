import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct.BettiNumber
import Canon.Lemmas.SingularHomology.CharZeroRank
import Canon.Lemmas.SingularHomology.HurewiczCyclic
import Canon.Manifold3.LensSpace
import Canon.Other.Proofs.Manifold.SingularHomology
import Mathlib.Algebra.Category.ModuleCat.Injective

/-!
# Betti numbers over a field and rational Betti numbers

There are two Betti numbers of a space `X` in degree `n`.

* `TopCat.bettiNumber` is the dimension of the rational cohomology `H^n(X; ℚ)`, a natural number
  that is `0` when the dimension is infinite.
* `Canon.bettiNumber k` is the dimension of the homology `H_n(X; k)` over a field `k`, a natural
  number or `⊤`.

They agree on all spaces when `k` has characteristic zero, and for no other field: over a field of
characteristic `p` the first Betti number of the lens space `L(p, 1)` is not zero.

## Main results

* `Published.Links.BettiNumber.bettiNumber_eq_ite`: for `k` of characteristic zero,
  `Canon.bettiNumber k n X` is the value of `TopCat.bettiNumber` when `H^n(X; ℚ)` is
  finite-dimensional, and `⊤` otherwise.
* `Published.Links.BettiNumber.toNat_bettiNumber`: for `k` of characteristic zero, the natural
  number of `Canon.bettiNumber k n X` is the value of `TopCat.bettiNumber`.
* `Published.Links.BettiNumber.forall_toNat_bettiNumber_eq_iff`: this holds for all spaces and all
  degrees exactly when `k` has characteristic zero.
-/

open CategoryTheory AlgebraicTopology Limits Opposite TensorProduct

namespace Published.Links.BettiNumber

section FieldExtension

variable (F k : Type) [Field F] [Field k] [Algebra F k] (X : Type) [TopologicalSpace X] (n : ℕ)

/-- For fields `F ⊆ k` the images of the vectors of an `F`-basis of `H_n(X; F)` form a `k`-basis of
`H_n(X; k)`. So the two homology groups have the same dimension, also when it is infinite. -/
theorem rank_homology_of_algebra :
    Module.rank k ((singularChainComplexB k X).homology n) =
      Module.rank F ((singularChainComplexB F X).homology n) := by
  let b := Module.Basis.ofVectorSpace F k
  let z := Module.Basis.ofVectorSpace F ((singularChainComplexB F X).homology n)
  let g := homologyChangeCoeff (algebraMap F k) X n
  have hli : LinearIndependent k (g ∘ z) := by
    refine linearIndependent_iff'.2 fun s c hc i hi => b.repr.injective (Finsupp.ext fun j => ?_)
    have h := congrArg (homologyCoeffMap (b.coord j) X n) hc
    simp only [Function.comp_apply, g, map_sum, map_zero,
      homologyCoeffMap_smul_homologyChangeCoeff] at h
    rw [map_zero]
    exact linearIndependent_iff'.1 z.linearIndependent s (fun i => b.coord j (c i)) h i hi
  have hg (x : (singularChainComplexB F X).homology n) :
      g x ∈ Submodule.span k (Set.range (g ∘ z)) := by
    induction z.mem_span x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul q x _ hx =>
      rw [homologyChangeCoeff_smul]
      exact Submodule.smul_mem _ _ hx
  have hsp : ⊤ ≤ Submodule.span k (Set.range (g ∘ z)) := by
    rintro w -
    obtain ⟨y, hy, rfl⟩ := exists_cycleClass k n w
    obtain ⟨T, hT⟩ := singularChainComplexB.exists_eq_sum_smul_changeCoeff b y
    have hF (j) : IsCycle F (singularChainComplexB F X) n
        (singularChainComplexB.coeffMap (b.coord j) X n y) :=
      hy.map_addMonoidHom (singularChainComplexB.coeffMap (b.coord j) X)
        fun _ x => singularChainComplexB.coeffMap_d (b.coord j) x
    have hk (j) := (hF j).map_addMonoidHom
      (singularChainComplexB.changeCoeff (algebraMap F k) X)
      fun _ x => singularChainComplexB.changeCoeff_d (algebraMap F k) x
    have h := (cycleClass_finset_sum n T _ fun j _ => (hk j).smul k n (b j)).2
    rw [← hT] at h
    rw [h]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [cycleClass_smul k n (b j) _ (hk j), ← homologyChangeCoeff_cycleClass _ _ (hF j)]
    exact Submodule.smul_mem _ _ (hg _)
  exact (Module.Basis.mk hli hsp).mk_eq_rank''.symm.trans z.mk_eq_rank''

end FieldExtension

/-- For a complex `K` of rational vector spaces, the cohomology of the complex `Hom(K, ℚ)` is the
dual of the homology of `K` in each degree, because `ℚ` is an injective `ℚ`-module. -/
theorem nonempty_linearEquiv_dual_homology (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (r : ℕ) :
    Nonempty (((((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).mapHomologicalComplex _).obj K.op).homology r ≃ₗ[ℚ]
        Module.Dual ℚ (K.homology r)) := by
  let D := (linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)
  have : PreservesLimits (D ⋙ forget _) :=
    inferInstanceAs (PreservesLimits (yoneda.obj (ModuleCat.of ℚ ℚ)))
  have : PreservesLimits D := preservesLimits_of_reflects_of_preserves _ (forget _)
  have : Module.Injective ℚ ℚ := ⟨fun {X Y} _ _ _ _ f hf g => by
    obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
    exact ⟨g ∘ₗ l, fun x => congrArg g (LinearMap.congr_fun hl x)⟩⟩
  have : Injective (ModuleCat.of ℚ ℚ) := Module.injective_object_of_injective_module ℚ ℚ
  have : D.PreservesEpimorphisms := ⟨fun f _ => (ModuleCat.epi_iff_surjective _).2 fun φ =>
    ⟨Injective.factorThru (J := ModuleCat.of ℚ ℚ) φ f.unop,
      Injective.comp_factorThru (J := ModuleCat.of ℚ ℚ) φ f.unop⟩⟩
  have := D.preservesHomology_of_preservesEpis_and_kernels
  exact ⟨((K.op.sc r).mapHomologyIso D ≪≫ D.mapIso (K.homologyOp r)).toLinearEquiv.trans
    ModuleCat.homLinearEquiv⟩

variable (k : Type) [Field k] (n : ℕ) (X : Type) [TopologicalSpace X]

/-- Over a field of characteristic zero the Betti numbers `Canon.bettiNumber` are those over the
rational numbers. -/
theorem bettiNumber_eq_bettiNumber_rat [CharZero k] :
    Canon.bettiNumber k n X = Canon.bettiNumber ℚ n X := by
  have e (F : Type) [Field F] := (singularHomologyLinearEquivOfCoefficients (R := F)
    (A := ModuleCat.of F F) (B := ModuleCat.of F (ULift.{0} F)) ULift.moduleEquiv.symm n X).rank_eq
  exact congrArg Cardinal.toENat
    ((e k).trans ((rank_homology_of_algebra ℚ k X n).trans (e ℚ).symm))

open Classical in
/-- **The two Betti numbers of a space.** Let `k` be a field of characteristic zero. The Betti
number `Canon.bettiNumber k n X`, the dimension of `H_n(X; k)` as a natural number or `⊤`, is the
natural number `TopCat.bettiNumber`, the dimension of `H^n(X; ℚ)`, whenever `H^n(X; ℚ)` is
finite-dimensional. Otherwise it is `⊤`. -/
theorem bettiNumber_eq_ite [CharZero k] :
    Canon.bettiNumber k n X =
      if Module.Finite ℚ
        ((TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ) (TopCat.of X)).homology n)
      then (TopCat.bettiNumber (TopCat.of X) n : ℕ∞) else ⊤ := by
  rw [bettiNumber_eq_bettiNumber_rat]
  let H := ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)
  obtain ⟨e⟩ : Nonempty ((TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ)
      (TopCat.of X)).homology n ≃ₗ[ℚ] Module.Dual ℚ H) := nonempty_linearEquiv_dual_homology _ n
  have hfin : Module.Finite ℚ ((TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ)
      (TopCat.of X)).homology n) ↔ Module.Finite ℚ H :=
    (Module.Finite.equiv_iff e).trans (Module.finite_dual_iff ℚ)
  split_ifs with h
  · have := hfin.1 h
    rw [TopCat.bettiNumber, e.finrank_eq, Subspace.dual_finrank_eq]
    change Cardinal.toENat (Module.rank ℚ H) = _
    rw [← Module.finrank_eq_rank, Cardinal.toENat_nat]
  · change Cardinal.toENat (Module.rank ℚ H) = _
    rw [Cardinal.toENat_eq_top, ← not_lt, Module.rank_lt_aleph0_iff]
    exact fun h' => h (hfin.2 h')

/-- Let `k` be a field of characteristic zero. The natural number of `Canon.bettiNumber k n X` is
`TopCat.bettiNumber`: both are `0` when the dimension is infinite. -/
theorem toNat_bettiNumber [CharZero k] :
    (Canon.bettiNumber k n X).toNat = TopCat.bettiNumber (TopCat.of X) n := by
  classical
  rw [bettiNumber_eq_ite]
  split_ifs with h
  · exact ENat.toNat_natCast _
  · exact (Module.finrank_of_infinite_dimensional h).symm

/-- The discrete space of the natural numbers has infinitely many components: its Betti number
`Canon.bettiNumber k 0` is `⊤`, and `TopCat.bettiNumber` is `0` on it in degree `0`. -/
theorem bettiNumber_zero_nat :
    Canon.bettiNumber k 0 ℕ = ⊤ ∧ TopCat.bettiNumber (TopCat.of ℕ) 0 = 0 := by
  have h (F : Type) [Field F] : Canon.bettiNumber F 0 ℕ = ⊤ := by
    refine (congrArg Cardinal.toENat (singularHomologyZeroLinearEquivOfTotallyDisconnected
      (ModuleCat.of F F) ℕ).rank_eq).trans ?_
    change Cardinal.toENat (Module.rank F (ℕ →₀ F)) = ⊤
    rw [rank_finsupp_self, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.toENat_eq_top]
  exact ⟨h k, by rw [← toNat_bettiNumber ℚ, h, ENat.toNat_top]⟩

/-- Over a field `k` of characteristic `p > 0` the Betti number `Canon.bettiNumber k 1` of the lens
space `L(p, 1)` is a positive natural number, and `TopCat.bettiNumber` is zero on it in degree `1`:
the first homology of the lens space is cyclic of order `p`. -/
theorem toNat_bettiNumber_lensSpace (p : ℕ) [Fact p.Prime] [CharP k p] :
    (Canon.bettiNumber k 1 (Manifold3.LensSpace p 1)).toNat ≠ 0 ∧
      TopCat.bettiNumber (TopCat.of (Manifold3.LensSpace p 1)) 1 = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have e (F : Type) [Field F] := Hurewicz.nonempty_homologyOne_linearEquiv_of_cyclic
    (A₀ := ModuleCat.of F F) (LinearEquiv.refl F F) (f := Manifold3.LensSpace.mk p 1)
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p hp) (Nat.pos_of_ne_zero hp)
    isCoprime_one_right (fun x y => Quotient.eq (r := Manifold3.lensSetoid p 1))
  have h (F : Type) [Field F] : (Canon.bettiNumber F 1 (Manifold3.LensSpace p 1)).toNat =
      Module.finrank F (F ⊗[ℤ] ZMod p) := (e F).some.finrank_eq
  constructor
  · let f : k ⊗[ℤ] ZMod p →ₗ[ℤ] k := TensorProduct.lift ((LinearMap.mul ℤ k).compl₂
      (ZMod.castHom dvd_rfl k).toAddMonoidHom.toIntLinearMap)
    have hf : f (1 ⊗ₜ 1) = 1 := by
      change (1 : k) * ZMod.castHom dvd_rfl k (1 : ZMod p) = 1
      rw [map_one, one_mul]
    have hne : (1 : k) ⊗ₜ[ℤ] (1 : ZMod p) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hf
      exact zero_ne_one hf
    have : Nontrivial (k ⊗[ℤ] ZMod p) := ⟨⟨_, _, hne⟩⟩
    rw [h]
    exact Module.finrank_pos.ne'
  · have : Subsingleton (ℚ ⊗[ℤ] ZMod p) := subsingleton_of_forall_eq 0 fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a m =>
        have ha : a = (p : ℤ) • (a / p) := by
          rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp)]
        rw [ha, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [← toNat_bettiNumber ℚ, h]
    exact Module.finrank_zero_of_subsingleton

/-- The natural number of `Canon.bettiNumber k n X` is `TopCat.bettiNumber` for all spaces `X` and
all degrees `n` exactly when the field `k` has characteristic zero. -/
theorem forall_toNat_bettiNumber_eq_iff :
    (∀ (n : ℕ) (X : Type) [TopologicalSpace X],
      (Canon.bettiNumber k n X).toNat = TopCat.bettiNumber (TopCat.of X) n) ↔ CharZero k := by
  refine ⟨fun h => ?_, fun _ n X _ => toNat_bettiNumber k n X⟩
  obtain h0 | ⟨p, hp, hk⟩ := CharP.exists' k
  · exact h0
  · have := toNat_bettiNumber_lensSpace k p
    exact absurd ((h 1 _).trans this.2) this.1

end Published.Links.BettiNumber
