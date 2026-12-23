import Canon.Lemmas.LanglandsSatake.Fibre.FamilyJets
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Polynomial loops away from the origin

Laurent polynomials map to every algebra with a chosen invertible element in place of `t`.  So
at `s ≠ 0`, with `t = u + s` in series in `u`, a polynomial loop is an arc: the loop is regular
there.

## Main results

* `LanglandsSatake.exists_algHom_laurentPolynomials`: the universal property.
* `LanglandsSatake.exists_arc_translate`: the arc of a polynomial loop at a nonzero point.
-/

noncomputable section

open Polynomial Matrix LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace LanglandsSatake

variable {k : Type u} [Field k]

/-- **Laurent polynomials map to an algebra with `t` at an invertible element.** -/
theorem exists_algHom_laurentPolynomials {A : Type*} [CommRing A] [Algebra k A] (w : Aˣ) :
    ∃ φ : laurentPolynomials k →ₐ[k] A, ∀ (n : ℕ) (p : k[X]) (r : laurentPolynomials k),
      (r : LaurentSeries k) = scaledSeries (-(n : ℤ)) p →
        (w : A) ^ n * φ r = aeval (w : A) p := by
  classical
  let F : Multiplicative ℤ →* LaurentSeries k :=
    { toFun := fun e => HahnSeries.single (Multiplicative.toAdd e) 1
      map_one' := by simp
      map_mul' := fun e e' => by simp [HahnSeries.single_mul_single] }
  let e : AddMonoidAlgebra k ℤ →ₐ[k] LaurentSeries k :=
    AddMonoidAlgebra.lift k (LaurentSeries k) ℤ F
  let ev : AddMonoidAlgebra k ℤ →ₐ[k] A :=
    AddMonoidAlgebra.lift k A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ w))
  have hsingle : ∀ (i : ℤ) (c : k), e (AddMonoidAlgebra.single i c) = HahnSeries.single i c :=
    fun i c => (AddMonoidAlgebra.lift_single F i c).trans (by
      rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
      simp [F])
  have hcoeff : ∀ q i, (e q).coeff i = q.coeff i := fun q i => by
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single l c =>
      rw [hsingle, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp_all
  have hinj : Function.Injective e := fun p q h => AddMonoidAlgebra.ext (Finsupp.ext fun i => by
    rw [← hcoeff, ← hcoeff, h])
  have hmem : ∀ r : laurentPolynomials k, (r : LaurentSeries k) ∈ e.range := fun r => by
    obtain ⟨m, hm⟩ := mem_laurentPolynomials.1 r.2
    have hfin : (Function.support (r : LaurentSeries k).coeff).Finite := by
      rcases eq_or_ne (r : LaurentSeries k) 0 with h | h
      · rw [h]
        exact Set.finite_empty.subset fun i hi => hi rfl
      · refine (Set.finite_Icc (r : LaurentSeries k).order m).subset fun i hi => ⟨?_, ?_⟩
        · exact HahnSeries.order_le_of_coeff_ne_zero hi
        · by_contra h'
          exact hi (hm i (not_le.1 h'))
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin),
      HahnSeries.ext (funext fun i => ?_)⟩
    exact hcoeff _ i
  refine ⟨ev.comp ((AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp
    (Subalgebra.inclusion fun r hr => hmem ⟨r, hr⟩)), fun n p r hr => ?_⟩
  let q : AddMonoidAlgebra k ℤ :=
    ∑ i ∈ p.support, AddMonoidAlgebra.single (-(n : ℤ) + i) (p.coeff i)
  have hq : e q = r := by
    rw [hr]
    conv_rhs => rw [p.as_sum_support, map_sum]
    simp only [q, map_sum, hsingle]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.smul_X_eq_monomial, map_smul, scaledSeries_X_pow]
    exact HahnSeries.ext (funext fun l => by simp [HahnSeries.coeff_single])
  have hval : (AlgEquiv.ofInjective e hinj).symm
      (Subalgebra.inclusion (fun r hr => hmem ⟨r, hr⟩) r) = q :=
    (AlgEquiv.symm_apply_eq _).2 (Subtype.ext hq.symm)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hval]
  simp only [q, map_sum, Finset.mul_sum]
  rw [aeval_eq_sum_range, ← Finset.sum_subset (supp_subset_range_natDegree_succ) fun i _ hi => by
    rw [notMem_support_iff.1 hi, zero_smul]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ev (AddMonoidAlgebra.single (-(n : ℤ) + i) (p.coeff i)) =
      p.coeff i • ((w ^ (-(n : ℤ) + i) : Aˣ) : A) from AddMonoidAlgebra.lift_single _ _ _,
    mul_smul_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast w n, ← zpow_add, ← zpow_natCast w i]
  congr 3
  ring

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **A polynomial loop is an arc at `s ≠ 0`**: `(u + s) ^ n` times its value is the translate
of the polynomial `t ^ n` times it. -/
theorem exists_arc_translate {g : LoopGroup k H k} (hg : g ∈ polynomialLoops k H) {s : k}
    (hs : s ≠ 0) :
    ∃ ζ : ArcGroup k H k, ∀ (f : H) (n : ℕ) (p : k[X]),
      g.val.ofConv f = scaledSeries (-(n : ℤ)) p →
        ((X + Polynomial.C s : k[X]) : PowerSeries k) ^ n * ζ.val.ofConv f =
          (taylor s p : k[X]) := by
  obtain ⟨g', rfl⟩ := hg
  have hu : IsUnit ((X + Polynomial.C s : k[X]) : PowerSeries k) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using hs)
  obtain ⟨φ, hφ⟩ := exists_algHom_laurentPolynomials (k := k) hu.unit
  refine ⟨HopfAlgebra.Points.ofAlgHom k H (φ.comp g'.val.ofConv), fun f n p h => ?_⟩
  refine (hφ n p (g'.val.ofConv f) h).trans ?_
  rw [hu.unit_spec, show ((X + Polynomial.C s : k[X]) : PowerSeries k) =
    Polynomial.coeToPowerSeries.algHom k (X + Polynomial.C s) by
      rw [Polynomial.coeToPowerSeries.algHom_apply]; simp, aeval_algHom_apply,
    Polynomial.coeToPowerSeries.algHom_apply, taylor_apply, comp_eq_aeval]
  simp

/-- The matrices of the arc of a polynomial loop agree with its frame modulo a power of the
root. -/
theorem exists_arc_frame_dvd (ρ : MatrixRealisation k H) {g : LoopGroup k H k}
    (hg : g ∈ polynomialLoops k H) {s : k} (hs : s ≠ 0) (N m : ℕ) :
    ∃ ζ : ArcGroup k H k, ∀ j, ∀ B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X],
      scaledFrame N B = ρ.matrix g j → ∀ a b, (X - Polynomial.C s) ^ m ∣ B a b -
        X ^ N * taylor (-s) (PowerSeries.trunc m (ζ.val.ofConv (ρ.coeff j a b))) := by
  obtain ⟨ζ, hζ⟩ := exists_arc_translate hg hs
  refine ⟨ζ, fun j B hB a b => ?_⟩
  set z := ζ.val.ofConv (ρ.coeff j a b)
  have h := hζ (ρ.coeff j a b) N (B a b) (congrFun₂ hB a b).symm
  have hz : PowerSeries.X ^ m ∣ z - ((PowerSeries.trunc m z : k[X]) : PowerSeries k) :=
    PowerSeries.X_pow_dvd_iff.2 fun i hi => by
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hi, sub_self]
  have hdvd : (X : k[X]) ^ m ∣
      taylor s (B a b) - (X + Polynomial.C s) ^ N * PowerSeries.trunc m z := by
    refine Polynomial.X_pow_dvd_iff.2 fun i hi => ?_
    rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, ← h,
      ← mul_sub]
    exact PowerSeries.X_pow_dvd_iff.1 (hz.mul_left _) i hi
  have h1 := map_dvd (taylorAlgHom (-s)) hdvd
  simpa [taylorAlgHom_apply, taylor_pow, taylor_taylor, ← sub_eq_add_neg] using h1

end LanglandsSatake

end
