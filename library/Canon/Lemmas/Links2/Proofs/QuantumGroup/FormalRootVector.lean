/-
Root vectors, Cartan elements and divided powers of the quantum group over formal power series.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRootVectors
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Basic
import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.UhCartan

/-!
# Root vectors, Cartan elements and divided powers over formal power series

The isomorphism `Published2.Links.FormalUh.equiv` between the quantum group
`Canon.FormalQuantumGroup` of the proofs and the official `QuantumGroup.UhB` at `v = e^{h/2}`
carries the root vectors of every word, the elements `K γ` and the divided powers of the generators
to the official ones.

## Main statements

* `Published2.Links.FormalUh.equiv_rootVectorE`, `equiv_rootVectorF`: the root vectors.
* `Published2.Links.FormalUh.equiv_K_eq_rootK`: the elements `K γ`.
* `Published2.Links.FormalUh.equiv_dividedE`, `equiv_dividedF`: the divided powers.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

namespace Published2.Links.FormalUh

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-! ### Maps out of the series over the symbols -/

/-- A map from the series over the symbols to the quantum group that is linear over the series of
scalars and under which the `H i` commute. -/
structure IsSeriesMap (ρ : PowerSeries (Free I k) →ₐ[k] Canon.FormalQuantumGroup a d) : Prop where
  map_scalar : ∀ (r : k⟦X⟧) u, ρ (scalarSeries r * u) = r • ρ u
  commute_H : ∀ i j, Commute (ρ (PowerSeries.C (freeH i))) (ρ (PowerSeries.C (freeH j)))

/-- The class of a series is such a map. -/
theorem isSeriesMap_mk : IsSeriesMap (Canon.FormalQuantumGroup.mk a d) where
  map_scalar r u := by
    rw [Algebra.smul_def, map_mul]
    rfl
  commute_H i j := commute_H a d i j

namespace IsSeriesMap

variable {ρ : PowerSeries (Free I k) →ₐ[k] Canon.FormalQuantumGroup a d} (hρ : IsSeriesMap ρ)

include hρ

/-- The value at a series depends on the values at its coefficients alone. -/
theorem congr_coeff {x y : PowerSeries (Free I k)}
    (h : ∀ N, ρ (PowerSeries.C (coeff N x)) = ρ (PowerSeries.C (coeff N y))) : ρ x = ρ y := by
  have key : ∀ (N : ℕ) (z : PowerSeries (Free I k)), (∀ n, ρ (PowerSeries.C (coeff n z)) = 0) →
      ∃ w, ρ z = (X ^ N : k⟦X⟧) • w := by
    intro N
    induction N with
    | zero => exact fun z _ => ⟨ρ z, by rw [pow_zero, one_smul]⟩
    | succ N ih =>
      intro z hz
      obtain ⟨w, hw⟩ := ih (PowerSeries.mk fun p => coeff (p + 1) z) fun n => by
        rw [coeff_mk]
        exact hz (n + 1)
      refine ⟨w, ?_⟩
      have hX : scalarSeries (X : k⟦X⟧) = (X : PowerSeries (Free I k)) := by
        rw [scalarSeries, PowerSeries.map_X]
      have h0 : ρ (PowerSeries.C (constantCoeff z)) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hz 0
      conv_lhs => rw [eq_X_mul_shift_add_const z]
      rw [map_add, h0, add_zero, ← hX, hρ.map_scalar, hw, smul_smul, pow_succ']
  have hc := isAdicComplete_formal (a := a) (d := d)
  rw [← sub_eq_zero, ← map_sub]
  refine hc.toIsHausdorff.haus _ fun N => SModEq.zero.2 ?_
  obtain ⟨w, hw⟩ := key N (x - y) fun n => by
    rw [map_sub, map_sub, map_sub, h, sub_self]
  rw [hw, Ideal.span_singleton_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

/-- The value at a series depends on its image coefficient by coefficient alone. -/
theorem congr_map {x y : PowerSeries (Free I k)}
    (h : mapAlgHom (ρ.comp (Canon.constSeries k (Free I k))) x =
      mapAlgHom (ρ.comp (Canon.constSeries k (Free I k))) y) : ρ x = ρ y :=
  hρ.congr_coeff fun N => by
    have e := congrArg (coeff N) h
    simpa [mapAlgHom_apply, Canon.constSeries] using e

/-- The values at exponentials of elements with commuting values multiply. -/
theorem map_exp_add {x y : Free I k}
    (h : Commute (ρ (PowerSeries.C x)) (ρ (PowerSeries.C y))) :
    ρ (expSeries (k := k) (x + y)) = ρ (expSeries (k := k) x) * ρ (expSeries (k := k) y) := by
  rw [← map_mul]
  refine hρ.congr_map ?_
  rw [map_mul, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply,
    map_add]
  exact expSeries_add_of_commute h

omit hρ in
/-- Multiples of elements with commuting values have commuting values. -/
theorem commute_smul {x y : Free I k} (h : Commute (ρ (PowerSeries.C x)) (ρ (PowerSeries.C y)))
    (r s : k) : Commute (ρ (PowerSeries.C (r • x))) (ρ (PowerSeries.C (s • y))) := by
  have e : ∀ (r : k) (x : Free I k),
      ρ (PowerSeries.C (r • x)) = r • ρ (PowerSeries.C x) :=
    fun r x => map_smul (ρ.comp (Canon.constSeries k (Free I k))) r x
  rw [e, e]
  exact (h.smul_left r).smul_right s

/-- The powers of the value at an exponential. -/
theorem map_exp_nsmul (x : Free I k) (n : ℕ) :
    ρ (expSeries (k := k) ((n : k) • x)) = ρ (expSeries (k := k) x) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, expSeries_zero_eq_one, map_one, pow_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, pow_succ, ← ih, hρ.map_exp_add, one_smul]
    exact commute_smul (Commute.refl _) _ _

/-- The value at the exponential of a reflected Cartan element. -/
theorem map_reflected_K (hsym : ∀ i j, half d i * (a i j : k) = half d j * (a j i : k))
    {h : I → Free I k} (hh : ∀ i j, Commute (ρ (PowerSeries.C (h i))) (ρ (PowerSeries.C (h j))))
    (i j : I) :
    ρ (kSeries d j (h j - (a j i : k) • h i)) =
      ρ (kSeries d j (h j)) * ρ (kSeries d i (h i)) ^ (-a i j).toNat *
        ρ (kSeries d i (-h i)) ^ (a i j).toNat := by
  have ha : (a i j : k) = ((a i j).toNat : k) - ((-a i j).toNat : k) := by
    have e := congrArg (fun z : ℤ => (z : k)) (Int.toNat_sub_toNat_neg (a i j))
    push_cast at e
    exact e.symm
  have e : half d j • (h j - (a j i : k) • h i) =
      half d j • h j + (((-a i j).toNat : k) • (half d i • h i) +
        ((a i j).toNat : k) • (half d i • -h i)) := by
    rw [smul_sub, smul_smul, ← hsym, ha]
    module
  have hc : ∀ l m (r s : k), Commute (ρ (PowerSeries.C (r • h l)))
      (ρ (PowerSeries.C (s • h m))) := fun l m => commute_smul (hh l m)
  have e' : ∀ r s : k, r • (s • -h i) = (-(r * s)) • h i := fun r s => by module
  rw [kSeries, e, hρ.map_exp_add, hρ.map_exp_add, hρ.map_exp_nsmul, hρ.map_exp_nsmul, mul_assoc]
  · rfl
  · rw [e', smul_smul]
    exact hc _ _ _ _
  · rw [e', smul_smul, ← add_smul]
    exact hc _ _ _ _

/-- Such a map after a symmetry is such a map. -/
theorem comp_braidSymmetry [DecidableEq I] (i : I) :
    IsSeriesMap (ρ.comp (Canon.HAdic.extend (braidSymmetry a d i))) where
  map_scalar r u := by
    rw [AlgHom.comp_apply, map_mul, Canon.HAdic.extend_scalarSeries, hρ.map_scalar]
    rfl
  commute_H j l := by
    have e : ∀ j, (ρ.comp (Canon.HAdic.extend (braidSymmetry a d i))) (PowerSeries.C (freeH j)) =
        ρ (PowerSeries.C (freeH j)) - (a j i : k) • ρ (PowerSeries.C (freeH i)) := fun j => by
      rw [AlgHom.comp_apply, Canon.HAdic.extend_apply_C, (braidSymmetry_generators a d i j).1]
      exact (map_sub (ρ.comp (Canon.constSeries k (Free I k))) _ _).trans
        (congrArg _ (map_smul (ρ.comp (Canon.constSeries k (Free I k))) _ _))
    rw [e, e]
    exact ((hρ.commute_H j l).sub_left ((hρ.commute_H i l).smul_left _)).sub_right
      (((hρ.commute_H j i).sub_left ((hρ.commute_H i i).smul_left _)).smul_right _)

end IsSeriesMap

/-- The map from the free algebra on symbols for `E j`, `F j`, `K j` and `K j⁻¹` given by the values
of a map from series. -/
def symbolLift (ρ : PowerSeries (Free I k) →ₐ[k] Canon.FormalQuantumGroup a d) :
    FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I) →ₐ[k⟦X⟧] Canon.FormalQuantumGroup a d :=
  FreeAlgebra.lift k⟦X⟧ (Sum.elim (fun j => ρ (PowerSeries.C (freeE j)))
    (Sum.elim (fun j => ρ (PowerSeries.C (freeF j)))
      (Sum.elim (fun j => ρ (kSeries d j (freeH j))) fun j => ρ (kSeries d j (-freeH j)))))

section RootVectors

variable {C : CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)

include hd

variable [DecidableEq I] {ρ : PowerSeries (Free I k) →ₐ[k] Canon.FormalQuantumGroup C.toOther.a d}
  (hρ : IsSeriesMap ρ)

include hρ

omit [DecidableEq I] hd in
/-- A summand of the value of a symmetry. -/
theorem map_summand (c : k⟦X⟧) (x y : Free I k) (n m : ℕ) :
    ρ (scalarSeries c * PowerSeries.C (x ^ n * y * x ^ m)) =
      c • (ρ (PowerSeries.C x) ^ n * ρ (PowerSeries.C y) * ρ (PowerSeries.C x) ^ m) := by
  rw [hρ.map_scalar]
  simp only [map_mul, map_pow]

/-- The substitution at a letter computes the symmetry of the letter. -/
theorem symbolLift_comp_braidSubst (i : I) :
    (symbolLift ρ).comp (QuantumGroup.braidSubst k⟦X⟧ (UhB.q k (halfParameter k)) C i) =
      symbolLift (ρ.comp (Canon.HAdic.extend (braidSymmetry C.toOther.a d i))) := by
  have hsym : ∀ i j, half d i * (C.toOther.a i j : k) = half d j * (C.toOther.a j i : k) :=
    fun i j => by
      have e := congrArg (fun n : ℤ => (n : k)) (C.toOther.symmetrizable i j)
      push_cast at e
      rw [half, half, hd, hd, mul_assoc, mul_assoc]
      exact congrArg _ e
  refine FreeAlgebra.hom_ext (funext fun z => ?_)
  simp only [Function.comp_apply, AlgHom.comp_apply, QuantumGroup.braidSubst,
    FreeAlgebra.lift_ι_apply]
  rcases z with j | j | j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [symbolLift, symbolLift, FreeAlgebra.lift_ι_apply, Sum.elim_inl, AlgHom.comp_apply,
      Canon.HAdic.extend_apply_C, (braidSymmetry_generators C.toOther.a d i j).2.1]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl]
      simp
    · rw [if_neg hji, if_neg hji, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_summand hρ]
      simp only [QuantumGroup.dividedPowerB, map_mul, map_smul, map_pow,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← invFactorial_eq hd]
      rw [q_pow_eq hd]
      congr 1
      simp only [CartanDatum.toOther_a]
      ring
  · rw [symbolLift, symbolLift, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl,
      AlgHom.comp_apply, Canon.HAdic.extend_apply_C,
      (braidSymmetry_generators C.toOther.a d i j).2.2]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl]
      simp
    · rw [if_neg hji, if_neg hji, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_summand hρ]
      simp only [QuantumGroup.dividedPowerB, map_mul, map_smul, map_pow,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← invFactorial_eq hd]
      rw [q_pow_eq hd]
      congr 1
      simp only [CartanDatum.toOther_a]
      ring
  · rw [symbolLift, symbolLift, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr,
      Sum.elim_inl, AlgHom.comp_apply, kSeries,
      extend_expSeries_of_apply _ (y := half d j • (freeH j - (C.toOther.a j i : k) • freeH i))
        ((map_smul _ _ _).trans ?_)]
    · simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      exact (hρ.map_reflected_K hsym hρ.commute_H i j).symm
    · rw [(braidSymmetry_generators C.toOther.a d i j).1]
      exact (map_smul (Canon.constSeries k (Free I k)) _ _).symm
  · rw [symbolLift, symbolLift, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr,
      Sum.elim_inr, AlgHom.comp_apply, kSeries,
      extend_expSeries_of_apply _ (y := half d j • (-freeH j - (C.toOther.a j i : k) • -freeH i))
        ((map_smul _ _ _).trans ?_)]
    · simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
      have hneg : ∀ i j, Commute (ρ (PowerSeries.C (-freeH i))) (ρ (PowerSeries.C (-freeH j))) :=
        fun i j => by
          simpa only [map_neg] using (hρ.commute_H i j).neg_left.neg_right
      have e := hρ.map_reflected_K hsym hneg i j
      rw [neg_neg] at e
      exact e.symm
    · rw [map_neg, (braidSymmetry_generators C.toOther.a d i j).1]
      refine Eq.trans ?_ (map_smul (Canon.constSeries k (Free I k)) _ _).symm
      congr 1
      rw [← map_neg]
      refine congrArg PowerSeries.C ?_
      rw [smul_neg]
      abel

/-- The substitutions along a word compute the composite symmetry of the word. -/
theorem symbolLift_foldr (w : List I) (j : I) :
    symbolLift ρ (w.foldr
        (fun i x => QuantumGroup.braidSubst k⟦X⟧ (UhB.q k (halfParameter k)) C i x)
        (FreeAlgebra.ι k⟦X⟧ (Sum.inl j))) = ρ (braidWord C.toOther.a d w (freeE j)) ∧
    symbolLift ρ (w.foldr
        (fun i x => QuantumGroup.braidSubst k⟦X⟧ (UhB.q k (halfParameter k)) C i x)
        (FreeAlgebra.ι k⟦X⟧ (Sum.inr (Sum.inl j)))) =
      ρ (braidWord C.toOther.a d w (freeF j)) := by
  induction w generalizing ρ with
  | nil => simp [symbolLift, braidWord, Canon.constSeries]
  | cons i w ih =>
    have e := ih (hρ.comp_braidSymmetry i)
    constructor <;> rw [List.foldr_cons, ← AlgHom.comp_apply, symbolLift_comp_braidSubst hd hρ i]
    · exact e.1
    · exact e.2

omit hρ

omit [DecidableEq I] in
/-- The generators of the `h`-adic quantum group as values of the symbols. -/
theorem equiv_comp_symbolLift_mk :
    ((equiv hd).toAlgHom.comp (symbolLift (Canon.FormalQuantumGroup.mk C.toOther.a d))) =
      FreeAlgebra.lift k⟦X⟧ (Sum.elim (UhB.E k C (halfParameter k))
        (Sum.elim (UhB.F k C (halfParameter k))
          (Sum.elim (fun i => (UhB.K k C (halfParameter k) i : UhB k C (halfParameter k)))
            fun i => (((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) :
              UhB k C (halfParameter k))))) := by
  refine FreeAlgebra.hom_ext (funext fun z => ?_)
  rcases z with j | j | j | j <;>
    simp only [Function.comp_apply, AlgHom.comp_apply, symbolLift, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, Sum.elim_inr]
  exacts [equiv_E hd j, equiv_F hd j, equiv_K hd j, equiv_K_inv hd j]

/-- **The root vectors `E_γ` agree**, for every Cartan datum, every word and every position. -/
theorem equiv_rootVectorE (w : List I) (r : Fin w.length) :
    equiv hd (rootVectorE C.toOther.a d w r) =
      UhB.posRootVector k C (halfParameter k) w r := by
  rw [rootVectorE, ← (symbolLift_foldr hd isSeriesMap_mk _ _).1]
  exact DFunLike.congr_fun (equiv_comp_symbolLift_mk hd) _

/-- **The root vectors `F_γ` agree**, for every Cartan datum, every word and every position. -/
theorem equiv_rootVectorF (w : List I) (r : Fin w.length) :
    equiv hd (rootVectorF C.toOther.a d w r) =
      UhB.negRootVector k C (halfParameter k) w r := by
  rw [rootVectorF, ← (symbolLift_foldr hd isSeriesMap_mk _ _).2]
  exact DFunLike.congr_fun (equiv_comp_symbolLift_mk hd) _

end RootVectors

section Cartan

variable [Fintype I] {C : CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)

include hd

/-- **The elements `K γ` agree**: the exponential `K γ = exp (ℏ H_γ / 2)` of the proofs is the
official `K_γ`, for every combination `γ` of simple roots with coefficients in any ring mapping to
`k`. -/
theorem equiv_K_eq_rootK {R : Type*} [CommRing R] [Algebra R k] (γ : I →₀ R) :
    equiv hd (Canon.FormalQuantumGroup.K C.toOther.a d γ) =
      (UhB.rootK k C (halfParameter k) γ : UhB k C (halfParameter k)) := by
  rw [Canon.FormalQuantumGroup.K, equiv_mk]
  change _ = UhB.mk k C (halfParameter k) _
  congr 1
  rw [halfParameter, exp_subst_cartanArg_C, series_apply, mapAlgHom_expSeries_apply]
  refine Eq.trans ?_ (mapAlgHom_expSeries_apply (Polynomial.aeval (UhB.preRootH k C γ))
    (algebraMap ℚ k (1 / 2) • Polynomial.X)).symm
  congr 1
  rw [map_sum, map_smul, Polynomial.aeval_X, UhB.preRootH, Finsupp.sum_fintype _ _ (by simp),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  change (_ : k) • symbols I k (freeH i) = _ • (_ • FreeAlgebra.ι k (Sum.inr (Sum.inr i)))
  rw [symbols_freeH, smul_smul, half, hd]
  congr 1
  ring

end Cartan

section DividedPowers

variable {C : CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)

/-- **The divided powers of the `E i` agree.** -/
theorem equiv_dividedE (i : I) (n : ℕ) :
    equiv hd (dividedE C.toOther.a d i n) =
      QuantumGroup.dividedPowerB (UhB.q k (halfParameter k) ^ C.d i)
        (UhB.E k C (halfParameter k) i) n := by
  rw [dividedE, map_smul, map_pow, equiv_E, invFactorial_eq hd, QuantumGroup.dividedPowerB]

/-- **The divided powers of the `F i` agree.** -/
theorem equiv_dividedF (i : I) (n : ℕ) :
    equiv hd (dividedF C.toOther.a d i n) =
      QuantumGroup.dividedPowerB (UhB.q k (halfParameter k) ^ C.d i)
        (UhB.F k C (halfParameter k) i) n := by
  rw [dividedF, map_smul, map_pow, equiv_F, invFactorial_eq hd, QuantumGroup.dividedPowerB]

end DividedPowers

end Published2.Links.FormalUh
