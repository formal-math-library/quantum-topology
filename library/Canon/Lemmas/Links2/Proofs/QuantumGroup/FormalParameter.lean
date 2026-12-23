/-
The quantum group over formal power series of the proofs is the official h-adic quantum group, for
every parameter.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio

/-!
# The quantum group over formal power series at any parameter

`Canon.FormalQuantumGroup` of a Cartan datum with scalings `d i` has the parameters
`q_i = e^{d_i h / 2}`. The official `QuantumGroup.UhB` has the parameters `q_i = e^{C.d_i t h}`, for
the symmetrisers `C.d i`. If these parameters agree, the two algebras are presented by the same
relations, so they are the same algebra over `k⟦X⟧`.

## Main definitions

* `Published2.Links.FormalUh.parameterEquiv`: the isomorphism.

## Main statements

* `Published2.Links.FormalUh.series_image_rel_of`: the relations agree.
* `Published2.Links.FormalUh.parameterEquiv_E`, `parameterEquiv_F`, `parameterEquiv_H`,
  `parameterEquiv_K`: the generators agree.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (Pre preE preF preH preCartan preSerre preScalar relators cartanArg
  cartanSeries)

namespace Published2.Links.FormalUh

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

section Parameter

variable {C : CartanDatum I} {d : I → kˣ} {t : k⟦X⟧}
  (ht : ∀ i, C.d i • t = PowerSeries.C (half d i))

omit [Algebra ℚ k] in
/-- An exponential with a multiple of the variable substituted is a rescaled exponential. -/
theorem exp_subst_X_mul_C {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) :
    (exp A).subst (X * PowerSeries.C c) = rescale c (exp A) := by
  rw [rescale_eq_subst, smul_eq_C_mul, mul_comm]

include ht in
/-- The parameters `q_i` agree. -/
theorem q_pow_eq_of (i : I) : QuantumGroup.UhB.q k t ^ C.d i = q d i := by
  refine Units.ext ?_
  rw [QuantumGroup.UhB.q_pow_val, ht, exp_subst_X_mul_C]
  rfl

/-- The exponential of `X T c` in series over `k[T]`. -/
theorem exp_subst_cartanArg_C (c : k) :
    (exp (Polynomial k)).subst (cartanArg k (PowerSeries.C c)) =
      expSeries (k := k) (c • (Polynomial.X : Polynomial k)) := by
  rw [cartanArg, map_C, mul_assoc, ← map_mul, exp_subst_X_mul_C]
  ext n : 1
  rw [coeff_rescale, coeff_exp, Canon.FormalQuantumGroup.expSeries, coeff_mk, one_div,
    IsScalarTower.algebraMap_apply ℚ k (Polynomial k), Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul, mul_comm Polynomial.X (Polynomial.C c), Polynomial.algebraMap_eq,
    mul_comm ((Polynomial.C c * Polynomial.X) ^ n)]

include ht in
/-- The Cartan series of the two commutators agree. -/
theorem cartanSeries_eq_of (i : I) :
    cartanSeries k (C.d i • t) = kRatio (k := k) d i (Polynomial.X : Polynomial k) := by
  rw [ht]
  refine qDiff_mul_left_cancel d i ?_
  rw [qDiff_mul_kRatio]
  set c := half d i with hc
  have h := QuantumGroup.UhB.map_C_mul_cartanSeries (PowerSeries.C c)
  have e : -cartanArg k (PowerSeries.C c) = cartanArg k (PowerSeries.C (-c)) := by
    simp [cartanArg]
  rw [e, exp_subst_cartanArg_C, exp_subst_cartanArg_C, exp_subst_X_mul_C,
    ← mul_neg, ← map_neg, exp_subst_X_mul_C] at h
  rw [qDiff, kSeries, kSeries, ← hc, smul_neg, ← neg_smul]
  exact h

end Parameter

section Symbols

variable (I k)

omit [Algebra ℚ k]

/-- The symbols `H`, `E`, `F` of `Canon.FormalQuantumGroup` as the symbols of `QuantumGroup.UhB`,
which stand in the order `E`, `F`, `H`. -/
def symbols : Free I k ≃ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I) :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift k (Sum.elim (fun i => FreeAlgebra.ι k (Sum.inr (Sum.inr i)))
      (Sum.elim (fun i => FreeAlgebra.ι k (Sum.inl i))
        fun i => FreeAlgebra.ι k (Sum.inr (Sum.inl i)))))
    (FreeAlgebra.lift k (Sum.elim freeE (Sum.elim freeF freeH)))
    (FreeAlgebra.hom_ext (funext fun x => by
      rcases x with i | i | i <;> simp [freeH, freeE, freeF]))
    (FreeAlgebra.hom_ext (funext fun x => by
      rcases x with i | i | i <;> simp [freeH, freeE, freeF]))

variable {I k}

@[simp]
theorem symbols_freeH (i : I) :
    symbols I k (freeH i) = FreeAlgebra.ι k (Sum.inr (Sum.inr i)) := by
  simp [symbols, freeH]

@[simp]
theorem symbols_freeE (i : I) : symbols I k (freeE i) = FreeAlgebra.ι k (Sum.inl i) := by
  simp [symbols, freeE]

@[simp]
theorem symbols_freeF (i : I) :
    symbols I k (freeF i) = FreeAlgebra.ι k (Sum.inr (Sum.inl i)) := by
  simp [symbols, freeF]

variable (I k)

/-- The series over the symbols of the two algebras. -/
def series : PowerSeries (Free I k) ≃+* Pre k I :=
  RingEquiv.ofRingHom (PowerSeries.map (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I)))
    (PowerSeries.map ((symbols I k).symm : FreeAlgebra k (I ⊕ I ⊕ I) →+* Free I k))
    (by ext; simp) (by ext; simp)

variable {I k}

@[simp]
theorem series_C (x : Free I k) :
    series I k (PowerSeries.C x) = PowerSeries.C (symbols I k x) :=
  PowerSeries.map_C _ _

theorem series_apply (u : PowerSeries (Free I k)) :
    series I k u = mapAlgHom (symbols I k : Free I k →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I)) u :=
  rfl

/-- A series of scalars as a series over the symbols of either algebra. -/
@[simp]
theorem series_scalarSeries (r : k⟦X⟧) : series I k (scalarSeries r) = preScalar k r := by
  rw [series_apply, mapAlgHom_scalarSeries]
  rfl

@[simp]
theorem series_X : series I k X = X :=
  PowerSeries.map_X _

end Symbols

section Relations

variable {C : CartanDatum I} {d : I → kˣ} {t : k⟦X⟧}
  (ht : ∀ i, C.d i • t = PowerSeries.C (half d i))
include ht

/-- The commutator series of `E i` and `F i` agree. -/
theorem series_kRatio_of (i : I) :
    series I k (kRatio (k := k) d i (freeH i)) =
      preCartan k i (cartanSeries k (C.d i • t)) := by
  have h := mapAlgHom_kRatio d (Polynomial.aeval (symbols I k (freeH (k := k) i))) i Polynomial.X
  rw [Polynomial.aeval_X] at h
  rw [series_apply, mapAlgHom_kRatio, cartanSeries_eq_of ht]
  refine h.symm.trans ?_
  rw [symbols_freeH]
  rfl

/-- The quantum Serre elements agree. -/
theorem series_serre_of (i j : I) (x : I → Free I k) :
    series I k (serre d C.toOther.a (fun l => PowerSeries.C (x l)) i j) =
      preSerre k t C i j (PowerSeries.C (symbols I k (x i)))
        (PowerSeries.C (symbols I k (x j))) := by
  have hq : ∀ n l : ℕ, Canon.qBinom (q d i) n l =
      QuantumGroup.qBinomial (QuantumGroup.UhB.q k t ^ C.d i) n l := fun n l => by
    rw [QuantumGroup.otherQBinom_eq, q_pow_eq_of ht]
  simp only [serre, preSerre, map_sum, map_mul, map_pow, map_neg, map_one, series_C,
    series_scalarSeries, hq, CartanDatum.serreExp, CartanDatum.toOther_a]

/-- The defining relations of the two algebras are the same. -/
theorem series_image_rel_of :
    series I k '' {r | Rel d C.toOther.a r} = relators k t C := by
  classical
  ext r
  constructor
  · rintro ⟨r, hr, rfl⟩
    cases hr with
    | H_H i j =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, by simp [preH]⟩)))))
    | H_E i j =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, by
        simp [preH, preE, Int.cast_smul_eq_zsmul]⟩)))))
    | H_F i j =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, by
        simp [preH, preF, Int.cast_smul_eq_zsmul]⟩))))
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        refine Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ?_⟩)))
        rw [if_pos rfl, map_sub, series_kRatio_of ht]
        simp [preE, preF]
      · refine Or.inl (Or.inl (Or.inr ⟨i, j, hij, ?_⟩))
        rw [if_neg hij, sub_zero]
        simp [preE, preF]
    | serre_E i j h =>
      refine Or.inl (Or.inr ⟨i, j, h, ?_⟩)
      rw [series_serre_of ht]
      simp [preE]
    | serre_F i j h =>
      refine Or.inr ⟨i, j, h, ?_⟩
      rw [series_serre_of ht]
      simp [preF]
  · rintro ((((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
      ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩)
    · exact ⟨_, Rel.H_H i j, by simp [preH]⟩
    · exact ⟨_, Rel.H_E i j, by simp [preH, preE, Int.cast_smul_eq_zsmul]⟩
    · exact ⟨_, Rel.H_F i j, by simp [preH, preF, Int.cast_smul_eq_zsmul]⟩
    · refine ⟨_, Rel.E_F i i, ?_⟩
      rw [if_pos rfl, map_sub, series_kRatio_of ht]
      simp [preE, preF]
    · refine ⟨_, Rel.E_F i j, ?_⟩
      rw [if_neg hij, sub_zero]
      simp [preE, preF]
    · refine ⟨_, Rel.serre_E i j hij, ?_⟩
      rw [series_serre_of ht]
      simp [preE]
    · refine ⟨_, Rel.serre_F i j hij, ?_⟩
      rw [series_serre_of ht]
      simp [preF]

omit [Algebra ℚ k] ht in
/-- An isomorphism of rings respects the generation of ideals. -/
theorem map_mem_span_image_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (T : Set R) (u : R) :
    e u ∈ TwoSidedIdeal.span (e '' T) ↔ u ∈ TwoSidedIdeal.span T := by
  constructor
  · intro h
    have : TwoSidedIdeal.span (e '' T) ≤ (TwoSidedIdeal.span T).comap e.symm := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, RingEquiv.symm_apply_apply]
      exact TwoSidedIdeal.subset_span ht
    simpa [TwoSidedIdeal.mem_comap] using this h
  · intro h
    have : TwoSidedIdeal.span T ≤ (TwoSidedIdeal.span (e '' T)).comap e :=
      TwoSidedIdeal.span_le.2 fun t ht =>
        (TwoSidedIdeal.mem_comap e).2 (TwoSidedIdeal.subset_span ⟨t, ht, rfl⟩)
    exact (TwoSidedIdeal.mem_comap e).1 (this h)

omit [Algebra ℚ k] ht in
/-- The span of a union is the join of the spans. -/
theorem span_union_eq_sup {A : Type*} [Ring A] (S T : Set A) :
    TwoSidedIdeal.span (S ∪ T) = TwoSidedIdeal.span S ⊔ TwoSidedIdeal.span T := by
  refine le_antisymm (TwoSidedIdeal.span_le.2 ?_)
    (sup_le (TwoSidedIdeal.span_le.2 fun x hx => TwoSidedIdeal.subset_span (Or.inl hx))
      (TwoSidedIdeal.span_le.2 fun x hx => TwoSidedIdeal.subset_span (Or.inr hx)))
  rintro x (hx | hx)
  · exact TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.subset_span hx)
  · exact TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span hx)

/-- The closed ideals of the relations of the two algebras are the same. -/
theorem series_mem_ideal_iff_of (u : PowerSeries (Free I k)) :
    series I k u ∈ UhB.ideal k t C ↔ u ∈ definingIdeal C.toOther.a d := by
  rw [UhB.ideal, definingIdeal, Canon.HAdic.closedSpan, TwoSidedIdeal.mem_iInf,
    TwoSidedIdeal.mem_iInf]
  refine forall_congr' fun N => ?_
  rw [← map_mem_span_image_iff (series I k), Set.image_union, Set.image_singleton,
    series_image_rel_of ht, map_pow, series_X, span_union_eq_sup]

/-- The quantum group over formal power series of the proofs is the official `h`-adic quantum group
at a parameter `t` with the same `q_i`. -/
def parameterEquiv : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k⟦X⟧] UhB k C t :=
  AlgEquiv.ofRingEquiv
    (f := RingCon.congr (c := (definingIdeal C.toOther.a d).ringCon)
      (d := (UhB.ideal k t C).ringCon) (series I k) (by
        ext x y
        rw [RingCon.comap_rel, TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff,
          ← series_mem_ideal_iff_of ht, map_sub]))
    fun r => by
      change UhB.mk k C t (series I k (scalarSeries r)) = UhB.mk k C t (preScalar k r)
      rw [series_scalarSeries]

/-- The value of the isomorphism on the class of a series. -/
theorem parameterEquiv_mk (u : PowerSeries (Free I k)) :
    parameterEquiv ht (Canon.FormalQuantumGroup.mk C.toOther.a d u) = UhB.mk k C t (series I k u) :=
  rfl

/-- `E i` is `E i`. -/
@[simp]
theorem parameterEquiv_E (i : I) : parameterEquiv ht (E C.toOther.a d i) = UhB.E k C t i := by
  rw [E, parameterEquiv_mk, series_C, symbols_freeE]
  rfl

/-- `F i` is `F i`. -/
@[simp]
theorem parameterEquiv_F (i : I) : parameterEquiv ht (F C.toOther.a d i) = UhB.F k C t i := by
  rw [F, parameterEquiv_mk, series_C, symbols_freeF]
  rfl

/-- `H i` is `H i`. -/
@[simp]
theorem parameterEquiv_H (i : I) : parameterEquiv ht (H C.toOther.a d i) = UhB.H k C t i := by
  rw [H, parameterEquiv_mk, series_C, symbols_freeH]
  rfl

/-- The class of the exponential of `H i` is `K i`. -/
theorem parameterEquiv_K (i : I) :
    parameterEquiv ht (Canon.FormalQuantumGroup.mk C.toOther.a d (kSeries d i (freeH i))) =
      (UhB.K k C t i : UhB k C t) := by
  have h : series I k (kSeries d i (freeH i)) =
      preCartan k i ((exp (Polynomial k)).subst (cartanArg k (C.d i • t))) := by
    rw [ht, exp_subst_cartanArg_C, series_apply, kSeries, mapAlgHom_expSeries_apply, map_smul]
    refine Eq.trans ?_ (mapAlgHom_expSeries_apply (Polynomial.aeval
      (FreeAlgebra.ι k (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))) (half d i • Polynomial.X)).symm
    simp
  rw [parameterEquiv_mk, h]
  rfl

/-- The class of the exponential of `-H i` is the inverse of `K i`. -/
theorem parameterEquiv_K_inv (i : I) :
    parameterEquiv ht (Canon.FormalQuantumGroup.mk C.toOther.a d (kSeries d i (-freeH i))) =
      (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [← mul_one (parameterEquiv ht _), ← Units.mul_inv (UhB.K k C t i), ← mul_assoc,
    ← parameterEquiv_K ht, ← map_mul, ← map_mul, kSeries, kSeries, smul_neg]
  have h := expSeries_mul_neg (k := k) (-(half d i • (freeH i : Free I k)))
  rw [neg_neg] at h
  rw [h, map_one, map_one, one_mul]

end Relations

end Published2.Links.FormalUh
