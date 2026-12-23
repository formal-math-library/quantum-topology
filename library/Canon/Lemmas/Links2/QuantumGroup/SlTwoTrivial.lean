/-
The quantum group of `sl₂` is the algebra of formal series over `U(sl₂)`.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Canon.Lemmas.Hadic.FormalSeriesComplete
import Canon.Lemmas.Hadic.FormalSeriesLift
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalIso
import Canon.Lemmas.QuantumGroup.UhCentralGroupLike
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The quantum group of `sl₂` as an algebra

The quantum group `U_h(sl₂)` is isomorphic to the algebra `U(sl₂)[[h]]` of formal series over the
enveloping algebra, by an isomorphism that carries the Cartan generator `H` to `h` and `F` to `f`.
The image of `E` is a series in `h` with constant term `e`: its coefficients are elements `y` of
weight `2` of the enveloping algebra with `[y, f]` the given odd polynomials in `h` that are the
coefficients of `(K - K⁻¹) / (q - q⁻¹)`.

* `Published2.SlTwoTrivial.mem_of_odd`: a space of polynomials that contains all the differences
  `(T + 1)ⁿ - (T - 1)ⁿ` for even `n` contains all odd polynomials.
* `Published2.SlTwoTrivial.exists_commutator_eq_aeval`: every odd polynomial in `h` is `[y, f]` for
  an element `y` of weight `2`.
* `Published2.SlTwoTrivial.constantCoeff_eq_of_generators`: homomorphisms from a quantum group to
  formal series that agree on the generators modulo `h` agree modulo `h`.
* `Published2.SlTwoTrivial.exists_algEquiv`: the isomorphism.
-/

namespace Published2.SlTwoTrivial

open Polynomial in
/-- A space of polynomials that contains `(T + 1)ⁿ - (T - 1)ⁿ` for all even `n > 0` contains every
odd polynomial. -/
theorem mem_of_odd {K : Type*} [Field K] [CharZero K] (S : Submodule K K[X])
    (hS : ∀ n : ℕ, (X + 1) ^ (2 * n + 2) - (X - 1) ^ (2 * n + 2) ∈ S) {p : K[X]}
    (hp : p.comp (-X) = -p) : p ∈ S := by
  have heven : ∀ n, p.coeff (2 * n) = 0 := fun n => by
    have h := congrArg (coeff · (2 * n)) hp
    have h1 : (-X : K[X]) = C (-1) * X := by simp
    rw [h1] at h
    simp only [comp_C_mul_X_coeff, coeff_neg, even_two_mul n, Even.neg_pow, one_pow, mul_one] at h
    exact self_eq_neg.mp h
  have key : ∀ (N : ℕ) (p : K[X]), (∀ n, p.coeff (2 * n) = 0) → degree p < N → p ∈ S := by
    intro N
    induction N with
    | zero =>
      intro p _ hN
      have : p = 0 := by
        rw [← degree_eq_bot]
        simpa [Nat.WithBot.lt_zero_iff] using hN
      rw [this]
      exact S.zero_mem
    | succ N ih =>
      intro p hp hN
      rw [degree_lt_iff_coeff_zero] at hN
      rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
      · refine ih p hp ?_
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        rcases hj.eq_or_lt with rfl | hj
        · exact hp m
        · exact hN j hj
      · set s : K[X] := (X + 1) ^ (2 * m + 2) - (X - 1) ^ (2 * m + 2) with hs
        have hsc : ∀ j, s.coeff j = ((2 * m + 2).choose j : K) * (1 - (-1) ^ (2 * m + 2 - j)) := by
          intro j
          have h1 : (X - 1 : K[X]) = X + C (-1) := by simp [sub_eq_add_neg]
          rw [hs, coeff_sub, coeff_X_add_one_pow, h1, coeff_X_add_C_pow]
          ring
        have h4 : (2 * (2 * m + 2) : K) ≠ 0 := by
          have : ((2 * (2 * m + 2) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simpa using this
        have hq : p - C (p.coeff (2 * m + 1) / (2 * (2 * m + 2))) * s ∈ S := by
          refine ih _ (fun n => ?_) ?_
          · rw [coeff_sub, coeff_C_mul, hp, hsc]
            rcases le_or_gt (2 * n) (2 * m + 2) with h | h
            · rw [Even.neg_one_pow ⟨m + 1 - n, by omega⟩]
              ring
            · rw [Nat.choose_eq_zero_of_lt h]
              simp
          · rw [degree_lt_iff_coeff_zero]
            intro j hj
            rw [coeff_sub, coeff_C_mul, hsc]
            rcases hj.eq_or_lt with rfl | hj
            · rw [show 2 * m + 2 = 2 * m + 1 + 1 from rfl, Nat.choose_succ_self_right,
                Nat.add_sub_cancel_left]
              push_cast
              field_simp
              ring
            · rw [hN j hj]
              rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hj
              · simp
              · rw [Nat.choose_eq_zero_of_lt hj]
                simp
        have h := S.add_mem hq (S.smul_mem (p.coeff (2 * m + 1) / (2 * (2 * m + 2))) (hS m))
        rwa [← hs, smul_eq_C_mul, sub_add_cancel] at h
  exact key (p.natDegree + 1) p heven (by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    exact coeff_eq_zero_of_natDegree_lt hj)

section Algebra

variable {K : Type*} [Field K] [CharZero K] {U : Type*} [Ring U] [Algebra K U] {e f x : U}

/-- In an algebra with an `sl₂`-triple `e`, `f`, `x` there is an element `y` of weight `2` whose
commutator with `f` is a quarter of `(x + 1)ⁿ - (x - 1)ⁿ`, for every even `n > 0`. -/
theorem exists_commutator_eq_pow (hxe : x * e - e * x = 2 • e) (hxf : x * f - f * x = -(2 • f))
    (hef : e * f - f * e = x) (n : ℕ) :
    ∃ y, x * y - y * x = 2 • y ∧
      4 • (y * f - f * y) = (x + 1) ^ (2 * n + 2) - (x - 1) ^ (2 * n + 2) := by
  have hxe' : x * e = e * x + 2 • e := by rw [← hxe]; abel
  have hfx : f * x = x * f + 2 • f := by rw [← neg_eq_iff_eq_neg.mpr hxf]; abel
  have hef' : e * f = f * e + x := by rw [← hef]; abel
  set a : U := (x - 1) ^ 2 with ha
  set b : U := (x + 1) ^ 2 with hb
  set c : U := a + 4 • (e * f) with hc
  have hcb : c = b + 4 • (f * e) := by
    rw [hc, ha, hb, hef']
    noncomm_ring
  have hfa : SemiconjBy f a b := by
    have h : SemiconjBy f (x - 1) (x + 1) := by
      change f * (x - 1) = (x + 1) * f
      rw [mul_sub, hfx]
      noncomm_ring
    exact h.pow_right 2
  have hfc : SemiconjBy f c c := by
    change f * c = c * f
    rw [hc, mul_add, hfa.eq, ← hc, hcb, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hxc : Commute c x := by
    have h : x * (e * f) = e * f * x := by
      rw [← mul_assoc, hxe', mul_assoc e f x, hfx]
      noncomm_ring
    have h' : Commute (e * f) x := h.symm
    exact (((Commute.refl x).sub_left (Commute.one_left x)).pow_left 2).add_left
      (h'.smul_left 4)
  have hac : Commute c a := (hxc.sub_right (Commute.one_right c)).pow_right 2
  have hbc : Commute c b := (hxc.add_right (Commute.one_right c)).pow_right 2
  set G : U := ∑ i ∈ Finset.range (n + 1), c ^ i * a ^ (n - i) with hG
  set G' : U := ∑ i ∈ Finset.range (n + 1), c ^ i * b ^ (n - i) with hG'
  have hfG : f * G = G' * f := by
    rw [hG, hG', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => ((hfc.pow_right i).mul_right (hfa.pow_right _)).eq
  have hxG : x * G = G * x :=
    (Commute.sum_right _ _ _ fun i _ => (hxc.symm.pow_right i).mul_right
      (((Commute.refl x).sub_right (Commute.one_right x)).pow_right 2 |>.pow_right _)).eq
  refine ⟨G * e, ?_, ?_⟩
  · rw [← mul_assoc, hxG, mul_assoc, mul_assoc, ← mul_sub, hxe, mul_smul_comm]
  · have h1 : G * (4 • (e * f)) = c ^ (n + 1) - a ^ (n + 1) := by
      have h := hac.geom_sum₂_mul (n + 1)
      rwa [Nat.add_sub_cancel, ← hG, hc, add_sub_cancel_left, ← hc] at h
    have h2 : G' * (4 • (f * e)) = c ^ (n + 1) - b ^ (n + 1) := by
      have h := hbc.geom_sum₂_mul (n + 1)
      have h' : c - b = 4 • (f * e) := by rw [hcb, add_sub_cancel_left]
      rwa [Nat.add_sub_cancel, ← hG', h'] at h
    calc 4 • (G * e * f - f * (G * e)) = G * (4 • (e * f)) - G' * (4 • (f * e)) := by
          rw [← mul_assoc f, hfG, smul_sub, mul_smul_comm, mul_smul_comm, mul_assoc, mul_assoc]
      _ = b ^ (n + 1) - a ^ (n + 1) := by rw [h1, h2]; abel
      _ = _ := by rw [ha, hb, ← pow_mul, ← pow_mul, mul_add, mul_one]

open Polynomial in
/-- In an algebra with an `sl₂`-triple `e`, `f`, `x` every odd polynomial in `x` is the commutator
with `f` of an element of weight `2`. -/
theorem exists_commutator_eq_aeval (hxe : x * e - e * x = 2 • e) (hxf : x * f - f * x = -(2 • f))
    (hef : e * f - f * e = x) {p : K[X]} (hp : p.comp (-X) = -p) :
    ∃ y, x * y - y * x = 2 • y ∧ y * f - f * y = aeval x p := by
  let S : Submodule K K[X] :=
    { carrier := {p | ∃ y, x * y - y * x = 2 • y ∧ y * f - f * y = aeval x p}
      add_mem' := by
        rintro p q ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩
        refine ⟨y + z, ?_, ?_⟩
        · rw [smul_add, ← hy, ← hz]
          noncomm_ring
        · rw [map_add, ← hy', ← hz']
          noncomm_ring
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro c p ⟨y, hy, hy'⟩
        refine ⟨c • y, ?_, ?_⟩
        · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hy, smul_comm]
        · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hy', map_smul] }
  refine mem_of_odd S (fun n => ?_) hp
  obtain ⟨y, hy, hy'⟩ := exists_commutator_eq_pow hxe hxf hef n
  refine ⟨4 • y, ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hy, smul_comm]
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hy']
    simp

end Algebra

open PowerSeries QuantumGroup Hadic FormalSeries

/-- The value at a constant series `x` of a series with polynomial coefficients has as coefficients
the values of these at `x`. -/
theorem toPowerSeries_cartanEval_const {K : Type*} [Field K] {U : Type*} [Ring U] [Algebra K U]
    (x : U) (P : (Polynomial K)⟦X⟧) :
    toPowerSeries (UhB.cartanEval K (const x) P) =
      PowerSeries.map (Polynomial.aeval x).toRingHom P := by
  have key : UhB.cartanEval K (const x) = (toPowerSeries (S := U)).symm.toRingHom.comp
      (PowerSeries.map (Polynomial.aeval x : Polynomial K →ₐ[K] U).toRingHom) := by
    refine ringHom_ext_of_C_of_isHausdorff (X : K⟦X⟧) _ _ (seriesEval_X _ _) ?_ fun p => ?_
    · rw [RingHom.comp_apply, PowerSeries.map_X]
      exact toPowerSeries_symm_X_eq_smul
    · rw [UhB.cartanEval, seriesEval_C]
      refine RingHom.congr_fun (Polynomial.ringHom_ext (f := UhB.polyHom K (const x))
        (g := ((toPowerSeries (S := U)).symm.toRingHom.comp
          (PowerSeries.map (Polynomial.aeval x : Polynomial K →ₐ[K] U).toRingHom)).comp
            PowerSeries.C) (fun c => ?_) ?_) p
      · apply toPowerSeries.injective
        rw [UhB.polyHom_C, FormalSeries.algebraMap_apply]
        simp
      · apply toPowerSeries.injective
        rw [UhB.polyHom_X, toPowerSeries_const]
        simp
  rw [key]
  rfl

/-- In the formal series over an algebra with an `sl₂`-triple `e`, `f`, `x` there is a series with
constant term `e` that satisfies with `f` and `x` the relations of the quantum group of `sl₂`. -/
theorem exists_formalSeries_relation {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] {U : Type*}
    [Ring U] [Algebra K U] {e f x : U} (hxe : x * e - e * x = 2 • e)
    (hxf : x * f - f * x = -(2 • f)) (hef : e * f - f * e = x) (s : K⟦X⟧) :
    ∃ E : FormalSeries U, constantCoeff (toPowerSeries E) = e ∧
      const x * E - E * const x = 2 • E ∧
      E * const f - const f * E = UhB.cartanEval K (const x) (UhB.cartanSeries K s) := by
  have hodd : ∀ n, (coeff n (UhB.cartanSeries K s)).comp (-Polynomial.X) =
      -coeff n (UhB.cartanSeries K s) := fun n => by
    have h := UhB.map_cartanSeries_neg (RingHom.id (Polynomial K))
      (Polynomial.compRingHom (-Polynomial.X)) s (by ext c; simp) (by simp)
    have h' := congrArg (coeff n) h
    rw [coeff_map, PowerSeries.map_id] at h'
    exact h'
  choose y hy hy' using fun n => exists_commutator_eq_aeval hxe hxf hef (hodd n)
  refine ⟨toPowerSeries.symm (PowerSeries.mk fun n => if n = 0 then e else y n), ?_, ?_, ?_⟩
  · rw [RingEquiv.apply_symm_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, if_pos rfl]
  · apply toPowerSeries.injective
    rw [map_sub, map_mul, map_mul, map_nsmul, toPowerSeries_const, RingEquiv.apply_symm_apply]
    ext n
    rw [map_sub, coeff_C_mul, coeff_mul_C, map_nsmul, coeff_mk]
    split_ifs
    · exact hxe
    · exact hy n
  · apply toPowerSeries.injective
    rw [toPowerSeries_cartanEval_const, map_sub, map_mul, map_mul, toPowerSeries_const,
      RingEquiv.apply_symm_apply]
    ext n
    rw [map_sub, coeff_C_mul, coeff_mul_C, coeff_map, coeff_mk]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, UhB.constantCoeff_cartanSeries, hef]
      exact (Polynomial.aeval_X x).symm
    · exact hy' n

/-- An endomorphism of `S[[h]]` over the power series in `h` that is the identity modulo `h` is
bijective. -/
theorem bijective_of_constantCoeff {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S]
    (α : FormalSeries S →ₐ[k⟦X⟧] FormalSeries S)
    (hα : ∀ a, constantCoeff (toPowerSeries (α a)) = constantCoeff (toPowerSeries a)) :
    Function.Bijective α := by
  have hα' : ∀ a, ∃ b, a = α a + (X : k⟦X⟧) • b := fun a => by
    obtain ⟨b, hb⟩ := exists_eq_smul_of_constantCoeff_eq_zero (k := k) (a := a - α a)
      (by rw [map_sub, map_sub, hα, sub_self])
    exact ⟨b, by rw [← hb, add_sub_cancel]⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    have key : ∀ n a, α a = 0 → ∃ b, a = (X : k⟦X⟧) ^ n • b := by
      intro n
      induction n with
      | zero => exact fun a _ => ⟨a, by rw [pow_zero, one_smul]⟩
      | succ n ih =>
        intro a ha
        obtain ⟨b, hb⟩ := hα' a
        rw [ha, zero_add] at hb
        have hb0 : α b = 0 := by
          have h : (X : k⟦X⟧) • α b = 0 := by rw [← map_smul, ← hb, ha]
          have h' := congrArg toPowerSeries h
          rw [toPowerSeries_smul, PowerSeries.map_X, map_zero] at h'
          exact toPowerSeries.injective (X_mul_cancel (h'.trans (mul_zero _).symm))
        obtain ⟨c, hc⟩ := ih b hb0
        exact ⟨c, by rw [hb, hc, smul_smul, pow_succ']⟩
    exact fun a ha => (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance a fun n => key n a ha
  · refine surjective_of_mkQ_comp_surjective (I := Ideal.span {(X : k⟦X⟧)}) (f := α.toLinearMap)
      fun y => ?_
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨b, hb⟩ := hα' a
    refine ⟨a, ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : α.toLinearMap a - a = (X : k⟦X⟧) • (-b) := by
      rw [smul_neg, AlgHom.toLinearMap_apply]
      nth_rw 2 [hb]
      abel
    rw [h]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- Two homomorphisms from the quantum group to the formal series over an algebra whose values at
the generators have the same constant terms have the same constant terms everywhere. -/
theorem constantCoeff_eq_of_generators {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*}
    {C : CartanDatum I} {t : k⟦X⟧} {S : Type*} [Ring S] [Algebra k S]
    {φ φ' : UhB k C t →ₐ[k⟦X⟧] FormalSeries S}
    (hE : ∀ i, constantCoeff (toPowerSeries (φ (UhB.E k C t i))) =
      constantCoeff (toPowerSeries (φ' (UhB.E k C t i))))
    (hF : ∀ i, constantCoeff (toPowerSeries (φ (UhB.F k C t i))) =
      constantCoeff (toPowerSeries (φ' (UhB.F k C t i))))
    (hH : ∀ i, constantCoeff (toPowerSeries (φ (UhB.H k C t i))) =
      constantCoeff (toPowerSeries (φ' (UhB.H k C t i)))) (u : UhB k C t) :
    constantCoeff (toPowerSeries (φ u)) = constantCoeff (toPowerSeries (φ' u)) := by
  let _ : Algebra k⟦X⟧ S := ((algebraMap k S).comp constantCoeff).toAlgebra' fun c s =>
    Algebra.commutes (constantCoeff c) s
  let π : FormalSeries S →ₐ[k⟦X⟧] S :=
    { (constantCoeff (R := S)).comp (toPowerSeries (S := S)).toRingHom with
      commutes' := fun c => by
        change constantCoeff (PowerSeries.map (algebraMap k S) c) = algebraMap k S (constantCoeff c)
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply] }
  have : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) S := by
    refine (isHausdorff_span_iff (X : k⟦X⟧)).2 fun s hs => ?_
    obtain ⟨s', rfl⟩ := hs 1
    rw [pow_one, Algebra.smul_def]
    change algebraMap k S (constantCoeff X) * s' = 0
    rw [constantCoeff_X, map_zero, zero_mul]
  exact DFunLike.congr_fun (UhB.hom_ext (φ := π.comp φ) (ψ := π.comp φ') hE hF hH) u

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra in
/-- **The quantum group of `sl₂` is `U(sl₂)[[h]]` as an algebra, with the Cartan generator in its
place.**  There is an isomorphism over the power series in `h` that carries `H` to `h` and `F` to
`f`, and `E` to a series with constant term `e`. -/
theorem exists_algEquiv {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] (t : K⟦X⟧)
    (ht : constantCoeff t ≠ 0) :
    ∃ ψ : UhB K (CartanDatum.typeA 1) t ≃ₐ[K⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)),
      (∀ i, constantCoeff (toPowerSeries (ψ (UhB.E K _ t i))) =
        UniversalEnvelopingAlgebra.ι K ((Sl2Chevalley.basisFin K).e i)) ∧
      (∀ i, toPowerSeries (ψ (UhB.F K _ t i)) =
        PowerSeries.C (UniversalEnvelopingAlgebra.ι K ((Sl2Chevalley.basisFin K).f i))) ∧
      ∀ i, toPowerSeries (ψ (UhB.H K _ t i)) =
        PowerSeries.C (UniversalEnvelopingAlgebra.ι K ((Sl2Chevalley.basisFin K).h i)) := by
  obtain ⟨ψ₀, hE₀, hF₀, hH₀⟩ := UhB.exists_algEquiv_formalSeries K (CartanDatum.typeA 1) t
    (Sl2Chevalley.basisFin K) CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 ht [0]
    CartanDatum.isLongestWord_typeA_one (Sl2Chevalley.basisFin_A K)
  have hsl := (Sl2Chevalley.basisFin K).sl2 0
  set e := (Sl2Chevalley.basisFin K).e 0 with he
  set f := (Sl2Chevalley.basisFin K).f 0 with hf
  set x := (Sl2Chevalley.basisFin K).h 0 with hx
  have hι : ∀ y z, UniversalEnvelopingAlgebra.ι K ⁅y, z⁆ =
      UniversalEnvelopingAlgebra.ι K y * UniversalEnvelopingAlgebra.ι K z -
        UniversalEnvelopingAlgebra.ι K z * UniversalEnvelopingAlgebra.ι K y :=
    fun y z : SpecialLinear.sl (Fin 2) K => by rw [LieHom.map_lie]; rfl
  have hxe := (hι x e).symm.trans
    ((congrArg _ hsl.lie_h_e_nsmul).trans (map_nsmul (UniversalEnvelopingAlgebra.ι K) 2 e))
  have hxf := (hι x f).symm.trans ((congrArg _ hsl.lie_h_f_nsmul).trans
    ((map_neg (UniversalEnvelopingAlgebra.ι K) _).trans
      (congrArg Neg.neg (map_nsmul (UniversalEnvelopingAlgebra.ι K) 2 f))))
  have hef := (hι e f).symm.trans (congrArg _ hsl.lie_e_f)
  obtain ⟨E, hE, hxE, hEf⟩ := exists_formalSeries_relation hxe hxf hef
    ((CartanDatum.typeA 1).d 0 • t)
  have hi : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  have hcartan : ∀ i j, (CartanDatum.typeA 1).cartan i j = ((2 : ℕ) : ℤ) := fun i j => by
    rw [hi i, hi j, (CartanDatum.typeA 1).cartan_diag]
    rfl
  have hconst : ∀ y z : UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K),
      const y * const z - const z * const y = const (y * z - z * y) := fun y z => by
    rw [map_sub, map_mul, map_mul]
  obtain ⟨φ, hφE, hφF, hφH⟩ : ∃ φ : UhB K (CartanDatum.typeA 1) t →ₐ[K⟦X⟧]
      FormalSeries (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)),
      (∀ i, φ (UhB.E K _ t i) = E) ∧
      (∀ i, φ (UhB.F K _ t i) = const (UniversalEnvelopingAlgebra.ι K f)) ∧
      ∀ i, φ (UhB.H K _ t i) = const (UniversalEnvelopingAlgebra.ι K x) :=
    ⟨UhB.lift K (CartanDatum.typeA 1) t (fun _ => E)
      (fun _ => const (UniversalEnvelopingAlgebra.ι K f))
      (fun _ => const (UniversalEnvelopingAlgebra.ι K x))
      (UhB.preEval_eq_zero_of_relations _ _ _ (fun _ _ => rfl)
        (fun i j => by rw [hcartan, natCast_zsmul, hxE])
        (fun i j => by rw [hcartan, natCast_zsmul, hconst, hxf, map_neg, map_nsmul])
        (fun i => by rw [hi i, hEf])
        (fun i j hij => absurd (Subsingleton.elim i j) hij)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)
        fun i j hij => absurd (Subsingleton.elim i j) hij),
      fun i => UhB.lift_E _ _ _ _ i, fun i => UhB.lift_F _ _ _ _ i, fun i => UhB.lift_H _ _ _ _ i⟩
  have hα := bijective_of_constantCoeff (φ.comp ψ₀.symm.toAlgHom) fun a => by
    have h := constantCoeff_eq_of_generators (φ := φ) (φ' := ψ₀.toAlgHom)
      (fun i => by rw [hφE, hE]; exact (hE₀ i).symm)
      (fun i => by rw [hφF, toPowerSeries_const, constantCoeff_C]; exact (hF₀ i).symm)
      (fun i => by rw [hφH, toPowerSeries_const, constantCoeff_C]; exact (hH₀ i).symm) (ψ₀.symm a)
    exact h.trans (congrArg _ (congrArg _ (ψ₀.apply_symm_apply a)))
  have hφ : Function.Bijective φ := by
    have h := hα.comp ψ₀.bijective
    have h' : (φ.comp ψ₀.symm.toAlgHom : _ → _) ∘ ψ₀ = φ := funext fun u =>
      congrArg φ (ψ₀.symm_apply_apply u)
    rwa [h'] at h
  exact ⟨AlgEquiv.ofBijective φ hφ, fun i => (congrArg _ (congrArg _ (hφE i))).trans hE,
    fun i => congrArg _ (hφF i), fun i => congrArg _ (hφH i)⟩

end Published2.SlTwoTrivial
