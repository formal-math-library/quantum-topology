import Canon.Lemmas.KacMoody.Canonical.Gamma.Pairing
import Canon.Lemmas.KacMoody.Canonical.Gamma.PositiveSigns
import Canon.Lemmas.KLR.K0.Effective
import Canon.Lemmas.KLR.K0.DivClass
import Canon.Lemmas.KLR.K0.Pairing
import Canon.Lemmas.KLR.DivClassSpan
import Canon.Lemmas.KLR.Gamma.Semilinear

/-!
# The canonical basis and the self-dual indecomposable modules

For an orientation of a graph of finite type let `γ : A_f → K₀(R)` be linear over `ℤ[q, q⁻¹]`,
bijective, compatible with the bar involutions and send the products of divided powers to the
classes of their sequences.  If every indecomposable projective module has a unique self-dual
shift and the self-dual ones are almost orthonormal for the pairing of graded dimensions, then
`γ` sends the canonical basis onto their classes.  The signs are right because induction sends
classes of modules to classes of modules.

## Main results

* `KLRAlgebra.exists_isSelfDualShift_zero`: a class is a shift of a self-dual one.
* `KLRAlgebra.canonicalBasis_iff_of_gamma`: the canonical basis goes onto the self-dual classes.
-/

universe u v w

open CategoryTheory
open scoped DirectSum RatFunc

namespace KLRAlgebra

/-- An indecomposable projective module with a self-dual shift has the class of a shift of a
self-dual one. -/
theorem exists_isSelfDualShift_zero {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
    {c : I → I → ℤ} {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous c Q)]
    [Fact (∀ i j, c i j = c j i)] (P : IndecomposableProjective c Q) {s : ℤ}
    (h : P.IsSelfDualShift s) :
    ∃ P' : IndecomposableProjective c Q, P'.IsSelfDualShift 0 ∧
      P.k0 = (LaurentPolynomial.T (-s) : LaurentPolynomial ℤ) • P'.k0 := by
  have hP := (GradedModuleCatB.isFGProjective_shift_iff s P.module).2 P.isFGProjective
  refine ⟨⟨P.ν, P.module.shift s, hP,
    GradedModuleCatB.indecomposable_shift P.indecomposable s⟩,
    IsSelfDual.of_iso c Q P.ν h (GradedModuleCatB.shiftZeroIso _).symm, ?_⟩
  exact (congrArg (DirectSum.of (K₀ c Q) P.ν)
    (KTheory.GradedK0.of_eq_T_smul_of_iso_shift P.isFGProjective hP
      (GradedModuleCatB.shiftShiftNegIso P.module s).symm)).trans
    (DirectSum.of_smul (LaurentPolynomial ℤ) P.ν _ _)

open QuantumGroup

/-- **The canonical basis goes onto the classes of self-dual indecomposable modules**, for an
orientation of a graph of finite type, given that self-dual shifts exist and are unique and
almost orthonormal. -/
theorem canonicalBasis_iff_of_gamma {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
    [Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type w) [Field k]
    (γ : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+*
      grothendieckAlgebra (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩))
    (hγ1 : ∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
      (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
        (RatFunc.X : RatFunc ℚ) •
          (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) →
      γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x)
    (hγ2 : ∀ (w : List (I × ℕ))
        (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)),
      (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
        (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (graphCartanDatum D.toSimpleGraphInclusive) p.1) p.2).prod →
      γ x = K0.divClass (graphForm D.toSimpleGraphInclusive)
        (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) w)
    (hγ3 : Function.Bijective γ)
    (hγ5 : ∀ x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
      ∃ y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
        (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
          LusztigAlgebraB.bar (graphCartanDatum D.toSimpleGraphInclusive)
            (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) ∧
        γ y = K0.bar (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) (γ x))
    (hex : ∀ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
      ∃! s : ℤ, P.IsSelfDualShift s)
    (hpair : ∀ B, K0.IsGdimPairing (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) B →
      ∀ P P' : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
        P.IsSelfDualShift 0 → P'.IsSelfDualShift 0 →
        (∀ N < 0, (B P.k0 P'.k0).coeff N = 0) ∧
          (P.k0 = P'.k0 → (B P.k0 P'.k0).coeff 0 = 1) ∧
          (P.k0 ≠ P'.k0 → (B P.k0 P'.k0).coeff 0 = 0))
    (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)) :
    (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) ∈
        LusztigAlgebraB.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) ↔
      ∃ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
        P.IsSelfDualShift 0 ∧ γ x = P.k0 := by
  classical
  let C := graphCartanDatum D.toSimpleGraphInclusive
  let c := graphForm D.toSimpleGraphInclusive
  let Q := orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩
  let S : Set (LusztigAlgebraB C) := {z | ∃ (y : LusztigAlgebraB.integralForm C)
    (P : IndecomposableProjective c Q),
      P.IsSelfDualShift 0 ∧ γ y = P.k0 ∧ (y : LusztigAlgebraB C) = z}
  -- effective classes come from sums of shifted self-dual ones
  have heff : ∀ u ∈ K0.effective c Q, ∀ y : LusztigAlgebraB.integralForm C, γ y = u →
      (y : LusztigAlgebraB C) ∈ LusztigAlgebraB.positiveSpan S := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem u hu =>
      obtain ⟨P, rfl⟩ := hu
      intro y hy
      obtain ⟨s, hs, -⟩ := hex P
      obtain ⟨P', hP', e⟩ := exists_isSelfDualShift_zero P hs
      obtain ⟨y', hy'⟩ := hγ3.2 P'.k0
      have hyy : y = laurentEquiv (LaurentPolynomial.T (-s)) • y' := hγ3.1 <| by
        rw [LusztigAlgebraB.map_laurent_smul_of_map_X_smul γ hγ1, hy', ← e]
        exact hy
      refine AddSubmonoid.subset_closure ⟨-s, _, ⟨y', P', hP', hy', rfl⟩, ?_⟩
      rw [hyy, ← coe_laurentEquiv_T]
      rfl
    | zero =>
      intro y hy
      rw [hγ3.1 (hy.trans (map_zero γ).symm), ZeroMemClass.coe_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      intro y hy
      obtain ⟨ya, hya⟩ := hγ3.2 a
      obtain ⟨yb, hyb⟩ := hγ3.2 b
      have hyy : y = ya + yb := hγ3.1 <| by
        rw [map_add, hya, hyb]
        exact hy
      rw [hyy, Subalgebra.coe_add]
      exact add_mem (ha ya hya) (hb yb hyb)
  -- `S` is almost orthonormal
  have hort : LusztigAlgebraB.IsAlmostOrthonormal C S := by
    rintro _ ⟨y, P, hP, hy, rfl⟩ _ ⟨y', P', hP', hy', rfl⟩
    obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_of_pos c Q fun i => by
      rw [(Fact.out : ∀ i, c i i = 2) i]
      norm_num
    obtain ⟨hneg, hone, hzero⟩ := hpair B hB P P' hP hP'
    refine ⟨PowerSeries.mk fun n => (B P.k0 P'.k0).coeff ((n : ℤ) + 1),
      HahnSeries.ext (funext fun N => ?_)⟩
    rw [← coeff_pairing_gamma D hfin k γ hγ1 hγ2 hB y y' N, hy, hy', HahnSeries.coeff_add,
      PowerSeries.coeff_coe]
    have hiff : (y : LusztigAlgebraB C) = y' ↔ P.k0 = P'.k0 := by
      rw [← hy, ← hy', hγ3.1.eq_iff, Subtype.ext_iff]
    rcases lt_trichotomy N 0 with hN | rfl | hN
    · rw [hneg N hN, if_pos hN, Int.cast_zero, add_zero]
      split_ifs
      · rw [HahnSeries.coeff_one, if_neg hN.ne]
      · rw [HahnSeries.coeff_zero]
    · rw [if_neg (lt_irrefl 0), Int.natAbs_zero, PowerSeries.coeff_zero_X_mul, add_zero]
      by_cases hyy : (y : LusztigAlgebraB C) = y'
      · rw [if_pos hyy, HahnSeries.coeff_one, if_pos rfl, hone (hiff.1 hyy), Int.cast_one]
      · rw [if_neg hyy, HahnSeries.coeff_zero, hzero (mt hiff.2 hyy), Int.cast_zero]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) + 1 := ⟨(N - 1).toNat, by omega⟩
      rw [if_neg (show ¬ ((n : ℤ) + 1 < 0) by omega), show ((n : ℤ) + 1).natAbs = n + 1 by omega,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
      split_ifs
      · rw [HahnSeries.coeff_one, if_neg (by omega), zero_add]
      · rw [HahnSeries.coeff_zero, zero_add]
  -- the classes of the sequences are effective
  have hdiv : ∀ w, K0.divClass c Q w ∈ K0.effective c Q := fun w =>
    K0.of_mem_effective c Q _ _
  have hS : LusztigAlgebraB.IsCanonicalBasisUpToSign C S := by
    refine ⟨hort.linearIndependent.restrict_scalars' (laurentSubalgebra ℤ ℚ), ?_, ?_, hort⟩
    · refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
      · rintro _ ⟨y, P, -, -, rfl⟩
        exact y.2
      · have hle : ∀ v ∈ LusztigAlgebraB.positiveSpan S,
            v ∈ Submodule.span (laurentSubalgebra ℤ ℚ) S := by
          intro v hv
          induction hv using AddSubmonoid.closure_induction with
          | mem v hv =>
            obtain ⟨n, z, hz, rfl⟩ := hv
            rw [← coe_laurentEquiv_T]
            exact Submodule.smul_mem _ (laurentEquiv (LaurentPolynomial.T n))
              (Submodule.subset_span hz)
          | zero => exact zero_mem _
          | add a b _ _ ha hb => exact add_mem ha hb
        suffices H : ∀ u ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (K0.divClass c Q)),
            ∀ y : LusztigAlgebraB.integralForm C, γ y = u →
              (y : LusztigAlgebraB C) ∈ Submodule.span (laurentSubalgebra ℤ ℚ) S from
          H _ (by rw [K0.span_divClass]; trivial) ⟨z, hz⟩ rfl
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨w, rfl⟩ := hu
          exact fun y hy => hle _ (heff _ (hdiv w) y hy)
        | zero =>
          intro y hy
          rw [hγ3.1 (hy.trans (map_zero γ).symm), ZeroMemClass.coe_zero]
          exact zero_mem _
        | add a b _ _ ha hb =>
          intro y hy
          obtain ⟨ya, hya⟩ := hγ3.2 a
          obtain ⟨yb, hyb⟩ := hγ3.2 b
          have hyy : y = ya + yb := hγ3.1 <| by
            rw [map_add, hya, hyb]
            exact hy
          rw [hyy, Subalgebra.coe_add]
          exact add_mem (ha ya hya) (hb yb hyb)
        | smul f a _ ha =>
          intro y hy
          obtain ⟨ya, hya⟩ := hγ3.2 a
          have hyy : y = laurentEquiv f • ya := hγ3.1 <| by
            rw [LusztigAlgebraB.map_laurent_smul_of_map_X_smul γ hγ1, hya]
            exact hy
          rw [hyy]
          exact Submodule.smul_mem _ (laurentEquiv f) (ha ya hya)
    · rintro _ ⟨y, P, hP, hy, rfl⟩
      obtain ⟨y', hy', hyy⟩ := hγ5 y
      have hbar : K0.bar c Q P.k0 = P.k0 :=
        IsSelfDual.bar_of c Q P.ν (IsSelfDual.of_iso c Q P.ν hP
          (GradedModuleCatB.shiftZeroIso P.module)) P.isFGProjective
      rw [← hy', hγ3.1 (hyy.trans ((by rw [hy]; exact hbar) : _ = γ y))]
  rw [hS.canonicalBasis_eq_of_positive
    (heff _ (hdiv []) 1 ((map_one γ).trans (K0.divClass_nil c Q).symm))
    (fun i n z hz => ?_)]
  · exact ⟨fun ⟨y, P, hP, hy, e⟩ => ⟨P, hP, Subtype.ext e ▸ hy⟩,
      fun ⟨P, hP, hx⟩ => ⟨x, P, hP, hx, rfl⟩⟩
  · obtain ⟨y, P, hP, hy, rfl⟩ := hz
    refine heff _ (K0.mul_mem_effective c Q (hdiv [(i, n)])
      (AddSubmonoid.subset_closure ⟨P, rfl⟩))
      (⟨_, LusztigAlgebraB.dividedPower_theta_mem_integralForm C (laurentSubalgebra ℤ ℚ) i n⟩ * y)
      ?_
    rw [map_mul, hy, hγ2 [(i, n)] _ (by
      rw [List.map_singleton, List.prod_singleton]
      exact congrArg (dividedPowerB · (LusztigAlgebraB.theta C i) n) (pow_one _))]
    rfl

end KLRAlgebra
