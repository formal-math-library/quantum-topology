import Canon.GarsideBaxter.FrozenUpperAlgebras
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalChart
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The Poisson coordinates of `A_prin`

The monomials `t i * ∏ j, A j ^ ε i j` in the coordinates of a seed of `A_prin` are algebraically
independent and are mutated as Poisson coordinates.  So the rational functions of the cluster
Poisson variety embed in those of `A_prin`, seed by seed, and a function on the first is regular
exactly when its image is regular.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.xLift`: the monomials.
* `GarsideBaxter.DonaldsonThomas.principalChart`: the embedding of fields.

## Main statements

* `GarsideBaxter.DonaldsonThomas.principalChart_xMutationRun`: it respects every seed.
* `GarsideBaxter.DonaldsonThomas.principalChart_mem_frozenAPrinUpperAlgebra_iff`: it detects regular
  functions.
-/

open Cluster MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {F K I : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq I]

section XCoordinates

/-- The two forms of the factor in the mutation of a Poisson coordinate. -/
theorem one_add_zpow_neg_sign {x : K} (hx : x ≠ 0) (a : ℤ) :
    (1 + x ^ (-a.sign)) ^ (-a) = x ^ max a 0 * (1 + x) ^ (-a) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [Int.sign_eq_neg_one_of_neg ha, max_eq_right ha.le]
  · simp
  · rw [Int.sign_eq_one_of_pos ha, max_eq_left ha.le, zpow_neg_one,
      show 1 + x⁻¹ = (1 + x) / x by field_simp; ring, div_zpow, zpow_neg x, div_inv_eq_mul,
      mul_comm]

/-- A run commutes with homomorphisms of fields. -/
theorem map_xMutationRun {L : Type*} [Field L] (f : K →+* L) (ks : List I) :
    ∀ (ε : Matrix I I ℤ) (x : I → K) (i : I),
      f (xMutationRun ε ks x i) = xMutationRun ε ks (fun j => f (x j)) i := by
  induction ks with
  | nil => exact fun _ _ _ => rfl
  | cons k ks ih =>
    intro ε x i
    rw [xMutationRun, ih, xMutationRun]
    congr 1
    funext j
    by_cases hj : j = k <;> simp [xMutationValue, hj, map_zpow₀]

variable [Fintype I] {x : I → K}

/-- **A mutation of Poisson coordinates keeps rational coordinates.** -/
theorem coordinates_xMutationValue (ε : Matrix I I ℤ) (k : I) (hx : AlgebraicIndependent F x)
    (hxt : IntermediateField.adjoin F (Set.range x) = ⊤) :
    AlgebraicIndependent F (xMutationValue ε k x) ∧
      IntermediateField.adjoin F (Set.range (xMutationValue ε k x)) = ⊤ := by
  suffices h : IntermediateField.adjoin F (Set.range (xMutationValue ε k x)) = ⊤ from
    ⟨hx.of_adjoin_eq_top hxt h, h⟩
  set L := IntermediateField.adjoin F (Set.range (xMutationValue ε k x))
  have hL : ∀ i, xMutationValue ε k x i ∈ L := fun i =>
    IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
  have hk : x k ∈ L := by
    simpa [xMutationValue] using inv_mem (hL k)
  rw [← top_le_iff, ← hxt, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = k
  · exact hi ▸ hk
  have h := hL i
  simp only [xMutationValue, hi, if_false, one_add_zpow_neg_sign (hx.ne_zero k)] at h
  set c := x k ^ max (ε i k) 0 * (1 + x k) ^ (-ε i k)
  have hc : c ∈ L := mul_mem (zpow_mem hk _) (zpow_mem (add_mem (one_mem L) hk) _)
  have hc0 : c ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (hx.ne_zero k)) (zpow_ne_zero _ (hx.one_add_ne_zero k))
  have h' := div_mem h hc
  rwa [mul_div_cancel_right₀ _ hc0] at h'

/-- **Rational coordinates stay such along a run of Poisson mutations.** -/
theorem coordinates_xMutationRun (ks : List I) :
    ∀ (ε : Matrix I I ℤ) {x : I → K}, AlgebraicIndependent F x →
      IntermediateField.adjoin F (Set.range x) = ⊤ →
        AlgebraicIndependent F (xMutationRun ε ks x) ∧
          IntermediateField.adjoin F (Set.range (xMutationRun ε ks x)) = ⊤ := by
  induction ks with
  | nil => exact fun _ _ hx hxt => ⟨hx, hxt⟩
  | cons k ks ih =>
    intro ε x hx hxt
    have h := coordinates_xMutationValue ε k hx hxt
    exact ih _ h.1 h.2

end XCoordinates

variable [Fintype I] {z : I ⊕ I → K}

/-- The Poisson coordinate `i` of the coordinates `z` of `A_prin` in a seed with the matrix `η`. -/
def xLift (η : Matrix I I ℤ) (z : I ⊕ I → K) (i : I) : K :=
  z (.inr i) * ∏ j, z (.inl j) ^ η i j

/-- The Poisson coordinate is a Laurent monomial. -/
theorem xLift_eq_prod_zpow (η : Matrix I I ℤ) (z : I ⊕ I → K) (i : I) :
    xLift η z i = ∏ s, z s ^ Sum.elim (η i) (Pi.single i 1 : I → ℤ) s := by
  rw [Fintype.prod_sum_type, xLift, mul_comm]
  congr 1
  simpa using (prod_zpow_single (z := fun j => z (.inr j)) i 1).symm

omit [DecidableEq I] in
/-- The coefficients are the Poisson coordinates for the opposite matrix. -/
theorem xLift_neg (η : Matrix I I ℤ) (hz : ∀ s, z s ≠ 0) (i : I) :
    xLift (-η) (Sum.elim (fun j => z (.inl j)) (xLift η z)) i = z (.inr i) := by
  simp only [xLift, Sum.elim_inr, Sum.elim_inl, Matrix.neg_apply, mul_assoc,
    ← Finset.prod_mul_distrib, ← zpow_add₀ (hz _), add_neg_cancel, zpow_zero,
    Finset.prod_const_one, mul_one]

omit [DecidableEq I] in
/-- **The variables and the Poisson coordinates are rational coordinates.** -/
theorem coordinates_sumElim_xLift (η : Matrix I I ℤ) (hz : AlgebraicIndependent F z)
    (hzt : IntermediateField.adjoin F (Set.range z) = ⊤) :
    AlgebraicIndependent F (Sum.elim (fun j => z (.inl j)) (xLift η z)) ∧
      IntermediateField.adjoin F (Set.range (Sum.elim (fun j => z (.inl j)) (xLift η z))) = ⊤ := by
  set W := Sum.elim (fun j => z (.inl j)) (xLift η z)
  suffices h : IntermediateField.adjoin F (Set.range W) = ⊤ from ⟨hz.of_adjoin_eq_top hzt h, h⟩
  have hW : ∀ s, W s ∈ IntermediateField.adjoin F (Set.range W) := fun s =>
    IntermediateField.subset_adjoin F _ ⟨s, rfl⟩
  rw [← top_le_iff, ← hzt, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j | i, rfl⟩
  · exact hW (.inl j)
  · rw [← xLift_neg η hz.ne_zero i]
    exact mul_mem (hW (.inr i)) (prod_mem fun j _ => zpow_mem (hW (.inl j)) _)

omit [Algebra F K] [Field F] in
/-- **The monomials are mutated as Poisson coordinates.** -/
theorem xMutationValue_xLift {ε : Matrix I I ℤ} {k : I} (hkk : ε k k = 0)
    (hz : ∀ s, z s ≠ 0) :
    xMutationValue ε k (xLift ε z) =
      xLift (matrixMutation id ε k) (principalAMutation ε k z) := by
  have hP : ∀ (v : I → ℤ), ∏ j, z (.inl j) ^ v j ≠ 0 := fun v =>
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz _)
  have hadd : ∀ v w : I → ℤ, ∏ j, z (.inl j) ^ (v j + w j) =
      (∏ j, z (.inl j) ^ v j) * ∏ j, z (.inl j) ^ w j :=
    prod_zpow_add (x := fun j => z (.inl j)) fun j => hz _
  have hmul : ∀ (v : I → ℤ) (c : ℤ), ∏ j, z (.inl j) ^ (c * v j) =
      (∏ j, z (.inl j) ^ v j) ^ c := fun v c => by
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, zpow_mul]
  have hX : xLift ε z k ≠ 0 := mul_ne_zero (hz _) (hP _)
  set P := ∏ j, z (.inl j) ^ max (-ε k j) 0 with hPdef
  set N := z (.inr k) * (∏ j, z (.inl j) ^ (ε k j).toNat) + ∏ j, z (.inl j) ^ (-ε k j).toNat
    with hNdef
  have hN : N = (1 + xLift ε z k) * P := by
    have hneg : ∏ j, z (.inl j) ^ (-ε k j).toNat = P :=
      Finset.prod_congr rfl fun j _ => by rw [← zpow_natCast, Int.toNat_eq_max]
    have hpos : ∏ j, z (.inl j) ^ (ε k j).toNat = (∏ j, z (.inl j) ^ ε k j) * P := by
      rw [← hadd]
      exact Finset.prod_congr rfl fun j _ => by rw [← zpow_natCast]; congr 1; omega
    rw [hNdef, hneg, hpos, xLift]
    ring
  have hA : ∀ j, j ≠ k → principalAMutation ε k z (.inl j) = z (.inl j) := fun j hj => by
    simp [principalAMutation, hj]
  funext i
  by_cases hi : i = k
  · subst hi
    rw [xMutationValue, if_pos rfl]
    simp only [xLift]
    rw [mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    · simp [principalAMutation]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [matrixMutation_of_eq id ε i i j (.inl rfl), ← zpow_neg]
    by_cases hj : j = i
    · subst hj
      simp [hkk]
    · exact congrArg (· ^ _) (hA j hj).symm
  · have hterm : ∀ j, principalAMutation ε k z (.inl j) ^ matrixMutation id ε k i j =
        z (.inl j) ^ (ε i j + max (ε i k) 0 * ε k j + ε i k * max (-ε k j) 0) *
          if j = k then N ^ (-ε i k) else 1 := by
      intro j
      by_cases hj : j = k
      · subst hj
        rw [matrixMutation_of_eq id ε j i j (.inr rfl), if_pos rfl]
        simp [principalAMutation, hkk, ← hNdef, mul_zpow, inv_zpow', mul_comm]
      · rw [matrixMutation_of_ne id ε k i j hi hj, hA j hj, if_neg hj, mul_one]
        rfl
    simp only [xMutationValue, if_neg hi]
    rw [one_add_zpow_neg_sign hX]
    simp only [xLift, Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, if_pos, hadd, hmul]
    rw [← hPdef, hN, xLift, mul_zpow, mul_zpow, zpow_neg P]
    simp only [principalAMutation, Sum.elim_inr, if_neg hi, ← zpow_natCast, Int.toNat_eq_max]
    have hP0 : P ≠ 0 := hP _
    field_simp [zpow_ne_zero (ε i k) hP0]

/-- **The monomials follow a run as Poisson coordinates.** -/
theorem xMutationRun_xLift {ex : Finset I} (ks : List ex) :
    ∀ {ε : Matrix I I ℤ}, (∀ i ∈ ex, ∀ j, ε i j = -ε j i) → ∀ {z : I ⊕ I → K},
      AlgebraicIndependent F z → IntermediateField.adjoin F (Set.range z) = ⊤ →
        xMutationRun ε (ks.map Subtype.val) (xLift ε z) =
          xLift ((ks.map Subtype.val).foldl (matrixMutation id) ε)
            (principalARun ε (ks.map Subtype.val) z) := by
  induction ks with
  | nil => exact fun _ _ _ _ => rfl
  | cons k ks ih =>
    intro ε hε z hz hzt
    have hkk := apply_self_eq_zero_of_mem hε k
    rw [List.map_cons, xMutationRun, xMutationValue_xLift hkk hz.ne_zero, principalARun,
      List.foldl_cons]
    have h := coordinates_principalAMutation hkk hz hzt
    exact ih (matrixMutation_skew_of_mem hε k) h.1 h.2

section Chart

variable (F)

omit [DecidableEq I] in
/-- The Poisson coordinates of the initial seed of `A_prin` are algebraically independent. -/
theorem algebraicIndependent_xLift_X (ε : Matrix I I ℤ) :
    AlgebraicIndependent F (xLift ε fun s =>
      algebraMap (MvPolynomial (I ⊕ I) F) (FractionRing (MvPolynomial (I ⊕ I) F)) (X s)) :=
  (coordinates_sumElim_xLift ε (isTranscendenceBasis_algebraMap_X (I ⊕ I) F).1
    (adjoin_range_algebraMap_X (I ⊕ I) F)).1.comp Sum.inr Sum.inr_injective

/-- **The embedding of the rational functions of the cluster Poisson variety in those of
`A_prin`**: `X i` goes to `t i * ∏ j, A j ^ ε i j`. -/
def principalChart (ε : Matrix I I ℤ) :
    FractionRing (MvPolynomial I F) →ₐ[F] FractionRing (MvPolynomial (I ⊕ I) F) :=
  IsFractionRing.liftAlgHom (g := aeval _)
    (algebraicIndependent_iff_injective_aeval.1 (algebraicIndependent_xLift_X F ε))

omit [DecidableEq I] in
/-- The value of the embedding at a variable. -/
theorem principalChart_X (ε : Matrix I I ℤ) (i : I) :
    principalChart F ε (algebraMap (MvPolynomial I F) _ (X i)) =
      xLift ε (fun s => algebraMap (MvPolynomial (I ⊕ I) F) _ (X s)) i := by
  rw [principalChart, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact aeval_X _ i

omit [DecidableEq I] in
/-- The embedding is injective. -/
theorem principalChart_injective (ε : Matrix I I ℤ) : Function.Injective (principalChart F ε) :=
  (principalChart F ε).toRingHom.injective

variable {ε : Matrix I I ℤ} {ex : Finset I}

/-- The monomials of the initial seed follow every run as Poisson coordinates. -/
theorem xMutationRun_xLift_X (hε : ∀ i ∈ ex, ∀ j, ε i j = -ε j i) (ks : List ex) :
    xMutationRun ε (ks.map Subtype.val) (xLift ε fun s =>
        algebraMap (MvPolynomial (I ⊕ I) F) (FractionRing (MvPolynomial (I ⊕ I) F)) (X s)) =
      xLift ((ks.map Subtype.val).foldl (matrixMutation id) ε)
        (principalARun ε (ks.map Subtype.val) fun s =>
        algebraMap (MvPolynomial (I ⊕ I) F) (FractionRing (MvPolynomial (I ⊕ I) F)) (X s)) :=
  xMutationRun_xLift ks hε (isTranscendenceBasis_algebraMap_X (I ⊕ I) F).1
    (adjoin_range_algebraMap_X (I ⊕ I) F)

/-- **The embedding respects every seed.** -/
theorem principalChart_xMutationRun (hε : ∀ i ∈ ex, ∀ j, ε i j = -ε j i) (ks : List ex)
    (i : I) :
    principalChart F ε (xMutationRun ε (ks.map Subtype.val)
        (fun j => algebraMap (MvPolynomial I F) _ (X j)) i) =
      xLift ((ks.map Subtype.val).foldl (matrixMutation id) ε)
        (principalARun ε (ks.map Subtype.val) fun s =>
          algebraMap (MvPolynomial (I ⊕ I) F) _ (X s)) i := by
  rw [← xMutationRun_xLift_X F hε ks]
  refine (map_xMutationRun (principalChart F ε).toRingHom _ ε _ i).trans ?_
  exact congrArg (fun x => xMutationRun ε _ x i) (funext (principalChart_X F ε))

end Chart

/-- Laurent monomials lie in the algebra that the coordinates and their inverses generate. -/
theorem prod_zpow_mem_adjoin {κ : Type*} [Fintype κ] {w : κ → K} (hw : ∀ s, w s ≠ 0)
    (a : κ → ℤ) :
    ∏ s, w s ^ a s ∈ Algebra.adjoin F (Set.range w ∪ Set.range fun s => (w s)⁻¹) := by
  rw [← Subalgebra.mem_toSubmodule, adjoin_toSubmodule_eq_span_prod_zpow hw]
  exact Submodule.subset_span ⟨a, rfl⟩

/-- A Laurent polynomial becomes a polynomial on multiplication by a monomial. -/
theorem exists_mul_prod_pow_eq_aeval {κ : Type*} [Fintype κ] {w : κ → K} (hw : ∀ s, w s ≠ 0)
    {f : K} (hf : f ∈ Algebra.adjoin F (Set.range w ∪ Set.range fun s => (w s)⁻¹)) :
    ∃ (N : κ → ℕ) (R : MvPolynomial κ F), f * ∏ s, w s ^ N s = aeval w R := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨0, X s, by simp⟩
    · refine ⟨Pi.single s 1, 1, ?_⟩
      rw [Finset.prod_eq_single s (fun l _ hl => by simp [hl]) (by simp)]
      simp [hw s]
  | algebraMap r => exact ⟨0, C r, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨N, R, h⟩ := hy
    obtain ⟨N', R', h'⟩ := hy'
    refine ⟨N + N', R * ∏ s, X s ^ N' s + R' * ∏ s, X s ^ N s, ?_⟩
    simp only [map_add, map_mul, map_prod, map_pow, aeval_X, ← h, ← h', Pi.add_apply, pow_add,
      Finset.prod_mul_distrib]
    ring
  | mul y y' _ _ hy hy' =>
    obtain ⟨N, R, h⟩ := hy
    obtain ⟨N', R', h'⟩ := hy'
    refine ⟨N + N', R * R', ?_⟩
    simp only [map_mul, ← h, ← h', Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring

/-- **A function on the cluster Poisson variety is regular exactly when its image on `A_prin`
is.** -/
theorem principalChart_mem_frozenAPrinUpperAlgebra_iff {ε : Matrix I I ℤ} {ex : Finset I}
    (hε : ∀ i ∈ ex, ∀ j, ε i j = -ε j i) {f : FractionRing (MvPolynomial I F)} :
    principalChart F ε f ∈ frozenAPrinUpperAlgebra ε ex F ↔
      f ∈ frozenXUpperAlgebra ε ex F := by
  simp only [frozenAPrinUpperAlgebra, frozenXUpperAlgebra, Algebra.mem_iInf]
  refine forall_congr' fun ks => ?_
  set η := (ks.map Subtype.val).foldl (matrixMutation id) ε
  obtain ⟨hz, hzt⟩ := coordinates_principalARun_X F hε ks
  obtain ⟨hy, hyt⟩ := coordinates_xMutationRun (ks.map Subtype.val) ε
    (isTranscendenceBasis_algebraMap_X I F).1 (adjoin_range_algebraMap_X I F)
  have hφ := principalChart_xMutationRun F hε ks
  set z := principalARun ε (ks.map Subtype.val) fun s =>
    algebraMap (MvPolynomial (I ⊕ I) F) (FractionRing (MvPolynomial (I ⊕ I) F)) (X s)
  set y := xMutationRun ε (ks.map Subtype.val) fun i =>
    algebraMap (MvPolynomial I F) (FractionRing (MvPolynomial I F)) (X i)
  constructor
  · intro hf
    set W := Sum.elim (fun j => z (.inl j)) (xLift η z) with hW
    have hWi : AlgebraicIndependent F W := (coordinates_sumElim_xLift η hz hzt).1
    have hzW : ∀ s, ∃ a : I ⊕ I → ℤ, z s = ∏ l, W l ^ a l := by
      rintro (j | i)
      · exact ⟨Pi.single (.inl j) 1, by simp [prod_zpow_single, hW]⟩
      · exact ⟨_, ((xLift_neg η hz.ne_zero i).symm.trans (xLift_eq_prod_zpow (-η) W i))⟩
    have hle : Algebra.adjoin F (Set.range z ∪ Set.range fun s => (z s)⁻¹) ≤
        Algebra.adjoin F (Set.range W ∪ Set.range fun s => (W s)⁻¹) := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> obtain ⟨a, ha⟩ := hzW s
      · exact ha ▸ prod_zpow_mem_adjoin hWi.ne_zero a
      · have h := prod_zpow_mem_adjoin (F := F) hWi.ne_zero (-a)
        simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib] at h
        simp only [ha]
        exact h
    obtain ⟨N, R, hR⟩ := exists_mul_prod_pow_eq_aeval hWi.ne_zero (hle hf)
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff F y f).1
      (hyt ▸ IntermediateField.mem_top)
    by_cases hQ : aeval y Q = 0
    · rw [hPQ, hQ, div_zero]
      exact zero_mem _
    have hren : ∀ p : MvPolynomial I F,
        aeval W (rename Sum.inr p) = principalChart F ε (aeval y p) := fun p => by
      rw [aeval_rename, comp_aeval_apply]
      exact congrArg (fun g => aeval g p) (funext fun i => (hφ i).symm)
    have hid : rename Sum.inr P * ∏ s, X s ^ N s = R * rename Sum.inr Q := hWi (by
      simp only [map_mul, map_prod, map_pow, aeval_X, hren, ← hR, hPQ, map_div₀]
      field_simp [(map_ne_zero_iff _ (principalChart_injective F ε)).2 hQ])
    have h1 := congrArg (aeval (Sum.elim (fun _ : I => (1 : FractionRing (MvPolynomial I F))) y))
      hid
    simp only [map_mul, map_prod, map_pow, aeval_X, aeval_rename, Sum.elim_comp_inr,
      Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one,
      one_mul] at h1
    have hpow : ∏ i, y i ^ N (.inr i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hy.ne_zero i)
    have hf' : f = aeval (Sum.elim (fun _ : I => (1 : FractionRing (MvPolynomial I F))) y) R *
        ∏ i, y i ^ (-(N (.inr i) : ℤ)) := by
      simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, hPQ]
      rw [← div_eq_mul_inv, div_eq_div_iff hQ hpow, h1]
    rw [hf']
    refine mul_mem ?_ (prod_zpow_mem_adjoin hy.ne_zero _)
    refine (show (aeval (Sum.elim (fun _ : I => (1 : FractionRing (MvPolynomial I F))) y)).range ≤
      _ from ?_) (AlgHom.mem_range_self _ R)
    rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
    rintro _ ⟨j | i, rfl⟩
    · exact one_mem _
    · exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  · intro hf
    have h : principalChart F ε f ∈ (Algebra.adjoin F
        (Set.range y ∪ Set.range fun i => (y i)⁻¹)).map (principalChart F ε) := ⟨f, hf, rfl⟩
    rw [AlgHom.map_adjoin] at h
    refine (Algebra.adjoin_le ?_) h
    rintro _ ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
    · rw [hφ, xLift_eq_prod_zpow]
      exact prod_zpow_mem_adjoin hz.ne_zero _
    · rw [map_inv₀, hφ, xLift_eq_prod_zpow, ← Finset.prod_inv_distrib]
      simp only [← zpow_neg]
      exact prod_zpow_mem_adjoin hz.ne_zero
        (fun s => -Sum.elim (η i) (Pi.single i 1 : I → ℤ) s)

end

end GarsideBaxter.DonaldsonThomas
