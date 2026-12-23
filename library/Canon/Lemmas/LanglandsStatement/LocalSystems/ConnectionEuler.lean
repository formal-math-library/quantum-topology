import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionCurve

/-!
# The Euler characteristic of a bundle with connection on a curve

A bundle with connection has degree zero: in a basis of each lattice the trace of the connection
is regular, and it differs from the trace in one basis of the generic fibre by the logarithmic
derivative of a determinant. Hence the twist by a divisor `E` has Euler characteristic
`r (1 - g) + r deg E`, and for a divisor `D` of positive degree one integer `m₀` depending only
on the rank and the curve makes the twist by `m • D` free of first cohomology, with sections of
known dimension, for all `m ≥ m₀`. All bundles with connection of a given rank thus lie in one
chart of the stack of bundles.

## Main results

* `CurveField.finsum_ord_det_eq_zero`, `CurveField.chi_twist`.
* `CurveField.subsingleton_H1_twist_smul`, `CurveField.finrank_H0_twist_smul`.
-/

open AlgebraicSet Module Matrix

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k] {η : Ω[K⁄k]} {δ : Derivation k K K} {c : Place k K →₀ ℤ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {nabla : V →+ V} {n : ℕ}

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] [Module k V] [IsScalarTower k K V] in
/-- The trace of a connection changes by the logarithmic derivative of the determinant of the
change of basis. -/
theorem trace_connection_change (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (b b' : Basis (Fin n) K V) :
    ∑ i, b'.repr (nabla (b' i)) i =
      ∑ i, b.repr (nabla (b i)) i + δ (b.det b') / b.det b' := by
  set P := b.toMatrix b' with hP
  set G : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => b.repr (nabla (b j)) l
  have hinv : P⁻¹ = b'.toMatrix b := Matrix.inv_eq_left_inv (b'.toMatrix_mul_toMatrix_flip b)
  have hdet : P.det ≠ 0 := fun h => by
    have h1 := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
    rw [det_mul, det_one, ← hP, h, zero_mul] at h1
    exact zero_ne_one h1
  have hnew : (Matrix.of fun l j => b'.repr (nabla (b' j)) l) = P⁻¹ * (P.map δ + G * P) := by
    ext l j
    rw [of_apply, hinv, ← b.toMatrix_mulVec_repr b' (nabla (b' j)), mul_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [Canon.LanglandsStatement.LocalSystems.repr_connection nabla hnabla b (b' j) i]
    simp [mul_apply, G, hP, Basis.toMatrix_apply]
  have h := congrArg Matrix.trace hnew
  rw [mul_add, trace_add, ← Derivation.map_det_div, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mul, hP,
    ← b.det_apply b'] at h
  exact h.trans (add_comm _ _)

/-- **A bundle with connection has degree zero.** -/
theorem finsum_ord_det_eq_zero (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x)
    (b : Basis (Fin n) K V) (bx : Place k K → Basis (Fin n) K V)
    (hbx : ∀ x, L x = basisLattice (bx x) x) :
    ∑ᶠ x, ord x (b.det (bx x)) = 0 := by
  refine (degree_eq_zero_of_line_connection hδ hc (∑ i, b.repr (nabla (b i)) i)
    (fun x => ord x (b.det (bx x))) fun x => ⟨b.det (bx x), ?_, ?_⟩).2
  · exact placeOrd_apply x (b.isUnit_det (bx x)).ne_zero
  · rw [← trace_connection_change hnabla b (bx x)]
    exact (placeOrd x).map_le_sum fun i _ => neg_le_repr_connection hreg (hbx x) i i

/-- **The Euler characteristic of a twist.** -/
theorem chi_twist (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hL : IsLatticeFamily L) (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x) (E : Place k K →₀ ℤ) :
    chi (twist L E) = finrank K V * (1 - genus k K + degree E : ℤ) := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose bx hbx using hL.exists_basis
  choose π hπ0 hπ using fun x : Place k K => exists_ord_eq_one x
  have hsupp : (Function.support fun x => ord x (b.det (bx x))).Finite :=
    (chi_eq b bx hbx hb).2.1
  have hu : ∀ x, π x ^ (-E x) ≠ 0 := fun x => zpow_ne_zero _ (hπ0 x)
  let bE := fun x => (bx x).map (LinearEquiv.smulOfUnit (Units.mk0 _ (hu x)))
  have hbE : ∀ x, twist L E x = basisLattice (bE x) x := fun x =>
    twist_eq_basisLattice (hbx x) (hu x) (by rw [ord_zpow, hπ, mul_one])
  have hfin : {x | twist L E x ≠ basisLattice b x}.Finite :=
    (hb.union E.hasFiniteSupport).subset fun x hx => by
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support] at hn
      exact hx (twist_eq_of_apply_eq_zero hn.1 hn.2)
  have hord : ∀ x, ord x (b.det (bE x)) = ord x (b.det (bx x)) + -(finrank K V * E x) :=
    fun x => by
    rw [show (bE x : Fin (finrank K V) → V) = fun i => π x ^ (-E x) • bx x i from rfl,
      (b.det).map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ord_mul x (pow_ne_zero _ (hu x)) (b.isUnit_det (bx x)).ne_zero, ← zpow_natCast, ← zpow_mul,
      ord_zpow, hπ]
    ring
  rw [(chi_eq b bE hbE hfin).2.2, finsum_congr hord,
    finsum_add_distrib hsupp (E.hasFiniteSupport.subset fun x hx => ?_),
    finsum_ord_det_eq_zero hδ hc hnabla hreg b bx hbx, zero_add, finsum_neg_distrib,
    sub_neg_eq_add, Fintype.card_fin, ← mul_finsum, mul_add]
  · rw [degree, Finsupp.sum, finsum_eq_sum_of_support_subset _ fun x hx => ?_]
    exact Finsupp.mem_support_iff.2 hx
  · simp only [Function.mem_support] at hx ⊢
    exact fun h => hx (by simp [h])

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The degree of an integer multiple of a divisor. -/
theorem degree_zsmul (m : ℤ) (D : Place k K →₀ ℤ) : degree (m • D) = m * degree D := by
  rw [degree, degree, Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]

variable [FiniteDimensional K V]

/-- **A uniform twist kills the first cohomology.** -/
theorem subsingleton_H1_twist_smul (hη : η ≠ 0)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hL : IsLatticeFamily L) (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x) {D : Place k K →₀ ℤ}
    (hD : 0 < degree D) {m : ℤ}
    (hm : (finrank K V + 2 : ℕ) * max (degree c) 0 < 2 * m) :
    Subsingleton (H1 (twist L (m • D))) := by
  refine subsingleton_H1_twist hη hδ hc hL hnabla hreg ?_
  rw [degree_zsmul]
  have h0 : 0 ≤ max (degree c) 0 := le_max_right _ _
  have h1 : degree c ≤ max (degree c) 0 := le_max_left _ _
  have hr : ((finrank K V - 1 : ℕ) : ℤ) ≤ finrank K V := Int.ofNat_le.2 (Nat.sub_le _ _)
  push_cast at hm
  have hm0 : 0 ≤ m := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hr h0,
    mul_le_mul_of_nonneg_left (show 1 ≤ degree D by omega) hm0]

/-- **The sections of a uniform twist.** -/
theorem finrank_H0_twist_smul (hη : η ≠ 0)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hL : IsLatticeFamily L) (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x) {D : Place k K →₀ ℤ}
    (hD : 0 < degree D) {m : ℤ}
    (hm : (finrank K V + 2 : ℕ) * max (degree c) 0 < 2 * m) :
    (finrank k (H0 (twist L (m • D))) : ℤ) =
      finrank K V * (1 - genus k K + m * degree D : ℤ) := by
  have := subsingleton_H1_twist_smul hη hδ hc hL hnabla hreg hD hm
  have h := chi_twist hδ hc hL hnabla hreg (m • D)
  rw [chi, finrank_zero_of_subsingleton (M := H1 (twist L (m • D))), Nat.cast_zero, sub_zero] at h
  rw [h, degree_zsmul]

end CurveField
