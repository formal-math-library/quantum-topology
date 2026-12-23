/-
The coloured Jones polynomials of a knot have a recursion of least order.
-/
import Canon.KnotResurgence.QDifference
import Canon.Lemmas.ColoredJones.FramedNormalizedHolonomic
import Canon.Lemmas.ColoredJones.SphereKnot

/-!
# A minimal recursion of the coloured Jones polynomials

The normalised coloured Jones polynomials of a knot of the 3-sphere, with the value `1` on the
unknot, satisfy a linear recursion with coefficients in `ℤ[q^{±1}, q^{±N}]`, and so one of least
order.  Over the field of fractions the polynomial of a braid word is a multisum of a `q`-proper
function of the colour `N`, and so are the factor of the framing and the inverse of the bracket
`{N}`.

## Main results

* `FurtherProofs.StokesIntegrality.isQHolonomic_normalized`: the normalised polynomial of a word
  is `q`-holonomic in the colour.
* `FurtherProofs.StokesIntegrality.exists_isMinimalRecursion`: the minimal recursion of a knot.
-/

open LaurentPolynomial QHolonomic ColoredJones

open scoped Manifold

noncomputable section

namespace FurtherProofs.StokesIntegrality

section Holonomic

variable {S : Type*} [CommRing S] [Algebra ℤ[T;T⁻¹] S] (s : Sˣ)
  (hs : (s : S) ^ 4 = algebraMap ℤ[T;T⁻¹] S (T 1))

include hs in
/-- The normalised coloured Jones polynomial of a braid word is a `q`-holonomic function of the
colour, with `s⁻¹` substituted for `T`, where `s ^ 4 = q`. -/
theorem isQHolonomic_normalized {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n : Unit → ℕ =>
      eval₂ (Int.castRingHom S) s⁻¹ (normalized (n ()) m w) := by
  let K := FractionRing ℤ[T;T⁻¹]
  let ι := algebraMap ℤ[T;T⁻¹] K
  obtain ⟨t, ht⟩ := isUnit_T (R := ℤ) 1
  let v : Kˣ := Units.map ι.toMonoidHom t
  have hv : (v : K) = ι (T 1) := congrArg ι ht
  have hzpow (n : ℤ) : ((v⁻¹ ^ n : Kˣ) : K) = ι (T (-n)) := by
    rw [inv_zpow', ← map_zpow, Units.coe_map, ← val_zpow_of_val_eq_T ht]
    rfl
  have hroot (n : ℤ) (hn : n ≠ 0) : v⁻¹ ^ n ≠ 1 := fun h =>
    T_ne_one (neg_ne_zero.2 hn) (IsFractionRing.injective ℤ[T;T⁻¹] K
      ((hzpow n).symm.trans ((congrArg Units.val h).trans (map_one ι).symm)))
  let φ : ℤ[T;T⁻¹] →+* K := ι.comp (invert (R := ℤ)).toAlgHom.toRingHom
  have hφ : φ (T 1) = ((v⁻¹ : Kˣ) : K) := by
    rw [← zpow_one v⁻¹, hzpow]
    simp [φ]
  obtain ⟨F, hF, hFval⟩ := exists_isQMultisum_quantumTrace φ hφ hroot (fun _ : Fin m => ()) w
    (funext fun _ => rfl)
  -- the factor of the framing, and the quotient of the brackets `{1}` and `{N}` for `N ≥ 1`
  let C : (Unit → ℤ) → K := fun x =>
    ((v⁻¹ ^ ((x () * x () - 1) * wordExponent w) : Kˣ) : K) *
      (brc (v⁻¹ ^ 2) 1 * (qFact (v⁻¹ ^ 2) (x () - 1) * qFactInv (v⁻¹ ^ 2) (x ())))
  have hC : IsQProper v⁻¹ C := by
    have h0 := (isQProper_bilin_aff (K := K) v⁻¹ ((isAff_coord ()).const_mul (wordExponent w))
      (isAff_coord ())).mul (isQProper_const v⁻¹ (((v⁻¹ ^ (-wordExponent w)) : Kˣ) : K))
    have h1 := (isQProperOne_qFact v⁻¹ hroot 2).comp_form
      (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) (-1)
    have h2 := (isQProperOne_qFactInv v⁻¹ hroot (e := 2) two_ne_zero).comp_form
      (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) 0
    convert h0.mul ((isQProper_const (ι := Unit) v⁻¹ (brc (v⁻¹ ^ 2) 1)).mul (h1.mul h2)) using 1
    funext x
    simp only [C, Pi.mul_apply]
    rw [← Units.val_mul, ← zpow_add]
    congr 3
    · ring
    · simp
  have hval (n : Unit → ℕ) : ι (invert (normalized (n ()) m w)) =
      F (fun i => (n i : ℤ)) * C (fun i => (n i : ℤ)) := by
    change φ (normalized (n ()) m w) = _
    have hT : φ (T (((n () : ℤ) ^ 2 - 1) * wordExponent w)) =
        ((v⁻¹ ^ (((n () : ℤ) * n () - 1) * wordExponent w) : Kˣ) : K) := by
      rw [← sq, hzpow]
      exact congrArg ι (invert_T _)
    rw [normalized_eq_T_mul_framedNormalized, map_mul, hT, mul_left_comm]
    congr 1
    obtain h0 | hpos := Nat.eq_zero_or_pos (n ())
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [h0, framedNormalized_zero_succ, map_zero, qFact_of_neg _ (by simp [h0]), zero_mul,
        mul_zero, mul_zero]
    · have hmul := congrArg φ (brace_mul_framedNormalized (n ()) hm w)
      rw [map_mul, map_mul, map_brace φ hφ, map_brace φ hφ, hFval] at hmul
      have hN : (0 : ℤ) ≤ (n () : ℤ) - 1 := by omega
      have hsucc := qFact_succ (v⁻¹ ^ 2) hN
      rw [sub_add_cancel] at hsucc
      have hb : brc (v⁻¹ ^ 2) (n () : ℤ) ≠ 0 := brc_ne_zero v⁻¹ hroot two_ne_zero (by positivity)
      have hq := qFact_ne_zero v⁻¹ hroot two_ne_zero hN
      beta_reduce
      rw [qFactInv, if_pos (by positivity), hsucc]
      refine mul_left_cancel₀ hb (hmul.trans ?_)
      linear_combination (-(brc (v⁻¹ ^ 2) 1 * F fun i => (n i : ℤ))) *
        mul_inv_cancel₀ (mul_ne_zero hb hq)
  have h := isQHolonomic_eval₂_of_hasGrowth s hs hv (hF.mul_isQProper hC).hasGrowth.inv
    (g := fun n : Unit → ℕ => invert (normalized (n ()) m w)) hval
  simpa only [eval₂_inv_eq_eval₂_invert] using h

include hs in
/-- The normalised polynomials of a word satisfy a linear relation in the colour `N` with
coefficients in `ℤ[q, q⁻¹]` and in the powers of `q ^ N`. -/
theorem exists_relation_normalized {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    ∃ c : ℕ × ℕ →₀ ℤ[T;T⁻¹], c ≠ 0 ∧ ∀ N : ℕ,
      ∑ p ∈ c.support, algebraMap ℤ[T;T⁻¹] S (c p * T 1 ^ (p.1 * N)) *
        eval₂ (Int.castRingHom S) s⁻¹ (normalized (N + p.2) m w) = 0 := by
  obtain ⟨P, hP, hP0⟩ := (Submodule.ne_bot_iff _).1
    (isQHolonomic_normalized s hs hm w).recursionIdeal_ne_bot
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((QWeylAlgebra.span_Q_pow_mul_E_pow (R := ℤ[T;T⁻¹]) (q := T 1) (ι := Unit)).symm ▸
      Submodule.mem_top (x := P))
  refine ⟨c, fun h => hP0 (by simp [h]), fun N => ?_⟩
  have hv := congrFun hP fun _ => N
  rw [Finsupp.sum, QWeylAlgebra.toEnd_sum_monomials_apply] at hv
  simpa [Algebra.smul_def] using hv

end Holonomic

/-- The coloured Jones polynomials of a knot satisfy a recursion. -/
theorem exists_isRecursion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (r : ℕ) (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]),
      QDifference.IsRecursion (fun k => ofLink K k) a := by
  obtain ⟨m, w, K₀, hw, -, hJ⟩ := exists_isClosure_invert_ofLink K
  have hs : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 4 = quarticHom (T 1) := by
    rw [IsUnit.unit_spec, T_pow, quarticHom_T]
    rfl
  obtain ⟨c, hc, h⟩ := @exists_relation_normalized ℤ[T;T⁻¹] _ quarticHom.toAlgebra _ hs m
    (Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure hw)) w
  have hq : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit = quarticHom :=
    laurent_ringHom_ext (by rw [eval₂_T, quarticHom_T, zpow_one, IsUnit.unit_spec, mul_one])
  have hJ' (N : ℕ) : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit⁻¹
      (normalized N m w) = ofLink K N := by
    have h1 : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit = RingHom.id _ :=
      laurent_ringHom_ext (by rw [eval₂_T, zpow_one, IsUnit.unit_spec, RingHom.id_apply])
    rw [eval₂_inv_eq_eval₂_invert, h1, ← hJ N, involutive_invert, RingHom.id_apply]
  simp only [hJ'] at h
  change ∀ N, ∑ p ∈ c.support, quarticHom _ * _ = 0 at h
  let r := c.support.sup Prod.snd
  have hr (p) (hp : p ∈ c.support) : p.2 < r + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp)
  refine ⟨r, fun j => ∑ p ∈ c.support with p.2 = (j : ℕ), C (c p) * T (p.1 : ℤ), fun hz => ?_,
    fun N _ => ?_⟩
  · obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.2 hc
    have h0 := congrArg (fun b : ℤ[T;T⁻¹][T;T⁻¹] => b.coeff (p₀.1 : ℤ))
      (congrFun hz ⟨p₀.2, hr p₀ hp₀⟩)
    simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Pi.zero_apply,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_single] at h0
    refine Finsupp.mem_support_iff.1 hp₀ ((Finsupp.single_eq_same.symm.trans
      (Finset.sum_eq_single_of_mem (s := {p ∈ c.support | p.2 = p₀.2})
        (f := fun p => Finsupp.single (p.1 : ℤ) (c p) p₀.1) p₀
        (Finset.mem_filter.2 ⟨hp₀, rfl⟩) fun p hp hne => ?_).symm).trans h0)
    exact Finsupp.single_eq_of_ne fun he =>
      hne (Prod.ext (Int.natCast_inj.1 he).symm (Finset.mem_filter.1 hp).2)
  · rw [← h N, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun p : ℕ × ℕ => (⟨min p.2 r, by omega⟩ : Fin (r + 1))) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [QDifference.coefficientAt, map_sum, Finset.sum_mul]
    refine Finset.sum_congr (Finset.filter_congr fun p hp => ?_) fun p hp => ?_
    · have := hr p hp
      simp only [Fin.ext_iff]
      omega
    · obtain ⟨hp, hj⟩ := Finset.mem_filter.1 hp
      have hj : p.2 = j := by
        have := hr p hp
        rw [← hj]
        exact (min_eq_left (by omega)).symm
      rw [map_mul, eval₂_C, eval₂_T, hq, LinkPoly.val_unit_T_zpow, map_mul, T_pow, quarticHom_T,
        ← hj]
      push_cast
      ring_nf

/-- **A minimal recursion.**  The coloured Jones polynomials of a knot of the 3-sphere satisfy a
recursion of least order. -/
theorem exists_isMinimalRecursion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (r : ℕ) (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]),
      QDifference.IsMinimalRecursion (fun k => ofLink K k) a := by
  classical
  obtain ⟨a, ha⟩ := Nat.find_spec (exists_isRecursion K)
  exact ⟨_, a, ha, fun s hs b hb => Nat.find_min (exists_isRecursion K) hs ⟨b, hb⟩⟩

end FurtherProofs.StokesIntegrality

end
