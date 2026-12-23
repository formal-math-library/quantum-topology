/-
Part of the Canon library: the final Kontsevich integral of a knot in degree two.
-/
import Canon.Lemmas.Vassiliev.TrefoilUnfolding
import Canon.Lemmas.Kontsevich.GradedSymbol
import Canon.Lemmas.Kontsevich.Invariance.Final
import Canon.Lemmas.ChordDiagram.Functional

/-!
# The final Kontsevich integral in degree two

Let `X` be the chord diagram of two crossing chords on a circle. The term of degree two of the
final Kontsevich integral is a Vassiliev invariant of order at most two whose symbol sends `X` to
its class (`Kontsevich.exists_finalIntegral_isSymbol_of`), and this symbol is the difference of
the values at the left trefoil and at the trivial knot
(`Vassiliev.apply_leftTrefoil_sub_apply_unknot`). With the term `X / 24` of the Kontsevich
integral of the hump this gives the terms of degree two of the left trefoil, without any
integration:

* `Kontsevich.finalIntegral_leftTrefoil_apply_two`: the final integral has the term
  `(23 / 24) X`, against `-(1 / 24) X` for the trivial knot;
* `Kontsevich.integral_leftTrefoil_apply_two`: the Kontsevich integral of the trefoil in its
  position with six critical points has the term `(13 / 12) X`.

The file also gives the term of degree two of the final integral of any knot through those of its
Kontsevich integral and of the hump.
-/

open scoped Manifold

noncomputable section

namespace Knot

/-- The derivative of the height along the left trefoil is `3 cos 3t`. -/
theorem deriv_height_leftTrefoil :
    deriv (leftTrefoil.height 0) = fun t => 3 * Real.cos (3 * t) := by
  rw [height_leftTrefoil]
  funext t
  have h : HasDerivAt (fun t : ℝ => Real.sin (3 * t)) (Real.cos (3 * t) * (3 * 1)) t :=
    ((hasDerivAt_id t).const_mul 3).sin
  rw [h.deriv]
  ring

end Knot

namespace Kontsevich

open ChordDiagram Knot Vassiliev

/-- The height has six critical points on the left trefoil. -/
theorem numCritical_leftTrefoil : numCritical leftTrefoil 0 = 6 := by
  unfold numCritical
  rw [deriv_height_leftTrefoil]
  have hpi := Real.pi_pos
  have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ 3 * Real.cos (3 * s) = 0} =
      (fun k : ℕ => (2 * (k : ℝ) + 1) * Real.pi / 6) '' (Finset.range 6 : Set ℕ) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨⟨h0, h1⟩, hc⟩
      have hc' : Real.cos (3 * s) = 0 := by linarith
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc'
      have hs : s = (2 * (k : ℝ) + 1) * Real.pi / 6 := by linarith
      have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by
        by_contra hneg
        push Not at hneg
        have : (2 * (k : ℝ) + 1) * Real.pi < 0 := mul_neg_of_neg_of_pos hneg hpi
        linarith
      have hk1 : 2 * (k : ℝ) + 1 < 12 := by
        by_contra hge
        push Not at hge
        have : 12 * Real.pi ≤ (2 * (k : ℝ) + 1) * Real.pi :=
          mul_le_mul_of_nonneg_right hge hpi.le
        linarith
      have hk0' : 0 ≤ k := by
        have h2 : (-1 : ℝ) < (k : ℝ) := by linarith
        have h3 : (-1 : ℤ) < k := by exact_mod_cast h2
        omega
      have hk1' : k < 6 := by
        have h2 : (k : ℝ) < 6 := by linarith
        exact_mod_cast h2
      refine ⟨k.toNat, by omega, ?_⟩
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have h2 := Int.toNat_of_nonneg hk0'
        exact_mod_cast h2
      rw [hs, hcast]
    · rintro ⟨k, hk, rfl⟩
      have hk' : (k : ℝ) ≤ 5 := by
        have h2 : k ≤ 5 := by omega
        exact_mod_cast h2
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      refine ⟨⟨by positivity, ?_⟩, ?_⟩
      · have h2 : (2 * (k : ℝ) + 1) * Real.pi ≤ 11 * Real.pi :=
          mul_le_mul_of_nonneg_right (by linarith) hpi.le
        linarith
      · have h2 : Real.cos (3 * ((2 * (k : ℝ) + 1) * Real.pi / 6)) = 0 := by
          rw [Real.cos_eq_zero_iff]
          exact ⟨k, by push_cast; ring⟩
        rw [h2, mul_zero]
  rw [hset, Set.ncard_image_of_injective, Set.ncard_coe_finset, Finset.card_range]
  intro a b hab
  have h : (2 * (a : ℝ) + 1) * Real.pi / 6 = (2 * (b : ℝ) + 1) * Real.pi / 6 := hab
  have h2 : (a : ℝ) = (b : ℝ) := by
    have h3 : (2 * (a : ℝ) + 1) * Real.pi = (2 * (b : ℝ) + 1) * Real.pi := by linarith
    have h4 := mul_right_cancel₀ hpi.ne' h3
    linarith
  exact_mod_cast h2

/-! ### Terms of degree at most two in the completed algebra -/

/-- The inverse of a series `1 + x₂ + ⋯` without term of degree one is `1 - x₂ + ⋯`. -/
theorem inverse_apply_of_low {x : Completed ℂ 1} (hx0 : (x 0 : ReducedSpace ℂ 1) = 1)
    (hx1 : (x 1 : ReducedSpace ℂ 1) = 0) :
    (Ring.inverse x 0 : ReducedSpace ℂ 1) = 1 ∧ (Ring.inverse x 1 : ReducedSpace ℂ 1) = 0 ∧
      (Ring.inverse x 2 : ReducedSpace ℂ 1) = -(x 2 : ReducedSpace ℂ 1) := by
  obtain ⟨u, rfl⟩ := Completed.isUnit_of_apply_zero x hx0
  rw [Ring.inverse_unit]
  have h0 := Invariance.inv_apply_zero hx0
  have hmul : (u : Completed ℂ 1) * ((u⁻¹ : (Completed ℂ 1)ˣ) : Completed ℂ 1) = 1 :=
    Units.mul_inv u
  have hlow : ∀ j, 0 < j → j < 2 → ((u : Completed ℂ 1) j : ReducedSpace ℂ 1) = 0 := by
    intro j hj hj'
    obtain rfl : j = 1 := by omega
    exact hx1
  have h1 := Invariance.mul_apply_of_low (n := 1) hx0 h0 (fun j hj hj' => absurd hj' (by omega))
    one_pos le_rfl
  have h2 := Invariance.mul_apply_of_low hx0 h0 hlow two_pos le_rfl
  rw [hmul, Completed.one_apply, if_neg (by norm_num)] at h1 h2
  rw [hx1, zero_add] at h1
  exact ⟨h0, h1.symm, eq_neg_of_add_eq_zero_right h2.symm⟩

/-- The inverse of the Kontsevich integral of the hump has no term in the positive degrees
below two. -/
theorem inverse_integral_hump_apply_of_low (j : ℕ) (hj : 0 < j) (hj' : j < 2) :
    (Ring.inverse (integral hump) j : ReducedSpace ℂ 1) = 0 := by
  obtain rfl : j = 1 := by omega
  exact (inverse_apply_of_low (integral_knot_apply_zero hump) (integral_knot_apply_one hump)).2.1

/-- The Kontsevich integral of a knot has no term in the positive degrees below two. -/
theorem integral_knot_apply_of_low
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (j : ℕ) (hj : 0 < j)
    (hj' : j < 2) : (integral K j : ReducedSpace ℂ 1) = 0 := by
  obtain rfl : j = 1 := by omega
  exact integral_knot_apply_one K

/-- The final integral of a Morse knot begins with the diagram without chords. -/
theorem finalIntegral_knot_apply_zero
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    (finalIntegral K 0 : ReducedSpace ℂ 1) = 1 := by
  obtain ⟨i0, -, -⟩ := inverse_apply_of_low (integral_knot_apply_zero hump)
    (integral_knot_apply_one hump)
  obtain ⟨p0, -, -⟩ := Invariance.pow_apply_of_low i0 inverse_integral_hump_apply_of_low
    (numCritical K 0 / 2)
  rw [Invariance.finalIntegral_knot hK, Invariance.mul_apply_zero, integral_knot_apply_zero, p0,
    one_mul]

/-- The term of degree two of the final integral of a Morse knot with `c` critical points is that
of its Kontsevich integral minus `c / 2` times that of the hump. -/
theorem finalIntegral_knot_apply_two
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    (finalIntegral K 2 : ReducedSpace ℂ 1) =
      (integral K 2 : ReducedSpace ℂ 1) -
        (numCritical K 0 / 2) • (integral hump 2 : ReducedSpace ℂ 1) := by
  obtain ⟨i0, -, i2⟩ := inverse_apply_of_low (integral_knot_apply_zero hump)
    (integral_knot_apply_one hump)
  obtain ⟨p0, -, p2⟩ := Invariance.pow_apply_of_low i0 inverse_integral_hump_apply_of_low
    (numCritical K 0 / 2)
  rw [Invariance.finalIntegral_knot hK,
    Invariance.mul_apply_of_low (integral_knot_apply_zero K) p0
      (integral_knot_apply_of_low K) two_pos le_rfl, p2 two_pos, i2, smul_neg, sub_eq_add_neg]

/-! ### The hump -/

/-- The term of degree two of the Kontsevich integral of the hump is `1/24` times the diagram of
two crossing chords. -/
theorem integral_hump_apply_two :
    (integral hump 2 : ReducedSpace ℂ 1) =
      (1 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) :=
  integral_apply_two_of_eq_hump hump (fun _ => rfl) (fun _ _ => rfl)

/-- The term of degree two of the final integral of the hump is `-1/24` times the diagram of two
crossing chords. -/
theorem finalIntegral_hump_apply_two :
    (finalIntegral hump 2 : ReducedSpace ℂ 1) =
      (-1 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [finalIntegral_knot_apply_two _ Invariance.isMorse_hump, Invariance.numCritical_hump,
    integral_hump_apply_two, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← sub_smul]
  congr 1
  norm_num

/-! ### The left trefoil -/

/-- The terms of degree two of the final integrals of the left trefoil and of the hump differ
by the diagram of two crossing chords: the term of degree two is a Vassiliev invariant whose
symbol sends this diagram to its class, and the trefoil and three trivial knots are the positive
resolution of a knot with two double points and this diagram. -/
theorem finalIntegral_leftTrefoil_apply_two_eq_add :
    (finalIntegral leftTrefoil 2 : ReducedSpace ℂ 1) =
      (finalIntegral hump 2 : ReducedSpace ℂ 1) +
        ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  obtain ⟨J, hM, hV, hS⟩ := exists_finalIntegral_isSymbol_of
    (fun _ _ hK hK' h => Invariance.finalIntegral_eq_of_isotopic hK hK' h)
    fun K hK => Invariance.isConvergent_of_isMorse hK
  have hX : (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)).order = 2 := by decide
  have hsym := hS 2 ⟨_, hX⟩
  have key := apply_leftTrefoil_sub_apply_unknot (fun K => J K 2) (hV 2).1 (by decide) hsym
  have hu : J unknot 2 = J hump 2 := (hV 2).1 _ _ Invariance.unknot_isotopic_hump
  rw [hu, hM _ isMorse_leftTrefoil, hM _ Invariance.isMorse_hump] at key
  have key' : (finalIntegral leftTrefoil 2 : ReducedSpace ℂ 1) -
      (finalIntegral hump 2 : ReducedSpace ℂ 1) =
        ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := congrArg Subtype.val key
  exact sub_eq_iff_eq_add'.1 key'

/-- The term of degree two of the final integral of the left trefoil is `23/24` times the
diagram of two crossing chords. -/
theorem finalIntegral_leftTrefoil_apply_two :
    (finalIntegral leftTrefoil 2 : ReducedSpace ℂ 1) =
      (23 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [finalIntegral_leftTrefoil_apply_two_eq_add, finalIntegral_hump_apply_two]
  nth_rewrite 2 [← one_smul ℂ (ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))]
  rw [← add_smul]
  congr 1
  norm_num

/-- The term of degree two of the Kontsevich integral of the left trefoil, in its position with
six critical points, is `13/12` times the diagram of two crossing chords. -/
theorem integral_leftTrefoil_apply_two :
    (integral leftTrefoil 2 : ReducedSpace ℂ 1) =
      (13 / 12 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  have h := finalIntegral_knot_apply_two leftTrefoil isMorse_leftTrefoil
  rw [finalIntegral_leftTrefoil_apply_two, numCritical_leftTrefoil, integral_hump_apply_two,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at h
  rw [eq_add_of_sub_eq h.symm, ← add_smul]
  congr 1
  norm_num

end Kontsevich

end
