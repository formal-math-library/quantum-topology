/-
First properties and values of the bridge number.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Knot.MorsePosition
import Canon.Lemmas.Knot.OneBridge.Morse
import Canon.Lemmas.Knot.TrefoilBridge
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Values of the bridge number

The bridge number of a knot of `ℝ³` is the least number of maxima of the height on a Morse knot
of its isotopy class.  This file proves that the minimum is attained and is at least one, that
the bridge number is an isotopy invariant, and the values

* `Knot.bridgeNumber_unknot`: the unknot has bridge number `1`;
* `Knot.bridgeNumber_eq_one_iff`: the knots of bridge number `1` are the trivial knots;
* `Knot.bridgeNumber_leftTrefoil`, `Knot.bridgeNumber_rightTrefoil`: the trefoils have bridge
  number `2`.
-/

open Set

open scoped Manifold ContDiff

namespace Knot

/-- A local maximum of the height of a knot stays a local maximum when the parameter is moved by
a multiple of the period. -/
theorem isLocalMax_height_of_add_int_mul
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (k : ℤ)
    (h : IsLocalMax (K.height 0) (t + k * (2 * Real.pi))) : IsLocalMax (K.height 0) t := by
  have h1 := h.comp_continuous (g := fun s : ℝ => s + k * (2 * Real.pi))
    (continuous_id.add continuous_const).continuousAt
  have h2 : (K.height 0 ∘ fun s : ℝ => s + k * (2 * Real.pi)) = K.height 0 := by
    funext s
    exact ((OneBridge.periodic_coord K 2).int_mul k) s
  rwa [h2] at h1

/-- The height of a Morse knot has finitely many maxima. -/
theorem finite_heightMaxima
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    (heightMaxima K).Finite := by
  have hz : ContDiff ℝ 2 (K.height 0) :=
    (OneBridge.contDiff_coord K 2).of_le ENat.LEInfty.out
  have hfin := NondegenerateCritical.finite_isLocalMax hz (hK 0) 0 (2 * Real.pi)
  refine (hfin.image (K 0)).subset ?_
  rintro p ⟨t, rfl, ht⟩
  obtain ⟨t₀, ht₀, k, rfl⟩ := OneBridge.exists_mem_Ico_add_int_mul 0 t
  refine ⟨t₀, ⟨⟨ht₀.1, by linarith [ht₀.2]⟩, isLocalMax_height_of_add_int_mul K k ht⟩, ?_⟩
  exact (((K.periodic 0).int_mul k) t₀).symm

/-- The height of a knot has a maximum. -/
theorem heightMaxima_nonempty
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (heightMaxima K).Nonempty := by
  obtain ⟨t, -, ht⟩ := NondegenerateCritical.exists_forall_le_of_periodic (h := K.height 0)
    (OneBridge.contDiff_coord K 2).continuous Real.two_pi_pos (OneBridge.periodic_coord K 2) 0
  exact ⟨K 0 t, t, rfl, Filter.Eventually.of_forall ht⟩

/-- The bridge number is attained: every knot is isotopic to a Morse knot whose number of maxima
is the bridge number. -/
theorem exists_isMorse_encard_eq_bridgeNumber
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = bridgeNumber K := by
  obtain ⟨K', hKK', hK'⟩ := K.exists_isotopic_isMorse
  have hne : {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = n}.Nonempty :=
    ⟨(finite_heightMaxima K' hK').toFinset.card, K', hKK', hK',
      (finite_heightMaxima K' hK').encard_eq_coe_toFinset_card⟩
  exact Nat.sInf_mem hne

/-- The bridge number of a knot is at most the number of maxima of any Morse knot isotopic to
it. -/
theorem bridgeNumber_le_of_isMorse
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hKK' : K.IsotopicB K') (hK' : K'.IsMorse) {n : ℕ} (h : (heightMaxima K').encard = n) :
    bridgeNumber K ≤ n :=
  Nat.sInf_le ⟨K', hKK', hK', h⟩

/-- The bridge number of a knot is at least one. -/
theorem one_le_bridgeNumber
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    1 ≤ bridgeNumber K := by
  obtain ⟨K', -, -, h⟩ := exists_isMorse_encard_eq_bridgeNumber K
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [h0, Nat.cast_zero, Set.encard_eq_zero] at h
  exact (heightMaxima_nonempty K').ne_empty h

/-- Isotopic knots have the same bridge number. -/
theorem bridgeNumber_eq_of_isotopic
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : bridgeNumber K = bridgeNumber K' := by
  unfold bridgeNumber
  congr 1
  ext n
  constructor
  · rintro ⟨K'', h1, h2, h3⟩
    exact ⟨K'', h.symm.trans h1, h2, h3⟩
  · rintro ⟨K'', h1, h2, h3⟩
    exact ⟨K'', h.trans h1, h2, h3⟩

/-- The unknot has bridge number one: turned by a quarter turn about the first coordinate axis
it is a Morse knot with height `sin t`, which has one maximum. -/
theorem bridgeNumber_unknot : bridgeNumber unknot = 1 := by
  refine le_antisymm ?_ (one_le_bridgeNumber _)
  have hheight : (unknot.mapEquiv (rotX (Real.pi / 2))).height 0 = Real.sin :=
    funext fun t => (unknot.height_mapEquiv_rotX_pi_div_two t).trans
      (by simp [unknot, unknotCurve])
  have hM : (unknot.mapEquiv (rotX (Real.pi / 2))).IsMorse := by
    intro i t h
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hheight] at h ⊢
    rw [Real.deriv_sin] at h ⊢
    rw [Real.deriv_cos]
    intro h0
    have := Real.sin_sq_add_cos_sq t
    rw [h, neg_eq_zero.1 h0] at this
    norm_num at this
  have hmax : heightMaxima (unknot.mapEquiv (rotX (Real.pi / 2))) =
      {unknot.mapEquiv (rotX (Real.pi / 2)) 0 (Real.pi / 2)} := by
    ext p
    constructor
    · rintro ⟨t, rfl, ht⟩
      rw [hheight] at ht
      have hz : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
      have hd : deriv Real.sin t = 0 := ht.deriv_eq_zero
      have hdd := NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hz ht
      rw [Real.deriv_sin] at hd hdd
      rw [Real.deriv_cos] at hdd
      have hsq := Real.sin_sq_add_cos_sq t
      rw [hd] at hsq
      have hsin : Real.sin t = 1 := by nlinarith
      obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq
        (a := t) (b := Real.pi / 2) (by rw [hd, Real.cos_pi_div_two])
        (by rw [hsin, Real.sin_pi_div_two])
      have ht' : t = Real.pi / 2 + k * (2 * Real.pi) := by linarith
      rw [mem_singleton_iff, ht']
      exact ((unknot.mapEquiv (rotX (Real.pi / 2))).periodic 0).int_mul k _
    · rintro rfl
      refine ⟨Real.pi / 2, rfl, ?_⟩
      rw [hheight]
      refine Filter.Eventually.of_forall fun s => ?_
      rw [Real.sin_pi_div_two]
      exact Real.sin_le_one s
  exact bridgeNumber_le_of_isMorse (unknot.isotopic_mapEquiv_rotX (Real.pi / 2)) hM
    (by rw [hmax, Set.encard_singleton, Nat.cast_one])

/-- The knots of bridge number one are the trivial knots. -/
theorem bridgeNumber_eq_one_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K = 1 ↔ K.IsotopicB unknot :=
  ⟨isotopic_unknot_of_bridgeNumber_eq_one K,
    fun h => (bridgeNumber_eq_of_isotopic h).trans bridgeNumber_unknot⟩

/-- The knots of bridge number at least two are the nontrivial knots. -/
theorem two_le_bridgeNumber_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    2 ≤ bridgeNumber K ↔ ¬ K.IsotopicB unknot := by
  rw [← bridgeNumber_eq_one_iff]
  have := one_le_bridgeNumber K
  omega

/-- The left trefoil has bridge number two. -/
theorem bridgeNumber_leftTrefoil : bridgeNumber leftTrefoil = 2 :=
  le_antisymm bridgeNumber_leftTrefoil_le
    ((two_le_bridgeNumber_iff _).2 not_isotopic_leftTrefoil_unknot)

/-- The right trefoil has bridge number two. -/
theorem bridgeNumber_rightTrefoil : bridgeNumber rightTrefoil = 2 :=
  le_antisymm bridgeNumber_rightTrefoil_le
    ((two_le_bridgeNumber_iff _).2 not_isotopic_rightTrefoil_unknot)

end Knot
