/-
At most two pairs of slopes on a knot of the 3-sphere can be purely cosmetic.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.SlopeRestriction

/-!
# At most two pairs of purely cosmetic slopes

The purely cosmetic surgery conjecture says that two different slopes on a non-trivial knot of the
3-sphere never give manifolds with an orientation-preserving homeomorphism.  Here the conjecture is
proved for all but two pairs of slopes on each knot: the pair `2`, `-2` and one pair `1 / n`,
`-1 / n`, where `n` depends on the knot alone.

For the slopes `1 / n` and `-1 / n` the degrees of the two cones balance, and so
`2 * n * ∑ s ^ 2 * r s = ∑ r s`, where `r s + 1` is the dimension of the hook at height `s`
of the knot complex.  As some `r s` is not zero, the equation determines `n`.

## Main results

* `FurtherProofs.exists_pairCones`: the cones of two homeomorphic surgeries, for every diagram.
* `FurtherProofs.two_mul_sum_sq_eq`: the equation for `n`.
* `FurtherProofs.HasReciprocalEquation.eq`: it has at most one solution.
* `FurtherProofs.exists_forall_slopes_eq_of_homeomorphPreserves`: the exceptions.
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis FarFloer.Cosmetic Finset
open scoped Manifold ContDiff Polynomial
open Metric (sphere)
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.HeegaardFloer FurtherProofs.RationalSurgery.KnotFloer

namespace FurtherProofs

section Arithmetic

variable {q : ℕ} {σ : ℤ → ℤ} (hσ₀ : ∀ N : ℤ, 0 ≤ N → N < (1 : ℕ) → σ N = 0)
  (hσ : ∀ N : ℤ, σ (N + (1 : ℕ)) = σ N + 2 * (N / q)) (hq : 0 < q)

include hσ hq in
/-- Along one block the shift of a reciprocal slope is affine. -/
theorem shift_one_block (s : ℤ) {i : ℕ} (hi : i ≤ q) : σ (s * q + i) = σ (s * q) + 2 * s * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := hσ (s * q + i)
    rw [ih (by omega), show (s * q + i : ℤ) / q = s by
      rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]] at h
    rw [show s * (q : ℤ) + ((i + 1 : ℕ) : ℤ) = s * q + i + (1 : ℕ) by push_cast; ring, h]
    push_cast
    ring

include hσ₀ hσ hq in
/-- The shift of a reciprocal slope at the start of a block. -/
theorem shift_one_start (s : ℤ) : σ (s * q) = q * s * (s - 1) := by
  have hstep : ∀ s : ℤ, σ ((s + 1) * q) = σ (s * q) + 2 * s * q := fun s => by
    rw [← shift_one_block hσ hq s le_rfl]
    congr 1
    ring
  induction s using Int.induction_on with
  | zero => simpa using hσ₀ 0 le_rfl (by simp)
  | succ i ih => rw [hstep, ih]; ring
  | pred i ih =>
    have h := hstep (-i - 1)
    rw [show (-(i : ℤ) - 1 + 1) = -i by ring, ih] at h
    linarith

include hσ₀ hσ hq in
/-- **The weight of a block** for a reciprocal slope. -/
theorem sum_blockLabels_one (s : ℤ) :
    ∑ N ∈ blockLabels 1 q (fun _ => True) s, (2 * σ N + 2 * (N / q) - 1) =
      2 * (q : ℤ) ^ 2 * s ^ 2 - q := by
  have h : ∀ i ∈ range q, 2 * σ (s * q + i) + 2 * ((s * q + i) / q) - 1 =
      2 * (q * s * (s - 1)) + 2 * s - 1 + 4 * s * i := fun i hi => by
    have hi := mem_range.1 hi
    rw [shift_one_block hσ hq s hi.le, shift_one_start hσ₀ hσ hq, Int.add_comm (s * q),
      Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring
  have hg : ∀ n : ℕ, 2 * ∑ i ∈ range n, (i : ℤ) = n * (n - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [show blockLabels 1 q (fun _ => True) s = Ico (s * q : ℤ) ((s + 1) * q) by
      ext; simp [blockLabels], Int.Ico_eq_finset_map, sum_map,
    show ((s + 1) * q - s * q : ℤ).toNat = q by rw [add_mul]; simp]
  refine (sum_congr rfl h).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  linear_combination 2 * s * hg q

end Arithmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T T' : Knot.Tube K}

/-- **The cones of two homeomorphic surgeries.**  For every diagram of the knot the cones of the
classes of the two surgeries correspond, for the knot complexes of a generic path. -/
theorem exists_pairCones (hT : T.IsZeroFramed) {p p' q q' : ℤ} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') {N N' : BordismB.ClosedOrientedManifold 3}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) N.orientation)
    (hN' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') N'.orientation)
    (hd : N.orientation.Diffeomorphic N'.orientation) :
    ∃ π : Fin p.natAbs ≃ Fin p'.natAbs, ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3))
      (z₀ : D₀.Surface), 0 < D₀.genus → IsSecondBasepoint K D₀ z₀ →
      SurgeryFormula.HoldsForKnotComplex K D₀ z₀ fun C =>
        ∃ hC : HasFlipEquivalence C, ∀ i : Fin p.natAbs, HasRelativelyGradedEquiv (R := ZMod 2)
          (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1)
          (coneHomologyDegree C hC (fun k => ((π i : ℤ) + p' * k) / q') 1) := by
  have := hN.pathConnectedSpace_of_sphere
  have := hN'.pathConnectedSpace_of_sphere
  obtain ⟨-, t, ht, hcone⟩ := exists_bijective_rationalSurgery_proved K T hT p q hp hq
    (Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_slope hN)) N.carrier N.orientation hN
  obtain ⟨-, t', ht', hcone'⟩ := exists_bijective_rationalSurgery_proved K T hT p' q' hp' hq'
    (Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_slope hN')) N'.carrier N'.orientation hN'
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨f, hf⟩ :=
    exists_equiv_isSpinPlusHomology_invariant (hN'.isRationalHomologySphere hT hp') hd
  refine ⟨(Equiv.ofBijective t ht).trans (f.trans (Equiv.ofBijective t' ht').symm),
    fun D₀ z₀ hg hK₀ => SurgeryFormula.holdsForGenericPath_mono
      (FlavourLevels.holdsForGenericPath_and D₀ (hcone D₀ z₀ hg hK₀) (hcone' D₀ z₀ hg hK₀))
      fun J hJ => ⟨hJ.1.1, fun C hC => ?_⟩⟩
  obtain ⟨hflip, -, h⟩ := hJ.1.2 C hC
  obtain ⟨_, -, h'⟩ := hJ.2.2 C hC
  refine ⟨hflip, fun i => hf (t i) _ _ _ _ (h i) ?_⟩
  have h'' := h' ((Equiv.ofBijective t' ht').symm (f (t i)))
  rwa [show t' ((Equiv.ofBijective t' ht').symm (f (t i))) = f (t i) from
    (Equiv.ofBijective t' ht').apply_symm_apply _] at h''

/-- **The equation of a reciprocal pair.**  If the surgeries `1 / q` and `-1 / q` are related by an
orientation-preserving homeomorphism, the dimensions of the hooks of the knot complex determine
`q`. -/
theorem two_mul_sum_sq_eq {G : Type} {C : KnotComplex G} (hC : HasFlipEquivalence C)
    (hcol : SurgeryFormula.HasSphereColumn C) (h0 : PlusCone.eulerMoment C 0 = 1)
    (h1 : PlusCone.eulerMoment C 1 = 0) (h2 : PlusCone.eulerMoment C 2 = 0) {q : ℕ} (hq : 1 ≤ q)
    (π : Fin 1 ≃ Fin 1)
    (hequiv : ∀ i : Fin 1, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + (1 : ℕ) * n) / q) 1)
      (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -((1 : ℕ) : ℤ) * n) / q) 1)) :
    ∃ B : ℤ, (∀ s, B ≤ |s| → Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1) ∧
      ∀ B' : ℤ, B ≤ B' → 2 * (q : ℤ) * ∑ s ∈ Ioo (-B') B',
          ((Module.finrank (ZMod 2) (HatCone.hatSpace C s) : ℤ) - 1) * s ^ 2 =
        ∑ s ∈ Ioo (-B') B', ((Module.finrank (ZMod 2) (HatCone.hatSpace C s) : ℤ) - 1) := by
  obtain ⟨R, B, hB, hcard, hW, hE⟩ := exists_classEquations hC hcol h0 h1 h2 le_rfl hq π hequiv
  refine ⟨B, fun s hs => by rw [← hcard s, hB s hs]; rfl, fun B' hB' => ?_⟩
  have h := weighted_moment_eq_zero_of_subset (S := Ioo (-B') B')
    (fun N h => not_not.1 (mt (hW N) h)) hE
    (fun s hs => mem_Ioo.2 (abs_lt.1 (lt_of_lt_of_le (not_le.1 (mt (hB s) hs)) hB')))
    one_pos (by omega) (fun _ => True) fun _ => Iff.rfl
  rw [sum_congr rfl fun s _ => by rw [sum_blockLabels_one (fun N => labelShift_eq_zero)
    (labelShift_add one_pos) (by omega) s]] at h
  have hr : ∀ s, (Module.finrank (ZMod 2) (HatCone.hatSpace C s) : ℤ) - 1 =
      Multiset.card (R s) := fun s => by rw [← hcard s]; push_cast; ring
  simp only [hr]
  refine mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) (sub_eq_zero.1 (Eq.trans ?_ h))
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- **The equation of the slopes `1 / q` and `-1 / q`**: for the knot complexes of every diagram of
the knot, `2 * q * ∑ s ^ 2 * r s = ∑ r s`, where `r s + 1` is the dimension of the hook at height
`s`, and the second moment of the complex vanishes. -/
def HasReciprocalEquation (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (q : ℕ) : Prop :=
  ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
    IsSecondBasepoint K D₀ z₀ → SurgeryFormula.HoldsForKnotComplex K D₀ z₀ fun C =>
      (GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∧
        SurgeryFormula.HasSphereColumn C ∧ PlusCone.eulerMoment C 2 = 0) ∧
      ∃ B : ℤ, (∀ s, B ≤ |s| → Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1) ∧
        ∀ B' : ℤ, B ≤ B' → 2 * (q : ℤ) * ∑ s ∈ Ioo (-B') B',
            ((Module.finrank (ZMod 2) (HatCone.hatSpace C s) : ℤ) - 1) * s ^ 2 =
          ∑ s ∈ Ioo (-B') B', ((Module.finrank (ZMod 2) (HatCone.hatSpace C s) : ℤ) - 1)

/-- If the surgeries `1 / q` and `-1 / q` on a knot are related by an orientation-preserving
homeomorphism, the equation holds. -/
theorem hasReciprocalEquation_of_homeomorphPreserves (hT : T.IsZeroFramed) {q : ℕ} (hq : 1 ≤ q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => (q : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => -(q : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : HasReciprocalEquation K q := by
  obtain ⟨N, N', hN, hN', hd⟩ := exists_closed_models hM hM' he
  obtain ⟨π, hπ⟩ := exists_pairCones hT one_ne_zero (p' := -1) (by decide) (by omega) (by omega) hN
    (hN'.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩) hd
  obtain ⟨_, _, _, _, hknot⟩ := SurgeryFormula.exists_knotComplex_invariant
    hatComplex_equivalent_tensor_vPower_proved exists_minusComplex_invariant_proved K
  refine fun D₀ z₀ hg hK₀ => SurgeryFormula.holdsForGenericPath_mono
    (FlavourLevels.holdsForGenericPath_and D₀ (hπ D₀ z₀ hg hK₀)
      (hknot K (.of_eq rfl) D₀ z₀ hg hK₀)) fun J hJ => ⟨hJ.1.1, fun C hC => ?_⟩
  obtain ⟨hflip, hequiv⟩ := hJ.1.2 C hC
  obtain ⟨-, hcolumn, hcol, -⟩ := hJ.2.2 C hC
  obtain ⟨h0, h1, Δ, hΔ, h2⟩ := PlusCone.eulerMoment_of_isKnotComplex hC
  rw [gamma_eq_zero hM hM' hT one_ne_zero (by omega) he hΔ, Int.cast_eq_zero] at h2
  exact ⟨⟨hcolumn, hcol, h2⟩, two_mul_sum_sq_eq hflip hcol h0 h1 h2 hq π hequiv⟩

/-- **The knot determines the denominator.**  On a non-trivial knot the equation holds for at most
one number. -/
theorem HasReciprocalEquation.eq (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {a b : ℕ}
    (ha : HasReciprocalEquation K a) (hb : HasReciprocalEquation K b) : a = b := by
  obtain ⟨D₀, z₀, hg, hK₀⟩ := SurgeryFormula.exists_isSecondBasepoint K
  obtain ⟨J, ⟨⟨C, hC⟩, hJ⟩, -, hJ'⟩ :=
    FlavourLevels.exists_path_and D₀ (ha D₀ z₀ hg hK₀) (hb D₀ z₀ hg hK₀)
  obtain ⟨⟨hmodel, hcol, h2⟩, B, hB, hsum⟩ := hJ C hC
  obtain ⟨-, B', -, hsum'⟩ := hJ' C hC
  have hpos : ∀ s, (0 : ℤ) ≤ (Module.finrank (ZMod 2) (HatCone.hatSpace C s) : ℤ) - 1 :=
    fun s => by
      have := HatCone.one_le_finrank hcol s
      omega
  obtain ⟨s, hs⟩ : ∃ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) ≠ 1 :=
    not_forall.1 fun h => hK (DehnSurgery.isotopicB_unknot_of_finrank_hatSpace_eq_one hmodel h2 h)
  have h := hsum (max B B') (le_max_left _ _)
  have h' := hsum' (max B B') (le_max_right _ _)
  have hmem : s ∈ Ioo (-max B B') (max B B') :=
    mem_Ioo.2 (abs_lt.1 ((not_le.1 (mt (hB s) hs)).trans_le (le_max_left _ _)))
  have hlt : 0 < ∑ s ∈ Ioo (-max B B') (max B B'),
      ((Module.finrank (ZMod 2) (HatCone.hatSpace C s) : ℤ) - 1) :=
    sum_pos' (fun s _ => hpos s) ⟨s, hmem, lt_of_le_of_ne (hpos s) (by omega)⟩
  rw [← h] at h' hlt
  have := mul_right_cancel₀ (right_ne_zero_of_mul hlt.ne') h'
  omega

/-- A surgery whose slope is the number `1 / c` is the surgery with the coefficients `1` and `c`. -/
theorem isOrientedDehnSurgery_one_of_div_eq {p q c : ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM) (hq : q ≠ 0) (hc : c ≠ 0) (h : (p : ℚ) / q = 1 / (c : ℚ)) :
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => c) oM := by
  rw [div_eq_div_iff (Int.cast_ne_zero.2 hq) (Int.cast_ne_zero.2 hc), one_mul] at h
  have h' : p * c = q := by exact_mod_cast h
  rcases Int.isUnit_iff.1 ((isCoprime_slope hM).isUnit_of_dvd' dvd_rfl ⟨c, h'.symm⟩) with rfl | rfl
  · rwa [← h', one_mul] at hM
  · exact hM.neg_coefficients fun _ => Or.inr ⟨rfl, by omega⟩

universe u v

/-- **At most two pairs of purely cosmetic slopes.**  For every non-trivial knot `K` of the
3-sphere there is a positive integer `n` such that two different slopes on `K` whose surgeries are
related by an orientation-preserving homeomorphism are `2` and `-2`, or `1 / n` and `-1 / n`.  In
other words, the purely cosmetic surgery conjecture holds on `K` for all other pairs of slopes. -/
theorem exists_forall_slopes_eq_of_homeomorphPreserves
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) :
    ∃ n : ℕ, 0 < n ∧ ∀ (T : Knot.Tube K), T.IsZeroFramed → ∀ p q p' q' : ℤ, p * q' ≠ p' * q →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
        (M' : Type v) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
        [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M'),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
          (fun _ => q) oM →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
          (fun _ => q') oM' →
        (∃ h : M ≃ₜ M', oM.HomeomorphPreserves oM' h) →
        q ≠ 0 ∧ q' ≠ 0 ∧ (({(p : ℚ) / q, (p' : ℚ) / q'} : Set ℚ) = {2, -2} ∨
          ({(p : ℚ) / q, (p' : ℚ) / q'} : Set ℚ) = {1 / (n : ℚ), -(1 / (n : ℚ))}) := by
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → HasReciprocalEquation K m → m = n := by
    by_cases h : ∃ n : ℕ, 0 < n ∧ HasReciprocalEquation K n
    · obtain ⟨n, hn, h⟩ := h
      exact ⟨n, hn, fun m _ hm => hm.eq hK h⟩
    · exact ⟨1, one_pos, fun m hm hm' => absurd ⟨m, hm, hm'⟩ h⟩
  refine ⟨n, hn, fun T hT p q p' q' hne M _ _ _ oM M' _ _ _ oM' hM hM' ⟨e, he⟩ => ?_⟩
  obtain ⟨hq, hq', h⟩ := DehnSurgery.slopes_eq_two_or_reciprocal_of_purelyCosmetic_proved K hK T hT
    p q p' q' hne oM hM oM' hM' ⟨e, he⟩
  refine ⟨hq, hq', h.imp_right fun ⟨m, hm, hset⟩ => ?_⟩
  obtain ⟨c, hc, h₁, h₂⟩ : ∃ c : ℤ, c ≠ 0 ∧ (p : ℚ) / q = 1 / (c : ℚ) ∧
      (p' : ℚ) / q' = 1 / ((-c : ℤ) : ℚ) := by
    rcases Set.pair_eq_pair_iff.1 hset with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨m, hm, h₁, by rw [h₂, Int.cast_neg, div_neg]⟩
    · exact ⟨-m, neg_ne_zero.2 hm, by rw [h₁, Int.cast_neg, div_neg], by rw [h₂, neg_neg]⟩
  have hM₁ := isOrientedDehnSurgery_one_of_div_eq hM hq hc h₁
  have hM₂ := isOrientedDehnSurgery_one_of_div_eq hM' hq' (neg_ne_zero.2 hc) h₂
  rw [h₁, h₂, Int.cast_neg, div_neg]
  obtain ⟨a, rfl | rfl⟩ := c.eq_nat_or_neg
  · obtain rfl := hn' a (by omega)
      (hasReciprocalEquation_of_homeomorphPreserves hT (by omega) hM₁ hM₂ he)
    simp
  · obtain rfl := hn' a (by omega) (hasReciprocalEquation_of_homeomorphPreserves hT (by omega)
      (by rwa [neg_neg] at hM₂) hM₁
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint))
    rw [Int.cast_neg, div_neg, neg_neg, Set.pair_comm]
    simp

end FurtherProofs

end
