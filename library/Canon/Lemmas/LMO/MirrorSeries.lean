import Canon.LMO.Universal
import Canon.Knot.Standard
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Kontsevich.Amphicheiral
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.FramedLift
import Canon.Lemmas.LMO.Iota
import Canon.Lemmas.LMO.OmegaSeries
import Canon.Lemmas.LMO.PairClosure
import Canon.Lemmas.LMO.UnknotSeries
import Canon.Lemmas.LMO.UnknotUnit
import Canon.Lemmas.FurtherNotions.ModifiedIntegral

/-!
# The series `Ω` of a mirror image

The Kontsevich integral of a mirror image is the integral with its terms of odd degree negated.
Carried through `ι_n` this becomes the change of sign of the trivalent graphs of odd degree, so
that for a surgery presentation of a rational homology sphere the mirror image with the opposite
framings, a presentation of the manifold with the opposite orientation, has the series with the
terms of odd degree negated (Proposition 5.2 of Le, Murakami and Ohtsuki).

## Main results

* `LMO.modifiedIntegral_mirror_apply`: the modified integral of a mirror image.
* `LMO.omega_mirror`: `Ω_n` of a mirror image.
* `LMO.component_omegaSeries_mirror`: the series of a mirror image.
* `LMO.isSurgery_mirror`: what the mirror image presents.
-/

open scoped Manifold
open Metric

noncomputable section

namespace ChordDiagram.Space.Completed

variable {R : Type*} [CommRing R] {k : ℕ}

/-- A completed sum with the terms of odd degree negated. -/
def negOdd (x : Space.Completed R k) : Space.Completed R k :=
  fun d => ⟨(-1 : R) ^ d • (x d : Space R k), Submodule.smul_mem _ _ (x d).2⟩

/-- The term of degree `d` after negating the terms of odd degree. -/
theorem negOdd_apply (x : Space.Completed R k) (d : ℕ) :
    (negOdd x d : Space R k) = (-1 : R) ^ d • (x d : Space R k) :=
  rfl

/-- Negating the terms of odd degree commutes with the connected sum. -/
theorem negOdd_connectedSum (i : Fin k) (a : Space.Completed R 1) (x : Space.Completed R k) :
    negOdd (connectedSum i a x) = connectedSum i (negOdd a) (negOdd x) := by
  funext d
  apply Subtype.ext
  rw [negOdd_apply, connectedSum_apply, connectedSum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [negOdd_apply, negOdd_apply, LinearMap.map_smul₂, map_smul, smul_smul, ← pow_add, hp]

/-- Negating the terms of odd degree is multiplicative on series on one circle. -/
theorem negOdd_mul (x y : Space.Completed R 1) : negOdd (x * y) = negOdd x * negOdd y := by
  funext d
  apply Subtype.ext
  rw [negOdd_apply, mul_apply, mul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [negOdd_apply, negOdd_apply, smul_mul_smul_comm, ← pow_add, hp]

/-- The unit has no term of odd degree. -/
theorem negOdd_one : negOdd (1 : Space.Completed R 1) = 1 := by
  funext d
  apply Subtype.ext
  rw [negOdd_apply, one_apply]
  split_ifs with h
  · rw [h, pow_zero, one_smul]
  · rw [smul_zero]

/-- Negating the terms of odd degree commutes with powers. -/
theorem negOdd_pow (x : Space.Completed R 1) (m : ℕ) : negOdd (x ^ m) = negOdd x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, negOdd_one]
  | succ m ih => rw [pow_succ, pow_succ, negOdd_mul, ih]

/-- Negating the terms of odd degree commutes with the inverse of an invertible series. -/
theorem negOdd_inverse {x : Space.Completed R 1} (hx : IsUnit x) :
    negOdd (Ring.inverse x) = Ring.inverse (negOdd x) := by
  have h1 : negOdd x * negOdd (Ring.inverse x) = 1 := by
    rw [← negOdd_mul, Ring.mul_inverse_cancel x hx, negOdd_one]
  have hu : IsUnit (negOdd x) := IsUnit.of_mul_eq_one _ h1
  calc negOdd (Ring.inverse x)
      = Ring.inverse (negOdd x) * negOdd x * negOdd (Ring.inverse x) := by
        rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (negOdd x) := by rw [mul_assoc, h1, mul_one]

/-- Negating the terms of odd degree commutes with connected sums along a list of circles. -/
theorem negOdd_foldr_connectedSum (a : Fin k → Space.Completed R 1) (x : Space.Completed R k)
    (l : List (Fin k)) :
    negOdd (l.foldr (fun i y => connectedSum i (a i) y) x) =
      l.foldr (fun i y => connectedSum i (negOdd (a i)) y) (negOdd x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, negOdd_connectedSum, ih]

end ChordDiagram.Space.Completed

namespace Kontsevich

open ChordDiagram

/-- The framing series with the terms of odd degree negated is that of the opposite exponent. -/
theorem negOdd_expTheta (z : ℂ) :
    Space.Completed.negOdd (framedIntegral.expTheta z) = framedIntegral.expTheta (-z) := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.negOdd_apply]
  change (-1 : ℂ) ^ d • ((z ^ d / (d.factorial : ℂ)) •
    Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d) = ((-z) ^ d / (d.factorial : ℂ)) • _
  rw [smul_smul, neg_pow z, mul_div_assoc]

/-- The lift to framed chord diagrams of the integral of a mirror image. -/
theorem toFramed_integral_mirror {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    framedIntegral.toFramed (integral L.mirror) =
      Space.Completed.negOdd (framedIntegral.toFramed (integral L)) := by
  funext d
  apply Subtype.ext
  change unframedSection ℂ n (integral L.mirror d : ReducedSpace ℂ n) =
    (-1 : ℂ) ^ d • unframedSection ℂ n (integral L d : ReducedSpace ℂ n)
  rw [integral_mirror_apply, map_smul]

/-- The framed integral of the hump with framing zero has no term of odd degree. -/
theorem negOdd_framedIntegral_hump :
    Space.Completed.negOdd (framedIntegral hump 0) = framedIntegral hump 0 := by
  rw [framedIntegral_hump_zero_eq_toFramed, ← toFramed_integral_mirror, integral_mirror,
    degreeSign_integral_hump]

/-- The framed integral of the mirror image with the opposite framings. -/
theorem framedIntegral_mirror {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) :
    framedIntegral L.mirror (fun i => -w i) = Space.Completed.negOdd (framedIntegral L w) := by
  unfold framedIntegral
  rw [Space.Completed.negOdd_foldr_connectedSum, toFramed_integral_mirror]
  simp only [negOdd_expTheta, Int.cast_neg, neg_div]

/-- The final framed integral of the mirror image with the opposite framings. -/
theorem finalFramedIntegral_mirror {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) :
    finalFramedIntegral L.mirror (fun i => -w i) =
      Space.Completed.negOdd (finalFramedIntegral L w) := by
  have hm : ∀ i, finalIntegral.numMaxima L.mirror i = finalIntegral.numMaxima L i := fun i => by
    unfold finalIntegral.numMaxima
    rw [numCritical_mirror]
  unfold finalFramedIntegral
  rw [Space.Completed.negOdd_foldr_connectedSum, framedIntegral_mirror]
  simp only [hm, Space.Completed.negOdd_pow,
    Space.Completed.negOdd_inverse isUnit_framedIntegral_hump, negOdd_framedIntegral_hump]

end Kontsevich

namespace LMO

open Jacobi

/-- The mirror image of a framed link, with the opposite framings. -/
def mirrorFramed {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k :=
  ⟨L.toLink.mirror, fun i => -L.framing i⟩

/-- The modified integral of a mirror image: the terms of odd degree are negated. -/
theorem modifiedIntegral_mirror {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    modifiedIntegral (mirrorFramed L) =
      ChordDiagram.Space.Completed.negOdd (modifiedIntegral L) := by
  obtain ⟨D, hD, hm⟩ := L.toLink.exists_isotopic_isMorse
  rw [FurtherNotions.ModifiedIntegral.eq_foldr (L := mirrorFramed L) hD.mirror
      ((Knot.Link.isMorse_mirror D).2 hm), FurtherNotions.ModifiedIntegral.eq_foldr hD hm,
    ChordDiagram.Space.Completed.negOdd_foldr_connectedSum]
  have hν : ChordDiagram.Space.Completed.negOdd modifiedIntegral.nu = modifiedIntegral.nu := by
    unfold modifiedIntegral.nu
    rw [ChordDiagram.Space.Completed.negOdd_inverse Kontsevich.isUnit_framedIntegral_hump,
      Kontsevich.negOdd_framedIntegral_hump]
  simp only [hν]
  rw [show Kontsevich.finalFramedIntegral D.mirror (mirrorFramed L).framing =
      ChordDiagram.Space.Completed.negOdd (Kontsevich.finalFramedIntegral D L.framing) from
    Kontsevich.finalFramedIntegral_mirror D L.framing]

/-- Graphs with `j` vertices multiplied by `i ^ j`: on the graphs of degree `d` the sign
`(-1) ^ d`. -/
def degreeTwist : Space ℂ Empty →ₗ[ℂ] Space ℂ Empty :=
  Space.lift (fun n D => Complex.I ^ n • Space.of ℂ n D)
    (fun n D e => by rw [Space.of_relabel])
    (fun n D v i j hij => by rw [Space.of_swap_slots _ D v hij, smul_neg])
    (fun n D v w hvw h => by rw [Space.of_ihx _ D hvw h, smul_add])

/-- The twist of a graph. -/
theorem degreeTwist_of (n : ℕ) (D : Diagram (Fin n) Empty) :
    degreeTwist (Space.of ℂ n D) = Complex.I ^ n • Space.of ℂ n D :=
  Space.lift_of _ _ _ _ n D

/-- On a part with `j` vertices the twist is the multiplication by `i ^ j`. -/
theorem degreeTwist_of_mem {j : ℕ} {x : Space ℂ Empty} (hx : x ∈ Space.trivalentPart ℂ Empty j) :
    degreeTwist x = Complex.I ^ j • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [degreeTwist_of]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

/-- The twist respects the disjoint union. -/
theorem degreeTwist_mul (x y : Space ℂ Empty) :
    degreeTwist (x * y) = degreeTwist x * degreeTwist y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | hsmul r x hx => simp only [smul_mul_assoc, map_smul, hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | hsmul r y hy => simp only [mul_smul_comm, map_smul, hy]
    | hof m E =>
      rw [degreeTwist_of, degreeTwist_of, smul_mul_smul_comm, ← pow_add]
      exact degreeTwist_of_mem (Space.mul_mem_trivalentPart ℂ
        (Space.of_mem_trivalentPart ℂ n D) (Space.of_mem_trivalentPart ℂ m E))

/-- The twist commutes with the projection to a part. -/
theorem vertexProj_degreeTwist (j : ℕ) (x : Space ℂ Empty) :
    Space.vertexProj ℂ Empty j (degreeTwist x) =
      Complex.I ^ j • Space.vertexProj ℂ Empty j x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul r x hx => simp only [map_smul, hx, smul_comm r]
  | hof n D =>
    rw [degreeTwist_of, map_smul, Space.vertexProj_of]
    split_ifs with h
    · subst h
      rfl
    · rw [smul_zero, smul_zero]

/-- The twist as a map of algebras. -/
def degreeTwistHom : Space ℂ Empty →+* Space ℂ Empty where
  toFun := degreeTwist
  map_one' := by
    rw [degreeTwist_of_mem (Space.one_mem_trivalentPart ℂ), pow_zero, one_smul]
  map_mul' := degreeTwist_mul
  map_zero' := map_zero _
  map_add' := map_add _

/-- The twist of the truncated algebra `A(∅)/D_{>n}`: the graphs of odd degree are negated. -/
def truncatedTwist (n : ℕ) : Space.Truncated ℂ n →+* Space.Truncated ℂ n :=
  Ideal.Quotient.lift (Space.degreeGT ℂ n)
    ((Space.Truncated.mk ℂ n).toRingHom.comp degreeTwistHom) fun x hx => by
      have h : Space.Truncated.mk ℂ n x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      refine (Space.Truncated.mk_eq_zero_iff ℂ n _).2 fun j hj => ?_
      change Space.vertexProj ℂ Empty j (degreeTwist x) = 0
      rw [vertexProj_degreeTwist, (Space.Truncated.mk_eq_zero_iff ℂ n x).1 h j hj, smul_zero]

/-- The twist of a class. -/
theorem truncatedTwist_mk (n : ℕ) (x : Space ℂ Empty) :
    truncatedTwist n (Space.Truncated.mk ℂ n x) = Space.Truncated.mk ℂ n (degreeTwist x) :=
  rfl

/-- The twist is linear. -/
theorem truncatedTwist_smul (n : ℕ) (c : ℂ) (y : Space.Truncated ℂ n) :
    truncatedTwist n (c • y) = c • truncatedTwist n y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  change truncatedTwist n (c • Space.Truncated.mk ℂ n x) =
    c • truncatedTwist n (Space.Truncated.mk ℂ n x)
  rw [← map_smul, truncatedTwist_mk, truncatedTwist_mk, map_smul, map_smul]

/-- The class of `ι_n` of a series with the terms of odd degree negated. -/
theorem iotaClass_negOdd (n : ℕ) {k : ℕ} (z : ChordDiagram.Space.Completed ℂ k) :
    omega.iotaClass ℂ n (ChordDiagram.Space.Completed.negOdd z) =
      (-1 : ℂ) ^ (n * k) • truncatedTwist n (omega.iotaClass ℂ n z) := by
  unfold omega.iotaClass
  rw [truncatedTwist_mk, ← map_smul, map_sum degreeTwist, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  rw [ChordDiagram.Space.Completed.negOdd_apply, map_smul]
  rcases lt_or_ge d (n * k) with hd | hd
  · unfold iota
    rw [iota_eq_zero_of_mem_degree_lt ℂ _ n k hd (z d).2, smul_zero, map_zero, smul_zero]
  · unfold iota
    rw [degreeTwist_of_mem (iota_mem_trivalentPart ℂ _ n k (z d).2), smul_smul]
    congr 1
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 * (n * k + e) - 2 * n * k = 2 * e by rw [mul_assoc]; omega,
      pow_mul Complex.I 2 e, Complex.I_sq, pow_add]

/-- The class of the unknot with the opposite framing. -/
theorem iotaClass_unknot_neg (n : ℕ) (ε : ℤ) :
    omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-ε))) =
      (-1 : ℂ) ^ n • truncatedTwist n (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε))) := by
  have h : modifiedIntegral (mirrorFramed (omega.unknot ε)) =
      modifiedIntegral (omega.unknot (-ε)) :=
    modifiedIntegral_knot_eq_of_isotopic
      ((Knot.Link.isMorse_mirror Kontsevich.hump).2 Kontsevich.Invariance.isMorse_hump)
      (isMorse_omega_unknot (-ε)) Kontsevich.mirror_hump_isotopic_hump rfl
  rw [← h, modifiedIntegral_mirror, iotaClass_negOdd, mul_one]

/-- The inverse class of the unknot with the opposite framing. -/
theorem inverse_iotaClass_unknot_neg (n : ℕ) {ε : ℤ} (hε : ε ≠ 0) :
    Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-ε)))) =
      (-1 : ℂ) ^ n • truncatedTwist n
        (Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε)))) := by
  have hu' : IsUnit (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-ε)))) :=
    isUnit_iotaClass_unknot n (neg_ne_zero.2 hε)
  have h1 : omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-ε))) *
      ((-1 : ℂ) ^ n • truncatedTwist n
        (Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε))))) = 1 := by
    rw [iotaClass_unknot_neg, smul_mul_smul_comm, ← map_mul,
      Ring.mul_inverse_cancel _ (isUnit_iotaClass_unknot n hε), map_one, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
  calc Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-ε))))
      = Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-ε)))) * 1 :=
        (mul_one _).symm
    _ = _ := by rw [← h1, ← mul_assoc, Ring.inverse_mul_cancel _ hu', one_mul]

/-- The linking matrix of a mirror image is the opposite one. -/
theorem linkingMatrix_mirror {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ((mirrorFramed L).toSphere.toLink.linkingMatrix (mirrorFramed L).framing).map
        (Int.cast : ℤ → ℝ) =
      -(L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [Matrix.neg_apply, Matrix.map_apply, Matrix.map_apply, ← Int.cast_neg]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self]
    rfl
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij, Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
    change (L.toLink.mirror.toSphere.sphereLinkingNumber i j) =
      -(L.toLink.toSphere.sphereLinkingNumber i j)
    rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.sphereLinkingNumber_toSphere,
      Knot.Link.linkingNumber_mirror]

/-- `Ω_n` of the mirror image of a link with nondegenerate linking matrix. -/
theorem omega_mirror (n : ℕ) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) :
    omega n (mirrorFramed L) = truncatedTwist n (omega n L) := by
  set A := (L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ) with hA
  have hAh : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [hA, Matrix.map_apply, Matrix.map_apply,
      (L.toSphere.toLink.linkingMatrix_isSymm L.framing).apply i j]
    simp
  have hAdet : A.det ≠ 0 := by
    rw [hA, ← Int.cast_det]
    exact Int.cast_ne_zero.2 hdet
  have hsum : A.posInertia + A.negInertia = k :=
    (Matrix.posInertia_add_negInertia_eq_card_of_det_ne_zero hAh hAdet).trans (Fintype.card_fin k)
  have hpos := inverse_iotaClass_unknot_neg n (ε := -1) (by norm_num)
  rw [neg_neg] at hpos
  have hneg := inverse_iotaClass_unknot_neg n (ε := 1) one_ne_zero
  unfold omega
  rw [linkingMatrix_mirror, ← Matrix.negInertia_eq_posInertia_neg,
    ← Matrix.posInertia_eq_negInertia_neg, modifiedIntegral_mirror, iotaClass_negOdd, ← hA,
    map_mul, map_mul, map_pow, map_pow]
  generalize Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1))) = P at hpos hneg ⊢
  generalize Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1)))) = Q at hpos hneg ⊢
  rw [show P ^ A.negInertia * Q ^ A.posInertia =
      ((-1 : ℂ) ^ n • truncatedTwist n Q) ^ A.negInertia *
        ((-1 : ℂ) ^ n • truncatedTwist n P) ^ A.posInertia by rw [← hpos, ← hneg],
    smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm]
  have hs : ((-1 : ℂ) ^ n) ^ A.negInertia * ((-1 : ℂ) ^ n) ^ A.posInertia *
      (-1 : ℂ) ^ (n * k) = 1 := by
    rw [← pow_add, add_comm, hsum, ← pow_mul, ← pow_add]
    exact Even.neg_one_pow ⟨n * k, rfl⟩
  rw [hs, one_smul]
  ring

/-- Surgery on the mirror image with the opposite framings gives the opposite orientation. -/
theorem isSurgery_mirror {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) 1 N] {o : Manifold.Orientation (𝓡 3) N}
    (h : Kirby.IsSurgery L.toSphere N o) :
    Kirby.IsSurgery (mirrorFramed L).toSphere N (-o) := by
  have h' := h.mapDiffeo_of_reverses Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses
  have he : L.toLink.toSphere.mapDiffeo Braid.reflectDiffeomorph = L.toLink.mirror.toSphere :=
    (Braid.mirror_toSphere_eq_mapDiffeo L.toLink).symm
  change Kirby.IsSurgery ⟨L.toLink.mirror.toSphere, fun i => -L.framing i⟩ N (-o)
  rw [← he]
  exact h'

/-- The series of the mirror image of a presentation with nondegenerate linking matrix: the terms
of odd degree are negated. -/
theorem component_omegaSeries_mirror (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hL' : (mirrorFramed L).toLink.IsMorse)
    (hM' : Kirby.IsSurgery (mirrorFramed L).toSphere M.carrier (-M.orientation)) (n : ℕ) :
    GradedCompletion.component (Space.degreePart ℂ) n
        (omegaSeries ⟨M.carrier, -M.orientation⟩ (mirrorFramed L) hL' hM') =
      (-1 : ℂ) ^ n • GradedCompletion.component (Space.degreePart ℂ) n (omegaSeries M L hL hM) := by
  rw [component_omegaSeries, component_omegaSeries]
  split_ifs with hn
  · rw [hn, pow_zero, one_smul]
  · rw [omega_mirror n L hdet]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (omega n L)
    replace hx : Space.Truncated.mk ℂ n x = omega n L := hx
    rw [← hx, truncatedTwist_mk, omegaSeries.topPart_mk, omegaSeries.topPart_mk,
      vertexProj_degreeTwist, pow_mul, Complex.I_sq]

end LMO

end
