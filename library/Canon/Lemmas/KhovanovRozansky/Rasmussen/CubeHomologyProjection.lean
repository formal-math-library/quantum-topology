import Canon.Lemmas.KhovanovRozansky.Rasmussen.QuotientHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CardPart
import Canon.Lemmas.Homology.IteratedSurjection

/-!
# The Koszul factorizations of the cube of resolutions and the cube of quotients

The projection of the cube of resolutions of a braid word onto the cube of quotients commutes
with `d₊ + d₋` and with `d_v`, and its kernel is acyclic for `d₊ + d₋`, piece by piece for the
grading of the Koszul factorizations: the Koszul factorization of a resolution, whose potential
vanishes, is acyclic wherever its contraction `d₊` is. The pieces `krPiece` of the cube of
resolutions project onto the pieces `krQuotPiece` of the cube of quotients.

## Main definitions

* `KhovanovRozansky.Rasmussen.krPieceProj`: the projection of the cube of resolutions onto a
  piece for the grading of the Koszul factorizations.
* `KhovanovRozansky.Rasmussen.dKoszulQuot`, `KhovanovRozansky.Rasmussen.dVertQuot`: the maps
  `d₊ + d₋` and `d_v` of the cube of quotients, as maps of rational vector spaces.
* `KhovanovRozansky.Rasmussen.krQuotPiece`: the pieces of the cube of quotients for the grading
  of the Koszul factorizations.

## Main results

* `KhovanovRozansky.Rasmussen.dKoszulPoly_krPieceProj`: `d₊ + d₋` is homogeneous of degree
  `n + 1`.
* `KhovanovRozansky.Rasmussen.dVertPoly_mem_krPiece`: `d_v` raises the cube degree by one.
* `KhovanovRozansky.Rasmussen.exists_dKoszulPoly_eq_of_proj_eq_zero`,
  `KhovanovRozansky.Rasmussen.exists_mem_krPiece_dKoszulPoly_eq`: the kernel of the projection
  is acyclic for `d₊ + d₋`, and piece by piece.
* `KhovanovRozansky.Rasmussen.map_proj_krPiece`: the pieces of the cube of quotients are the
  images of the pieces of the cube of resolutions.
* `KhovanovRozansky.Rasmussen.nonempty_krHomology_linearEquiv_quot`: the homology
  `H(H(C, d₊ + d₋), d_v*)` of the cube of resolutions is the same homology of the cube of
  quotients.
-/

namespace KhovanovRozansky
namespace Rasmussen

open MvPolynomial MatrixFactorization

section Pieces

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The projection of the cube of resolutions onto its piece of the cube degree `i` and the
degree `j` for the gradings of the Koszul factorizations: at a resolution of cube degree `i`
the homogeneous component of the degree that the piece prescribes, and zero at the other
resolutions. -/
noncomputable def krPieceProj (i j : ℤ) :
    CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ] CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  LinearMap.pi fun ε => LinearMap.pi fun I =>
    if cubeDegree w ε = i then
      (weightedHomogeneousComponent (fun _ : Mark w => (2 : ℤ))
        (j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w ε I)) ∘ₗ
          (coeff w ε I).restrictScalars ℚ
    else 0

/-- The coefficients of the projection onto a piece. -/
theorem krPieceProj_apply (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    krPieceProj n w i j z ε I =
      if cubeDegree w ε = i then
        weightedHomogeneousComponent (fun _ : Mark w => (2 : ℤ))
          (j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w ε I) (z ε I)
      else 0 := by
  unfold krPieceProj
  simp only [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The projection onto a piece takes its values in the piece. -/
theorem krPieceProj_mem_krPiece (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    krPieceProj n w i j z ∈ krPiece n w i j := by
  rw [mem_krPiece_iff]
  intro ε I
  rw [krPieceProj_apply]
  refine ⟨fun h => ?_, fun h => if_neg h⟩
  rw [if_pos h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- The projection onto a piece fixes the piece. -/
theorem krPieceProj_of_mem {i j : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ krPiece n w i j) : krPieceProj n w i j z = z := by
  rw [mem_krPiece_iff] at hz
  funext ε I
  rw [krPieceProj_apply]
  by_cases h : cubeDegree w ε = i
  · rw [if_pos h]
    exact weightedHomogeneousComponent_eq_self ((hz ε I).1 h)
  · rw [if_neg h, (hz ε I).2 h]

/-- The differential `d₊` carries the projection onto the piece of the degrees `(i, j)` to the
projection onto the piece of the degrees `(i, j + n + 1)`. -/
theorem dPlus_krPieceProj (i j : ℤ) (u : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dPlus n w X (krPieceProj n w i j u) = krPieceProj n w i (j + n + 1) (dPlus n w X u) := by
  funext ε I
  rw [krPieceProj_apply, dPlus_coeff, dPlus_coeff]
  by_cases h : cubeDegree w ε = i
  · rw [if_pos h, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_compl.mp hr
    rw [krPieceProj_apply, if_pos h]
    have hdeg : j + ↑n + 1 + ↑m - ↑n * writhe w + (↑n - 1) * (I.card : ℤ) - qShift w ε I =
        (0 + (2 + wideShift w ε r)) + (j + ↑m - ↑n * writhe w +
          (↑n - 1) * ((insert r I).card : ℤ) - qShift w ε (insert r I)) := by
      rw [qShift_insert w ε I r hr', Finset.card_insert_of_notMem hr']
      push_cast
      ring
    rw [hdeg, weightedHomogeneousComponent_mul_of_hasDegree
      ((hasDegree_koszulSign w r I).mul (hasDegree_rowPair_snd n w ε r))]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [krPieceProj_apply, if_neg h, mul_zero]

/-- The differential `d₋` carries the projection onto the piece of the degrees `(i, j)` to the
projection onto the piece of the degrees `(i, j + n + 1)`. -/
theorem dMinus_krPieceProj (i j : ℤ) (u : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dMinus n w X (krPieceProj n w i j u) = krPieceProj n w i (j + n + 1) (dMinus n w X u) := by
  funext ε I
  rw [krPieceProj_apply, dMinus_coeff, dMinus_coeff]
  by_cases h : cubeDegree w ε = i
  · rw [if_pos h, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [krPieceProj_apply, if_pos h]
    have hcard : ((I.erase r).card : ℤ) = I.card - 1 := by
      rw [Finset.card_erase_of_mem hr, Nat.cast_sub (Finset.card_pos.mpr ⟨r, hr⟩)]
      rfl
    have hdeg : j + ↑n + 1 + ↑m - ↑n * writhe w + (↑n - 1) * (I.card : ℤ) - qShift w ε I =
        (0 + (2 * ↑n - wideShift w ε r)) + (j + ↑m - ↑n * writhe w +
          (↑n - 1) * ((I.erase r).card : ℤ) - qShift w ε (I.erase r)) := by
      rw [qShift_erase w ε I r hr, hcard]
      ring
    rw [hdeg, weightedHomogeneousComponent_mul_of_hasDegree
      ((hasDegree_koszulSign w r I).mul (hasDegree_rowPair_fst n w ε r))]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [krPieceProj_apply, if_neg h, mul_zero]

/-- The sum `d₊ + d₋` carries the projection onto the piece of the degrees `(i, j)` to the
projection onto the piece of the degrees `(i, j + n + 1)`: it is homogeneous of the degree
`n + 1` for the grading of the Koszul factorizations. -/
theorem dKoszulPoly_krPieceProj (i j : ℤ) (u : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dKoszulPoly n w (krPieceProj n w i j u) =
      krPieceProj n w i (j + n + 1) (dKoszulPoly n w u) := by
  change dPlus n w X (krPieceProj n w i j u) + dMinus n w X (krPieceProj n w i j u) =
    krPieceProj n w i (j + n + 1) (dPlus n w X u + dMinus n w X u)
  rw [map_add, dPlus_krPieceProj, dMinus_krPieceProj]

/-- The sum `d₊ + d₋` raises the degree of the Koszul factorizations by `n + 1` and preserves
the cube degree. -/
theorem dKoszulPoly_mem_krPiece {i j : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ krPiece n w i j) : dKoszulPoly n w z ∈ krPiece n w i (j + n + 1) := by
  rw [← krPieceProj_of_mem n w hz, dKoszulPoly_krPieceProj]
  exact krPieceProj_mem_krPiece n w _ _ _

/-- The differential `d_v` raises the cube degree by one and preserves the degree of the Koszul
factorizations. -/
theorem dVertPoly_mem_krPiece {i j : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ krPiece n w i j) : dVertPoly w z ∈ krPiece n w (i + 1) j := by
  rw [mem_krPiece_iff] at hz ⊢
  intro ε I
  have hv : dVertPoly w z ε I = _ := dVert_apply w X z ε I
  rw [hv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasDegree.sum _ _ _ fun l _ => ?_
    by_cases hl : ε l = !(w.get l).2
    · rw [if_pos hl]
      have hsign : HasDegree ((-1 : MvPolynomial (Mark w) ℚ) ^ (I.card + wideBefore w ε l)) 0 :=
        (HasDegree.one.neg.pow _).congr (mul_zero _)
      have hfac : HasDegree (vertFactor w (X : Mark w → MvPolynomial (Mark w) ℚ) l I)
          (if decide (secondMark w l ∈ I) = (w.get l).2 then 2 else 0) := by
        unfold vertFactor
        split_ifs
        · exact (HasDegree.X _).sub (HasDegree.X _)
        · exact HasDegree.one
      refine ((hsign.mul hfac).mul ((hz _ I).1
        (by rw [cubeDegree_update w ε l hl, h]; ring))).congr ?_
      rw [qShift_update w ε I l hl]
      ring
    · rw [if_neg hl]
      exact HasDegree.zero _
  · refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : ε l = !(w.get l).2
    · rw [if_pos hl, (hz _ I).2 (by
        rw [cubeDegree_update w ε l hl]
        intro h'
        exact h (by omega)), mul_zero]
    · rw [if_neg hl]


/-- The projection onto a piece preserves the kernel of the projection onto the cube of
quotients. -/
theorem proj_krPieceProj_eq_zero (i j : ℤ) {u : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hu : proj n w u = 0) : proj n w (krPieceProj n w i j u) = 0 := by
  rw [proj_eq_zero_iff] at hu ⊢
  intro ε K hK
  rw [krPieceProj_apply]
  split_ifs
  · exact weightedHomogeneousComponent_mem_innerIdeal n w ε (hu ε K hK) _
  · exact zero_mem _

end Pieces

section Acyclic

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The sum `d₊ + d₋` squares to zero on the cube of resolutions: the potential of a closed
braid vanishes. -/
theorem dKoszulPoly_dKoszulPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dKoszulPoly n w (dKoszulPoly n w z) = 0 := by
  have h1 := LinearMap.congr_fun
    (dPlus_comp_dPlus n w (X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h2 := LinearMap.congr_fun
    (dMinus_comp_dMinus n w (X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h3 := LinearMap.congr_fun
    (dPlus_comp_dMinus_add n w (X : Mark w → MvPolynomial (Mark w) ℚ)) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3
  simp only [dKoszulPoly, LinearMap.restrictScalars_apply, LinearMap.add_apply, map_add]
  linear_combination h1 + h2 + h3

/-- The differential `d_v` anticommutes with the sum `d₊ + d₋`. -/
theorem dKoszulPoly_dVertPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dKoszulPoly n w (dVertPoly w z) = -dVertPoly w (dKoszulPoly n w z) := by
  have h1 := LinearMap.congr_fun
    (dVert_comp_dPlus_add n w (X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h2 := LinearMap.congr_fun
    (dVert_comp_dMinus_add n w (X : Mark w → MvPolynomial (Mark w) ℚ)) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  simp only [dKoszulPoly, dVertPoly, LinearMap.restrictScalars_apply, LinearMap.add_apply,
    map_add]
  linear_combination h1 + h2

/-- **The kernel of the projection onto the cube of quotients is acyclic for `d₊ + d₋`**: a
cycle of `d₊ + d₋` in the kernel of the projection is the image under `d₊ + d₋` of an element
of the kernel. -/
theorem exists_dKoszulPoly_eq_of_proj_eq_zero {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : proj n w z = 0) (hd : dKoszulPoly n w z = 0) :
    ∃ u : CubeSpace w (MvPolynomial (Mark w) ℚ), proj n w u = 0 ∧ dKoszulPoly n w u = z := by
  have h : ∀ ε : Fin w.length → Bool, ∃ u : Finset (Mark w) → MvPolynomial (Mark w) ℚ,
      u ∈ kerProj (Finset.univ.filter fun r : Mark w => (ofLex r).1 ≠ 0) (innerIdeal n w ε) ∧
        contract (fun r => (rowPair n w X ε r).2) u +
          wedge (fun r => (rowPair n w X ε r).1) u = z ε := fun ε =>
    exists_contract_add_wedge_eq (fun r => (rowPair n w X ε r).1)
      (fun r => (rowPair n w X ε r).2) (sum_rowPair n w X ε) _
      (fun c _ hu => cardPart_mem_kerProj c hu) (fun _ hu => wedge_mem_kerProj _ hu)
      (fun _ hu hud => exists_contract_eq_of_mem_kerProj_inner n w ε hu hud)
      ((proj_eq_zero_iff n w).1 hz ε) (congrFun hd ε)
  choose u hu hud using h
  exact ⟨u, (proj_eq_zero_iff n w).2 hu, funext fun ε => hud ε⟩

/-- **The kernel of the projection onto the cube of quotients is acyclic for `d₊ + d₋`, piece
by piece**: if the image under `d₊ + d₋` of an element of a piece lies in the kernel of the
projection, it is the image under `d₊ + d₋` of an element of the piece in the kernel. -/
theorem exists_mem_krPiece_dKoszulPoly_eq {i j : ℤ} {v : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hv : v ∈ krPiece n w i j) (hproj : proj n w (dKoszulPoly n w v) = 0) :
    ∃ u ∈ krPiece n w i j, proj n w u = 0 ∧ dKoszulPoly n w u = dKoszulPoly n w v := by
  obtain ⟨u₀, hu₀, hu₀d⟩ := exists_dKoszulPoly_eq_of_proj_eq_zero n w hproj
    (dKoszulPoly_dKoszulPoly n w v)
  refine ⟨krPieceProj n w i j u₀, krPieceProj_mem_krPiece n w _ _ _,
    proj_krPieceProj_eq_zero n w _ _ hu₀, ?_⟩
  rw [dKoszulPoly_krPieceProj, hu₀d, krPieceProj_of_mem n w (dKoszulPoly_mem_krPiece n w hv)]

end Acyclic

section Quotient

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The sum `d₊ + d₋` on the cube of quotients, as a map of rational vector spaces. -/
noncomputable def dKoszulQuot : QuotientCubeSpace n w →ₗ[ℚ] QuotientCubeSpace n w :=
  (dPlusQ n w + dMinusQ n w).restrictScalars ℚ

/-- The differential `d_v` of the cube of quotients, as a map of rational vector spaces. -/
noncomputable def dVertQuot : QuotientCubeSpace n w →ₗ[ℚ] QuotientCubeSpace n w :=
  (dVertQ n w).restrictScalars ℚ

/-- The projection onto the cube of quotients commutes with `d₊ + d₋`. -/
theorem proj_dKoszulPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    proj n w (dKoszulPoly n w z) = dKoszulQuot n w (proj n w z) := by
  change proj n w (dPlus n w X z + dMinus n w X z) =
    dPlusQ n w (proj n w z) + dMinusQ n w (proj n w z)
  rw [map_add, proj_dPlus, proj_dMinus]

/-- The projection onto the cube of quotients commutes with `d_v`. -/
theorem proj_dVertPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    proj n w (dVertPoly w z) = dVertQuot n w (proj n w z) :=
  proj_dVert n w z

/-- The elements of the cube of quotients of cube degree `i` and degree `j` for the grading of
the Koszul factorizations: the coefficient at a resolution of cube degree `i` and a set of
positions is the class of a homogeneous polynomial of the degree that the piece `krPiece`
prescribes at the set of marks of level `0`, and the coefficients at the other resolutions
vanish. -/
noncomputable def krQuotPiece (i j : ℤ) : Submodule ℚ (QuotientCubeSpace n w) :=
  ⨅ ε : Fin w.length → Bool, ⨅ J : Finset (Fin m),
    Submodule.comap ((LinearMap.proj J : (Finset (Fin m) → _) →ₗ[ℚ] _) ∘ₗ LinearMap.proj ε)
      (if cubeDegree w ε = i then
        (weightedHomogeneousSubmodule ℚ (fun _ : Mark w => (2 : ℤ))
          (j + m - n * writhe w + (n - 1) * (J.card : ℤ) - qShift w ε (outer w J))).map
            (Ideal.Quotient.mkₐ ℚ (innerIdeal n w ε)).toLinearMap
      else ⊥)

/-- Membership in a piece of the cube of quotients for the grading of the Koszul
factorizations, coefficient by coefficient. -/
theorem mem_krQuotPiece_iff (i j : ℤ) (y : QuotientCubeSpace n w) :
    y ∈ krQuotPiece n w i j ↔ ∀ (ε : Fin w.length → Bool) (J : Finset (Fin m)),
      (cubeDegree w ε = i → ∃ q : MvPolynomial (Mark w) ℚ,
        HasDegree q (j + m - n * writhe w + (n - 1) * (J.card : ℤ) - qShift w ε (outer w J)) ∧
          Ideal.Quotient.mk (innerIdeal n w ε) q = y ε J) ∧
      (cubeDegree w ε ≠ i → y ε J = 0) := by
  unfold krQuotPiece
  simp only [Submodule.mem_iInf, Submodule.mem_comap]
  refine forall₂_congr fun ε J => ?_
  by_cases h : cubeDegree w ε = i
  · rw [if_pos h]
    exact ⟨fun ⟨q, hq, hqy⟩ => ⟨fun _ => ⟨q, hq, hqy⟩, fun h' => absurd h h'⟩,
      fun hy => hy.1 h⟩
  · rw [if_neg h]
    exact ⟨fun hy => ⟨fun h' => absurd h' h, fun _ => (Submodule.mem_bot ℚ).1 hy⟩,
      fun hy => (Submodule.mem_bot ℚ).2 (hy.2 h)⟩

/-- The pieces of the cube of quotients for the grading of the Koszul factorizations are the
images of the pieces of the cube of resolutions under the projection. -/
theorem map_proj_krPiece (i j : ℤ) :
    (krPiece n w i j).map ((proj n w).restrictScalars ℚ) = krQuotPiece n w i j := by
  classical
  ext y
  rw [mem_krQuotPiece_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ ε J
    have h := (mem_krPiece_iff n w i j z).1 hz ε (outer w J)
    rw [card_outer] at h
    exact ⟨fun hc => ⟨z ε (outer w J), h.1 hc, (proj_apply n w z ε J).symm⟩,
      fun hc => (proj_apply n w z ε J).trans (by rw [h.2 hc, map_zero])⟩
  · intro hy
    have hex : ∀ (ε : Fin w.length → Bool) (J : Finset (Fin m)),
        ∃ q : MvPolynomial (Mark w) ℚ,
          (cubeDegree w ε = i → HasDegree q
            (j + m - n * writhe w + (n - 1) * (J.card : ℤ) - qShift w ε (outer w J))) ∧
          (cubeDegree w ε ≠ i → q = 0) ∧ Ideal.Quotient.mk (innerIdeal n w ε) q = y ε J := by
      intro ε J
      by_cases h : cubeDegree w ε = i
      · obtain ⟨q, hq, hqy⟩ := (hy ε J).1 h
        exact ⟨q, fun _ => hq, fun h' => absurd h h', hqy⟩
      · exact ⟨0, fun h' => absurd h' h, fun _ => rfl, by rw [map_zero, (hy ε J).2 h]⟩
    choose q hq hq0 hqy using hex
    refine ⟨fun ε K => if K = outer w (K.image fun r : Mark w => (ofLex r).2) then
      q ε (K.image fun r : Mark w => (ofLex r).2) else 0, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_krPiece_iff]
      intro ε K
      by_cases hK : K = outer w (K.image fun r : Mark w => (ofLex r).2)
      · have hcard : K.card = (K.image fun r : Mark w => (ofLex r).2).card := by
          conv_lhs => rw [hK, card_outer]
        simp only [if_pos hK]
        rw [hcard]
        refine ⟨fun hc => ?_, fun hc => hq0 ε _ hc⟩
        have := hq ε (K.image fun r : Mark w => (ofLex r).2) hc
        rwa [← hK] at this
      · simp only [if_neg hK]
        exact ⟨fun _ => isWeightedHomogeneous_zero ℚ _ _, fun _ => trivial⟩
    · funext ε J
      change proj n w _ ε J = y ε J
      rw [proj_apply, image_snd_outer, if_pos rfl, hqy]

/-- **The homology `H(H(C, d₊ + d₋), d_v*)` of the cube of resolutions is computed on the cube
of quotients**: the projection onto the cube of quotients induces an isomorphism from the
homology of the cube of resolutions, in every cube degree and every degree of the Koszul
factorizations, onto the homology of the cube of quotients for the pair `d₊ + d₋`, `d_v` and
the pieces `krQuotPiece`. -/
theorem nonempty_krHomology_linearEquiv_quot (i j : ℤ) :
    Nonempty (krHomology n w i j ≃ₗ[ℚ] iterHomology (dKoszulQuot n w) (dVertQuot n w)
      (krQuotPiece n w (i - 1) j) (krQuotPiece n w i j)) := by
  refine nonempty_iterHomology_linearEquiv_of_surjective (dKoszulPoly n w) (dVertPoly w)
    (dKoszulQuot n w) (dVertQuot n w) (krPiece n w (i - 1) j) (krPiece n w i j) _ _
    ((proj n w).restrictScalars ℚ) (proj_surjective n w) (proj_dKoszulPoly n w)
    (proj_dVertPoly n w) (dKoszulPoly_dKoszulPoly n w)
    (fun v hv => by rw [dKoszulPoly_dVertPoly, hv, map_zero, neg_zero])
    (map_proj_krPiece n w (i - 1) j) (map_proj_krPiece n w i j) (fun v hv => ?_)
    (fun z hz => ?_) (fun v hv hD => ?_) (fun v hv hD => ?_)
  · have h := dVertPoly_mem_krPiece n w hv
    rwa [sub_add_cancel] at h
  · obtain ⟨u, hu, hud⟩ := exists_dKoszulPoly_eq_of_proj_eq_zero n w
      (LinearMap.mem_ker.1 hz.1) (LinearMap.mem_ker.1 hz.2)
    exact ⟨u, LinearMap.mem_ker.2 hu, hud⟩
  · obtain ⟨u, hu, hu0, hud⟩ :=
      exists_mem_krPiece_dKoszulPoly_eq n w hv (LinearMap.mem_ker.1 hD)
    exact ⟨u, ⟨LinearMap.mem_ker.2 hu0, hu⟩, hud⟩
  · obtain ⟨u, hu, hu0, hud⟩ :=
      exists_mem_krPiece_dKoszulPoly_eq n w hv (LinearMap.mem_ker.1 hD)
    exact ⟨u, ⟨LinearMap.mem_ker.2 hu0, hu⟩, hud⟩

end Quotient

end Rasmussen
end KhovanovRozansky
