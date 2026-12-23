import Canon.Lemmas.KhovanovRozansky.Rasmussen.OuterProjection
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Complex
import Canon.Lemmas.KhovanovRozansky.RasmussenSign
import Canon.Lemmas.KhovanovRozansky.Moves.CubeHomogeneous

/-!
# Rasmussen's complex of a braid word is the cube of quotients

The projection of the cube of resolutions of a braid word onto the cube of quotients, which
keeps the coefficients at the sets of marks of level `0` and reduces them modulo the ideals of
the resolutions, induces an isomorphism on the homology of `d₊`. Under it the differential of
Rasmussen's complex is the map induced by `d₋ + d_v` on the cube of quotients, and the
filtration is the filtration by the pieces of the cube of quotients.

The one point that is not formal is that the isomorphism is onto the filtration: a cycle of
the cube of quotients in a piece has to be lifted to a cycle of `d₊` in the piece of the same
degrees. For this the kernel of the projection is shown to be acyclic piece by piece, with the
projections of the cube onto its pieces: `d₊` carries the projection onto a piece to the
projection onto the piece it maps to, and the ideals of the resolutions are homogeneous.

## Main definitions

* `KhovanovRozansky.Rasmussen.pieceProj`: the projection of the cube of resolutions onto a
  piece.
* `KhovanovRozansky.Rasmussen.quotPiece`: the pieces of the cube of quotients.
* `KhovanovRozansky.Rasmussen.dPlusQuot`, `KhovanovRozansky.Rasmussen.dTotalQuot`: the maps
  `d₊` and `d₋ + d_v` of the cube of quotients, as maps of rational vector spaces.

## Main results

* `KhovanovRozansky.Rasmussen.dPlusPoly_pieceProj`: `d₊` and the projections onto the pieces.
* `KhovanovRozansky.Rasmussen.exists_mem_cubePiece_dPlus_eq`: the kernel of the projection onto
  the cube of quotients is acyclic for `d₊`, piece by piece.
* `KhovanovRozansky.Rasmussen.exists_mem_cubePiece_dPlus_eq_zero_proj_eq`: a cycle of the cube
  of quotients in a piece is the projection of a cycle in the piece of the same degrees.
* `KhovanovRozansky.Rasmussen.exists_homologyEquiv_of_surjective`: a surjection with a kernel
  that is acyclic induces an isomorphism on homology.
* `KhovanovRozansky.Rasmussen.exists_homologyPlus_equiv_quotient`: the isomorphism of `H⁺` with
  the homology of `d₊` on the cube of quotients, with the differentials and the filtrations.
-/

namespace KhovanovRozansky
namespace Rasmussen

open MvPolynomial MatrixFactorization

section Component

variable {ι : Type}

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The homogeneous component of a product with a homogeneous polynomial, every variable having
the degree `2`: the product with the component of the complementary degree. -/
theorem weightedHomogeneousComponent_mul_of_hasDegree {c : MvPolynomial ι ℚ} {k : ℤ}
    (hc : HasDegree c k) (d : ℤ) (q : MvPolynomial ι ℚ) :
    weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) (k + d) (c * q) =
      c * weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d q := by
  classical
  have h := DirectSum.coe_decompose_mul_add_of_left_mem
    (weightedHomogeneousSubmodule ℚ (fun _ : ι => (2 : ℤ))) (i := k) (j := d) (b := q)
    (show c ∈ weightedHomogeneousSubmodule ℚ (fun _ : ι => (2 : ℤ)) k from hc)
  rwa [← weightedDecomposition.decompose'_apply, ← weightedDecomposition.decompose'_apply]

end Component

section Pieces

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The projection of the cube of resolutions onto its piece of the homological degree `i`, the
quantum degree `j` and the filtration degree at least `p`: at a resolution and a set of the
right homological and filtration degrees, the homogeneous component of the degree that the
quantum degree prescribes, and zero at the others. -/
noncomputable def pieceProj (i j p : ℤ) :
    CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ] CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  LinearMap.pi fun ε => LinearMap.pi fun I =>
    if cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m then
      (weightedHomogeneousComponent (fun _ : Mark w => (2 : ℤ))
        (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I)) ∘ₗ
          (coeff w ε I).restrictScalars ℚ
    else 0

/-- The coefficients of the projection onto a piece. -/
theorem pieceProj_apply (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    pieceProj n w i j p z ε I =
      if cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m then
        weightedHomogeneousComponent (fun _ : Mark w => (2 : ℤ))
          (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I) (z ε I)
      else 0 := by
  unfold pieceProj
  simp only [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The projection onto a piece takes its values in the piece. -/
theorem pieceProj_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    pieceProj n w i j p z ∈ cubePiece n w i j p := by
  rw [mem_cubePiece_iff]
  intro ε I
  rw [pieceProj_apply]
  refine ⟨fun h => ?_, fun h => if_neg h⟩
  rw [if_pos h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- The projection onto a piece fixes the piece. -/
theorem pieceProj_of_mem {i j p : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ cubePiece n w i j p) : pieceProj n w i j p z = z := by
  rw [mem_cubePiece_iff] at hz
  funext ε I
  rw [pieceProj_apply]
  by_cases h : cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m
  · rw [if_pos h]
    exact weightedHomogeneousComponent_eq_self ((hz ε I).1 h)
  · rw [if_neg h, (hz ε I).2 h]

/-- The differential `d₊` carries the projection onto the piece of the degrees `(i, j, p)` to
the projection onto the piece of the degrees `(i - 1, j + 2 n + 2, p - 2)`: the degree of the
second entry of a Koszul pair makes up for the change of the `q`-exponent. -/
theorem dPlusPoly_pieceProj (i j p : ℤ) (u : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dPlusPoly n w (pieceProj n w i j p u) =
      pieceProj n w (i - 1) (j + 2 * n + 2) (p - 2) (dPlusPoly n w u) := by
  funext ε I
  rw [pieceProj_apply, show dPlusPoly n w (pieceProj n w i j p u) ε I = _ from
    dPlus_coeff n w MvPolynomial.X _ ε I, show dPlusPoly n w u ε I = _ from
    dPlus_coeff n w MvPolynomial.X u ε I]
  have hcond : ∀ r ∈ Iᶜ,
      (cubeDegree w ε + (insert r I).card - m = i ∧
        p ≤ 2 * ((insert r I).card : ℤ) - writhe w - m) ↔
      (cubeDegree w ε + I.card - m = i - 1 ∧ p - 2 ≤ 2 * (I.card : ℤ) - writhe w - m) := by
    intro r hr
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hr)]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  by_cases h : cubeDegree w ε + I.card - m = i - 1 ∧ p - 2 ≤ 2 * (I.card : ℤ) - writhe w - m
  · rw [if_pos h, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_compl.mp hr
    rw [pieceProj_apply, if_pos ((hcond r hr).2 h)]
    have hdeg : j + 2 * ↑n + 2 - ↑n * (writhe w + ↑m - 2 * (I.card : ℤ)) - qShift w ε I =
        (0 + (2 + wideShift w ε r)) + (j - ↑n * (writhe w + ↑m - 2 * ((insert r I).card : ℤ)) -
          qShift w ε (insert r I)) := by
      rw [qShift_insert w ε I r hr', Finset.card_insert_of_notMem hr']
      push_cast
      ring
    rw [hdeg, weightedHomogeneousComponent_mul_of_hasDegree
      ((hasDegree_koszulSign w r I).mul (hasDegree_rowPair_snd n w ε r))]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [pieceProj_apply, if_neg fun h' => h ((hcond r hr).1 h'), mul_zero]

/-- The ideal of a resolution contains the homogeneous components of its elements. -/
theorem weightedHomogeneousComponent_mem_innerIdeal (ε : Fin w.length → Bool)
    {q : MvPolynomial (Mark w) ℚ} (hq : q ∈ innerIdeal n w ε) (d : ℤ) :
    weightedHomogeneousComponent (fun _ : Mark w => (2 : ℤ)) d q ∈ innerIdeal n w ε := by
  refine weightedHomogeneousComponent_mem_span _ ?_ _ hq d
  rintro _ ⟨r, -, rfl⟩
  exact ⟨_, hasDegree_rowPair_snd n w ε r⟩

/-- The projection onto a piece preserves the kernel of the projection onto the cube of
quotients. -/
theorem proj_pieceProj_eq_zero (i j p : ℤ) {u : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hu : proj n w u = 0) : proj n w (pieceProj n w i j p u) = 0 := by
  rw [proj_eq_zero_iff] at hu ⊢
  intro ε K hK
  rw [pieceProj_apply]
  split_ifs
  · exact weightedHomogeneousComponent_mem_innerIdeal n w ε (hu ε K hK) _
  · exact zero_mem _

/-- **The kernel of the projection onto the cube of quotients is acyclic for `d₊`, piece by
piece**: a cycle of `d₊` in a piece of the cube and in the kernel of the projection is the image
under `d₊` of an element of the kernel in the piece that `d₊` maps to that piece. -/
theorem exists_mem_cubePiece_dPlus_eq {i j p : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ cubePiece n w i j p) (hproj : proj n w z = 0) (hd : dPlus n w X z = 0) :
    ∃ u ∈ cubePiece n w (i + 1) (j - 2 * n - 2) (p + 2),
      proj n w u = 0 ∧ dPlus n w X u = z := by
  obtain ⟨u₀, hu₀, hu₀d⟩ := exists_dPlus_eq_of_proj_eq_zero n w hproj hd
  refine ⟨pieceProj n w (i + 1) (j - 2 * n - 2) (p + 2) u₀, pieceProj_mem_cubePiece n w _ _ _ _,
    proj_pieceProj_eq_zero n w _ _ _ hu₀, ?_⟩
  have h := dPlusPoly_pieceProj n w (i + 1) (j - 2 * n - 2) (p + 2) u₀
  have e1 : i + 1 - 1 = i := add_sub_cancel_right _ _
  have e2 : j - 2 * (n : ℤ) - 2 + 2 * n + 2 = j := by ring
  have e3 : p + 2 - 2 = p := add_sub_cancel_right _ _
  rw [e1, e2, e3] at h
  have h' : dPlusPoly n w u₀ = z := hu₀d
  rw [h', pieceProj_of_mem n w hz] at h
  exact h

end Pieces

section QuotientPieces

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The elements of the cube of quotients of homological degree `i`, quantum degree `j` and
filtration degree at least `p`: the coefficient at a resolution and a set of positions of the
right homological and filtration degrees is the class of a homogeneous polynomial of the degree
that the quantum degree prescribes, and every other coefficient vanishes. The degrees are those
of the piece `cubePiece` of the cube of resolutions at the sets of marks of level `0`. -/
noncomputable def quotPiece (i j p : ℤ) : Submodule ℚ (QuotientCubeSpace n w) :=
  ⨅ ε : Fin w.length → Bool, ⨅ J : Finset (Fin m),
    Submodule.comap ((LinearMap.proj J : (Finset (Fin m) → _) →ₗ[ℚ] _) ∘ₗ LinearMap.proj ε)
      (if cubeDegree w ε + J.card - m = i ∧ p ≤ 2 * (J.card : ℤ) - writhe w - m then
        (weightedHomogeneousSubmodule ℚ (fun _ : Mark w => (2 : ℤ))
          (j - n * (writhe w + m - 2 * (J.card : ℤ)) - qShift w ε (outer w J))).map
            (Ideal.Quotient.mkₐ ℚ (innerIdeal n w ε)).toLinearMap
      else ⊥)

/-- Membership in a piece of the cube of quotients, coefficient by coefficient. -/
theorem mem_quotPiece_iff (i j p : ℤ) (y : QuotientCubeSpace n w) :
    y ∈ quotPiece n w i j p ↔ ∀ (ε : Fin w.length → Bool) (J : Finset (Fin m)),
      (cubeDegree w ε + J.card - m = i ∧ p ≤ 2 * (J.card : ℤ) - writhe w - m →
        ∃ q : MvPolynomial (Mark w) ℚ,
          HasDegree q (j - n * (writhe w + m - 2 * (J.card : ℤ)) - qShift w ε (outer w J)) ∧
            Ideal.Quotient.mk (innerIdeal n w ε) q = y ε J) ∧
      (¬(cubeDegree w ε + J.card - m = i ∧ p ≤ 2 * (J.card : ℤ) - writhe w - m) →
        y ε J = 0) := by
  unfold quotPiece
  simp only [Submodule.mem_iInf, Submodule.mem_comap]
  refine forall₂_congr fun ε J => ?_
  by_cases h : cubeDegree w ε + J.card - m = i ∧ p ≤ 2 * (J.card : ℤ) - writhe w - m
  · rw [if_pos h]
    exact ⟨fun ⟨q, hq, hqy⟩ => ⟨fun _ => ⟨q, hq, hqy⟩, fun h' => absurd h h'⟩,
      fun hy => hy.1 h⟩
  · rw [if_neg h]
    exact ⟨fun hy => ⟨fun h' => absurd h' h, fun _ => (Submodule.mem_bot ℚ).1 hy⟩,
      fun hy => (Submodule.mem_bot ℚ).2 (hy.2 h)⟩

/-- The projection onto the cube of quotients maps the pieces of the cube of resolutions into
the pieces of the cube of quotients. -/
theorem proj_mem_quotPiece {i j p : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ cubePiece n w i j p) : proj n w z ∈ quotPiece n w i j p := by
  rw [mem_cubePiece_iff] at hz
  rw [mem_quotPiece_iff]
  intro ε J
  have h := hz ε (outer w J)
  rw [card_outer] at h
  exact ⟨fun hc => ⟨z ε (outer w J), h.1 hc, (proj_apply n w z ε J).symm⟩,
    fun hc => by rw [proj_apply, h.2 hc, map_zero]⟩

/-- Every element of a piece of the cube of quotients is the projection of an element of the
piece of the same degrees of the cube of resolutions. -/
theorem exists_mem_cubePiece_proj_eq {i j p : ℤ} {y : QuotientCubeSpace n w}
    (hy : y ∈ quotPiece n w i j p) : ∃ z ∈ cubePiece n w i j p, proj n w z = y := by
  classical
  rw [mem_quotPiece_iff] at hy
  have hex : ∀ (ε : Fin w.length → Bool) (J : Finset (Fin m)), ∃ q : MvPolynomial (Mark w) ℚ,
      (cubeDegree w ε + J.card - m = i ∧ p ≤ 2 * (J.card : ℤ) - writhe w - m →
        HasDegree q (j - n * (writhe w + m - 2 * (J.card : ℤ)) - qShift w ε (outer w J))) ∧
      (¬(cubeDegree w ε + J.card - m = i ∧ p ≤ 2 * (J.card : ℤ) - writhe w - m) → q = 0) ∧
      Ideal.Quotient.mk (innerIdeal n w ε) q = y ε J := by
    intro ε J
    by_cases h : cubeDegree w ε + J.card - m = i ∧ p ≤ 2 * (J.card : ℤ) - writhe w - m
    · obtain ⟨q, hq, hqy⟩ := (hy ε J).1 h
      exact ⟨q, fun _ => hq, fun h' => absurd h h', hqy⟩
    · exact ⟨0, fun h' => absurd h' h, fun _ => rfl, by rw [map_zero, (hy ε J).2 h]⟩
  choose q hq hq0 hqy using hex
  refine ⟨fun ε K => if K = outer w (K.image fun r : Mark w => (ofLex r).2) then
    q ε (K.image fun r : Mark w => (ofLex r).2) else 0, ?_, ?_⟩
  · rw [mem_cubePiece_iff]
    intro ε K
    by_cases hK : K = outer w (K.image fun r : Mark w => (ofLex r).2)
    · have hcard : K.card = (K.image fun r : Mark w => (ofLex r).2).card := by
        conv_lhs => rw [hK, card_outer]
      simp only [if_pos hK]
      rw [hcard]
      refine ⟨fun hc => ?_, fun hc => hq0 ε _ hc⟩
      have := hq ε _ hc
      rwa [← hK] at this
    · simp only [if_neg hK]
      exact ⟨fun _ => isWeightedHomogeneous_zero ℚ _ _, fun _ => trivial⟩
  · funext ε J
    rw [proj_apply, image_snd_outer, if_pos rfl, hqy]

/-- **The projection onto the cube of quotients is surjective on the homology of `d₊`, piece by
piece**: a cycle of the cube of quotients in a piece is the projection of a cycle of `d₊` in
the piece of the same degrees of the cube of resolutions. -/
theorem exists_mem_cubePiece_dPlus_eq_zero_proj_eq {i j p : ℤ} {y : QuotientCubeSpace n w}
    (hy : y ∈ quotPiece n w i j p) (hd : dPlusQ n w y = 0) :
    ∃ z ∈ cubePiece n w i j p, dPlus n w X z = 0 ∧ proj n w z = y := by
  obtain ⟨z₀, hz₀, rfl⟩ := exists_mem_cubePiece_proj_eq n w hy
  have h1 : dPlus n w X z₀ ∈ cubePiece n w (i - 1) (j + 2 * n + 2) (p - 2) :=
    dPlusPoly_mem_cubePiece n w i j p z₀ hz₀
  obtain ⟨u, hu, hu0, hud⟩ := exists_mem_cubePiece_dPlus_eq n w h1
    (by rw [proj_dPlus, hd]) (dPlus_dPlus n w X z₀)
  have e1 : i - 1 + 1 = i := sub_add_cancel _ _
  have e2 : j + 2 * (n : ℤ) + 2 - 2 * n - 2 = j := by ring
  have e3 : p - 2 + 2 = p := sub_add_cancel _ _
  rw [e1, e2, e3] at hu
  exact ⟨z₀ - u, Submodule.sub_mem _ hz₀ hu, by rw [map_sub, hud, sub_self],
    by rw [map_sub, hu0, sub_zero]⟩

end QuotientPieces

section Subquotient

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A surjective map `π` that intertwines `d` with `d'` and `D` with `D'`, and whose kernel is
acyclic for `d`, induces an isomorphism from the homology of `d` onto the homology of `d'`: it
sends the class of a cycle `z` to the class of `π z` and intertwines the maps induced by `D`
and `D'`. -/
theorem exists_homologyEquiv_of_surjective {d D : V →ₗ[K] V} {d' D' : W →ₗ[K] W}
    (π : V →ₗ[K] W) (hπ : Function.Surjective π) (hd : ∀ z, π (d z) = d' (π z))
    (hD : ∀ z, π (D z) = D' (π z)) (hdd : ∀ z, d (d z) = 0)
    (hstab : (∀ z ∈ LinearMap.ker d, D z ∈ LinearMap.ker d) ∧
      ∀ z ∈ LinearMap.range d, D z ∈ LinearMap.range d)
    (hacyc : ∀ z, π z = 0 → d z = 0 → ∃ u, π u = 0 ∧ d u = z) :
    ∃ e : (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[K]
        (↥(LinearMap.ker d') ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')),
      (∀ y, e (inducedOnHomology d D y) = inducedOnHomology d' D' (e y)) ∧
      ∀ (z : V) (hz : z ∈ LinearMap.ker d) (hz' : π z ∈ LinearMap.ker d'),
        e (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨π z, hz'⟩ := by
  have hk : ∀ z ∈ LinearMap.ker d, π z ∈ LinearMap.ker d' := fun z hz => by
    rw [LinearMap.mem_ker] at hz ⊢
    rw [← hd, hz, map_zero]
  have hlift : ∀ y ∈ LinearMap.ker d', ∃ z ∈ LinearMap.ker d, π z = y := by
    intro y hy
    obtain ⟨y₀, rfl⟩ := hπ y
    obtain ⟨u, hu, hdu⟩ := hacyc (d y₀) (by rw [hd]; exact hy) (hdd y₀)
    exact ⟨y₀ - u, by rw [LinearMap.mem_ker, map_sub, hdu, sub_self],
      by rw [map_sub, hu, sub_zero]⟩
  have hstab' : (∀ z ∈ LinearMap.ker d', D' z ∈ LinearMap.ker d') ∧
      ∀ z ∈ LinearMap.range d', D' z ∈ LinearMap.range d' := by
    constructor
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hlift y hy
      rw [← hD]
      exact hk _ (hstab.1 z hz)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hπ y
      obtain ⟨v, hv⟩ := hstab.2 (d z) ⟨z, rfl⟩
      exact ⟨π v, by rw [← hd, hv, hD, hd]⟩
  let f : ↥(LinearMap.ker d) →ₗ[K] ↥(LinearMap.ker d') := π.restrict hk
  have hr : (LinearMap.range d).submoduleOf (LinearMap.ker d) ≤
      ((LinearMap.range d').submoduleOf (LinearMap.ker d')).comap f := by
    rintro ⟨z, hz⟩ ⟨y, hy⟩
    exact ⟨π y, by rw [← hd, hy]; rfl⟩
  let g := Submodule.mapQ _ _ f hr
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨y₀, rfl⟩ := hπ y
    have hy' : d' (π y₀) = π z := hy
    obtain ⟨u, hu, hdu⟩ := hacyc (z - d y₀) (by rw [map_sub, hd, hy', sub_self])
      (by rw [map_sub, hdd, LinearMap.mem_ker.1 hz, sub_zero])
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨u + y₀, show d (u + y₀) = z by rw [map_add, hdu, sub_add_cancel]⟩
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨z, hz, rfl⟩ := hlift y hy
    exact ⟨Submodule.Quotient.mk ⟨z, hz⟩, rfl⟩
  refine ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩, ?_, fun z hz hz' => rfl⟩
  intro y
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  unfold inducedOnHomology
  rw [dif_pos hstab, dif_pos hstab']
  refine congrArg _ (Subtype.ext ?_)
  exact hD z

end Subquotient

section Homology

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The differential `d₊` of the cube of quotients, as a map of rational vector spaces. -/
noncomputable def dPlusQuot : QuotientCubeSpace n w →ₗ[ℚ] QuotientCubeSpace n w :=
  (dPlusQ n w).restrictScalars ℚ

/-- The sum `d₋ + d_v` on the cube of quotients, as a map of rational vector spaces. -/
noncomputable def dTotalQuot : QuotientCubeSpace n w →ₗ[ℚ] QuotientCubeSpace n w :=
  (dMinusQ n w + dVertQ n w).restrictScalars ℚ

/-- **Rasmussen's complex of a braid word is the cube of quotients**: the projection onto the
cube of quotients induces an isomorphism from `H⁺` onto the homology of `d₊` on the cube of
quotients. It intertwines the differential of the complex with the map induced by `d₋ + d_v`
on the cube of quotients, and it carries the filtration onto the classes of the cycles in the
pieces of the cube of quotients. -/
theorem exists_homologyPlus_equiv_quotient :
    ∃ e : homologyPlus n w ≃ₗ[ℚ] (↥(LinearMap.ker (dPlusQuot n w)) ⧸
        (LinearMap.range (dPlusQuot n w)).submoduleOf (LinearMap.ker (dPlusQuot n w))),
      (∀ y, e (differential n w y) =
        inducedOnHomology (dPlusQuot n w) (dTotalQuot n w) (e y)) ∧
      (∀ z : ↥(LinearMap.ker (dPlusPoly n w)),
        ∃ h : proj n w z ∈ LinearMap.ker (dPlusQuot n w),
          e (cycleClass n w z) = Submodule.Quotient.mk ⟨proj n w z, h⟩) ∧
      ∀ i j p : ℤ, (filtration n w i j p).map e.toLinearMap =
        ((quotPiece n w i j p).submoduleOf (LinearMap.ker (dPlusQuot n w))).map
          (Submodule.mkQ _) := by
  have hker : ∀ z ∈ LinearMap.ker (dPlusPoly n w),
      proj n w z ∈ LinearMap.ker (dPlusQuot n w) := fun z hz => by
    have h : dPlus n w X z = 0 := hz
    change dPlusQ n w (proj n w z) = 0
    rw [← proj_dPlus, h, map_zero]
  obtain ⟨e, he, hcl⟩ := exists_homologyEquiv_of_surjective
    (d := dPlusPoly n w) (D := dTotalPoly n w) (d' := dPlusQuot n w) (D' := dTotalQuot n w)
    ((proj n w).restrictScalars ℚ) (proj_surjective n w) (proj_dPlus n w)
    (fun z => by
      change proj n w (dMinus n w X z + dVert w X z) =
        dMinusQ n w (proj n w z) + dVertQ n w (proj n w z)
      rw [map_add, proj_dMinus, proj_dVert])
    (dPlusPoly_dPlusPoly n w) (dTotalPoly_stable n w)
    (fun z hz hd => exists_dPlus_eq_of_proj_eq_zero n w hz hd)
  refine ⟨e, he, fun z => ⟨hker z z.2, hcl z z.2 (hker z z.2)⟩, fun i j p => ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_filtration_iff n w i j p y).1 hy
    exact ⟨⟨proj n w z, hker z z.2⟩, proj_mem_quotPiece n w hz, (hcl z z.2 (hker z z.2)).symm⟩
  · rintro ⟨⟨y, hy⟩, hyq, rfl⟩
    obtain ⟨z, hz, hzd, rfl⟩ := exists_mem_cubePiece_dPlus_eq_zero_proj_eq n w
      (show y ∈ quotPiece n w i j p from hyq) hy
    exact ⟨cycleClass n w ⟨z, hzd⟩, (mem_filtration_iff n w i j p _).2 ⟨⟨z, hzd⟩, hz, rfl⟩,
      hcl z hzd hy⟩

end Homology

end Rasmussen
end KhovanovRozansky
