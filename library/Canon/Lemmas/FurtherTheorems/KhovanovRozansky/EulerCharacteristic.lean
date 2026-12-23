/-
The Khovanov–Rozansky homology of a link: finiteness, invariance and Euler characteristic.
-/
import Canon.Homfly.QuantumLinkPolynomial
import Canon.Lemmas.Checks.KhovanovRozansky.LinkEuler
import Canon.Lemmas.Homfly.SmoothingCount
import Canon.Lemmas.KhovanovRozansky.ComplexFinite
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.SkeinModels

/-!
# The Euler characteristic of the homology of a link

The spaces `Hₙ^{i,j}` of an oriented link diagram are finite-dimensional and almost all zero, two
diagrams of one link have isomorphic spaces, and the graded Euler characteristic is the quantum
`sl(n)` link polynomial.  The complex of a crossing takes the crossing that is positive in the
source to be the left-handed one, while the polynomial `Homfly.quantumLinkPolynomial` takes the
right-handed one: the Euler characteristic is the polynomial of the mirror image, that is, the
polynomial of the link with `q` and `q⁻¹` exchanged.

## Main results

* `FurtherTheorems.KREuler.finite_directSum_linkHomology`: the sum of all the spaces is
  finite-dimensional.
* `FurtherTheorems.KREuler.nonempty_linkHomology_linearEquiv`: two diagrams of one link have
  isomorphic spaces.
* `FurtherTheorems.KREuler.finsum_negOnePow_finrank_eq_coeff_invert`: the Euler characteristic.
-/

open scoped Manifold DirectSum

open Diagram Diagram.PD KhovanovRozansky LaurentPolynomial

namespace FurtherTheorems.KREuler

/-! ### Finiteness and invariance -/

/-- The homology of an oriented link diagram is finite-dimensional in every bidegree. -/
theorem finite_linkHomology (n : ℕ) (D : PD) (o : D.Orientation) (i j : ℤ) :
    Module.Finite ℚ (linkHomology n D o i j) := by
  have h0 := finite_homology_linkComplex (n := n) (D := D) (o := o) 0 i j
  have h1 := finite_homology_linkComplex (n := n) (D := D) (o := o) 1 i j
  exact inferInstanceAs (Module.Finite ℚ
    (((linkComplex n D o 0 j).homology i) × ((linkComplex n D o 1 j).homology i)))

/-- The homology of an oriented link diagram vanishes outside a finite set of bidegrees. -/
theorem exists_finset_subsingleton_linkHomology (n : ℕ) (D : PD) (o : D.Orientation) :
    ∃ S : Finset (ℤ × ℤ), ∀ i j : ℤ, (i, j) ∉ S → Subsingleton (linkHomology n D o i j) := by
  obtain ⟨S, hS⟩ := exists_finset_subsingleton_homology_linkComplex (n := n) (D := D) (o := o)
  refine ⟨S, fun i j hij => ?_⟩
  have h0 := hS 0 i j hij
  have h1 := hS 1 i j hij
  exact inferInstanceAs (Subsingleton
    (((linkComplex n D o 0 j).homology i) × ((linkComplex n D o 1 j).homology i)))

/-- The sum over all bidegrees of the homology of an oriented link diagram is
finite-dimensional. -/
theorem finite_directSum_linkHomology (n : ℕ) (D : PD) (o : D.Orientation) :
    Module.Finite ℚ (⨁ p : ℤ × ℤ, linkHomology n D o p.1 p.2) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_subsingleton_linkHomology n D o
  have hfin : ∀ p : ℤ × ℤ, Module.Finite ℚ (linkHomology n D o p.1 p.2) := fun p =>
    finite_linkHomology n D o p.1 p.2
  refine Module.Finite.of_injective
    (LinearMap.pi fun p : S => DirectSum.component ℚ (ℤ × ℤ)
      (fun p => linkHomology n D o p.1 p.2) p.1) fun x y hxy => ?_
  refine DFinsupp.ext fun p => ?_
  by_cases hp : p ∈ S
  · exact congrFun hxy ⟨p, hp⟩
  · have := hS p.1 p.2 hp
    exact Subsingleton.elim _ _

/-- Two diagrams of one link of the 3-sphere have isomorphic homology in every bidegree. -/
theorem nonempty_linkHomology_linearEquiv_of_isDiagramOfSphere (n : ℕ) {k : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K') (hK : K.Equivalent K') (i j : ℤ) :
    Nonempty (linkHomology n D o i j ≃ₗ[ℚ] linkHomology n D' o' i j) :=
  nonempty_linkHomology_linearEquiv_of_eqvGen n o o'
    ((hD.planarChain hD' hK).eqvGen_isCodeMove (linkOrientation D o).toRaw
      (linkOrientation D' o').toRaw (fun _ => rfl) fun _ => rfl) i j

/-- Two diagrams of isotopic links of the Euclidean space have isomorphic homology in every
bidegree. -/
theorem nonempty_linkHomology_linearEquiv (n : ℕ) {k : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.IsDiagramOf o L)
    (hD' : D'.IsDiagramOf o' L') (hL : L.IsotopicB L') (i j : ℤ) :
    Nonempty (linkHomology n D o i j ≃ₗ[ℚ] linkHomology n D' o' i j) :=
  nonempty_linkHomology_linearEquiv_of_eqvGen n o o'
    (((hD.of_isotopic hL).planarChain hD').eqvGen_isCodeMove (linkOrientation D o).toRaw
      (linkOrientation D' o').toRaw (fun _ => rfl) fun _ => rfl) i j

/-! ### The HOMFLY-PT relations and signs -/

/-- Let `P` satisfy the HOMFLY-PT relations with the parameters `a` and `z`.  The function that
multiplies `P` by `-1` on the diagrams with an even number of components satisfies them with the
parameters `a` and `-z`. -/
theorem isHomflyPT_neg {R : Type*} [CommRing R] {a : Rˣ} {z : R}
    {P : (Σ D : PD, D.Orientation) → R} (h : LinkPoly.IsHomflyPT a z P) :
    LinkPoly.IsHomflyPT a (-z) fun X => (-1) ^ (X.1.numComponentsB + 1) * P X := by
  refine ⟨fun D D' hD hD' hm => ?_, fun D h0 hl => ?_, fun Dp Dm D0 hp hs => ?_⟩
  · have e : D.1.numComponentsB = D'.1.numComponentsB := by
      rcases hm with hm | ⟨τ, ⟨hm, -⟩ | ⟨hm, -⟩⟩
      · exact hm.iso.numComponents_eq
      · exact hm.numComponents_eq
      · exact hm.numComponents_eq.symm
    rw [h.invariant D D' hD hD' hm, e]
  · rw [h.unknot D h0 hl, numComponents_of_numCrossings_eq_zero D.1 h0, hl]
    norm_num
  · have e : Dm.1.numComponentsB = Dp.1.numComponentsB := by
      obtain ⟨c, -, rfl, -⟩ := hs
      rfl
    have e0 : (-1 : R) ^ (D0.1.numComponentsB + 1) = -(-1) ^ (Dp.1.numComponentsB + 1) := by
      rcases hs.numComponents_smoothing with h0 | h0
      · rw [h0, pow_succ _ (Dp.1.numComponentsB + 1), mul_neg_one]
      · rw [← h0, pow_succ _ (D0.1.numComponentsB + 1), mul_neg_one, neg_neg]
    rw [e, e0]
    linear_combination (-1) ^ (Dp.1.numComponentsB + 1) * h.skein Dp Dm D0 hp hs

/-! ### Laurent polynomials as Laurent series -/

/-- The powers of the unit `q` of the ring of Laurent series. -/
theorem val_zpow_eq_single {u : (LaurentSeries ℤ)ˣ}
    (hu : (u : LaurentSeries ℤ) = HahnSeries.single 1 1) (j : ℤ) :
    ((u ^ j : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = HahnSeries.single j 1 := by
  have hinv : ((u⁻¹ : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = HahnSeries.single (-1) 1 := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hu, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  induction j using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one]; rfl
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hu, HahnSeries.single_mul_single, mul_one]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, HahnSeries.single_mul_single, mul_one,
      sub_eq_add_neg]

/-- A Laurent polynomial with integer coefficients, read as a Laurent series, has the same
coefficients. -/
theorem coeff_eval₂_C {u : (LaurentSeries ℤ)ˣ}
    (hu : (u : LaurentSeries ℤ) = HahnSeries.single 1 1) (p : LaurentPolynomial ℤ) (j : ℤ) :
    (eval₂ HahnSeries.C u p).coeff j = p.coeff j := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq]; rfl
  | C_mul_T k a =>
    rw [map_mul, eval₂_C, eval₂_T, val_zpow_eq_single hu, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, Homfly.coeff_C_mul_T]
    rcases eq_or_ne k j with rfl | h
    · rw [HahnSeries.coeff_single_same, if_pos rfl]
    · rw [HahnSeries.coeff_single_of_ne h.symm, if_neg h]

/-! ### The Euler characteristic -/

/-- The quantum integer `[n]` is the quotient of `q ^ n - q ^ (-n)` by `q - q⁻¹`. -/
theorem T_sub_T_neg_mul_qInt (n : ℤ) :
    (T 1 - T (-1)) * QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n =
      T n - T (-n) := by
  have h := QuantumGroup.sub_inv_mul_qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n
  rwa [← zpow_neg_one, Homfly.val_unit_T_zpow, Homfly.val_unit_T_zpow, Homfly.val_unit_T_zpow,
    IsUnit.unit_spec] at h

/-- Let `F` satisfy the HOMFLY-PT relations with the parameters `q ^ n` and `q - q⁻¹`.  Then
`(q - q⁻¹) Pₙ(L) = (q ^ n - q ^ (-n)) F(D)` for every diagram `D` of the link `L`. -/
theorem mul_quantumLinkPolynomial {n : ℤ} (hn : 0 < n)
    {F : (Σ D : PD, D.Orientation) → LaurentPolynomial ℤ}
    (hF : LinkPoly.IsHomflyPT ((isUnit_T (1 : ℤ)).unit ^ n) (T 1 - T (-1)) F) {k : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o L) :
    (T 1 - T (-1)) * Homfly.quantumLinkPolynomial n L = (T n - T (-n)) * F ⟨D, o⟩ := by
  obtain ⟨Q, hQ, hQF⟩ :=
    Homfly.exists_isHomflyPolynomial_of_isHomflyPT Homfly.isLeftRegular_T_sub_T_neg hF
  have h1 : Homfly.quantumSubstitution n (Homfly.polynomial L) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (Q k L) := by
    refine Homfly.map_polynomial_eq_of_isHomflyPolynomial _ _ ?_ ?_
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 Homfly.T_sub_T_neg_ne_zero) hQ L
    · rw [Homfly.quantumSubstitution, eval₂_C, RingHom.comp_apply, eval₂_T, ← zpow_mul,
        neg_mul_neg, mul_one]
    · rw [Homfly.quantumSubstitution, eval₂_T, zpow_one, Units.val_mk0]
  have h2 : Homfly.quantumLinkPolynomial n L = Homfly.quantumUnknotValue n * F ⟨D, o⟩ := by
    refine IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
      ((Classical.choose_spec (Homfly.exists_algebraMap_eq_quantumSpecialization n L)).trans ?_)
    rw [Homfly.quantumSpecialization, h1, hQF k L ⟨D, o⟩ hD, map_mul]
  rw [h2, Homfly.quantumUnknotValue, if_neg hn.ne', abs_of_pos hn, ← mul_assoc,
    T_sub_T_neg_mul_qInt]

/-- **The Euler characteristic.**  For an oriented diagram `D` of a link `L` of the 3-sphere the
alternating sum of the dimensions of the spaces `Hₙ^{i,j}(D)` over `i` is the coefficient of
`q ^ j` in the quantum `sl(n)` link polynomial of `L` with `q` and `q⁻¹` exchanged. -/
theorem finsum_negOnePow_finrank_eq_coeff_invert {n : ℕ} (hn : 0 < n) {k : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o L) (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank ℚ (linkHomology n D o i j) : ℤ) =
      (invert (Homfly.quantumLinkPolynomial n L)).coeff j := by
  have hc : 0 < D.numComponentsB := by rw [hD.numComponents_eq]; exact k.succ_pos
  have hp : D.IsPlanar := by obtain ⟨L', -, hL'⟩ := hD; exact hL'.isPlanar
  obtain ⟨u, v, χ, hu, hv, hχ, h⟩ :=
    Checks.KhovanovRozansky.exists_eulerCharacteristic_linkHomology n D o hc
  rw [← hχ]
  -- a HOMFLY-PT function with values in the Laurent polynomials
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT (R := LaurentPolynomial ℤ)
    ((isUnit_T (1 : ℤ)).unit ^ (n : ℤ)) (T 1 - T (-1))
    (QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n)
    (by rw [T_sub_T_neg_mul_qInt, ← zpow_neg, Homfly.val_unit_T_zpow, Homfly.val_unit_T_zpow])
  have hP := mul_quantumLinkPolynomial (by exact_mod_cast hn) hF hD
  -- the Laurent polynomials as Laurent series, with `q` and `q⁻¹` exchanged
  let t : (LaurentSeries ℤ)ˣ := ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl, by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl⟩
  have ht : (t : LaurentSeries ℤ) = HahnSeries.single 1 1 := rfl
  let ι : LaurentPolynomial ℤ →+* LaurentSeries ℤ :=
    (eval₂ HahnSeries.C t).comp (invert (R := ℤ)).toRingEquiv.toRingHom
  have hι : ∀ i : ℤ, ι (T i) = HahnSeries.single (-i) 1 := fun i => by
    show eval₂ HahnSeries.C t (invert (T i)) = _
    rw [invert_T, eval₂_T, val_zpow_eq_single ht]
  have hu' : ι (T 1 - T (-1)) = -(u : LaurentSeries ℤ) := by
    rw [map_sub, hι, hι, hu, neg_neg, neg_sub]
  -- the two HOMFLY-PT functions with values in the Laurent series agree
  have h1 := isHomflyPT_neg (hF.map ι)
  have h2 := (LinkPoly.isHomflyPT_homflyPT (a := Units.map (C : LaurentPolynomial ℤ →+*
    LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom (isUnit_T 1).unit) rfl).map
    (eval₂ (eval₂ HahnSeries.C v) u)
  have e1 : Units.map (ι : LaurentPolynomial ℤ →* LaurentSeries ℤ)
      ((isUnit_T (1 : ℤ)).unit ^ (n : ℤ)) = v :=
    Units.ext ((congrArg ι (Homfly.val_unit_T_zpow n)).trans ((hι n).trans hv.symm))
  have e2 : Units.map (eval₂ (eval₂ HahnSeries.C v) u :
      LaurentPolynomial (LaurentPolynomial ℤ) →* LaurentSeries ℤ)
      (Units.map (C : LaurentPolynomial ℤ →+*
        LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom (isUnit_T 1).unit) = v :=
    Units.ext (by
      show eval₂ (eval₂ HahnSeries.C v) u (C (T 1)) = v
      rw [eval₂_C, eval₂_T, zpow_one])
  rw [e1, hu', neg_neg] at h1
  rw [e2, eval₂_T, zpow_one] at h2
  have h3 := h2.eq_of_isPlanar u.isUnit.isRegular.left h1 D o hp (by
    by_contra h0
    have h0' : D.numCrossings = 0 ∧ D.loops = 0 := by omega
    rw [numComponents_of_numCrossings_eq_zero D h0'.1, h0'.2] at hc
    exact hc.false)
  -- the comparison
  have h4 : χ = ι (Homfly.quantumLinkPolynomial n L) := by
    refine u.isUnit.mul_left_cancel (h.trans ?_)
    have h5 := congrArg ι hP
    rw [map_mul, map_mul, hu', map_sub, hι, hι, neg_neg] at h5
    have h6 : ((-1 : LaurentSeries ℤ) ^ (D.numComponentsB + 1)) *
        (-1) ^ (D.numComponentsB + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h3' : eval₂ (eval₂ HahnSeries.C v) u (LinkPoly.homflyPT D o) =
      (-1) ^ (D.numComponentsB + 1) * ι (F ⟨D, o⟩) := h3
    rw [h3']
    linear_combination (HahnSeries.single (n : ℤ) 1 - HahnSeries.single (-(n : ℤ)) 1) *
      ι (F ⟨D, o⟩) * h6 + h5
  rw [h4]
  exact coeff_eval₂_C ht _ j

end FurtherTheorems.KREuler
