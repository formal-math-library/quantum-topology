/-
The fixed-point basis and the Hilbert-scheme invariant for algebraically independent parameters.
-/
import Canon.EllipticHall.HilbertInvariant
import Canon.Lemmas.FurtherNotions.HilbertAction.Localisation

/-!
# The fixed-point basis and localisation

For algebraically independent `q`, `t` in a field of characteristic zero the localised class of
every symmetric function is its expansion in modified Macdonald functions.  The sum over the fixed
points is a principal specialisation, and so is the invariant of every torus knot in every colour.

## Main results

* `FurtherTheory.isFixedPointExpansion_iff`: the classes are expansions in modified functions.
* `FurtherTheory.isModifiedMacdonald_iff`: the classes of the fixed points.
* `FurtherTheory.existsUnique_isFixedPointExpansion`: every symmetric function has one class.
* `FurtherTheory.exteriorEulerSeries_eq`: the sum over the fixed points.
* `FurtherTheory.isHilbertSchemeInvariant_iff_of_colour`: the invariant of a torus knot.
* `FurtherTheory.isHilbertSchemeInvariant_iff`: the same for the colour of one box.
* `FurtherTheory.isHilbertSchemeInvariant_symm`: the exchange of `q` and `t`.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall EllipticHall.HallAlgebra MvPolynomial FurtherNotions.HilbertAction SkeinStructure
  SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- A localised class corresponds to the combination of modified Macdonald functions with its
coefficients. -/
theorem isFixedPointExpansion_iff {f : MvPolynomial ℕ K} {c : YoungDiagram →₀ K} :
    IsFixedPointExpansion q t f c ↔
      AlgebraicIndependent ℚ ![q, t] ∧ FixedPoint.IsFixedPointExpansion q t f c := by
  refine ⟨?_, fun ⟨hqt, h⟩ => exists_isomorphism hqt h⟩
  rintro ⟨A, ρ, Φ, hA, hρ, hΦ, h1, rfl⟩
  exact ⟨hA.independent, isFixedPointExpansion_of_forall
    (isModifiedMacdonald_of_isomorphism hρ hA (Φ := Φ.toLinearMap) hΦ h1) c⟩

/-- **The class of a fixed point** corresponds to its modified Macdonald function. -/
theorem isModifiedMacdonald_iff (hqt : AlgebraicIndependent ℚ ![q, t]) {μ : YoungDiagram}
    {H : MvPolynomial ℕ K} :
    IsModifiedMacdonald q t μ H ↔ IsFixedPointExpansion q t H (Finsupp.single μ 1) := by
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  rw [isFixedPointExpansion_iff, and_iff_right hqt, FixedPoint.isFixedPointExpansion_iff hB,
    Finsupp.sum_single_index (zero_smul K (B μ)), one_smul, hB]

/-- Every symmetric function has exactly one localised class. -/
theorem existsUnique_isFixedPointExpansion (hqt : AlgebraicIndependent ℚ ![q, t])
    (f : MvPolynomial ℕ K) : ∃! c, IsFixedPointExpansion q t f c := by
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  have h : ∀ c, IsFixedPointExpansion q t f c ↔ c = B.repr f := fun c => by
    refine isFixedPointExpansion_iff.trans ((and_iff_right hqt).trans
      ((FixedPoint.isFixedPointExpansion_iff hB).trans ?_))
    rw [← Finsupp.linearCombination_apply, ← B.repr.injective.eq_iff, B.repr_linearCombination,
      eq_comm]
  exact ⟨B.repr f, (h _).2 rfl, fun c hc => (h c).1 hc⟩

/-- The class of a function under the exchange of the axes. -/
theorem isFixedPointExpansion_transpose {f : MvPolynomial ℕ K} {c : YoungDiagram →₀ K}
    (hc : IsFixedPointExpansion q t f c) :
    IsFixedPointExpansion t q f (c.mapDomain YoungDiagram.transpose) := by
  classical
  obtain ⟨hqt, H, hH, rfl⟩ := isFixedPointExpansion_iff.1 hc
  refine isFixedPointExpansion_iff.2 ⟨algebraicIndependent_swap hqt, fun μ => H μ.transpose,
    fun μ hμ => ?_, ?_⟩
  · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hμ)
    simpa only [YoungDiagram.transpose_transpose] using isModifiedMacdonald_transpose hqt (hH ν hν)
  · refine ((Finsupp.sum_mapDomain_index (h := fun (μ : YoungDiagram) a => a • H μ.transpose)
      (fun μ => zero_smul _ _) fun μ a b => add_smul a b _).trans ?_).symm
    simp only [YoungDiagram.transpose_transpose]

/-- **The sum over the fixed points** for the class of the function `p_k ↦ p_k / (1 - t^(-k))` of
`f` is the principal specialisation of `f` at `t⁻¹`. -/
theorem exteriorEulerSeries_eq {f : MvPolynomial ℕ K} {c : YoungDiagram →₀ K}
    (hc : IsFixedPointExpansion q t (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f) c) :
    HilbertScheme.exteriorEulerSeries q t c = principalSpecialization t⁻¹ Polynomial.X f :=
  have h := isFixedPointExpansion_iff.1 hc
  exteriorEulerSeries_of_isFixedPointExpansion h.1 h.2

/-- **The invariant of a torus knot** in the colour `λ` is the principal specialisation of the
Macdonald function of `λ`, placed on the ray of the knot and applied to `1`. -/
theorem isHilbertSchemeInvariant_iff_of_colour (hqt : AlgebraicIndependent ℚ ![q, t])
    {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {lam : YoungDiagram} {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hco : IsCoprime (n : ℤ) m) {x : Index} (hxn : (x : ℤ × ℤ) = ((n : ℤ), m))
    {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t⁻¹ lam P)
    {ι : MvPolynomial ℕ K →ₐ[K] nonnegative q⁻¹ t} (hι : IsRayMap (fun k => q ^ k - 1) x ι)
    (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ n m hn HS lam ↔
      HS = principalSpecialization t⁻¹ Polynomial.X (ρ (ι P) 1) := by
  obtain rfl : x = ⟨((n : ℤ), m), fun h => hn.ne' (by simpa using congrArg Prod.fst h)⟩ :=
    Subtype.ext hxn
  have hqt' := algebraicIndependent_inv_left hqt
  refine ⟨fun ⟨_, _, P', ι', c, hP', hι', _, hc, e⟩ => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_macdonaldBasis (algebraicIndependent_inv_right hqt)
    obtain rfl : P' = P := ((hB lam _).1 hP').trans ((hB lam _).1 hP).symm
    obtain rfl : ι' = ι :=
      (existsUnique_isRayMap h.not_root _ _ (Int.natCast_nonneg n)).unique hι' hι
    exact e.trans (exteriorEulerSeries_eq hc)
  · rintro rfl
    have hq1 : (q⁻¹)⁻¹ - 1 ≠ 0 := fun e => h.not_root 1 one_pos (by
      rw [pow_one]
      exact inv_eq_one.1 (sub_eq_zero.1 e))
    have hhom := raisesDegree_rayMap (alpha_ne_zero hqt') hq1 (span_isMacdonaldFunction hqt') h
      (Int.natCast_nonneg n) hι (isWeightedHomogeneous_of_isMacdonaldFunction hP) 1 0
      (isWeightedHomogeneous_one K partWeight)
    obtain ⟨c, hcn, hc⟩ := exists_sum_isModifiedMacdonald hqt hhom
    have hc' := isFixedPointExpansion_iff.2 ⟨hqt, hc⟩
    refine ⟨hco, h, P, ι, c, hP, hι, fun μ hμ => (hcn μ hμ).trans ?_, hc',
      (exteriorEulerSeries_eq hc').symm⟩
    simp [mul_comm]

/-- The invariant of a torus knot in the colour of one box is the principal specialisation of
`(q - 1) u_(n,m) · 1`. -/
theorem isHilbertSchemeInvariant_iff (hqt : AlgebraicIndependent ℚ ![q, t])
    {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hco : IsCoprime (n : ℤ) m) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxn : (x : ℤ × ℤ) = ((n : ℤ), m)) (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ n m hn HS ↔
      HS = principalSpecialization t⁻¹ Polynomial.X
        ((q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1) := by
  obtain ⟨B, hB⟩ := exists_macdonaldBasis (algebraicIndependent_inv_right hqt)
  obtain ⟨ι, hι, -⟩ := existsUnique_isRayMap (t := t) h.not_root (fun k => q ^ k - 1) x hx
  rw [isHilbertSchemeInvariant_iff_of_colour hqt h hn hco hxn ((hB _ _).2 rfl) hι,
    rayMap_box h (by decide) ((hB _ _).2 rfl) hx hι, map_smul, LinearMap.smul_apply]

/-- In the colour of one box the invariant is the sum over the fixed points of
`φ ((q - 1) u_(n,m) · 1)`. -/
theorem isHilbertSchemeInvariant_iff_formula (hqt : AlgebraicIndependent ℚ ![q, t])
    {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hco : IsCoprime (n : ℤ) m) (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ n m hn HS ↔
      FixedPoint.IsHilbertSchemeInvariant q t ρ n m hn HS := by
  have hx : ((n : ℤ), m) ≠ 0 := fun h => hn.ne' (by simpa using congrArg Prod.fst h)
  rw [isHilbertSchemeInvariant_iff hqt h hn hco (x := ⟨_, hx⟩) (Int.natCast_nonneg n) rfl]
  refine ⟨?_, fun ⟨_, c, _, hc, e⟩ =>
    e.trans (exteriorEulerSeries_eq (isFixedPointExpansion_iff.2 ⟨hqt, hc⟩))⟩
  rintro rfl
  obtain ⟨c, hcn, hc⟩ := exists_sum_isModifiedMacdonald_apply hqt h (x := ⟨_, hx⟩)
    (Int.natCast_nonneg n) (n := n) rfl
  exact ⟨h, c, hcn, hc, (exteriorEulerSeries_eq (isFixedPointExpansion_iff.2 ⟨hqt, hc⟩)).symm⟩

/-- **The invariants of torus knots are symmetric** in the characters of the torus, up to the factor
of the horizontal operators. -/
theorem isHilbertSchemeInvariant_symm {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    {ρ' : nonnegative t⁻¹ q →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    {n : ℕ} {m : ℤ} {hn : 0 < n} {HS HS' : Polynomial K}
    (h : IsHilbertSchemeInvariant q t ρ n m hn HS)
    (h' : IsHilbertSchemeInvariant t q ρ' n m hn HS') :
    Polynomial.C ((t - 1) * q ^ n) * HS = Polynomial.C ((q - 1) * t ^ n) * HS' := by
  obtain ⟨hco, hρ, _, _, _, -, -, -, h1, -⟩ := id h
  obtain ⟨-, hρ', _, _, _, -, -, -, h1', -⟩ := id h'
  have hqt := (isFixedPointExpansion_iff.1 h1).1
  have hqt' := (isFixedPointExpansion_iff.1 h1').1
  obtain ⟨-, c, -, ⟨H, hH, e⟩, rfl⟩ :=
    (isHilbertSchemeInvariant_iff_formula hqt hρ hn hco HS).1 h
  obtain ⟨-, c', -, ⟨H', hH', e'⟩, rfl⟩ :=
    (isHilbertSchemeInvariant_iff_formula hqt' hρ' hn hco HS').1 h'
  obtain ⟨σ, hσ⟩ := exists_localisation K
  have hs := congrArg (fun T => σ (T 1)) (geometricOperator_symm hqt hρ hρ' hco
    (x := ⟨((n : ℤ), m), fun h => hn.ne' (by simpa using congrArg Prod.fst h)⟩)
    (Int.natCast_nonneg n) rfl)
  simp only [LinearMap.smul_apply, map_smul] at hs
  rw [map_smul, ← geometricOperator_apply hqt, map_one] at e
  rw [map_smul, ← geometricOperator_apply hqt', map_one] at e'
  rw [← (hσ q t hqt).2 c H hH, ← (hσ t q hqt').2 c' H' hH', ← e, ← e', map_smul, map_smul,
    ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, smul_smul, smul_smul,
    show (t - 1) * q ^ n * (q - 1) = (t - 1) * (q - 1) * q ^ n by ring,
    show (q - 1) * t ^ n * (t - 1) = (t - 1) * (q - 1) * t ^ n by ring, mul_smul _ (q ^ n),
    mul_smul _ (t ^ n), hs]

end FurtherTheory

end
