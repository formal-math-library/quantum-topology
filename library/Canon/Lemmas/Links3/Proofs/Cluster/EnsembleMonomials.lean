import Canon.Cluster.EnsembleMap
import Canon.Cluster.FeedAMutationParts
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.MonomialRun

/-!
# The monomials of an exchange matrix

The monomials of the rows of an exchange matrix are the coordinates of the cluster ensemble map,
and the sum of the two monomials of an exchange relation is `A_k⁺ + A_k⁻`.

## Main statements

* `Published3.Links.EnsembleMonomials.coordinate_ensembleMap`: the coordinates of the image of a
  point of the split torus under the cluster ensemble map are the monomials of the rows.
* `Published3.Links.EnsembleMonomials.exists_coordinate`: all non-zero elements of a field are the
  coordinates of a point.
* `Published3.Links.EnsembleMonomials.exchangeSum_eq`: the exchange sum is `A_k⁺ + A_k⁻`.
* `Published3.Links.EnsembleMonomials.exists_coordinateSeed`, `exists_feed`: every skew-symmetric
  integer matrix is the exchange matrix of a seed and of a feed.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Cluster GarsideBaxter.DonaldsonThomas

namespace Published3.Links.EnsembleMonomials

variable {I : Type u}

/-- The coordinates of a point of the split torus with values in a field. -/
def coordinate {K : Type u} [Field K] (x : Spec (CommRingCat.of K) ⟶ splitTorus I) (i : I) : K :=
  (Spec.preimage x).hom (AddMonoidAlgebra.single (Finsupp.single i 1) 1)

/-- Non-zero elements of a field are the coordinates of a point of the split torus. -/
theorem exists_coordinate {K : Type u} [Field K] {a : I → K} (ha : ∀ i, a i ≠ 0) :
    ∃ x : Spec (CommRingCat.of K) ⟶ splitTorus I, coordinate x = a := by
  let ψ : (I →₀ ℤ) →+ Additive Kˣ :=
    Finsupp.liftAddHom fun i => zmultiplesHom _ (Additive.ofMul (Units.mk0 (a i) (ha i)))
  let φ := AddMonoidAlgebra.lift ℤ K (I →₀ ℤ) ((Units.coeHom K).comp ψ.toMultiplicativeLeft)
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), funext fun i => ?_⟩
  rw [coordinate, Spec.preimage_map]
  change φ _ = _
  simp [φ, ψ]

variable [Fintype I]

/-- A ring homomorphism out of the Laurent polynomials takes a monomial to the product of the
powers of the values of the coordinates. -/
theorem map_single {K : Type*} [Field K] (φ : AddMonoidAlgebra ℤ (I →₀ ℤ) →+* K) (v : I →₀ ℤ) :
    φ (AddMonoidAlgebra.single v 1) =
      ∏ j, φ (AddMonoidAlgebra.single (Finsupp.single j 1) 1) ^ v j := by
  let ψ : Multiplicative (I →₀ ℤ) →* Kˣ :=
    ((φ : AddMonoidAlgebra ℤ (I →₀ ℤ) →* K).comp (AddMonoidAlgebra.of ℤ (I →₀ ℤ))).toHomUnits
  have h : Multiplicative.ofAdd v =
      ∏ j, Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) ^ v j := by
    conv_lhs => rw [← Finsupp.univ_sum_single v]
    rw [ofAdd_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have := congrArg Units.val (congrArg ψ h)
  rw [map_prod, Units.coe_prod] at this
  simp only [map_zpow, Units.val_zpow_eq_zpow_val] at this
  exact this

/-- The coordinates of the image of a point under the cluster ensemble map are the monomials of
the rows of the exchange matrix. -/
theorem coordinate_ensembleMap {K : Type u} [Field K] (s : CoordinateSeed I)
    (x : Spec (CommRingCat.of K) ⟶ splitTorus I) :
    coordinate (x ≫ s.ensembleMap) = monomialPoint (Matrix.of s.exponent) (coordinate x) := by
  funext i
  have h : s.ensemblePullback (AddMonoidAlgebra.single (Finsupp.single i 1) 1) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (s.exponent i)) 1 := by
    simp [CoordinateSeed.ensemblePullback, CoordinateSeed.ensembleCharacter]
  rw [coordinate, CoordinateSeed.ensembleMap, Spec.preimage_comp, Spec.preimage_map]
  change (Spec.preimage x).hom (s.ensemblePullback _) = _
  rw [h, map_single]
  rfl

/-- Every skew-symmetric integer matrix is the exchange matrix of a seed. -/
theorem exists_coordinateSeed (ε : Matrix I I ℤ) (hε : ∀ i j, ε i j = -ε j i) :
    ∃ s : CoordinateSeed I, Matrix.of s.exponent = ε :=
  ⟨⟨∅, fun i j => ε i j, 1, fun i j _ => ⟨ε i j, rfl⟩, fun _ => one_pos, fun i j => by
    simp [hε i j]⟩, by ext i j; simp [CoordinateSeed.exponent]⟩

/-- The exchange sum is the sum of the two monomials `A_k⁺` and `A_k⁻` of a feed. -/
theorem exchangeSum_eq {K : Type*} [Field K] [DecidableEq I] (f : Feed I) (k : I) (a : I → K) :
    exchangeSum f.ε k a = (f.aMutationParts k a).1.1 + (f.aMutationParts k a).1.2 :=
  rfl

/-- Every skew-symmetric integer matrix is the matrix of a feed. -/
theorem exists_feed (ε : Matrix I I ℤ) (hε : ∀ i j, ε i j = -ε j i) : ∃ f : Feed I, f.ε = ε :=
  ⟨⟨ε, 1, fun _ => one_pos, fun i j => by simp [hε i j]⟩, rfl⟩

end Published3.Links.EnsembleMonomials
