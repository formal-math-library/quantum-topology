/-
Maps of tensor products on simple tensors.
-/
import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.FieldTheoryResults.ConformalNets.Tensor

/-!
# Maps of tensor products on simple tensors

The maps of spatial tensor products that act on the factors, exchange them or move the brackets have
the expected values on an element that corresponds to `x ⊗ y`.
-/

open VonNeumannAlgebra ConformalNet

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
  {N : VonNeumannAlgebra K}

/-- The first factor of a spatial tensor product is a subring. -/
theorem leftFactor_mul (x y : M.toStarSubalgebra) :
    leftFactor N (x * y) = leftFactor N x * leftFactor N y :=
  Subtype.ext (HilbertTensor.ext fun _ _ => by simp [leftFactor])

/-- The second factor of a spatial tensor product is a subring. -/
theorem rightFactor_mul (x y : N.toStarSubalgebra) :
    rightFactor M (x * y) = rightFactor M x * rightFactor M y :=
  Subtype.ext (HilbertTensor.ext fun _ _ => by simp [rightFactor])

end VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {M N R M' N' R' T U P P' : VonNeumannAlgCat.{0}}
  {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}

/-- An element that corresponds to `x ⊗ y` is a product of elements of the two factors. -/
theorem exists_factors (hι : Function.Bijective ι.toStarAlgHom) {z x y}
    (h : ι z = leftFactor _ x * rightFactor _ y) :
    ∃ a b, z = a * b ∧ ι a = leftFactor _ x ∧ ι b = rightFactor _ y := by
  obtain ⟨a, ha⟩ := hι.2 (leftFactor _ x)
  obtain ⟨b, hb⟩ := hι.2 (rightFactor _ y)
  exact ⟨a, b, hι.1 (h.trans ((map_mul _ _ _).trans (congrArg₂ _ ha hb)).symm), ha, hb⟩

/-- A tensor product of homomorphisms carries `x ⊗ y` to `φ x ⊗ ψ y`. -/
theorem IsTensorMap.apply_mul {ι' : NormalStarAlgHom U.alg (spatialTensor M'.alg N'.alg)}
    {φ : NormalStarAlgHom M.alg M'.alg} {ψ : NormalStarAlgHom N.alg N'.alg}
    {χ : NormalStarAlgHom T.alg U.alg} (hχ : IsTensorMap ι ι' φ ψ χ) {z x y}
    (h : ι z = leftFactor _ x * rightFactor _ y) :
    ι' (χ z) = leftFactor _ (φ x) * rightFactor _ (ψ y) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_factors hχ.source h
  exact (congrArg _ (map_mul _ a b)).trans
    ((map_mul _ _ _).trans (congrArg₂ _ (hχ.left a x ha) (hχ.right b y hb)))

/-- A map that exchanges the factors carries `x ⊗ y` to `y ⊗ x`. -/
theorem IsExchangeMap.apply_mul {ι' : NormalStarAlgHom U.alg (spatialTensor N.alg M.alg)}
    {χ : NormalStarAlgHom T.alg U.alg} (hχ : IsExchangeMap ι ι' χ) {z x y}
    (h : ι z = leftFactor _ x * rightFactor _ y) :
    ι' (χ z) = leftFactor _ y * rightFactor _ x := by
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_factors hχ.source h
  exact (congrArg _ (map_mul _ a b)).trans ((map_mul _ _ _).trans ((congrArg₂ _ (hχ.left a x ha)
    (hχ.right b y hb)).trans (commute_leftFactor_rightFactor y x).symm))

/-- A map that moves the brackets carries `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem IsReassociationMap.apply_mul {π : NormalStarAlgHom P.alg (spatialTensor T.alg R.alg)}
    {κ : NormalStarAlgHom U.alg (spatialTensor N.alg R.alg)}
    {π' : NormalStarAlgHom P'.alg (spatialTensor M.alg U.alg)}
    {χ : NormalStarAlgHom P.alg P'.alg} (hχ : IsReassociationMap ι π κ π' χ) {t u p x y z}
    (ht : ι t = leftFactor _ x * rightFactor _ y) (hu : κ u = leftFactor _ y * rightFactor _ z)
    (hp : π p = leftFactor _ t * rightFactor _ z) :
    π' (χ p) = leftFactor _ x * rightFactor _ u := by
  obtain ⟨c, d, rfl, hc, hd⟩ := exists_factors hχ.source hp
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_factors hχ.source_left ht
  obtain ⟨v, w, rfl, hv, hw⟩ := exists_factors hχ.target_right hu
  obtain ⟨c₁, h₁⟩ := hχ.source.2 (leftFactor _ a)
  obtain ⟨c₂, h₂⟩ := hχ.source.2 (leftFactor _ b)
  obtain rfl : c = c₁ * c₂ := hχ.source.1 (hc.trans
    ((leftFactor_mul a b).trans ((map_mul π.toStarAlgHom c₁ c₂).trans (congrArg₂ _ h₁ h₂)).symm))
  refine ((congrArg _ ((map_mul χ.toStarAlgHom (c₁ * c₂) d).trans
    (congrArg (· * _) (map_mul _ c₁ c₂)))).trans ((map_mul π'.toStarAlgHom _ _).trans
      (congrArg (· * _) (map_mul _ _ _)))).trans ?_
  refine (congrArg₂ _ (congrArg₂ _ (hχ.left x a c₁ ha h₁) (hχ.middle y b c₂ v hb h₂ hv))
    (hχ.right z d w hd hw)).trans ((mul_assoc _ _ _).trans (congrArg _ (rightFactor_mul _ _).symm))

end FieldTheoryResults.ConformalNets
