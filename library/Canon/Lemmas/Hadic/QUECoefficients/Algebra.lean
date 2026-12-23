/-
The topological Hopf algebra with given coefficients.
-/
import Canon.Lemmas.Hadic.QUECoefficients

/-!
# The topological Hopf algebra of a family of coefficients

A `QUEAlgebra` is a family of coefficients that satisfies the laws of a Hopf algebra.  The module
`U(g)⟦h⟧` with the multiplication given by these coefficients is an algebra over `k⟦X⟧`, `h = X`,
and the other coefficients are those of a coproduct, a counit and an antipode of this algebra.

* `QUEAlgebra.Total`: the algebra.
* `QUEAlgebra.exists_isCoefficients`: the coproduct, the counit and the antipode.
-/

open PowerSeries FormalHom FormalHom.Series Hadic
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst seriesPairMul)

noncomputable section

namespace QUEAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] (Q : QUEAlgebra k g)

/-- The multiplication of `Q` is associative. -/
theorem ofHom_mul_assoc (x y z : Series (UniversalEnvelopingAlgebra k g)) :
    ofHom Q.mul (FormalHom.Series.tmul k (ofHom Q.mul (FormalHom.Series.tmul k x y)) z) =
      ofHom Q.mul (FormalHom.Series.tmul k x (ofHom Q.mul (FormalHom.Series.tmul k y z))) := by
  have h := congrArg (ofHom · (FormalHom.Series.tmul k (FormalHom.Series.tmul k x y) z)) Q.mul_assoc
  simpa only [ofHom_seriesComp, ofHom_assoc_tmul, ofHom_seriesTensor_tmul,
    ofHom_seriesConst_id] using h

/-- The unit of `Q` is a left unit. -/
theorem ofHom_unit_mul (x : Series (UniversalEnvelopingAlgebra k g)) :
    ofHom Q.mul (FormalHom.Series.tmul k (ofHom Q.unit (oneSeries k)) x) = x := by
  have h := congrArg (ofHom · (FormalHom.Series.tmul k (oneSeries k) x)) Q.unit_mul
  simpa only [ofHom_seriesComp, ofHom_lid_tmul, ofHom_seriesTensor_tmul,
    ofHom_seriesConst_id] using h

/-- The unit of `Q` is a right unit. -/
theorem ofHom_mul_unit (x : Series (UniversalEnvelopingAlgebra k g)) :
    ofHom Q.mul (FormalHom.Series.tmul k x (ofHom Q.unit (oneSeries k))) = x := by
  have h := congrArg (ofHom · (FormalHom.Series.tmul k x (oneSeries k))) Q.mul_unit
  simpa only [ofHom_seriesComp, ofHom_rid_tmul, ofHom_seriesTensor_tmul,
    ofHom_seriesConst_id] using h

/-- The module `U(g)⟦h⟧`, to carry the multiplication of `Q`. -/
def Total (_ : QUEAlgebra k g) : Type _ :=
  Series (UniversalEnvelopingAlgebra k g)

namespace Total

instance instAddCommGroup : AddCommGroup Q.Total :=
  inferInstanceAs (AddCommGroup (Series (UniversalEnvelopingAlgebra k g)))

instance : Module k⟦X⟧ Q.Total :=
  inferInstanceAs (Module k⟦X⟧ (Series (UniversalEnvelopingAlgebra k g)))

/-- The multiplication of `Q`, as a bilinear map. -/
def mulBilin : Q.Total →ₗ[k⟦X⟧] Q.Total →ₗ[k⟦X⟧] Q.Total :=
  (tmulBilin k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).compr₂
    (ofHom Q.mul)

instance : Ring Q.Total where
  __ := instAddCommGroup Q
  mul x y := mulBilin Q x y
  one := ofHom Q.unit (oneSeries k)
  left_distrib x y z := map_add (mulBilin Q x) y z
  right_distrib x y z := LinearMap.map_add₂ (mulBilin Q) x y z
  zero_mul x := LinearMap.map_zero₂ (mulBilin Q) x
  mul_zero x := map_zero (mulBilin Q x)
  mul_assoc := Q.ofHom_mul_assoc
  one_mul := Q.ofHom_unit_mul
  mul_one := Q.ofHom_mul_unit

instance : Algebra k⟦X⟧ Q.Total :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mulBilin Q) r x y)
    fun r x y => map_smul (mulBilin Q x) r y

/-- The coordinates of the algebra of `Q`. -/
def coordinates : Coordinates k (UniversalEnvelopingAlgebra k g) Q.Total :=
  LinearEquiv.refl k⟦X⟧ (Series (UniversalEnvelopingAlgebra k g))

end Total

variable {Q} {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {e : Coordinates k (UniversalEnvelopingAlgebra k g) A}

/-- An algebra whose product and unit have the coefficients of `Q` has a coproduct, a counit and an
antipode with the coefficients of `Q`. -/
theorem exists_isCoefficients_of_mul (hmul : ∀ x y : Series (UniversalEnvelopingAlgebra k g),
      e x * e y = e (ofHom Q.mul (FormalHom.Series.tmul k x y)))
    (hunit : 1 = e (ofHom Q.unit (oneSeries k))) : ∃ Δ ε S, Q.IsCoefficients e Δ ε S := by
  have h₁ (x y : Series (UniversalEnvelopingAlgebra k g)) :
      ofHom Q.comul (ofHom Q.mul (FormalHom.Series.tmul k x y)) =
        ofHom (seriesPairMul Q.mul Q.mul)
          (FormalHom.Series.tmul k (ofHom Q.comul x) (ofHom Q.comul y)) := by
    have h := congrArg (ofHom · (FormalHom.Series.tmul k x y)) Q.comul_mul
    simp only [ofHom_seriesComp, ofHom_seriesTensor_tmul] at h
    rw [h, seriesPairMul, ofHom_seriesComp]
  have h₂ : ofHom Q.comul (ofHom Q.unit (oneSeries k)) =
      FormalHom.Series.tmul k (ofHom Q.unit (oneSeries k)) (ofHom Q.unit (oneSeries k)) := by
    have h := congrArg (ofHom · (oneSeries k)) Q.comul_unit
    simpa only [ofHom_seriesComp, ofHom_lid_symm, ofHom_seriesTensor_tmul] using h
  let Δ : A →ₐ[k⟦X⟧] completedTensor k A A :=
    AlgHom.ofLinearMap ((tensorEquiv e e).toLinearMap ∘ₗ ofHom Q.comul ∘ₗ e.symm.toLinearMap)
      (by
        change tensorEquiv e e (ofHom Q.comul (e.symm 1)) = 1
        rw [hunit, LinearEquiv.symm_apply_apply, h₂, tensorEquiv_tmul, ← hunit, tmul_one_one])
      fun a b => by
        obtain ⟨x, rfl⟩ := e.surjective a
        obtain ⟨y, rfl⟩ := e.surjective b
        change tensorEquiv e e (ofHom Q.comul (e.symm (e x * e y))) =
          tensorEquiv e e (ofHom Q.comul (e.symm (e x))) *
            tensorEquiv e e (ofHom Q.comul (e.symm (e y)))
        rw [hmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, h₁, tensorEquiv_mul e e hmul hmul]
  have h₃ (x y : Series (UniversalEnvelopingAlgebra k g)) :
      ofHom Q.counit (ofHom Q.mul (FormalHom.Series.tmul k x y)) =
        ofHom (seriesConst (TensorProduct.lid k k).toLinearMap)
          (FormalHom.Series.tmul k (ofHom Q.counit x) (ofHom Q.counit y)) := by
    have h := congrArg (ofHom · (FormalHom.Series.tmul k x y)) Q.counit_mul
    simpa only [ofHom_seriesComp, ofHom_seriesTensor_tmul] using h
  have h₄ : ofHom Q.counit (ofHom Q.unit (oneSeries k)) = oneSeries k := by
    have h := congrArg (ofHom · (oneSeries k)) Q.counit_unit
    simpa only [ofHom_seriesComp, ofHom_seriesConst_id] using h
  let ε : A →ₐ[k⟦X⟧] k⟦X⟧ :=
    AlgHom.ofLinearMap ((scalarCoordinates k).toLinearMap ∘ₗ ofHom Q.counit ∘ₗ e.symm.toLinearMap)
      (by
        change scalarCoordinates k (ofHom Q.counit (e.symm 1)) = 1
        rw [hunit, LinearEquiv.symm_apply_apply, h₄, scalarCoordinates_oneSeries])
      fun a b => by
        obtain ⟨x, rfl⟩ := e.surjective a
        obtain ⟨y, rfl⟩ := e.surjective b
        change scalarCoordinates k (ofHom Q.counit (e.symm (e x * e y))) =
          scalarCoordinates k (ofHom Q.counit (e.symm (e x))) *
            scalarCoordinates k (ofHom Q.counit (e.symm (e y)))
        rw [hmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, h₃, scalarCoordinates_lid_tmul]
  exact ⟨Δ, ε, e.toLinearMap ∘ₗ ofHom Q.antipode ∘ₗ e.symm.toLinearMap, hmul, hunit,
    fun x => congrArg (fun x => tensorEquiv e e (ofHom Q.comul x)) (e.symm_apply_apply x),
    fun x => congrArg (fun x => scalarCoordinates k (ofHom Q.counit x)) (e.symm_apply_apply x),
    fun x => congrArg (fun x => e (ofHom Q.antipode x)) (e.symm_apply_apply x)⟩

variable (Q) in
/-- Every QUE algebra given by coefficients comes from a topological Hopf algebra. -/
theorem exists_isCoefficients : ∃ Δ ε S, Q.IsCoefficients (Total.coordinates Q) Δ ε S :=
  exists_isCoefficients_of_mul (fun _ _ => rfl) rfl

end QUEAlgebra
