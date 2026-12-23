/-
Twist equivalence of quasi-bialgebras for a completed tensor product is an equivalence relation.
-/
import Canon.Lemmas.FurtherNotions.AdicTwist.Transport
import Canon.Lemmas.FurtherNotions.AdicTwist.Twist

/-!
# Twist equivalence for a completed tensor product

Let `I` be an ideal of a commutative ring `k`. A quasi-bialgebra for the `I`-adically completed
tensor product is twist equivalent to another one when it is isomorphic to a twist of it. This
relation is reflexive, symmetric and transitive (`FurtherNotions.AdicTwist.completed_refl`,
`FurtherNotions.AdicTwist.completed_symm`, `FurtherNotions.AdicTwist.completed_trans`). The proof inverts
and composes twists (`FurtherNotions.AdicTwist.isTwistedBy_inv`, `FurtherNotions.AdicTwist.isTwistedBy_mul`)
and carries them along isomorphisms (`FurtherNotions.AdicTwist.exists_isTwistedBy_map`).
-/

open scoped TensorProduct

open AdicAlgebra Hopf Hopf.QuasiBialgebra

namespace FurtherNotions.AdicTwist

noncomputable section

variable {k : Type*} [CommRing k] {I : Ideal k} {H H' H'' : Type*} [Ring H] [Algebra k H] [Ring H']
  [Algebra k H'] [Ring H''] [Algebra k H'']

section Compose

variable {Q P : AdicQuasiBialgebra I H} {J : (completion I (H ⊗[k] H))ˣ}

/-- The twisted associator as an invertible element. -/
theorem associator_eq_of_isTwistedBy (h : Q.IsTwistedBy J P.comul P.associator.val) :
    P.associator = (Units.map (oneTensor I H).toMonoidHom J)⁻¹ *
      (Units.map (comulRight I H Q.comul).toMonoidHom J)⁻¹ * Q.associator *
      Units.map (comulLeft I Q.comul).toMonoidHom J * Units.map (tensorOne I H).toMonoidHom J :=
  Units.ext h.associator

/-- If `P` is the twist of `Q` by `J`, then `Q` is the twist of `P` by `J⁻¹`. -/
theorem isTwistedBy_inv (h : Q.IsTwistedBy J P.comul P.associator.val) (hε : P.counit = Q.counit) :
    P.IsTwistedBy J⁻¹ Q.comul Q.associator.val where
  counit_left := hε ▸ map_units_inv_eq_one _ J h.counit_left
  counit_right := hε ▸ map_units_inv_eq_one _ J h.counit_right
  comul x := by
    rw [h.comul, inv_inv, mul_assoc, mul_assoc, Units.mul_inv, mul_one, ← mul_assoc, Units.mul_inv,
      one_mul]
  associator := by
    rw [show P.comul = conjHom Q.comul J from AlgHom.ext h.comul]
    refine congrArg Units.val (?_ : Q.associator =
      (Units.map (oneTensor I H).toMonoidHom J⁻¹)⁻¹ *
        (Units.map (comulRight I H (conjHom Q.comul J)).toMonoidHom J⁻¹)⁻¹ * P.associator *
        Units.map (comulLeft I (conjHom Q.comul J)).toMonoidHom J⁻¹ *
        Units.map (tensorOne I H).toMonoidHom J⁻¹)
    simp only [units_map_comulRight_conjHom, units_map_comulLeft_conjHom,
      associator_eq_of_isTwistedBy h, map_inv]
    group

/-- If `P` is the twist of `Q` by `J`, then the twist of `P` by `K` is the twist of `Q` by `J K`. -/
theorem isTwistedBy_mul (h : Q.IsTwistedBy J P.comul P.associator.val) (hε : P.counit = Q.counit)
    {K : (completion I (H ⊗[k] H))ˣ} {Δ : H →ₐ[k] completion I (H ⊗[k] H)}
    {Φ : completion I ((H ⊗[k] H) ⊗[k] H)} (h' : P.IsTwistedBy K Δ Φ) :
    Q.IsTwistedBy (J * K) Δ Φ where
  counit_left := by
    rw [Units.val_mul, map_mul, h.counit_left, ← hε, h'.counit_left, mul_one]
  counit_right := by
    rw [Units.val_mul, map_mul, h.counit_right, ← hε, h'.counit_right, mul_one]
  comul x := by
    rw [h'.comul, h.comul, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  associator := by
    rw [h'.associator, show P.comul = conjHom Q.comul J from AlgHom.ext h.comul]
    refine congrArg Units.val (?_ :
      (Units.map (oneTensor I H).toMonoidHom K)⁻¹ *
        (Units.map (comulRight I H (conjHom Q.comul J)).toMonoidHom K)⁻¹ * P.associator *
        Units.map (comulLeft I (conjHom Q.comul J)).toMonoidHom K *
        Units.map (tensorOne I H).toMonoidHom K =
      (Units.map (oneTensor I H).toMonoidHom (J * K))⁻¹ *
        (Units.map (comulRight I H Q.comul).toMonoidHom (J * K))⁻¹ * Q.associator *
        Units.map (comulLeft I Q.comul).toMonoidHom (J * K) *
        Units.map (tensorOne I H).toMonoidHom (J * K))
    simp only [units_map_comulRight_conjHom, units_map_comulLeft_conjHom,
      associator_eq_of_isTwistedBy h, map_mul]
    group

end Compose

section Inverse

/-- The maps of completed tensor squares induced by an isomorphism and by its inverse are inverse to
each other. -/
theorem map_two_symm (e : H ≃ₐ[k] H') (x : completion I (H ⊗[k] H)) :
    map I (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom)
      (map I (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) x) = x := by
  have h : (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).comp
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) = AlgHom.id k (H ⊗[k] H) := by
    ext y <;> simp
  rw [map_map, h, map_id]
  rfl

/-- The maps of completed tensor cubes induced by an isomorphism and by its inverse are inverse to
each other. -/
theorem map_three_symm (e : H ≃ₐ[k] H') (x : completion I ((H ⊗[k] H) ⊗[k] H)) :
    map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom)
      e.symm.toAlgHom) (map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.toAlgHom
        e.toAlgHom) e.toAlgHom) x) = x := by
  have h : (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom)
      e.symm.toAlgHom).comp (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.toAlgHom
        e.toAlgHom) e.toAlgHom) = AlgHom.id k ((H ⊗[k] H) ⊗[k] H) := by
    ext y <;> simp
  rw [map_map, h, map_id]
  rfl

variable {P : AdicQuasiBialgebra I H} {Q' : AdicQuasiBialgebra I H'} {e : H ≃ₐ[k] H'}

/-- The inverse of an isomorphism that preserves the comultiplications preserves them. -/
theorem comul_symm
    (h : ∀ x, Q'.comul (e x) = map I (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) (P.comul x))
    (y : H') : P.comul (e.symm y) =
      map I (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom) (Q'.comul y) := by
  have h' := h (e.symm y)
  rw [e.apply_symm_apply] at h'
  rw [h', map_two_symm]

/-- The inverse of an isomorphism that preserves the counits preserves them. -/
theorem counit_symm (h : ∀ x, Q'.counit (e x) = P.counit x) (y : H') :
    P.counit (e.symm y) = Q'.counit y := by
  rw [← h, e.apply_symm_apply]

/-- The inverse of an isomorphism that preserves the associators preserves them. -/
theorem associator_symm
    (h : map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom)
      e.toAlgHom) P.associator.val = Q'.associator.val) :
    map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom)
      e.symm.toAlgHom) Q'.associator.val = P.associator.val := by
  rw [← h, map_three_symm]

end Inverse

/-- **Twists along algebra maps.** Let `f : H → H'` be an algebra map that preserves the
comultiplications, the counits and the associators of `P` and `Q'`, and let `P₁` be the twist of `P`
by `K`. Then `(f ⊗ f)(K)` is a twist for `Q'`, and `f` preserves the comultiplications and the
associators of `P₁` and of the twist of `Q'` by it. -/
theorem exists_isTwistedBy_map {P P₁ : AdicQuasiBialgebra I H} {Q' : AdicQuasiBialgebra I H'}
    {f : H →ₐ[k] H'} (hΔ : ∀ x, Q'.comul (f x) = map I (Algebra.TensorProduct.map f f) (P.comul x))
    (hε : ∀ x, Q'.counit (f x) = P.counit x)
    (hΦ : map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) P.associator.val =
      Q'.associator.val)
    {K : (completion I (H ⊗[k] H))ˣ} (hK : P.IsTwistedBy K P₁.comul P₁.associator.val) :
    ∃ Q₁ : AdicQuasiBialgebra I H', Q₁.counit = Q'.counit ∧
      Q'.IsTwistedBy (Units.map (map I (Algebra.TensorProduct.map f f)).toMonoidHom K) Q₁.comul
        Q₁.associator.val ∧
      (∀ x, Q₁.comul (f x) = map I (Algebra.TensorProduct.map f f) (P₁.comul x)) ∧
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f) P₁.associator.val =
        Q₁.associator.val := by
  obtain ⟨Q₁, h₁, h₂⟩ := exists_isTwistedBy Q'
    (Units.map (map I (Algebra.TensorProduct.map f f)).toMonoidHom K)
    ((counit_left_map hε K.val).trans ((congrArg (map I f) hK.counit_left).trans (map_one _)))
    ((counit_right_map hε K.val).trans ((congrArg (map I f) hK.counit_right).trans (map_one _)))
  exact ⟨Q₁, h₁, h₂, isTwistedBy_map hΔ hΦ hK h₂⟩

section Equivalence

variable {Q : AdicQuasiBialgebra I H} {Q' : AdicQuasiBialgebra I H'}
  {Q'' : AdicQuasiBialgebra I H''}

/-- A quasi-bialgebra for a completed tensor product is twist equivalent to each of its twists. -/
theorem completed_of_isTwistedBy {J : (completion I (H ⊗[k] H))ˣ} {P : AdicQuasiBialgebra I H}
    (hP : P.counit = Q.counit) (h : Q.IsTwistedBy J P.comul P.associator.val) :
    IsTwistEquivalent.completed Q P := by
  have h₂ : Algebra.TensorProduct.map (AlgEquiv.refl : H ≃ₐ[k] H).toAlgHom
      (AlgEquiv.refl : H ≃ₐ[k] H).toAlgHom = AlgHom.id k (H ⊗[k] H) := by
    ext y <;> simp
  have h₃ : Algebra.TensorProduct.map (Algebra.TensorProduct.map
      (AlgEquiv.refl : H ≃ₐ[k] H).toAlgHom (AlgEquiv.refl : H ≃ₐ[k] H).toAlgHom)
      (AlgEquiv.refl : H ≃ₐ[k] H).toAlgHom = AlgHom.id k ((H ⊗[k] H) ⊗[k] H) := by
    ext y <;> simp
  refine ⟨J, P, AlgEquiv.refl, h, hP, fun x => ?_, fun _ => rfl, ?_⟩
  · rw [h₂, map_id]
    rfl
  · rw [h₃, map_id]
    rfl

/-- Twist equivalence for a completed tensor product is reflexive. -/
theorem completed_refl (Q : AdicQuasiBialgebra I H) : IsTwistEquivalent.completed Q Q := by
  refine completed_of_isTwistedBy (J := 1) rfl ⟨map_one _, map_one _, fun x => ?_, ?_⟩
  · rw [inv_one, Units.val_one, one_mul, mul_one]
  · simp only [map_one, inv_one, Units.val_one, one_mul, mul_one]

/-- Twist equivalence for a completed tensor product is symmetric. -/
theorem completed_symm (h : IsTwistEquivalent.completed Q Q') :
    IsTwistEquivalent.completed Q' Q := by
  obtain ⟨J, P, e, h, hP, hΔ, hε, hΦ⟩ := h
  obtain ⟨Q₁, h₁, h₂, h₃, h₄⟩ := exists_isTwistedBy_map (f := e.toAlgHom) hΔ hε hΦ
    (isTwistedBy_inv h hP)
  refine ⟨_, Q₁, e.symm, h₂, h₁, comul_symm h₃, fun y => ?_, associator_symm h₄⟩
  rw [h₁, ← hP]
  exact counit_symm hε y

/-- Twist equivalence for a completed tensor product is transitive. -/
theorem completed_trans (h : IsTwistEquivalent.completed Q Q')
    (h' : IsTwistEquivalent.completed Q' Q'') : IsTwistEquivalent.completed Q Q'' := by
  obtain ⟨J, P, e, h, hP, hΔ, hε, hΦ⟩ := h
  obtain ⟨K, P', e', h', hP', hΔ', hε', hΦ'⟩ := h'
  obtain ⟨Q₁, h₁, h₂, h₃, h₄⟩ := exists_isTwistedBy_map (f := e.symm.toAlgHom) (comul_symm hΔ)
    (counit_symm hε) (associator_symm hΦ) h'
  have h₅ := comul_symm (e := e.symm) h₃
  have h₆ := associator_symm (e := e.symm) h₄
  have h₇ : Algebra.TensorProduct.map (e.trans e').toAlgHom (e.trans e').toAlgHom =
      (Algebra.TensorProduct.map e'.toAlgHom e'.toAlgHom).comp
        (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) := by
    ext y <;> simp
  have h₈ : Algebra.TensorProduct.map (Algebra.TensorProduct.map (e.trans e').toAlgHom
      (e.trans e').toAlgHom) (e.trans e').toAlgHom =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map e'.toAlgHom e'.toAlgHom)
        e'.toAlgHom).comp (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.toAlgHom
          e.toAlgHom) e.toAlgHom) := by
    ext y <;> simp
  refine ⟨J * _, Q₁, e.trans e', isTwistedBy_mul h hP h₂, h₁.trans hP, fun x => ?_, fun x => ?_, ?_⟩
  · rw [h₇, ← map_map]
    exact (hΔ' (e x)).trans (congrArg (map I _) (h₅ x))
  · rw [h₁]
    exact (hε' (e x)).trans ((AlgHom.congr_fun hP' (e x)).trans (hε x))
  · rw [h₈, ← map_map]
    exact (congrArg (map I _) h₆).trans hΦ'

end Equivalence

end

end FurtherNotions.AdicTwist
