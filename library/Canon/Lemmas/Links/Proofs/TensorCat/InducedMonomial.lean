import Canon.Lemmas.TensorCat.MignardSchauenburg.Objects
import Mathlib.RepresentationTheory.Induced

/-!
# The monomial representations of a semidirect product of two cyclic groups are induced

Let `G` be the semidirect product of `ZMod q` by `ZMod p`, in the coordinates of a
`TensorCat.MignardSchauenburg.Frame`.  For `y` in `ZMod q` the matrices
`TensorCat.MignardSchauenburg.Frame.jRep` form a representation of `G` of dimension `p`.  This is
the representation `Representation.ind` induced from the normal subgroup `ZMod q` by the character
`z ↦ exp (2πi y z / q)`, in the basis given by the elements `(0, -j)` of `G`.

## Main results

* `Published.Links.InducedMonomial.toMatrix_ind`: the matrices of the induced representation.
* `Published.Links.InducedMonomial.indEquiv`: the isomorphism of the two representations.
-/

open TensorCat.MignardSchauenburg

noncomputable section

namespace Published.Links.InducedMonomial

/-- In an induced representation an element of the subgroup can be moved across the tensor
product. -/
theorem indV_mk_mul {k N H A : Type*} [CommRing k] [Group N] [Group H] [AddCommGroup A]
    [Module k A] (φ : N →* H) (ρ : Representation k N A) (n : N) (h : H) (a : A) :
    Representation.IndV.mk φ ρ (φ n * h) (ρ n a) = Representation.IndV.mk φ ρ h a := by
  simpa using! Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular k H).comp φ) ρ) n
    (MonoidAlgebra.single h 1 ⊗ₜ a)

variable {G : Type} [Group G] {p q : ℕ} [NeZero p] [NeZero q] (F : Frame G p q)

/-- The inclusion of the normal subgroup `ZMod q` of the semidirect product. -/
def inclusion : Multiplicative (ZMod q) →* G where
  toFun z := F.elem z.toAdd 0
  map_one' := F.coord.injective (by rw [F.coord_elem, F.coord_one, toAdd_one])
  map_mul' z w := F.coord.injective (by
    rw [F.coord_mul', F.coord_elem, F.coord_elem, F.coord_elem, F.act_zero, one_mul, add_zero,
      toAdd_mul])

omit [NeZero q] in
/-- The subgroup `ZMod q` is the kernel of the projection to the cyclic quotient `ZMod p`. -/
theorem range_inclusion : (inclusion F).range = F.proj.ker := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    exact congrArg Multiplicative.ofAdd (congrArg Prod.snd (F.coord_elem z.toAdd 0))
  · exact fun h => ⟨.ofAdd (F.coord g).1, F.coord.injective ((F.coord_elem _ _).trans
      (Prod.ext rfl (congrArg Multiplicative.toAdd h).symm))⟩

/-- The representation of `ZMod q` by the character `z ↦ exp (2πi y z / q)`. -/
def character (y : ZMod q) : Representation ℂ (Multiplicative (ZMod q)) ℂ where
  toFun z := LinearMap.mulLeft ℂ (rootChar q (y * z.toAdd) : ℂ)
  map_one' := by ext; simp
  map_mul' z w := by ext; simp [mul_add, AddChar.map_add_eq_mul]

/-- The representation of `G` on column vectors by the matrices `Frame.jRep`. -/
def monomial (y : ZMod q) : Representation ℂ G (ZMod p → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (ZMod p) (ZMod p) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp (F.jRep y)

/-- The matrices permute the standard basis, up to roots of unity. -/
theorem monomial_single (y : ZMod q) (g : G) (j : ZMod p) :
    monomial F y g (Pi.single j 1) =
      Pi.single (j + (F.coord g).2)
        (rootChar q ((F.act (-(j + (F.coord g).2)) : ZMod q) * y * (F.coord g).1) : ℂ) := by
  change (F.jRep y g).mulVec (Pi.single j 1) = _
  rw [Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply, Pi.single_apply]
  change (if i - (F.coord g).2 = j then _ else _) = _
  by_cases h : i = j + (F.coord g).2
  · rw [if_pos h, if_pos (sub_eq_iff_eq_add.2 h), h]
  · rw [if_neg h, if_neg fun e => h (sub_eq_iff_eq_add.1 e)]

/-- The normal subgroup acts on the first vector of the standard basis by the character. -/
theorem monomial_inclusion (y : ZMod q) (z : Multiplicative (ZMod q)) :
    monomial F y (inclusion F z) (Pi.single 0 1) = character y z 1 • Pi.single 0 1 := by
  rw [monomial_single, ← Pi.single_smul]
  simp [character, inclusion]

/-- The homomorphism from the induced representation that belongs to the first vector of the
standard basis by Frobenius reciprocity. -/
def ofInduced (y : ZMod q) :
    (Representation.ind (inclusion F) (character y)).IntertwiningMap (monomial F y) :=
  ((Rep.indResHomEquiv (inclusion F) (Rep.of (character y)) (Rep.of (monomial F y))).symm
    (Rep.ofHom ⟨LinearMap.toSpanSingleton ℂ _ (Pi.single 0 1), fun z => by
      ext1
      simpa using! (monomial_inclusion F y z).symm⟩)).hom

/-- The values of the homomorphism from the induced representation. -/
theorem ofInduced_mk (y : ZMod q) (g : G) (a : ℂ) :
    ofInduced F y (Representation.IndV.mk _ _ g a) = a • monomial F y g⁻¹ (Pi.single 0 1) := by
  simp [ofInduced]

/-- The linear map to the induced representation that sends the `j`-th vector of the standard basis
to the class of `(0, -j)`. -/
def toInduced (y : ZMod q) :
    (ZMod p → ℂ) →ₗ[ℂ] Representation.IndV (inclusion F) (character y) :=
  (Pi.basisFun ℂ (ZMod p)).constr ℂ fun j => Representation.IndV.mk _ _ (F.elem 0 (-j)) 1

/-- The values of the linear map to the induced representation. -/
theorem toInduced_single (y : ZMod q) (j : ZMod p) (a : ℂ) :
    toInduced F y (Pi.single j a) = Representation.IndV.mk _ _ (F.elem 0 (-j)) a := by
  have h : (Pi.single j a : ZMod p → ℂ) = a • Pi.basisFun ℂ (ZMod p) j := by
    rw [Pi.basisFun_apply, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [toInduced, h, map_smul, Module.Basis.constr_basis, ← map_smul, smul_eq_mul, mul_one]

omit [NeZero q] in
/-- The coordinates of an inverse. -/
theorem coord_inv (h : G) : F.coord h⁻¹ =
    (-((F.act (-(F.coord h).2) : ZMod q) * (F.coord h).1), -(F.coord h).2) := by
  have e := F.coord_mul' h⁻¹ h
  rw [inv_mul_cancel, F.coord_one, Prod.mk.injEq] at e
  have e₂ : (F.coord h⁻¹).2 = -(F.coord h).2 := eq_neg_of_add_eq_zero_left e.2.symm
  rw [e₂] at e
  exact Prod.ext (eq_neg_of_add_eq_zero_left e.1.symm) e₂

/-- The two maps compose to the identity of the induced representation. -/
theorem toInduced_ofInduced (y : ZMod q) :
    toInduced F y ∘ₗ (ofInduced F y).toLinearMap = LinearMap.id := by
  refine Representation.IndV.hom_ext _ _ fun h => LinearMap.ext_ring ?_
  have h₁ : h = inclusion F (.ofAdd (F.coord h).1) * F.elem 0 (F.coord h).2 :=
    F.coord.injective (by simp [inclusion, F.coord_mul'])
  have h₂ := indV_mk_mul (inclusion F) (character y) (.ofAdd (F.coord h).1)
    (F.elem 0 (F.coord h).2) (rootChar q (-(y * (F.coord h).1)) : ℂ)
  rw [← h₁] at h₂
  change toInduced F y (ofInduced F y (Representation.IndV.mk _ _ h 1)) =
    Representation.IndV.mk _ _ h 1
  rw [ofInduced_mk, one_smul, monomial_single, toInduced_single, coord_inv]
  simp only [zero_add, neg_neg]
  convert h₂.symm using 2
  · refine congrArg (fun t => ((rootChar q t : ℂˣ) : ℂ)) ?_
    linear_combination (-(y * (F.coord h).1)) * F.act_neg_mul (F.coord h).2
  · change 1 = (rootChar q (y * (F.coord h).1) : ℂ) * (rootChar q (-(y * (F.coord h).1)) : ℂ)
    rw [← Units.val_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
      Units.val_one]

/-- The two maps compose to the identity of the column vectors. -/
theorem ofInduced_toInduced (y : ZMod q) :
    (ofInduced F y).toLinearMap ∘ₗ toInduced F y = LinearMap.id := by
  refine (Pi.basisFun ℂ (ZMod p)).ext fun j => ?_
  rw [Pi.basisFun_apply]
  change ofInduced F y (toInduced F y (Pi.single j 1)) = Pi.single j 1
  rw [toInduced_single, ofInduced_mk, one_smul, monomial_single, coord_inv]
  simp

/-- **The representation by the matrices `Frame.jRep` is induced**: it is isomorphic to the
representation induced from the normal subgroup `ZMod q` by the character
`z ↦ exp (2πi y z / q)`. -/
def indEquiv (y : ZMod q) :
    (Representation.ind (inclusion F) (character y)).Equiv (monomial F y) :=
  (ofInduced F y).ofBijective (Function.bijective_iff_has_inverse.2 ⟨toInduced F y,
    LinearMap.congr_fun (toInduced_ofInduced F y), LinearMap.congr_fun (ofInduced_toInduced F y)⟩)

/-- The basis of the induced representation given by the elements `(0, -j)` of the group. -/
def basis (y : ZMod q) :
    Module.Basis (ZMod p) ℂ (Representation.IndV (inclusion F) (character y)) :=
  .ofEquivFun (indEquiv F y).toLinearEquiv

/-- The `j`-th vector of the basis is the class of `(0, -j)`. -/
theorem basis_apply (y : ZMod q) (j : ZMod p) :
    basis F y j = Representation.IndV.mk _ _ (F.elem 0 (-j)) 1 := by
  rw [basis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq, ← toInduced_single]
  exact (LinearMap.congr_fun (ofInduced_toInduced F y) _).symm

/-- **The matrices `Frame.jRep` are those of an induced representation**: for every `y` the matrix
`Frame.jRep y g` describes the action of `g` on the representation induced from the normal subgroup
`ZMod q` by the character `z ↦ exp (2πi y z / q)`, in the basis of the classes of `(0, -j)`. -/
theorem toMatrix_ind (y : ZMod q) (g : G) :
    LinearMap.toMatrix (basis F y) (basis F y)
      (Representation.ind (inclusion F) (character y) g) = F.jRep y g := by
  ext i j
  have h : indEquiv F y (basis F y j) = Pi.single j 1 := by
    rw [basis, Module.Basis.coe_ofEquivFun]
    exact (indEquiv F y).toLinearEquiv.apply_symm_apply _
  have h' := LinearMap.congr_fun ((indEquiv F y).isIntertwining' g) (basis F y j)
  rw [LinearMap.toMatrix_apply]
  change indEquiv F y (Representation.ind (inclusion F) (character y) g (basis F y j)) i = _
  refine (congrFun h' i).trans ?_
  change monomial F y g (indEquiv F y (basis F y j)) i = _
  rw [h]
  exact congrFun (Matrix.mulVec_single_one _ _) i

end Published.Links.InducedMonomial
