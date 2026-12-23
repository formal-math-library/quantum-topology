/-
Representations of the Drinfeld double as the centre of right half-braidings.
-/
import Canon.Lemmas.CategoryTheory.RightCenter
import Canon.Lemmas.Hopf.DoubleCenter.Monoidal

/-!
# The right half-braidings of representations of the double

In the monoidal opposite of the representations of `H`, the maps `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` of a
representation `M` of the Drinfeld double are a half-braiding of the restriction of `M`. This
gives a strict isomorphism of categories with the centre of right half-braidings,
`Hopf.DoubleCenter.toRightCenter`, which is compatible with the tensor products, the units and
the braidings.

## Main results

* `Hopf.DoubleCenter.rightHalfBraiding_val`: the formula, in any basis.
* `Hopf.DoubleCenter.toRightCenter_ofRightCenter`, `Hopf.DoubleCenter.ofRightCenter_toRightCenter`.
* `Hopf.DoubleCenter.rightHalfBraiding_tensorObj`, `Hopf.DoubleCenter.rightHalfBraiding_unit`,
  `Hopf.DoubleCenter.braiding_eq_rightHalfBraiding`.
-/

open TensorProduct

noncomputable section

namespace Hopf

namespace DoubleCenter

universe u v

open CategoryTheory MonoidalCategory MonoidalOpposite DrinfeldDouble FDRep

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The right half-braiding `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` of the restriction of `M`. -/
def rightHalfBraiding (M : FDRep k (DrinfeldDouble k H)) : HalfBraiding (mop (restrictObj M)) :=
  (halfBraiding M).toRight

/-- The right half-braiding is the half-braiding map. -/
@[simp]
theorem rightHalfBraiding_hom_unmop (M : FDRep k (DrinfeldDouble k H)) (X : (FDRep k H)ᴹᵒᵖ) :
    ((rightHalfBraiding M).β X).hom.unmop = (halfIso M X.unmop).hom :=
  rfl

/-- The canonical element `∑ eⁱ ⊗ eᵢ` does not depend on the basis, after a pair of linear
maps. -/
theorem sum_basisForm_eq_sum_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ψ : Dual k H →ₗ[k] M) (χ : H →ₗ[k] N) :
    ∑ i, ψ (basisForm k H i) ⊗ₜ[k] χ (basisVec k H i) =
      ∑ j, ψ ((Dual.linearEquiv k H).symm (b.coord j)) ⊗ₜ[k] χ (b j) := by
  have h1 : ∀ i, ψ (basisForm k H i) ⊗ₜ[k] χ (basisVec k H i) =
      ∑ j, b.repr (basisVec k H i) j • (ψ (basisForm k H i) ⊗ₜ[k] χ (b j)) := fun i => by
    conv_lhs => rw [← b.sum_repr (basisVec k H i)]
    simp only [map_sum, map_smul, tmul_sum, tmul_smul]
  have h2 : ∀ j, ψ ((Dual.linearEquiv k H).symm (b.coord j)) ⊗ₜ[k] χ (b j) =
      ∑ i, b.repr (basisVec k H i) j • (ψ (basisForm k H i) ⊗ₜ[k] χ (b j)) := fun j => by
    conv_lhs =>
      rw [← sum_apply_smul_basisForm (k := k) ((Dual.linearEquiv k H).symm (b.coord j))]
    simp only [map_sum, map_smul, sum_tmul, smul_tmul']
    rfl
  simp only [h1, h2]
  exact Finset.sum_comm

/-- The right half-braiding in any basis. -/
theorem rightHalfBraiding_val {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (M : FDRep k (DrinfeldDouble k H)) (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : M.V) :
    ((rightHalfBraiding M).β X).hom.unmop.1 (x ⊗ₜ[k] v) =
      ∑ i, M.ρ (inl k H ((Dual.linearEquiv k H).symm (b.coord i))) v ⊗ₜ[k]
        X.unmop.ρ (b i) x := by
  refine (halfMap_tmul (formRep M) X.unmop.ρ x v).trans ?_
  exact sum_basisForm_eq_sum_coord b (LinearMap.applyₗ v ∘ₗ (formRep M).toLinearMap)
    (X.unmop.ρ.toLinearMap.flip x)

/-- Morphisms of representations of the double commute with the right half-braidings. -/
theorem restrictMap_rightHalfBraiding {M N : FDRep k (DrinfeldDouble k H)} (f : M ⟶ N)
    (Y : (FDRep k H)ᴹᵒᵖ) :
    (restrictMap f).mop ▷ Y ≫ ((rightHalfBraiding N).β Y).hom =
      ((rightHalfBraiding M).β Y).hom ≫ Y ◁ (restrictMap f).mop :=
  ((Center.leftToRight (FDRep k H)).map (toCenterMap f)).unmop.comm Y

variable (k H) in
/-- The functor to the centre of right half-braidings. -/
def toRightCenter : FDRep k (DrinfeldDouble k H) ⥤ (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ :=
  toCenter ⋙ Center.leftToRight (FDRep k H)

variable (k H) in
/-- The functor back from the centre of right half-braidings. -/
def ofRightCenter : (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ ⥤ FDRep k (DrinfeldDouble k H) :=
  Center.rightToLeft (FDRep k H) ⋙ ofCenter

/-- Morphisms of representations that act equally on vectors are equal, also when their ends are
only propositionally equal. -/
theorem heq_of_val_heq {A : Type*} [Ring A] [Algebra k A] {M M' N N' : FDRep k A} (hM : M = M')
    (hN : N = N') {f : M ⟶ N} {g : M' ⟶ N'} (h : HEq f.1 g.1) : HEq f g := by
  subst hM
  subst hN
  exact heq_of_eq (FDRep.hom_ext (eq_of_heq h))

omit [FiniteDimensional k H] in
/-- Morphisms of the centre with equal underlying linear maps are equal, also when their ends are
only propositionally equal. -/
theorem center_heq_of_val_heq {Z Z' W W' : Center (FDRep k H)} (hZ : Z = Z') (hW : W = W')
    {f : Z ⟶ W} {g : Z' ⟶ W'} (h : HEq f.f.1 g.f.1) : HEq f g := by
  subst hZ
  subst hW
  exact heq_of_eq (Center.ext _ _ (FDRep.hom_ext (eq_of_heq h)))

/-- The functor from the centre is left inverse to the functor to it. -/
theorem toCenter_ofCenter : toCenter ⋙ ofCenter = 𝟭 (FDRep k (DrinfeldDouble k H)) :=
  Functor.hext ofCenterObj_toCenterObj fun _ _ _ =>
    heq_of_val_heq (ofCenterObj_toCenterObj _) (ofCenterObj_toCenterObj _) HEq.rfl

/-- The functor from the centre is right inverse to the functor to it. -/
theorem ofCenter_toCenter : ofCenter ⋙ toCenter = 𝟭 (Center (FDRep k H)) :=
  Functor.hext toCenterObj_ofCenterObj fun _ _ _ =>
    center_heq_of_val_heq (toCenterObj_ofCenterObj _) (toCenterObj_ofCenterObj _) HEq.rfl

/-- Representations of the double are isomorphic to the centre of right half-braidings: one
composite. -/
theorem toRightCenter_ofRightCenter : toRightCenter k H ⋙ ofRightCenter k H = 𝟭 _ := by
  rw [toRightCenter, ofRightCenter, Functor.assoc, ← Functor.assoc (Center.leftToRight _),
    Center.leftToRight_rightToLeft, Functor.id_comp, toCenter_ofCenter]

/-- Representations of the double are isomorphic to the centre of right half-braidings: the other
composite. -/
theorem ofRightCenter_toRightCenter : ofRightCenter k H ⋙ toRightCenter k H = 𝟭 _ := by
  rw [toRightCenter, ofRightCenter, Functor.assoc, ← Functor.assoc ofCenter,
    ofCenter_toCenter, Functor.id_comp, Center.rightToLeft_leftToRight]

/-- The right half-braiding of a tensor product: the composite of the two right
half-braidings. -/
theorem rightHalfBraiding_tensorObj (M N : FDRep k (DrinfeldDouble k H)) (Y : (FDRep k H)ᴹᵒᵖ) :
    (restrictTensorIso M N).hom.mop ▷ Y ≫ ((rightHalfBraiding (M ⊗ N)).β Y).hom =
      ((α_ (mop (restrictObj N)) (mop (restrictObj M)) Y).hom ≫
        mop (restrictObj N) ◁ ((rightHalfBraiding M).β Y).hom ≫
          (α_ (mop (restrictObj N)) Y (mop (restrictObj M))).inv ≫
            ((rightHalfBraiding N).β Y).hom ▷ mop (restrictObj M) ≫
              (α_ Y (mop (restrictObj N)) (mop (restrictObj M))).hom) ≫
        Y ◁ (restrictTensorIso M N).hom.mop :=
  Quiver.Hom.unmop_inj <| (halfIso_tensorObj M N Y.unmop).trans (by simp [Category.assoc])

variable (k H) in
/-- The identification of the trivial representation with the restriction of the trivial
representation of the double. -/
def restrictUnitIso : 𝟙_ (FDRep k H) ≅ restrictObj (𝟙_ (FDRep k (DrinfeldDouble k H))) :=
  FDRep.isoOfLinearEquiv (M := trivial k H)
    (N := restrictObj (trivial k (DrinfeldDouble k H))) (LinearEquiv.refl k k) fun a =>
    LinearMap.ext fun r => by
      change trivialRep k H a r = trivialRep k _ (inr k H a) r
      rw [trivialRep_apply, trivialRep_apply]
      change _ = ((1 : Dual k H) 1 * Coalgebra.counit (R := k) a) * r
      rw [Dual.one_apply, Bialgebra.counit_one, one_mul]

/-- The right half-braiding of the trivial representation is the trivial one. -/
theorem rightHalfBraiding_unit (Y : (FDRep k H)ᴹᵒᵖ) :
    (restrictUnitIso k H).hom.mop ▷ Y ≫
        ((rightHalfBraiding (𝟙_ (FDRep k (DrinfeldDouble k H)))).β Y).hom =
      ((𝟙_ (Center (FDRep k H)ᴹᵒᵖ)).2.β Y).hom ≫ Y ◁ (restrictUnitIso k H).hom.mop :=
  Quiver.Hom.unmop_inj <| FDRep.hom_ext <| TensorProduct.ext' fun y r => by
    refine (halfMap_trivial_tmul Y.unmop y r).trans ?_
    change r ⊗ₜ[k] y = (1 : k) ⊗ₜ[k] (r • y)
    rw [← smul_tmul, smul_eq_mul, mul_one]

/-- The braiding of the canonical R-matrix is the right half-braiding of the second factor at
the first. -/
theorem braiding_eq_rightHalfBraiding (hR : IsUniversalRMatrix k (rMatrix k H))
    (M N : FDRep k (DrinfeldDouble k H)) :
    (restrictTensorIso M N).hom ≫ restrictMap ((FDRep.braidedCategory hR).braiding M N).hom =
      ((rightHalfBraiding N).β (mop (restrictObj M))).hom.unmop ≫
        (restrictTensorIso N M).hom :=
  FDRep.hom_ext (TensorProduct.ext' fun m n => congr($(braidMap_rMatrix M N) (m ⊗ₜ[k] n)))

end DoubleCenter

end Hopf
