import Canon.Bridge.Proofs.CraneYetter.StateSum
import Canon.Bridge.Proofs.TensorCat.RibbonCategory

/-!
# The 15j symbols

`Canon.StateSum.fifteenJPos` and `Canon.StateSum.fifteenJNeg` are the scalars of the closed networks
of five morphisms in a ribbon category, one for each tetrahedron of a 4-simplex.  They are the
official networks `CraneYetter.fifteenJ.network` and `CraneYetter.fifteenJ.networkMirror` of these
morphisms between braidings, for all objects and morphisms.

The official generalised 15j symbol `CraneYetter.fifteenJ` of a coloured 4-simplex puts on each
tetrahedron a dumbbell with a braiding at each end.  It is the symbol of `Canon.StateSum` times a
double braiding for each tetrahedron, that is times a scalar made of the twists of the labels.  Two
4-simplices that share a tetrahedron get inverse scalars, so on a closed triangulation the products
of the symbols are equal (`CraneYetter.Bridge.finprod_fifteenJ_eq_prod_fourSimplexValue`).

## Main results

* `Published2.Links.CraneYetter.fifteenJPos_eq_network`,
  `Published2.Links.CraneYetter.fifteenJNeg_eq_networkMirror`: the networks.
* `Published2.Links.CraneYetter.fifteenJ_eq`: the official symbol of a coloured 4-simplex.
-/

universe w v u i w'

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TensorCat
open _root_.CraneYetter _root_.CraneYetter.Bridge

namespace Published2.Links.CraneYetter

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]

section Network

variable {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

/-- The positive symbol of five morphisms is the scalar of the official closed network of the same
morphisms, each between the braiding of its source and the inverse braiding of its target. -/
theorem fifteenJPos_eq_network (g₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₁₂₃ ⊗ X₀₁₃) (g₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₁₃₄ ⊗ X₀₁₄)
    (g₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₂₃₄ ⊗ X₁₂₄) (f₃ : X₁₂₄ ⊗ X₀₁₄ ⟶ X₀₂₄ ⊗ X₀₁₂)
    (f₁ : X₂₃₄ ⊗ X₀₂₄ ⟶ X₀₃₄ ⊗ X₀₂₃) :
    Canon.StateSum.fifteenJPos k g₄ g₂ g₀ f₃ f₁ =
      endScalar k (fifteenJ.network (otherTwist C)
        ((β_ X₀₁₂ X₀₂₃).hom ≫ g₄ ≫ (β_ X₀₁₃ X₁₂₃).inv)
        ((β_ X₀₁₃ X₀₃₄).hom ≫ g₂ ≫ (β_ X₀₁₄ X₁₃₄).inv)
        ((β_ X₁₂₃ X₁₃₄).hom ≫ g₀ ≫ (β_ X₁₂₄ X₂₃₄).inv)
        (rightAdjointMate ((β_ X₀₁₄ X₁₂₄).hom ≫ f₃ ≫ (β_ X₀₁₂ X₀₂₄).inv))
        (rightAdjointMate ((β_ X₀₂₄ X₂₃₄).hom ≫ f₁ ≫ (β_ X₀₂₃ X₀₃₄).inv))) := by
  rw [network_eq_ribbonTrace (otherTwist C) _ _ _ _ _ _ _ _
    ((β_ X₀₁₄ X₁₂₄).hom ≫ f₃) ((β_ X₀₂₄ X₂₃₄).hom ≫ f₁) rfl rfl rfl
    (by rw [leftAdjointMate_rightAdjointMate, Category.assoc])
    (by rw [leftAdjointMate_rightAdjointMate, Category.assoc]),
    ← catTrace_eq_ribbonTrace (fun _ => rfl), ← TensorCat.otherEndScalar_eq k]
  refine Eq.trans ?_ (Canon.StateSum.tenJPos_eq_fifteenJPos (k := k) (g₄ ≫ (β_ X₀₁₃ X₁₂₃).inv)
    (g₂ ≫ (β_ X₀₁₄ X₁₃₄).inv) (g₀ ≫ (β_ X₁₂₄ X₂₃₄).inv) ((β_ X₀₁₄ X₁₂₄).hom ≫ f₃)
    ((β_ X₀₂₄ X₂₃₄).hom ≫ f₁)).symm
  simp

/-- The negative symbol of five morphisms is the scalar of the mirror image of the official closed
network of the same morphisms, each between the braiding of its source and the inverse braiding of
its target. -/
theorem fifteenJNeg_eq_networkMirror (g₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₂₃₄ ⊗ X₀₂₄)
    (g₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₁₂₄ ⊗ X₀₁₄) (f₀ : X₂₃₄ ⊗ X₁₂₄ ⟶ X₁₃₄ ⊗ X₁₂₃)
    (f₂ : X₁₃₄ ⊗ X₀₁₄ ⟶ X₀₃₄ ⊗ X₀₁₃) (f₄ : X₁₂₃ ⊗ X₀₁₃ ⟶ X₀₂₃ ⊗ X₀₁₂) :
    Canon.StateSum.fifteenJNeg k g₁ g₃ f₀ f₂ f₄ =
      endScalar k (fifteenJ.networkMirror (otherTwist C)
        ((β_ X₀₂₃ X₀₃₄).hom ≫ g₁ ≫ (β_ X₀₂₄ X₂₃₄).inv)
        ((β_ X₀₁₂ X₀₂₄).hom ≫ g₃ ≫ (β_ X₀₁₄ X₁₂₄).inv)
        (rightAdjointMate ((β_ X₁₂₄ X₂₃₄).hom ≫ f₀ ≫ (β_ X₁₂₃ X₁₃₄).inv))
        (rightAdjointMate ((β_ X₀₁₄ X₁₃₄).hom ≫ f₂ ≫ (β_ X₀₁₃ X₀₃₄).inv))
        (rightAdjointMate ((β_ X₀₁₃ X₁₂₃).hom ≫ f₄ ≫ (β_ X₀₁₂ X₀₂₃).inv))) := by
  rw [networkMirror_eq_ribbonTrace (otherTwist C) (isRibbon_otherTwist C) _ _ _ _ _ _ _
    ((β_ X₁₂₄ X₂₃₄).hom ≫ f₀) ((β_ X₀₁₄ X₁₃₄).hom ≫ f₂) ((β_ X₀₁₃ X₁₂₃).hom ≫ f₄) rfl rfl
    (by rw [leftAdjointMate_rightAdjointMate, Category.assoc])
    (by rw [leftAdjointMate_rightAdjointMate, Category.assoc])
    (by rw [leftAdjointMate_rightAdjointMate, Category.assoc]),
    ← catTrace_eq_ribbonTrace (fun _ => rfl), ← TensorCat.otherEndScalar_eq k]
  refine Eq.trans ?_ (Canon.StateSum.tenJNeg_eq_fifteenJNeg (k := k) (g₁ ≫ (β_ X₀₂₄ X₂₃₄).inv)
    (g₃ ≫ (β_ X₀₁₄ X₁₂₄).inv) ((β_ X₁₂₄ X₂₃₄).hom ≫ f₀) ((β_ X₀₁₄ X₁₃₄).hom ≫ f₂)
    ((β_ X₀₁₃ X₁₂₃).hom ≫ f₄)).symm
  simp

end Network

section Symbol

variable {ι : Type i} {J : ι → C}
  (B : ∀ a b c : ι, Module.Basis (Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) k (J a ⊗ J b ⟶ J c))
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (c : Colouring T.complex.toPreAbstractSimplicialComplex ι
    fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))

/-- The morphism of a coloured tetrahedron `abcd` from the labels of `acd`, `abc` to those of `bcd`,
`abd`, through the label of the tetrahedron. -/
noncomputable def upMap (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    J (c.face τ.face1) ⊗ J (c.face τ.face3) ⟶ J (c.face τ.face0) ⊗ J (c.face τ.face2) :=
  B _ _ _ (c.minus τ) ≫ fifteenJ.splitting k (B _ _ _) (c.plus τ)

/-- The morphism of a coloured tetrahedron `abcd` from the labels of `bcd`, `abd` to those of `acd`,
`abc`, through the label of the tetrahedron. -/
noncomputable def downMap (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    J (c.face τ.face0) ⊗ J (c.face τ.face2) ⟶ J (c.face τ.face1) ⊗ J (c.face τ.face3) :=
  B _ _ _ (c.plus τ) ≫ fifteenJ.splitting k (B _ _ _) (c.minus τ)

variable (t : ι → kˣ)

/-- The scalar of the double braiding of a coloured tetrahedron `abcd`: the twist of its label
divided by those of the labels of `bcd` and `abd`. -/
def twistRatio (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) : kˣ :=
  t (c.tet τ) * (t (c.face τ.face0))⁻¹ * (t (c.face τ.face2))⁻¹

open Classical in
/-- The official 15j symbol of a coloured 4-simplex of an oriented triangulation, for labels on
which the twist is a scalar, as it is on simple objects: the symbol of the morphisms of the five
tetrahedra times the scalars of their double braidings. -/
theorem fifteenJ_eq [IsSemisimple C]
    (ht : ∀ a, (Canon.RibbonCategory.twist (J a)).hom = (t a : k) • 𝟙 (J a))
    (o : T.Orientation 4) (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    fifteenJ k (otherTwist C) J B o c ξ =
      if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1 then
        ((twistRatio c t ξ.face4 * twistRatio c t ξ.face2 * twistRatio c t ξ.face0 *
            (twistRatio c t ξ.face3)⁻¹ * (twistRatio c t ξ.face1)⁻¹ : kˣ) : k) *
          Canon.StateSum.fifteenJPos k (upMap B c ξ.face4) (upMap B c ξ.face2) (upMap B c ξ.face0)
            (downMap B c ξ.face3) (downMap B c ξ.face1)
      else
        ((twistRatio c t ξ.face1 * twistRatio c t ξ.face3 * (twistRatio c t ξ.face0)⁻¹ *
            (twistRatio c t ξ.face2)⁻¹ * (twistRatio c t ξ.face4)⁻¹ : kˣ) : k) *
          Canon.StateSum.fifteenJNeg k (upMap B c ξ.face1) (upMap B c ξ.face3)
            (downMap B c ξ.face0) (downMap B c ξ.face2) (downMap B c ξ.face4) := by
  have hr := isRibbon_otherTwist C
  have hin : ∀ τ, fifteenJ.inward k J B c τ =
      (β_ _ _).hom ≫ upMap B c τ ≫ (β_ _ _).hom := fun τ => by
    rw [upMap, Category.assoc]
    rfl
  have hout := leftAdjointMate_outward (k := k) J B c
  have hup : ∀ τ, upMap B c τ ≫ (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).hom ≫
      (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).hom =
        (twistRatio c t τ : k) • upMap B c τ := fun τ => by
    rw [upMap, Category.assoc, comp_doubleBraiding_of_twist hr.1 (ht _) (ht _) (ht _),
      Linear.comp_smul, twistRatio]
  have hdown : ∀ τ, (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).inv ≫
      (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).inv ≫ downMap B c τ =
        (((twistRatio c t τ)⁻¹ : kˣ) : k) • downMap B c τ := fun τ => by
    have h := doubleBraiding_comp_of_twist hr.1 (ht (c.face τ.face0)) (ht (c.face τ.face2))
      (ht (c.tet τ)) (B _ _ _ (c.plus τ))
    replace h := congrArg (fun g => (β_ _ _).inv ≫ (β_ _ _).inv ≫ g ≫
      fifteenJ.splitting k (B _ _ _) (c.minus τ)) h
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id_assoc] at h
    conv_rhs => rw [downMap, h, smul_smul]
    rw [twistRatio, Units.inv_mul, one_smul, downMap]
  rw [fifteenJ_eq_symbol J B hr]
  unfold fifteenJ.symbol
  split_ifs
  · rw [endScalar_network (θ := otherTwist C) (fun _ => rfl) (hin ξ.face4) (hin ξ.face2)
      (hin ξ.face0) (hout ξ.face3) (hout ξ.face1) (hup ξ.face4) (hup ξ.face2) (hup ξ.face0)
      (hdown ξ.face3) (hdown ξ.face1)]
    push_cast
    rfl
  · rw [endScalar_networkMirror (θ := otherTwist C) (fun _ => rfl) hr (hin ξ.face1) (hin ξ.face3)
      (hout ξ.face0) (hout ξ.face2) (hout ξ.face4) (hup ξ.face1) (hup ξ.face3) (hdown ξ.face0)
      (hdown ξ.face2) (hdown ξ.face4)]
    push_cast
    rfl

end Symbol

end Published2.Links.CraneYetter
