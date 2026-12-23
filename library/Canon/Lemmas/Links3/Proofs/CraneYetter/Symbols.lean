import Canon.Bridge.Proofs.CraneYetter.StateSum

/-!
# The symbols of coloured 4-simplices: two versions that agree

Proofs in the library give a coloured 4-simplex the value `Canon.StateSum.fourSimplexValue`, the
scalar of one of the networks `Canon.StateSum.fifteenJPos` and `Canon.StateSum.fifteenJNeg`. The
official version is the generalised 15j symbol `CraneYetter.fifteenJ`, the scalar of the closed
network `CraneYetter.fifteenJ.network` or of its mirror image. The networks are the same. On the
maps of the tetrahedra two braidings go the other way round, so that the two values of one 4-simplex
differ by a product of values of the twist; over an oriented closed triangulation these factors
cancel.

## Main definitions

* `Published3.Links.CraneYetterSymbols.legTwist`,
  `Published3.Links.CraneYetterSymbols.simplexTwist`: the factors.

## Main results

In the namespace `Published3.Links.CraneYetterSymbols`:

* `fifteenJPos_eq_network`, `fifteenJNeg_eq_networkMirror`: the networks agree.
* `fifteenJ_eq_mul_fourSimplexValue`: the official symbol of a 4-simplex is its value times the
  factor of the 4-simplex.
* `finprod_fifteenJ_eq`: the products over all 4-simplices are equal.
-/

universe w v u i w'

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex CraneYetter CraneYetter.Bridge

namespace Published3.Links.CraneYetterSymbols

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)

section Network

variable {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

include hθ in
/-- **The positive network.** The network `fifteenJPos` of five maps is the official closed network
of these maps, each read through the braidings of its two upper and its two lower legs. -/
theorem fifteenJPos_eq_network
    (g₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₁₂₃ ⊗ X₀₁₃) (g₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₁₃₄ ⊗ X₀₁₄)
    (g₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₂₃₄ ⊗ X₁₂₄) (f₃ : X₁₂₄ ⊗ X₀₁₄ ⟶ X₀₂₄ ⊗ X₀₁₂)
    (f₁ : X₂₃₄ ⊗ X₀₂₄ ⟶ X₀₃₄ ⊗ X₀₂₃) :
    Canon.StateSum.fifteenJPos k g₄ g₂ g₀ f₃ f₁ =
      TensorCat.endScalar k (fifteenJ.network θ
        ((β_ X₀₁₂ X₀₂₃).hom ≫ g₄ ≫ (β_ X₀₁₃ X₁₂₃).inv)
        ((β_ X₀₁₃ X₀₃₄).hom ≫ g₂ ≫ (β_ X₀₁₄ X₁₃₄).inv)
        ((β_ X₁₂₃ X₁₃₄).hom ≫ g₀ ≫ (β_ X₁₂₄ X₂₃₄).inv)
        (((β_ X₀₁₄ X₁₂₄).hom ≫ f₃ ≫ (β_ X₀₁₂ X₀₂₄).inv)ᘁ)
        (((β_ X₀₂₄ X₂₃₄).hom ≫ f₁ ≫ (β_ X₀₂₃ X₀₃₄).inv)ᘁ)) := by
  rw [network_eq_ribbonTrace θ _ _ _ _ _ (g₄ ≫ (β_ X₀₁₃ X₁₂₃).inv) (g₂ ≫ (β_ X₀₁₄ X₁₃₄).inv)
    (g₀ ≫ (β_ X₁₂₄ X₂₃₄).inv) ((β_ X₀₁₄ X₁₂₄).hom ≫ f₃) ((β_ X₀₂₄ X₂₃₄).hom ≫ f₁) rfl rfl rfl
    (by simp [leftAdjointMate_rightAdjointMate]) (by simp [leftAdjointMate_rightAdjointMate]),
    ← catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  refine Eq.trans ?_ (Canon.StateSum.tenJPos_eq_fifteenJPos (k := k) _ _ _ _ _).symm
  simp

include hθ in
/-- **The negative network.** The network `fifteenJNeg` of five maps is the mirror image of the
official closed network, for these maps, each read through the braidings of its two upper and its
two lower legs. -/
theorem fifteenJNeg_eq_networkMirror (hr : TensorCat.IsRibbon θ)
    (g₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₂₃₄ ⊗ X₀₂₄) (g₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₁₂₄ ⊗ X₀₁₄)
    (f₀ : X₂₃₄ ⊗ X₁₂₄ ⟶ X₁₃₄ ⊗ X₁₂₃) (f₂ : X₁₃₄ ⊗ X₀₁₄ ⟶ X₀₃₄ ⊗ X₀₁₃)
    (f₄ : X₁₂₃ ⊗ X₀₁₃ ⟶ X₀₂₃ ⊗ X₀₁₂) :
    Canon.StateSum.fifteenJNeg k g₁ g₃ f₀ f₂ f₄ =
      TensorCat.endScalar k (fifteenJ.networkMirror θ
        ((β_ X₀₂₃ X₀₃₄).hom ≫ g₁ ≫ (β_ X₀₂₄ X₂₃₄).inv)
        ((β_ X₀₁₂ X₀₂₄).hom ≫ g₃ ≫ (β_ X₀₁₄ X₁₂₄).inv)
        (((β_ X₁₂₄ X₂₃₄).hom ≫ f₀ ≫ (β_ X₁₂₃ X₁₃₄).inv)ᘁ)
        (((β_ X₀₁₄ X₁₃₄).hom ≫ f₂ ≫ (β_ X₀₁₃ X₀₃₄).inv)ᘁ)
        (((β_ X₀₁₃ X₁₂₃).hom ≫ f₄ ≫ (β_ X₀₁₂ X₀₂₃).inv)ᘁ)) := by
  rw [networkMirror_eq_ribbonTrace θ hr _ _ _ _ _ (g₁ ≫ (β_ X₀₂₄ X₂₃₄).inv)
    (g₃ ≫ (β_ X₀₁₄ X₁₂₄).inv) ((β_ X₁₂₄ X₂₃₄).hom ≫ f₀) ((β_ X₀₁₄ X₁₃₄).hom ≫ f₂)
    ((β_ X₀₁₃ X₁₂₃).hom ≫ f₄) rfl rfl (by simp [leftAdjointMate_rightAdjointMate])
    (by simp [leftAdjointMate_rightAdjointMate]) (by simp [leftAdjointMate_rightAdjointMate]),
    ← catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  refine Eq.trans ?_ (Canon.StateSum.tenJNeg_eq_fifteenJNeg (k := k) _ _ _ _ _).symm
  simp

end Network

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (o : T.Orientation 4)
  {ι : Type i} {J : ι → C} (B : Canon.StateSum.VertexBases k J)

/-- The scalar by which two braidings of the legs `bcd` and `abd` of a coloured tetrahedron
`a < b < c < d` act on its map, for a twist with the values `t` on the labels. -/
def legTwist (t : ι → kˣ) {κ : ι → ι → ι → Type*}
    (c : Colouring T.complex.toPreAbstractSimplicialComplex ι κ)
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) : kˣ :=
  t (c.tet τ) * (t (c.face τ.face0))⁻¹ * (t (c.face τ.face2))⁻¹

/-- The product of the scalars `legTwist` of the even faces of a 4-simplex by the inverses of those
of its odd faces. -/
def simplexTwist (t : ι → kˣ) {κ : ι → ι → ι → Type*}
    (c : Colouring T.complex.toPreAbstractSimplicialComplex ι κ)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) : kˣ :=
  legTwist t c ξ.face4 * legTwist t c ξ.face2 * legTwist t c ξ.face0 *
    (legTwist t c ξ.face3)⁻¹ * (legTwist t c ξ.face1)⁻¹

variable [Fintype ι] [DecidableEq ι] (hJ : Canon.IsCompleteSimpleFamily k J)

include hθ hJ in
open Classical in
/-- **The symbol of a 4-simplex.** For a twist with the values `t` on the labels, the official
symbol of a coloured 4-simplex `η` of an oriented triangulation is the value `fourSimplexValue`
times the factor `simplexTwist`, or times its inverse when `η` is negative. -/
theorem fifteenJ_eq_mul_fourSimplexValue [TensorCat.IsSemisimple C] (hr : TensorCat.IsRibbon θ)
    {t : ι → kˣ} (ht : ∀ a, θ.hom.app (J a) = (t a : k) • 𝟙 (J a))
    (c : Colouring T.complex.toPreAbstractSimplicialComplex ι
      fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) (η : (orderedComplex T).Simplex 4) :
    fifteenJ k θ J B o c (fourSimplexEquiv η) =
      ((simplexTwist t c (fourSimplexEquiv η) ^ (o.sign (simplexEquiv T 4 η) : ℤ) : kˣ) : k) *
        Canon.StateSum.fourSimplexValue B (csbColouring hT o c) η := by
  have hJ' : @Canon.IsCompleteSimpleFamily k _ C _ _ _ ι
      (fun a b => Classical.propDecidable (a = b)) J := by convert hJ
  have hin : ∀ τ, fifteenJ.inward k J B c τ = (β_ _ _).hom ≫
      (B _ _ _ (c.minus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.plus τ)) ≫ (β_ _ _).hom := by
    intro τ
    rw [splitting_eq_splitting hJ' B, Category.assoc]
    rfl
  have hout : ∀ τ, (ᘁ(fifteenJ.outward k J B c τ) :
      J (c.face τ.face2) ⊗ J (c.face τ.face0) ⟶ J (c.face τ.face3) ⊗ J (c.face τ.face1)) =
      ((β_ (J (c.face τ.face0)) (J (c.face τ.face2))).inv ≫
        B _ _ _ (c.plus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.minus τ)) ≫
      (β_ (J (c.face τ.face3)) (J (c.face τ.face1))).inv := by
    intro τ
    rw [leftAdjointMate_outward, splitting_eq_splitting hJ' B]
  have hup : ∀ τ, (B _ _ _ (c.minus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.plus τ)) ≫
      (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).hom ≫
        (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).hom =
      (legTwist t c τ : k) • (B _ _ _ (c.minus τ) ≫
        Canon.StateSum.splitting k J B _ _ _ (c.plus τ)) := by
    intro τ
    rw [Category.assoc, comp_doubleBraiding_of_twist hr.1 (ht _) (ht _) (ht _),
      Linear.comp_smul]
    rfl
  have hdown : ∀ τ, (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).inv ≫
      (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).inv ≫
        B _ _ _ (c.plus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.minus τ) =
      (((legTwist t c τ)⁻¹ : kˣ) : k) •
        (B _ _ _ (c.plus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.minus τ)) := by
    intro τ
    have h := congrArg (fun g => (((legTwist t c τ)⁻¹ : kˣ) : k) • ((β_ _ _).inv ≫ (β_ _ _).inv ≫
      g ≫ Canon.StateSum.splitting k J B _ _ _ (c.minus τ)))
      (doubleBraiding_comp_of_twist hr.1 (ht (c.face τ.face0)) (ht (c.face τ.face2))
        (ht (c.tet τ)) (B _ _ _ (c.plus τ)))
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Iso.inv_hom_id_assoc,
      Category.assoc] at h
    rw [show (((legTwist t c τ)⁻¹ : kˣ) : k) * (t (c.tet τ) * (t (c.face τ.face0))⁻¹ *
      (t (c.face τ.face2))⁻¹ : kˣ) = 1 from (legTwist t c τ).inv_mul, one_smul] at h
    exact h.symm
  set ξ := fourSimplexEquiv η
  have hP : (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1) ↔
      o.sign (simplexEquiv T 4 η) = 1 := by
    have hv : ∀ i, (simplexEquiv T 4 η).vertex i = ξ.toFun i := fun i => by
      rw [vertex_simplexEquiv]
      fin_cases i <;> rfl
    exact ⟨fun ⟨s, hs, h⟩ =>
      simplex_eq_of_vertex_eq (fun i => (hs i).trans (hv i).symm) ▸ h, fun h => ⟨_, hv, h⟩⟩
  rw [fifteenJ_eq_symbol J B hr]
  unfold fifteenJ.symbol
  by_cases h : o.sign (simplexEquiv T 4 η) = 1
  · rw [if_pos (hP.2 h),
      endScalar_network hθ (hin ξ.face4) (hin ξ.face2) (hin ξ.face0) (hout ξ.face3)
        (hout ξ.face1) (hup ξ.face4) (hup ξ.face2) (hup ξ.face0) (hdown ξ.face3)
        (hdown ξ.face1), h, Units.val_one, zpow_one, simplexTwist]
    push_cast
    congr 1
    unfold Canon.StateSum.fourSimplexValue
    exact (if_pos h).symm
  · rw [if_neg fun h' => h (hP.1 h'),
      endScalar_networkMirror hθ hr (hin ξ.face1) (hin ξ.face3) (hout ξ.face0) (hout ξ.face2)
        (hout ξ.face4) (hup ξ.face1) (hup ξ.face3) (hdown ξ.face0) (hdown ξ.face2)
        (hdown ξ.face4), (Int.units_eq_one_or _).resolve_left h, Units.val_neg, Units.val_one,
        zpow_neg_one, simplexTwist]
    congr 1
    · simp only [mul_inv_rev, inv_inv, Units.val_mul]
      ring
    · unfold Canon.StateSum.fourSimplexValue
      exact (if_neg h).symm

include hθ hJ in
open Classical in
/-- The product of the official symbols over all 4-simplices of an oriented triangulated closed
manifold is the product of the values `fourSimplexValue`, for every colouring. -/
theorem finprod_fifteenJ_eq [TensorCat.IsSemisimple C] (hr : TensorCat.IsRibbon θ)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex ι
      fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) :
    ∏ᶠ ξ, fifteenJ k θ J B o c ξ =
      ∏ η, Canon.StateSum.fourSimplexValue B (csbColouring hT o c) η :=
  finprod_fifteenJ_eq_prod_fourSimplexValue hθ hT o B hJ hr c

end Published3.Links.CraneYetterSymbols
