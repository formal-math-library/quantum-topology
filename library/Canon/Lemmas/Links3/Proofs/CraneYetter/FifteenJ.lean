import Canon.Bridge.Proofs.CraneYetter.StateSum
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterBasis

/-!
# The 15j symbols of Crane, Kauffman and Yetter

Some proofs use `Canon.StateSum.networkValue`, the scalar that the closed network of a 4-simplex
gives to arbitrary maps of its tetrahedra. The official 15j symbol `CraneYetter.fifteenJ` of a
coloured 4-simplex is a value of this function: the tetrahedra have the maps of the colouring, with
one full twist of the two legs on one side. Over a closed manifold the full twists cancel, so that
the product of the official symbols is the product of the values on the maps of the colouring.

## Main results

* `Published3.Links.FifteenJ.fifteenJ_eq_networkValue`: the symbol of one 4-simplex.
* `Published3.Links.FifteenJ.finprod_fifteenJ_eq_prod_networkValue`: the product of all symbols.
-/

universe w v u i w'

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex CraneYetter CraneYetter.Bridge

namespace Published3.Links.FifteenJ

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)

section Network

variable {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

include hθ in
/-- The official closed network of dumbbells is the positive network of the proofs, on the maps of
the dumbbells with a full twist. -/
theorem endScalar_network
    {u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃} {u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄}
    {u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄} {d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ}
    {d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ}
    {g₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₁₂₃ ⊗ X₀₁₃} {g₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₁₃₄ ⊗ X₀₁₄}
    {g₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₂₃₄ ⊗ X₁₂₄} {f₃ : X₁₂₄ ⊗ X₀₁₄ ⟶ X₀₂₄ ⊗ X₀₁₂}
    {f₁ : X₂₃₄ ⊗ X₀₂₄ ⟶ X₀₃₄ ⊗ X₀₂₃}
    (h₄ : u₄ = (β_ X₀₁₂ X₀₂₃).hom ≫ g₄ ≫ (β_ X₁₂₃ X₀₁₃).hom)
    (h₂ : u₂ = (β_ X₀₁₃ X₀₃₄).hom ≫ g₂ ≫ (β_ X₁₃₄ X₀₁₄).hom)
    (h₀ : u₀ = (β_ X₁₂₃ X₁₃₄).hom ≫ g₀ ≫ (β_ X₂₃₄ X₁₂₄).hom)
    (h₃ : (ᘁd₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) =
      ((β_ X₁₂₄ X₀₁₄).inv ≫ f₃) ≫ (β_ X₀₁₂ X₀₂₄).inv)
    (h₁ : (ᘁd₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) =
      ((β_ X₂₃₄ X₀₂₄).inv ≫ f₁) ≫ (β_ X₀₂₃ X₀₃₄).inv) :
    TensorCat.endScalar k (fifteenJ.network θ u₄ u₂ u₀ d₃ d₁) =
      Canon.StateSum.fifteenJPos k
        (g₄ ≫ (β_ X₁₂₃ X₀₁₃).hom ≫ (β_ X₀₁₃ X₁₂₃).hom)
        (g₂ ≫ (β_ X₁₃₄ X₀₁₄).hom ≫ (β_ X₀₁₄ X₁₃₄).hom)
        (g₀ ≫ (β_ X₂₃₄ X₁₂₄).hom ≫ (β_ X₁₂₄ X₂₃₄).hom)
        ((β_ X₀₁₄ X₁₂₄).inv ≫ (β_ X₁₂₄ X₀₁₄).inv ≫ f₃)
        ((β_ X₀₂₄ X₂₃₄).inv ≫ (β_ X₂₃₄ X₀₂₄).inv ≫ f₁) := by
  rw [network_eq_ribbonTrace θ u₄ u₂ u₀ d₃ d₁ _ _ _ _ _ h₄ h₂ h₀ h₃ h₁,
    ← catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  change Canon.StateSum.tenJPos k (g₄ ≫ (β_ X₁₂₃ X₀₁₃).hom) (g₂ ≫ (β_ X₁₃₄ X₀₁₄).hom)
    (g₀ ≫ (β_ X₂₃₄ X₁₂₄).hom) ((β_ X₁₂₄ X₀₁₄).inv ≫ f₃) ((β_ X₂₃₄ X₀₂₄).inv ≫ f₁) = _
  rw [Canon.StateSum.tenJPos_eq_fifteenJPos, Category.assoc, Category.assoc, Category.assoc]

include hθ in
/-- The official mirror image of the closed network is the negative network of the proofs, on the
maps of the dumbbells with a full twist. -/
theorem endScalar_networkMirror (hr : TensorCat.IsRibbon θ)
    {u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄} {u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄}
    {d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ} {d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ}
    {d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ}
    {g₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₂₃₄ ⊗ X₀₂₄} {g₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₁₂₄ ⊗ X₀₁₄}
    {f₀ : X₂₃₄ ⊗ X₁₂₄ ⟶ X₁₃₄ ⊗ X₁₂₃} {f₂ : X₁₃₄ ⊗ X₀₁₄ ⟶ X₀₃₄ ⊗ X₀₁₃}
    {f₄ : X₁₂₃ ⊗ X₀₁₃ ⟶ X₀₂₃ ⊗ X₀₁₂}
    (h₁ : u₁ = (β_ X₀₂₃ X₀₃₄).hom ≫ g₁ ≫ (β_ X₂₃₄ X₀₂₄).hom)
    (h₃ : u₃ = (β_ X₀₁₂ X₀₂₄).hom ≫ g₃ ≫ (β_ X₁₂₄ X₀₁₄).hom)
    (h₀ : (ᘁd₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) =
      ((β_ X₂₃₄ X₁₂₄).inv ≫ f₀) ≫ (β_ X₁₂₃ X₁₃₄).inv)
    (h₂ : (ᘁd₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) =
      ((β_ X₁₃₄ X₀₁₄).inv ≫ f₂) ≫ (β_ X₀₁₃ X₀₃₄).inv)
    (h₄ : (ᘁd₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) =
      ((β_ X₁₂₃ X₀₁₃).inv ≫ f₄) ≫ (β_ X₀₁₂ X₀₂₃).inv) :
    TensorCat.endScalar k (fifteenJ.networkMirror θ u₁ u₃ d₀ d₂ d₄) =
      Canon.StateSum.fifteenJNeg k
        (g₁ ≫ (β_ X₂₃₄ X₀₂₄).hom ≫ (β_ X₀₂₄ X₂₃₄).hom)
        (g₃ ≫ (β_ X₁₂₄ X₀₁₄).hom ≫ (β_ X₀₁₄ X₁₂₄).hom)
        ((β_ X₁₂₄ X₂₃₄).inv ≫ (β_ X₂₃₄ X₁₂₄).inv ≫ f₀)
        ((β_ X₀₁₄ X₁₃₄).inv ≫ (β_ X₁₃₄ X₀₁₄).inv ≫ f₂)
        ((β_ X₀₁₃ X₁₂₃).inv ≫ (β_ X₁₂₃ X₀₁₃).inv ≫ f₄) := by
  rw [networkMirror_eq_ribbonTrace θ hr u₁ u₃ d₀ d₂ d₄ _ _ _ _ _ h₁ h₃ h₀ h₂ h₄,
    ← catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  change Canon.StateSum.tenJNeg k (g₁ ≫ (β_ X₂₃₄ X₀₂₄).hom) (g₃ ≫ (β_ X₁₂₄ X₀₁₄).hom)
    ((β_ X₂₃₄ X₁₂₄).inv ≫ f₀) ((β_ X₁₃₄ X₀₁₄).inv ≫ f₂) ((β_ X₁₂₃ X₀₁₃).inv ≫ f₄) = _
  rw [Canon.StateSum.tenJNeg_eq_fifteenJNeg, Category.assoc, Category.assoc]

end Network

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (o : T.Orientation 4)
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C} (hJ : Canon.IsCompleteSimpleFamily k J)
  (B : Canon.StateSum.VertexBases k J)
  (c : Colouring T.complex.toPreAbstractSimplicialComplex ι
    fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))

include hθ hJ in
/-- **The 15j symbol of a 4-simplex.** In a coloured triangulation the official symbol of a
4-simplex is the value of `Canon.StateSum.networkValue` on the maps of the coloured tetrahedra,
each with a full twist, positive or negative, of its legs at the faces `bcd` and `abd`. -/
theorem fifteenJ_eq_networkValue [TensorCat.IsSemisimple C] (hr : TensorCat.IsRibbon θ)
    (η : (orderedComplex T).Simplex 4) :
    fifteenJ k θ J B o c (fourSimplexEquiv η) =
      Canon.StateSum.networkValue k J
        (csbColouring hT o c).face
        (fun τ => Canon.StateSum.upMap B (csbColouring hT o c) τ ≫ (β_ _ _).hom ≫ (β_ _ _).hom)
        (fun τ => (β_ _ _).inv ≫ (β_ _ _).inv ≫
          Canon.StateSum.downMap B (csbColouring hT o c) τ) η := by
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
  by_cases h : ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1
  · rw [if_pos h, endScalar_network hθ (hin ξ.face4) (hin ξ.face2) (hin ξ.face0) (hout ξ.face3)
      (hout ξ.face1)]
    exact (if_pos (hP.1 h)).symm
  · rw [if_neg h, endScalar_networkMirror hθ hr (hin ξ.face1) (hin ξ.face3) (hout ξ.face0)
      (hout ξ.face2) (hout ξ.face4)]
    exact (if_neg fun h' => h (hP.2 h')).symm

include hθ hJ in
open Classical in
/-- **The product of the 15j symbols.** For every colouring of a triangulated closed manifold the
product of the official symbols of the 4-simplices is the product of the values of
`Canon.StateSum.networkValue` on the maps of the coloured tetrahedra: the full twists cancel. -/
theorem finprod_fifteenJ_eq_prod_networkValue [TensorCat.IsSemisimple C]
    (hr : TensorCat.IsRibbon θ) :
    ∏ᶠ ξ, fifteenJ k θ J B o c ξ =
      ∏ η, Canon.StateSum.networkValue k J (csbColouring hT o c).face
        (Canon.StateSum.upMap B (csbColouring hT o c))
        (Canon.StateSum.downMap B (csbColouring hT o c)) η :=
  finprod_fifteenJ_eq_prod_fourSimplexValue hθ hT o B hJ hr c

end Published3.Links.FifteenJ
