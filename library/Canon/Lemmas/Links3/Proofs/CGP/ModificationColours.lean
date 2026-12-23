/-
The coupons of a modification of a coloured triple, with official colours.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Insert

/-!
# The colours of a modification

The coupons of a modification of a coloured triple are translations of two coupons with official
colours, which are two morphisms composed to the identity.  The graph of the triple and the modified
graph are translations of graphs with official colours.

## Main results

* `Published3.Links.exists_bigonMorphisms`: the two morphisms.
* `Published3.Links.exists_translated_coupons`: the two coupons.
* `Published3.Links.exists_pulledBack_pair`: the two graphs.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory Set CGP.ModelBox QuantumGroup UnrolledSl2
open scoped Manifold ContDiff
open Canon (ClosedEmbeddedRibbonGraph CouponColour CouponLabel EmbeddedRibbonGraph RibbonCategory
  TangleEnd endsObject)
open Canon.ColouredTriple (modificationDiagram modificationBox)
open RibbonSkein.OtherBridge (lineObjIso labelArrow)

noncomputable section

namespace Published3.Links

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The two morphisms of a modification**, from the colours of its coupons. -/
theorem exists_bigonMorphisms {P V W : C} (k : CouponColour C [(P, true)] [(V, true), (W, true)])
    (l : CouponColour C [(V, true), (W, true)] [(P, true)]) (h : k ≫ l = 𝟙 _) :
    ∃ (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P), f ≫ g = 𝟙 P ∧
      labelArrow (CouponLabel.mk _ _ k) = Arrow.mk
        ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
          (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
            (FreeMonoidalCategory.of (W, true)))).inv) ∧
      labelArrow (CouponLabel.mk _ _ l) = Arrow.mk ((RibbonDiagramB.rowIso
        ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true)))).hom ≫
          g ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).inv) := by
  let eP : P ≅ endsObject (id : C → C) [(P, true)] :=
    (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).symm ≪≫ lineObjIso [(P, true)]
  let eVW : V ⊗ W ≅ endsObject (id : C → C) [(V, true), (W, true)] :=
    (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
      (FreeMonoidalCategory.of (W, true)))).symm ≪≫ lineObjIso [(V, true), (W, true)]
  have key : ∀ {A A' P Q X Y : C} (r₁ : A ≅ P) (l₁ : A ≅ X) (r₂ : A' ≅ Q) (l₂ : A' ≅ Y) (f : X ⟶ Y),
      l₁.hom ≫ f ≫ l₂.inv =
        r₁.hom ≫ ((r₁.symm ≪≫ l₁).hom ≫ f ≫ (r₂.symm ≪≫ l₂).inv) ≫ r₂.inv := by
    intros
    simp
  refine ⟨eP.hom ≫ k ≫ eVW.inv, eVW.hom ≫ l ≫ eP.inv, ?_, congrArg Arrow.mk ?_,
    congrArg Arrow.mk ?_⟩
  · have h' : k ≫ l ≫ eP.inv = eP.inv := by rw [← Category.assoc, h, Category.id_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h', Iso.hom_inv_id]
  · exact key _ (lineObjIso [(P, true)]) _ (lineObjIso [(V, true), (W, true)]) k
  · exact key _ (lineObjIso [(V, true), (W, true)]) _ (lineObjIso [(P, true)]) l

end Colours

section Translate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  {Φ : C ⥤ C'} [Φ.Braided] (D : CGP.Bridge.RibbonTransfer Φ)

/-- Colours whose translations are mutually inverse on one side are so. -/
theorem comp_eq_id_of_translateCoupon [Φ.Faithful] {s t : List (TangleEnd C)}
    {k : CouponColour C s t} {l : CouponColour C t s}
    (h : D.translateCoupon k ≫ D.translateCoupon l = 𝟙 _) : k ≫ l = 𝟙 _ := by
  have h₁ : D.translateCoupon (k ≫ l) = D.translateCoupon k ≫ D.translateCoupon l := by
    simp [CGP.Bridge.RibbonTransfer.translateCoupon, CGP.Bridge.RibbonTransfer.mapCoupon]
  have h₂ : D.translateCoupon (𝟙 (endsObject (id : C → C) s)) = 𝟙 _ := by
    simp [CGP.Bridge.RibbonTransfer.translateCoupon, CGP.Bridge.RibbonTransfer.mapCoupon]
  exact D.translateCoupon_injective (h₁.trans (h.trans h₂.symm))

end Translate

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- The two coupons of a modification are translated coupons. -/
theorem exists_translated_coupons {P W : Canon.UnrolledWeightModule r} {α : ℂ}
    (f : CouponColour (Canon.UnrolledWeightModule r) [(P, true)]
      [(Canon.UnrolledWeightModule.highestWeightModule r α, true), (W, true)])
    (g : CouponColour (Canon.UnrolledWeightModule r)
      [(Canon.UnrolledWeightModule.highestWeightModule r α, true), (W, true)] [(P, true)])
    (hfg : f ≫ g = 𝟙 _) :
    ∃ (P₀ W₀ : WeightModuleB r)
      (k : CouponColour (WeightModuleB r) [(P₀, true)] [(typicalModule r α, true), (W₀, true)])
      (l : CouponColour (WeightModuleB r) [(typicalModule r α, true), (W₀, true)] [(P₀, true)]),
      k ≫ l = 𝟙 _ ∧ CGP.Bridge.toOtherObj P₀ = P ∧
      (modificationDiagram f g).drawnStrands = (modificationDiagram
        ((CGP.Bridge.transfer r).translateCoupon k)
        ((CGP.Bridge.transfer r).translateCoupon l)).drawnStrands ∧
      (modificationDiagram f g).drawnCoupons = (modificationDiagram
        ((CGP.Bridge.transfer r).translateCoupon k)
        ((CGP.Bridge.transfer r).translateCoupon l)).drawnCoupons := by
  generalize hV : Canon.UnrolledWeightModule.highestWeightModule r α = V at f g hfg
  obtain rfl : CGP.Bridge.toOtherObj (typicalModule r α) = V :=
    (CGP.Bridge.toOtherObj_typicalModule α).trans hV
  obtain ⟨P₀, rfl⟩ := (CGP.Bridge.moduleEquiv r).surjective P
  obtain ⟨W₀, rfl⟩ := (CGP.Bridge.moduleEquiv r).surjective W
  obtain ⟨k, hk⟩ := (CGP.Bridge.transfer r).translateCoupon_surjective
    (s := [(P₀, true)]) (t := [(typicalModule r α, true), (W₀, true)]) f
  obtain ⟨l, hl⟩ := (CGP.Bridge.transfer r).translateCoupon_surjective
    (s := [(typicalModule r α, true), (W₀, true)]) (t := [(P₀, true)]) g
  subst hk hl
  exact ⟨P₀, W₀, k, l, comp_eq_id_of_translateCoupon (CGP.Bridge.transfer r) hfg, rfl, rfl, rfl⟩

/-- **A triple and its modification with the colours pulled back.** -/
theorem exists_pulledBack_pair {X : Canon.ColouredTriple r}
    {φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier} {P V W : WeightModuleB r}
    (k : CouponColour (WeightModuleB r) [(P, true)] [(V, true), (W, true)])
    (l : CouponColour (WeightModuleB r) [(V, true), (W, true)] [(P, true)])
    {G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier} (hG : G.numEnds = 0)
    (hX : X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox) =
      Canon.placeStrand φ '' {q | ∃ z ∈ Icc (0 : ℝ) 2,
        q = (CGP.Bridge.toOtherObj P, !₂[1, 0, z], !₂[0, 0, 1])})
    (hdisj : ∀ c, Disjoint (X.graph.coupon c '' Icc 0 1)
      (φ '' modificationBox))
    (hs : G.strandsAlong (𝓡 3) id (φ '' modificationBox) =
      Canon.placeStrand φ '' (modificationDiagram
        ((CGP.Bridge.transfer r).translateCoupon k)
        ((CGP.Bridge.transfer r).translateCoupon l)).drawnStrands)
    (hcs : G.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ =
      X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ)
    (hck : G.couponsAlong id = X.graph.couponsAlong id ∪
      (fun q ↦ (q.1, φ ∘ q.2)) '' (modificationDiagram
        ((CGP.Bridge.transfer r).translateCoupon k)
        ((CGP.Bridge.transfer r).translateCoupon l)).drawnCoupons) :
    ∃ S₁ S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
        X.manifold.carrier,
      EmbeddedRibbonGraph.IsCarriedBy id X.graph (S₁.substitute (CGP.Bridge.toOtherModule r).obj
        (CGP.Bridge.transfer r).translateCoupon).1 ∧
      EmbeddedRibbonGraph.IsCarriedBy id G (S.substitute (CGP.Bridge.toOtherModule r).obj
        (CGP.Bridge.transfer r).translateCoupon).1 ∧
      S₁.1.strandsAlong (𝓡 3) id (φ '' modificationBox) =
        Canon.placeStrand φ '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])} ∧
      (∀ c, Disjoint (S₁.1.coupon c '' Icc 0 1) (φ '' modificationBox)) ∧
      S.1.strandsAlong (𝓡 3) id (φ '' modificationBox) =
        Canon.placeStrand φ '' {q | ∃ i : Fin 6, ∃ z ∈ Icc (legBase i) (legBase i + 1 / 3),
          q = (![P, V, W, V, W, P] i, legPoint (legSide i) z,
            Canon.directionOf (legVelocity (legSide i) z))} ∧
      S.1.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ =
        S₁.1.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ ∧
      S.1.couponsAlong id = S₁.1.couponsAlong id ∪
        {(CouponLabel.mk _ _ k, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
            φ (Canon.SlicedTangle.couponBox (0 : ℕ) 0 (p : ℝ × ℝ))),
         (CouponLabel.mk _ _ l, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
            φ (Canon.SlicedTangle.couponBox (1 : ℕ) 0 (p : ℝ × ℝ)))} := by
  obtain ⟨f₂, g₂, h₁, h₂, h₃, h₄⟩ := Canon.exists_inverse_mapColours
    (f := (CGP.Bridge.toOtherModule r).obj) (g := (CGP.Bridge.transfer r).translateCoupon)
    (CGP.Bridge.moduleEquiv r).bijective fun s t =>
      ⟨(CGP.Bridge.transfer r).translateCoupon_injective,
        (CGP.Bridge.transfer r).translateCoupon_surjective⟩
  set B := φ '' modificationBox
  have hcar : ∀ T : ClosedEmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier,
      EmbeddedRibbonGraph.IsCarriedBy id T.1 ((T.substitute f₂ g₂).substitute
        (CGP.Bridge.toOtherModule r).obj (CGP.Bridge.transfer r).translateCoupon).1 := fun T => by
    refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
    · rw [strandsAlong_substitute, strandsAlong_substitute, image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₂ q.1) rfl
    · rw [couponsAlong_substitute, couponsAlong_substitute, image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₃ q.1) rfl
  refine ⟨ClosedEmbeddedRibbonGraph.substitute f₂ g₂ ⟨X.graph, X.isClosed⟩,
    ClosedEmbeddedRibbonGraph.substitute f₂ g₂ ⟨G, hG⟩, hcar ⟨X.graph, X.isClosed⟩, hcar ⟨G, hG⟩,
    ?_, hdisj, ?_, ?_, ?_⟩
  · rw [strandsAlong_substitute, hX]
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, Prod.ext (h₁ P).symm rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, Prod.ext (h₁ P) rfl⟩
  · rw [strandsAlong_substitute, hs]
    show Prod.map f₂ id '' (Canon.placeStrand φ '' _) = _
    refine (congrArg (fun X => Prod.map f₂ id '' (Canon.placeStrand φ '' X))
      (drawnStrands_twoCoupons _ _)).trans ?_
    have key : ∀ i : Fin 6, f₂ (![(CGP.Bridge.toOtherModule r).obj P,
        (CGP.Bridge.toOtherModule r).obj V, (CGP.Bridge.toOtherModule r).obj W,
        (CGP.Bridge.toOtherModule r).obj V, (CGP.Bridge.toOtherModule r).obj W,
        (CGP.Bridge.toOtherModule r).obj P] i) =
          ![P, V, W, V, W, P] i := fun i => by
      fin_cases i <;> exact h₁ _
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, z, hz, rfl⟩, Prod.ext (key i).symm rfl⟩
    · rintro ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩, Prod.ext (key i) rfl⟩
  · rw [strandsAlong_substitute, strandsAlong_substitute, hcs]
  · rw [couponsAlong_substitute, couponsAlong_substitute, hck, image_union]
    refine congrArg (_ ∪ ·) ((congrArg (fun X => Prod.map (CouponLabel.mapColours f₂ g₂) id ''
      ((fun q => (q.1, φ ∘ q.2)) '' X)) (drawnCoupons_twoCoupons _ _)).trans ?_)
    rw [image_pair, image_pair]
    exact congrArg₂ (fun x y => ({x, y} : Set _)) (Prod.ext (h₄ (CouponLabel.mk _ _ k)) rfl)
      (Prod.ext (h₄ (CouponLabel.mk _ _ l)) rfl)

end Published3.Links

end
