/-
The graphs of a local modification of the proofs in official colours.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Insert

/-!
# A local modification in official colours

A local modification of the proofs changes a ribbon graph coloured by the weight modules of the
proofs. These are translations of official weight modules. Here the two graphs of a modification are
written as translations of graphs with official colours, which differ in the same way.

## Main results

* `Published2.Links.ColouredTriple.exists_pulledBackModification`
-/

open CategoryTheory MonoidalCategory Set QuantumGroup UnrolledSl2 CGP CGP.ModelBox
open scoped Manifold ContDiff
open Canon (ClosedEmbeddedRibbonGraph CouponColour CouponLabel EmbeddedRibbonGraph)

noncomputable section

namespace Published2.Links.ColouredTriple

section Transfer

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {C' : Type*} [Category C'] [MonoidalCategory C'] [RightRigidCategory C']
  [BraidedCategory C'] [Canon.RibbonCategory C'] {Φ : C ⥤ C'} [Φ.Braided] [Φ.Faithful]
  (D : Bridge.RibbonTransfer Φ)

/-- Colours whose translations are mutually inverse on one side are so themselves. -/
theorem comp_eq_id_of_translateCoupon {s t : List (Canon.TangleEnd C)} {k : CouponColour C s t}
    {l : CouponColour C t s} (h : D.translateCoupon k ≫ D.translateCoupon l = 𝟙 _) :
    k ≫ l = 𝟙 _ := by
  refine D.translateCoupon_injective (Eq.trans ?_ (h.trans ?_)) <;>
    simp [Bridge.RibbonTransfer.translateCoupon, Bridge.RibbonTransfer.mapCoupon]

end Transfer

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {Y : Canon.ColouredTriple r}
  {G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) Y.manifold.carrier}
  {ω' : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- **The graphs of a local modification in official colours.** -/
theorem exists_pulledBackModification (h : Y.IsLocalModification G ω') :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → Y.manifold.carrier) (P W : WeightModuleB r) (α : ℂ)
      (k : CouponColour (WeightModuleB r) [(P, true)] [(typicalModule r α, true), (W, true)])
      (l : CouponColour (WeightModuleB r) [(typicalModule r α, true), (W, true)] [(P, true)])
      (S₁ S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
        Y.manifold.carrier),
      Projective P ∧ (∀ n : ℤ, α ≠ n) ∧ k ≫ l = 𝟙 _ ∧
      (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Function.Injective φ ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) Y.manifold.orientation φ ∧
      (∀ c, Disjoint (S₁.1.coupon c '' Icc 0 1) (φ '' Canon.ColouredTriple.modificationBox)) ∧
      S₁.1.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox) =
        Canon.placeStrand φ '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])} ∧
      S.1.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox) =
        Canon.placeStrand φ '' {q | ∃ i : Fin 6, ∃ z ∈ Icc (legBase i) (legBase i + 1 / 3),
          q = (![P, typicalModule r α, W, typicalModule r α, W, P] i, legPoint (legSide i) z,
            Canon.directionOf (legVelocity (legSide i) z))} ∧
      S.1.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox)ᶜ =
        S₁.1.strandsAlong (𝓡 3) id (φ '' Canon.ColouredTriple.modificationBox)ᶜ ∧
      S.1.couponsAlong id = S₁.1.couponsAlong id ∪
        {(CouponLabel.mk _ _ k, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
            φ (Canon.SlicedTangle.couponBox (0 : ℕ) 0 (p : ℝ × ℝ))),
         (CouponLabel.mk _ _ l, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
            φ (Canon.SlicedTangle.couponBox (1 : ℕ) 0 (p : ℝ × ℝ)))} ∧
      EmbeddedRibbonGraph.IsCarriedBy id Y.graph
        (S₁.substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon).1 ∧
      EmbeddedRibbonGraph.IsCarriedBy id G
        (S.substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon).1 ∧
      Y.AgreesOutside G ω' (φ '' Canon.ColouredTriple.modificationBox) := by
  obtain ⟨φ, P₀, W₀, α, f₀, g₀, ⟨hP, hd, hi, ho, hc, hs⟩, hα, hfg, h₁, h₂, h₃, ⟨hG, -⟩, hag⟩ :=
    Canon.ColouredTriple.isLocalModification_iff.1 h
  obtain ⟨P, rfl⟩ := (Bridge.moduleEquiv r).surjective P₀
  obtain ⟨W, rfl⟩ := (Bridge.moduleEquiv r).surjective W₀
  have hV : Canon.UnrolledWeightModule.highestWeightModule r α =
      (Bridge.toOtherModule r).obj (typicalModule r α) := (Bridge.toOtherObj_typicalModule α).symm
  generalize Canon.UnrolledWeightModule.highestWeightModule r α = V₀ at f₀ g₀ hV hfg h₁ h₃
  subst hV
  obtain ⟨k, rfl⟩ := (Bridge.transfer r).translateCoupon_surjective
    (s := [(P, true)]) (t := [(typicalModule r α, true), (W, true)]) f₀
  obtain ⟨l, rfl⟩ := (Bridge.transfer r).translateCoupon_surjective
    (s := [(typicalModule r α, true), (W, true)]) (t := [(P, true)]) g₀
  obtain ⟨f₂, g₂, e₁, e₂, e₃, e₄⟩ := Canon.exists_inverse_mapColours
    (f := (Bridge.toOtherModule r).obj) (g := (Bridge.transfer r).translateCoupon)
    (Bridge.moduleEquiv r).bijective fun s t =>
      ⟨(Bridge.transfer r).translateCoupon_injective,
        (Bridge.transfer r).translateCoupon_surjective⟩
  have hback : ∀ (G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) Y.manifold.carrier) (hG : G.numEnds = 0),
      EmbeddedRibbonGraph.IsCarriedBy id G ((ClosedEmbeddedRibbonGraph.substitute f₂ g₂
        ⟨G, hG⟩).substitute (Bridge.toOtherModule r).obj (Bridge.transfer r).translateCoupon).1 :=
    fun G hG => by
      refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
      · rw [strandsAlong_substitute, strandsAlong_substitute, image_image]
        refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
        exact fun q _ => Prod.ext (e₂ q.1) rfl
      · rw [couponsAlong_substitute, couponsAlong_substitute, image_image]
        refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
        exact fun q _ => Prod.ext (e₃ q.1) rfl
  refine ⟨φ, P, W, α, k, l, ClosedEmbeddedRibbonGraph.substitute f₂ g₂ ⟨Y.graph, Y.isClosed⟩,
    ClosedEmbeddedRibbonGraph.substitute f₂ g₂ ⟨G, hG⟩, (Bridge.projective_toOtherObj_iff P).1 hP,
    hα, ?_, hd, hi, ho, hc, ?_, ?_, ?_, ?_, hback _ _, hback _ _, hag⟩
  · exact comp_eq_id_of_translateCoupon (Bridge.transfer r) hfg
  · rw [strandsAlong_substitute]
    show Prod.map f₂ id '' (Y.graph.strandsAlong (𝓡 3) id _) = _
    rw [hs]
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, Prod.ext (e₁ P).symm rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, Prod.ext (e₁ P) rfl⟩
  · rw [strandsAlong_substitute]
    show Prod.map f₂ id '' (G.strandsAlong (𝓡 3) id _) = _
    rw [h₁]
    refine (congrArg (fun X => Prod.map f₂ id '' (Canon.placeStrand φ '' X))
      (drawnStrands_twoCoupons _ _)).trans ?_
    have key : ∀ i : Fin 6, f₂ (![(Bridge.toOtherModule r).obj P,
        (Bridge.toOtherModule r).obj (typicalModule r α), (Bridge.toOtherModule r).obj W,
        (Bridge.toOtherModule r).obj (typicalModule r α), (Bridge.toOtherModule r).obj W,
        (Bridge.toOtherModule r).obj P] i) =
          ![P, typicalModule r α, W, typicalModule r α, W, P] i := fun i => by
      fin_cases i <;> exact e₁ _
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, z, hz, rfl⟩, Prod.ext (key i).symm rfl⟩
    · rintro ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨i, z, hz, rfl⟩, rfl⟩, Prod.ext (key i) rfl⟩
  · rw [strandsAlong_substitute, strandsAlong_substitute]
    exact congrArg (Prod.map f₂ id '' ·) h₂
  · rw [couponsAlong_substitute, couponsAlong_substitute]
    show Prod.map (CouponLabel.mapColours f₂ g₂) id '' G.couponsAlong id = _
    rw [h₃, image_union]
    refine congrArg (Prod.map (CouponLabel.mapColours f₂ g₂) id '' Y.graph.couponsAlong id ∪ ·) ?_
    refine (congrArg (fun X => Prod.map (CouponLabel.mapColours f₂ g₂) id ''
      ((fun q => (q.1, φ ∘ q.2)) '' X)) (drawnCoupons_twoCoupons _ _)).trans ?_
    rw [image_pair, image_pair]
    exact congrArg₂ (fun x y => ({x, y} : Set _)) (Prod.ext (e₄ (CouponLabel.mk _ _ k)) rfl)
      (Prod.ext (e₄ (CouponLabel.mk _ _ l)) rfl)

end Published2.Links.ColouredTriple

end
