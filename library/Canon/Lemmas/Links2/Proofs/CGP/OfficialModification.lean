/-
A local modification of the proofs gives an official one.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.ClassOfValues
import Canon.Bridge.Proofs.CGP.State.ValueCompatible
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertedGraph
import Canon.CGP.ZInvariant
import Canon.Lemmas.Links2.Proofs.CGP.BoxOfChart
import Canon.Lemmas.Links2.Proofs.CGP.PulledBackModification
import Canon.Lemmas.Links2.Proofs.CGP.StraightPicture
import Canon.Lemmas.Links2.Proofs.CGP.TripleReading

/-!
# Official modifications from modifications of the proofs

Let a coloured triple of the proofs have a local modification, for `r ≥ 2`. Then it reads an
official triple that is diffeomorphic to one with a local modification in a coordinate cube, and
the modified coloured triple reads the modified official triple.

## Main results

* `Published2.Links.ColouredTriple.exists_isModelModification`
-/

open CategoryTheory MonoidalCategory Set AlgebraicTopology QuantumGroup UnrolledSl2 CGP
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (lineObjIso labelArrow)
open Canon (CouponColour CouponLabel EmbeddedRibbonGraph)

noncomputable section

namespace Published2.Links.ColouredTriple

section Colours

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {P V W : C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A morphism rebracketed and back. -/
private theorem conj_conj {A A' P Q X Y : C} (r₁ : A ≅ P) (l₁ : A ≅ X) (r₂ : A' ≅ Q) (l₂ : A' ≅ Y)
    (k : X ⟶ Y) : l₁.hom ≫ k ≫ l₂.inv =
      r₁.hom ≫ ((r₁.symm ≪≫ l₁).hom ≫ k ≫ (r₂.symm ≪≫ l₂).inv) ≫ r₂.inv := by
  simp

/-- The morphisms of a modification from the colours of its two coupons. -/
theorem exists_morphisms {k : CouponColour C [(P, true)] [(V, true), (W, true)]}
    {l : CouponColour C [(V, true), (W, true)] [(P, true)]} (h : k ≫ l = 𝟙 _) :
    ∃ (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P), f ≫ g = 𝟙 P ∧
      labelArrow (CouponLabel.mk _ _ k) = Arrow.mk
        ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
          (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
            (FreeMonoidalCategory.of (W, true)))).inv) ∧
      labelArrow (CouponLabel.mk _ _ l) = Arrow.mk ((RibbonDiagramB.rowIso
        ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true)))).hom ≫
          g ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).inv) := by
  let eP : P ≅ Canon.endsObject (id : C → C) [(P, true)] :=
    (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).symm ≪≫ lineObjIso [(P, true)]
  let eVW : V ⊗ W ≅ Canon.endsObject (id : C → C) [(V, true), (W, true)] :=
    (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
      (FreeMonoidalCategory.of (W, true)))).symm ≪≫ lineObjIso [(V, true), (W, true)]
  refine ⟨eP.hom ≫ k ≫ eVW.inv, eVW.hom ≫ l ≫ eP.inv, ?_, congrArg Arrow.mk ?_,
    congrArg Arrow.mk ?_⟩
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h, Iso.hom_inv_id]
  · exact conj_conj _ (lineObjIso [(P, true)]) _ (lineObjIso [(V, true), (W, true)]) k
  · exact conj_conj _ (lineObjIso [(V, true), (W, true)]) _ (lineObjIso [(P, true)]) l

end Colours

/-- The two unit cubes are the same. -/
private theorem cube_eq_cube : cube = ModelBox.cube := by
  rw [ModelBox.cube_eq]
  ext ⟨x, y, z⟩
  simp [cube, RibbonGraphB.unitSquare, and_assoc]
  tauto

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {Y : Canon.ColouredTriple r}
  {G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) Y.manifold.carrier}
  {ω' : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- **A local modification of the proofs gives an official one.** -/
theorem exists_isModelModification (h : Y.IsLocalModification G ω') :
    ∃ (hG : G.numEnds = 0) (H : Y.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.manifold.carrier)
      (T T' U : RibbonGraphB.InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther Y.manifold.orientation))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsTripleReading Y U u ∧ IsTripleDiffeomorphism H T w U u ∧ IsModelModification T w T' w' ∧
        IsTripleReading ⟨Y.manifold, G, hG, ω'⟩ T' w' := by
  obtain ⟨hG, hcomp⟩ : ∃ hG, Canon.ColouredTriple.IsCompatible ⟨Y.manifold, G, hG, ω'⟩ := by
    obtain ⟨φ, P, W, α, f, g, hm⟩ := Canon.ColouredTriple.isLocalModification_iff.1 h
    exact hm.isCompatible
  obtain ⟨φ, P, W, α, k, l, S₁, S, hP, hα, hkl, hd, hi, ho, hc, hs, h₁, h₂, h₃, hS₁, hS, hag⟩ :=
    exists_pulledBackModification h
  obtain ⟨ψ, hmem, hcube, rfl⟩ := exists_spaceMap_boxChart_eq
    (o := Manifold.Orientation.ofOther Y.manifold.orientation) hd hi
    (by rwa [Manifold.Orientation.toOther_ofOther])
  have : Nonempty Y.manifold.carrier := ⟨ψ.chart 0⟩
  obtain ⟨H, hH, T, hid, hU, hpart⟩ := exists_straightPicture ψ one_pos hmem hc hs
  set U := T.mapDiffeomorph H hH
  obtain ⟨f, g, hfg, ha, hb⟩ := exists_morphisms hkl
  obtain ⟨u, hu⟩ := exists_isTripleReading hS₁ hU
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther Y.manifold.orientation), P₀.graph = T := T.exists_graph_eq
  try rw [cube_eq_cube] at hcube
  try rw [cube_eq_cube] at hid
  try rw [cube_eq_cube] at hpart
  obtain ⟨T', hpic, hin', hoff⟩ := ModelBox.exists_inserted ψ one_pos hmem f g P₀ hP₀ hcube hid
    hpart hU ha hb h₁ h₂ h₃
  try rw [← cube_eq_cube] at hcube
  try rw [← cube_eq_cube] at hid
  try rw [← cube_eq_cube] at hpart
  try rw [← cube_eq_cube] at hin'
  try rw [← cube_eq_cube] at hoff
  obtain ⟨w', hw'⟩ := exists_isTripleReading (Y := ⟨Y.manifold, G, hG, ω'⟩) hS hpic
  have hB : ModelBox.spaceMap (ModelBox.boxChart ψ one_pos hmem) ''
      Canon.ColouredTriple.modificationBox = ψ.chart '' cube := by
    rw [cube_eq_cube]
    exact ModelBox.image_boxMap ψ one_pos hmem
  rw [hB] at hag
  set B := ψ.chart '' cube
  have hsU : U.support = H '' T.support := T.mapDiffeomorph_support H hH
  have hinj : Function.Injective H := H.injective
  have hm : MapsTo H (T.support)ᶜ (U.support)ᶜ := fun x hx hx' =>
    hx (by rwa [hsU, hinj.mem_set_image] at hx')
  let e : C(↥(T.support)ᶜ, ↥(U.support)ᶜ) :=
    ⟨hm.restrict H _ _, (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the part of a figure in a set, written out
  have hpt (V : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther Y.manifold.orientation)) (A : Set Y.manifold.carrier) :
      ({x | x ∈ V.figure.1 ∧ x.1 ∈ A}, {c | c ∈ V.figure.2 ∧ ∃ p, c.1 p ∈ A}) =
        RibbonGraphB.ManifoldFigure.part V.figure A := by
    first
      | rfl
      | (unfold RibbonGraphB.ManifoldFigure.part; rfl)
      | (refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun c => ?_) <;>
          simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff]
         done)
      | (refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun c => ?_) <;>
          simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff] <;> tauto
         done)
      | (refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun c => ?_) <;>
          simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff] <;> grind
         done)
      | (refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun c => ?_) <;>
          simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff])
  refine ⟨hG, H, T, T', U, singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e u, w',
    u, hu, ⟨hH, RibbonGraphB.InManifold.carries_mapDiffeomorph _ _ hH, hm, rfl⟩,
    ⟨P, W, α, f, g, ψ, hP, hα, hfg, hcube, (hpt T B).trans hpart, (hpt T' B).trans hin',
      (hpt T Bᶜ).trans (hoff.trans (hpt T' Bᶜ).symm), ?_, hw'.isCompatible_of hcomp⟩, hw'⟩
  -- off the cube the classes agree
  obtain ⟨j, j', hj, hj', hjw⟩ := hag
  have hsub : ∀ x, x ∉ T.support ∪ B → x ∉ Y.graph.image ∪ B := by
    rintro x hx (h | h)
    · rw [hu.image_eq, hsU] at h
      obtain ⟨y, hy, rfl⟩ := h
      have hyB : H y = y := hid y fun hyB => hx (Or.inr (by
        by_contra hH
        exact hH ((congrArg (· ∈ B) (hinj (hid (H y) hH))).mpr hyB)))
      exact hx (Or.inl (hyB.symm ▸ hy))
    · exact hx (Or.inr h)
  let m : C(↥(T.support ∪ B)ᶜ, ↥(Y.graph.image ∪ B)ᶜ) :=
    ⟨fun p => ⟨p, hsub p p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι : C(↥(T.support ∪ B)ᶜ, ↥(T.support)ᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  let ι' : C(↥(T.support ∪ B)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨fun p => ⟨p, fun h => (j' (m p)).2 ((hj' (m p)).symm ▸ hw'.image_eq.superset h)⟩,
      continuous_subtype_val.subtype_mk _⟩
  refine ⟨ι, ι', fun _ => rfl, fun _ => rfl,
    singularCohomologyB.eq_of_evalLoop_circleLoop_eq fun γ => ?_⟩
  refine (singularCohomologyB.evalLoop_map ι _ _).trans
    (Eq.trans ?_ (singularCohomologyB.evalLoop_map ι' _ w').symm)
  refine (singularCohomologyB.evalLoop_map e _ u).trans ?_
  obtain ⟨-, -, -, -, hv⟩ := hu
  obtain ⟨-, -, -, -, hv'⟩ := hw'
  have h₁ : Y.omega (Canon.loopHomologyClass (j.comp (m.comp γ))) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (e.comp (ι.comp γ))) u :=
    hv _ _ fun z => (hid _ fun h => (γ z).2 (Or.inr h)).trans (hj (m (γ z))).symm
  have h₂ : ω' (Canon.loopHomologyClass (j'.comp (m.comp γ))) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ι'.comp γ)) w' :=
    hv' _ _ fun z => (hj' (m (γ z))).symm
  have h₃ := hjw (Canon.loopHomologyClass (m.comp γ))
  rw [Canon.singularHomologyMap_loopHomologyClass, Canon.singularHomologyMap_loopHomologyClass,
    h₁, h₂] at h₃
  exact h₃.symm

end Published2.Links.ColouredTriple

end
