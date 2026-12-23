/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reading
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.UprightColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.CutColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.EqualColouring

/-!
# The colouring of a filling that is read from a coloured graph

A coloured graph that fills a surface is read, along a system of tracks, as a filling whose arcs are
named by the inputs of the coupons.  Without cut arcs this filling refines the coloured graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.refinementByInputs`: the refinement of upright graphs.
* `FurtherTheorems.GraphHQFT.colouringIsoByInputs`: the isomorphism of the colourings.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj tensorIso
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Graph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (hΓ : Γ.IsUpright)
  (h : ∀ c, IsUprightAt Γ c)

/-- An upright graph in the interior, with its arcs named by the inputs, as a refinement. -/
def refinementByInputs :
    (CutGraph.ofUncut hΓ.byInputs).toUpright.Refinement (UprightGraph.ofRibbonGraph h) id where
  continuous := continuous_id
  injective := injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support := fun w hw => by
    rw [CutGraph.support_toUpright, CutGraph.support_ofUncut, hΓ.support_byInputs]
    exact hw
  arc r := hΓ.legEquiv false (CutGraph.uncutArc hΓ.byInputs r)
  coupon := id
  injective_coupon := injective_id
  size_eq _ := rfl
  arc_leg top c i := by
    cases top
    · exact congrArg (fun r => hΓ.legEquiv false (CutGraph.uncutArc hΓ.byInputs r))
        (CutGraph.strand_ofUncut hΓ.byInputs _ false)
    · exact (congrArg (fun r => hΓ.legEquiv false (CutGraph.uncutArc hΓ.byInputs r))
        (CutGraph.strand_ofUncut hΓ.byInputs _ true)).trans
          (hΓ.legEquiv_false_perm_symm c (i.cast (hΓ.2 c).1.symm))
  coupon_eq _ _ _ := rfl
  arc_eq r q hq := ⟨q.2.1, hq.2.1, rfl⟩
  size_inserted c hc := (hc ⟨c, rfl⟩).elim
  arc_inserted c hc := (hc ⟨c, rfl⟩).elim
  coupon_inserted c hc := (hc ⟨c, rfl⟩).elim

end Graph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : ColouredMappedGraph S φ} (r : P.Reading) (hP : P.IsFilling)
  (h : ∀ c, IsUprightAt P.graph c)

theorem agree_byInputs : UprightGraph.Refinement.Agree id
    ((CutGraph.ofUncut (r.toFilling hP).graph).uprightMap
      (ColouredCutGraph.ofFilling (r.toFilling hP)).map)
    (UprightGraph.ribbonMap (P := P.toMappedGraph) h) := by
  rintro ⟨_, _⟩ ⟨w, _⟩ rfl
  rfl

theorem height_byInputs (s : (CutGraph.ofUncut hP.2.byInputs).Strand) (t : I) :
    (refinementByInputs hP.2 h).height s t = t :=
  (refinementByInputs hP.2 h).eq_height rfl

theorem mk_startPath (a : Fin P.graph.arcs) : .mk (MappedGraph.startPath (P := P.toMappedGraph) a) =
    UprightGraph.startClass (P := P.toMappedGraph) h a :=
  mk_eq_along _ _ _ (straight unitHalf 1) fun _ => congrArg P.map (Subtype.ext
    (congrArg (P.graph.arc a) (Prod.ext ((AffineMap.fst_lineMap _ _ _).trans
      (AffineMap.lineMap_same_apply _ _)) (Prod.ext (AffineMap.snd_lineMap _ _ _) rfl))))

/-- The tracks of the arcs are the same. -/
theorem arcElem_byInputs (s : (CutGraph.ofUncut hP.2.byInputs).Strand) :
    (refinementByInputs hP.2 h).arcElem (agree_byInputs r hP h) φ rfl
      (((ColouredCutGraph.ofFilling (r.toFilling hP)).colouring.toUpright).track s)
      ((UprightGraph.Colouring.ofSystem (P := P.toMappedGraph) h r.colour_mem r.hom).track _) =
        1 := by
  have h₁ : (refinementByInputs hP.2 h).arcClass (agree_byInputs r hP h) (r' := s) rfl =
      .refl _ :=
    (along_congr (height_byInputs hP h s 1) rfl _ _).trans (along_self _ _)
  have h₂ := (r.mk_arcPath (hP.2.legEquiv false (CutGraph.uncutArc _ s))).trans
    (congrArg (Path.Homotopic.Quotient.trans _) (mk_startPath h _))
  have key : ∀ {y : X} {α β : Path.Homotopic.Quotient x y} {δ : Path.Homotopic.Quotient y y},
      α = β → δ = .refl y → between φ α δ β = 1 := by
    rintro y α _ _ rfl rfl
    exact between_self φ α
  exact key h₂ h₁

/-- The tracks of the coupons are the same. -/
theorem couponElem_byInputs (c : Fin P.graph.coupons) :
    (refinementByInputs hP.2 h).couponElem (agree_byInputs r hP h) φ (c := c)
      (((ColouredCutGraph.ofFilling (r.toFilling hP)).colouring.toUpright).couponTrack c)
      ((UprightGraph.Colouring.ofSystem (P := P.toMappedGraph) h r.colour_mem
        r.hom).couponTrack c) = 1 := by
  have key : ∀ {y : X} {α β : Path.Homotopic.Quotient x y} {δ : Path.Homotopic.Quotient y y},
      α = β → δ = .refl y → between φ α δ β = 1 := by
    rintro y α _ _ rfl rfl
    exact between_self φ α
  exact key (r.mk_couponPath c) (along_self _ _)

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem heq_of_eqToIso {Y Z Y' Z' : C} {e : Y ≅ Y'} {e' : Z ≅ Z'} (he : ∃ h, e = eqToIso h)
    (he' : ∃ h, e' = eqToIso h) (f : Y' ⟶ Z') : e.hom ≫ f ≫ e'.inv ≍ f := by
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := he'
  simp

/-- The morphisms of the coupons are the same. -/
theorem hom_byInputs_heq (c : Fin P.graph.coupons) :
    (ColouredCutGraph.ofFilling (r.toFilling hP)).colouring.toUpright.hom c ≍
      (UprightGraph.Colouring.ofSystem (P := P.toMappedGraph) h r.colour_mem r.hom).hom c := by
  refine (heq_of_eqToIso (rowIso_eqToIso S _ rfl _) (rowIso_eqToIso S _ rfl _) _).trans ?_
  refine (ColouredCutGraph.hom_ofFilling_heq (r.toFilling hP) c).trans ?_
  have h₁ : ∃ h, (MappedGraph.inputsIso (S := S) (τ := r.arcTrack) hP.2 r.couponTrack φ
      r.colour c).symm = eqToIso h := by
    obtain ⟨e, he⟩ := rowIso_eqToIso S _ rfl _
    exact ⟨e.symm, congrArg Iso.symm he⟩
  have h₂ : ∃ h, (MappedGraph.outputsIso (S := S) (τ := r.arcTrack) hP.2 r.couponTrack φ
      r.colour c).symm = eqToIso h := by
    obtain ⟨e, he⟩ := rowIso_eqToIso S _ (hP.2.2 c).1 _
    exact ⟨e.symm, congrArg Iso.symm he⟩
  refine (heq_of_eqToIso h₁ h₂ (r.hom c)).trans ?_
  exact (heq_of_eqToIso (exists_tensorIso_eq _ _ fun i => ⟨_, rfl⟩)
    (exists_tensorIso_eq _ _ fun i => ⟨_, rfl⟩) (r.hom c)).symm

/-- **The colouring of a filling that is read is that of the graph.** -/
def colouringIsoByInputs : (refinementByInputs hP.2 h).ColouringIso (agree_byInputs r hP h)
    (ColouredCutGraph.ofFilling (r.toFilling hP)).colouring.toUpright
    (.ofSystem (P := P.toMappedGraph) h r.colour_mem r.hom) :=
  .ofEq _ _ surjective_id (arcElem_byInputs r hP h) (couponElem_byInputs r hP h) (fun _ => rfl)
    (hom_byInputs_heq r hP h)

end FurtherTheorems.GraphHQFT

end
