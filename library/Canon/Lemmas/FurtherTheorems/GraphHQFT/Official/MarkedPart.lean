/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Form
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PartUpright

/-!
# Marked points of parts of coloured cobordisms

A coloured cobordism is a part of another one, and an identification of the colour at a marked point
of one of its surfaces is the one there.  Then so are the identifications of the colours in the
upright graphs.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.differsBy_tipTrack`: the tracks at a marked point.
* `FurtherTheorems.GraphHQFT.GraphCobordism.compIso_colourIso_part`: the colours at a marked point.
-/

open Set CategoryTheory TensorCat
open FurtherTheory.GraphHQFT hiding tensorObj

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphCobordism

/-- A comparison that is changed by an isomorphism over `1`, with two names of the last object. -/
theorem compIso_symm_of_one {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (T : GroupAction G C) {Y Y' Z Z' U U' : C} {a b c : G}
    {f' : Y' ≅ (T.F a).obj U'} {κ : U' ≅ (T.F b).obj U} {E : Y' ≅ (T.F 1).obj Y}
    {f : Y ≅ (T.F c).obj U} {m : Y ≅ Z} {m' : Y' ≅ Z'} (e : Z' = Z)
    (hm : m' = E ≪≫ T.unitIso.app Y ≪≫ m ≪≫ eqToIso e.symm) {h : a * b = 1 * c}
    (H : T.compIso h f' κ = T.compIso rfl E f) (h' : a * b = c) :
    T.compIso h' (m'.symm ≪≫ f') κ = eqToIso e ≪≫ m.symm ≪≫ f := by
  subst e
  rw [eqToIso_refl, Iso.trans_refl] at hm
  have := T.compIso_eq_of_one rfl hm H h' rfl
  rwa [eqToIso_refl, Iso.trans_refl, ← Iso.refl_trans (m.symm ≪≫ f)] at this

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' L L' : LabelledSurface S φ} {W₀ : GraphCobordism M M'} {W : GraphCobordism L L'}
  {g₀ : W₀.Rep} {g : W.Rep} {j : C(W₀.space.W, W.space.W)}
  {arc : Fin W₀.graph.arcs → Fin W.graph.arcs} {coupon : Fin W₀.graph.coupons → Fin W.graph.coupons}
  {F : GGraph.IsPart g₀.1 g.1 j arc coupon} (Φ : F.ColouringIso W₀.colouring W.colouring)
  (h₀ : ∀ c, IsUprightAt W₀.graph c) (h : ∀ c, IsUprightAt W.graph c)
  (r₀ : (W₀.withMap g₀).Reading) (r : (W.withMap g).Reading) {a : Marks M M'} {b : Marks L L'}
  (hr : (W.freeEnds b).1 = arc (W₀.freeEnds a).1) {e : G}
  (he : quot φ (r.arcTrack (W.freeEnds b).1) ((r₀.arcTrack (W₀.freeEnds a).1).cast rfl
    (GraphPart.map_arc (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) F
      hr)) = e)
  (hh : between φ (markTrack b) ((W.form h r).tileClass b)
        ((W.form h r).colouring.track ((W.form h r).arcAt b)) * e =
      between φ (markTrack a) ((W₀.form h₀ r₀).tileClass a)
        ((W₀.form h₀ r₀).colouring.track ((W₀.form h₀ r₀).arcAt a)))

include F he hh

/-- The tracks of a marked point in both graphs have the same image. -/
theorem differsBy_tipTrack :
    GGraph.DiffersBy φ g.1 g₀.1 (W.tipTrack b).track (W₀.tipTrack a).track 1 := by
  obtain ⟨c, hc⟩ := GraphPart.exists_differsBy_arc (P := (W₀.withMap g₀).toMappedGraph)
    (Q := (W.withMap g).toMappedGraph) F φ (W.tipTrack b).track hr (W₀.tipTrack a).track
  have h₁ := GraphPart.quot_mul_arc (P := (W₀.withMap g₀).toMappedGraph)
    (Q := (W.withMap g).toMappedGraph) F φ hr hc he
  have h₂ := (congrArg (· * _) (quot_tipTrack h r b)).trans (hh.trans (quot_tipTrack h₀ r₀ a).symm)
  obtain rfl : c = 1 := mul_right_cancel (h₁.symm.trans (h₂.trans (one_mul _).symm))
  exact hc

/-- **The colours at a marked point** in both upright graphs are identified in the same way. -/
theorem compIso_colourIso_part (ec : markColour b = markColour a)
    (hm : ∀ h₁, W.markIso b = Φ.iso (W.tipTrack b).track (W₀.tipTrack a).track hr 1 h₁ ≪≫
      S.action.unitIso.app _ ≪≫ W₀.markIso a ≪≫ eqToIso ec.symm) :
    S.action.compIso hh ((W.form h r).colourIso b) (GraphPart.arcIso
        (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) Φ r₀.frame.toFrame
          r.frame.toFrame hr he) =
      eqToIso ec ≪≫ (W₀.form h₀ r₀).colourIso a :=
  have h₁ := differsBy_tipTrack (F := F) h₀ h r₀ r hr he hh
  compIso_symm_of_one S.action ec (hm h₁) (GraphPart.compIso_arcIso
    (P := (W₀.withMap g₀).toMappedGraph) (Q := (W.withMap g).toMappedGraph) Φ r₀.frame.toFrame
      r.frame.toFrame _ hr _ 1 h₁ _ _ he (hh.trans (one_mul _).symm)) hh

end FurtherTheorems.GraphHQFT.GraphCobordism

end
