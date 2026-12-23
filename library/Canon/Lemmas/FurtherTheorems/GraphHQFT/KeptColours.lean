/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.FurtherTheorems.GraphHQFT.PulledColouring

/-!
# Isomorphisms that keep the colours

An isomorphism of coloured `G`-graphs can have identities as its isomorphisms of colours.  Then it
carries the morphisms of coupons to each other.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.KeepsColours`: such isomorphisms.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.KeepsColours.hom_heq`: the morphisms of coupons.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Carries.of_keepsColours`: identifications of ends
  with the same colours.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Morphisms that agree along equalities of objects. -/
theorem comp_eq_comp_iff_heq {C : Type u} [Category.{v} C] {A B A' B' : C} {i : A' ≅ A}
    {j : B' ≅ B} {f : A ⟶ B} {f' : A' ⟶ B'} (hi : ∃ e, i = eqToIso e) (hj : ∃ e, j = eqToIso e) :
    i.hom ≫ f = f' ≫ j.hom ↔ f ≍ f' := by
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨rfl, rfl⟩ := hj
  simp

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph.Iso

variable {P Q : ColouredXGraph S φ}

/-- The isomorphism `F` **keeps the colours**: it identifies the colours of tracks and of their
images, which are the same. -/
def KeepsColours (F : P.Iso Q) : Prop :=
  ∀ ⦃p : P.Point⦄ ⦃q : Q.Point⦄ ⦃r : Fin P.graph.arcs⦄ ⦃r' : Fin Q.graph.arcs⦄ (hr : r' = F.arc r)
    (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r')) (h), ∃ e, F.colourIso hr γ γ' h = eqToIso e

variable {F : P.Iso Q} (hF : F.KeepsColours)

include hF in
/-- It carries the morphisms of coupons to each other. -/
theorem KeepsColours.hom_heq {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons}
    {γ : P.Track p (.inr c)} {γ' : Q.Track q (.inr (F.coupon c))} (h : F.MapsTrack γ γ') :
    P.colouring.hom γ ≍ Q.colouring.hom γ' := by
  have e := F.hom_comp γ γ' h fun top i => F.mapsTrack_leg h top i
  refine (comp_eq_comp_iff_heq ?_ ?_).1 e <;>
  refine exists_tensorIso_signedIso_eq _ _ _ fun i => ?_
  all_goals
    obtain ⟨e, h⟩ := hF (congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c _) i)) _ _
      (F.mapsTrack_leg h _ i)
    exact ⟨e.symm, congrArg CategoryTheory.Iso.symm h⟩

theorem KeepsColours.symm (hF : F.KeepsColours) : F.symm.KeepsColours :=
  fun p q r r' hr γ γ' h => by
    obtain ⟨e, he⟩ := hF (by rw [hr]; exact (F.arc.apply_symm_apply _).symm) γ' γ
      (F.mapsTrack_symm_iff.1 h)
    exact ⟨e.symm, congrArg CategoryTheory.Iso.symm he⟩

end ColouredXGraph.Iso

/-- The isomorphism of a coloured graph whose colouring is pulled back keeps the colours. -/
theorem ColouredXGraph.keepsColours_pullbackIso (Q : ColouredXGraph S φ) {P : GGraph X x}
    (f : P.Iso Q.toXGraph) : (Q.pullbackIso f).KeepsColours :=
  fun _ _ _ _ _ _ _ _ => ⟨_, rfl⟩

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P P' Q Q' : ColouredXGraph S φ} {o : Bool} {r : M.EndIso P o}
  {r' : M.EndIso P' o} {s : M.EndIso Q o} {s' : M.EndIso Q' o}

/-- Two isomorphisms that keep the colours carry identifications of ends with the same colours to
such identifications. -/
theorem Carries.of_keepsColours {F : P.Iso Q} {F' : P'.Iso Q'} (hF : F.KeepsColours)
    (hF' : F'.KeepsColours)
    (H : r.Carries s (.refl M rfl) F.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h)
    (H' : r'.Carries s' (.refl M rfl) F'.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F'.colourIso hr τ τ' h) {j : P.space.W → P'.space.W}
    (hj : r.Carries r' (.refl M rfl) j fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e)
    {i : Q.space.W → Q'.space.W} (hi : ∀ m, s'.toFun m = i (s.toFun m)) :
    s.Carries s' (.refl M rfl) i fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e := by
  rw [carries_iff] at H H'
  rw [carries_refl_iff] at hj ⊢
  refine ⟨hi, ?_⟩
  rintro p a γ _ ⟨e, rfl⟩
  have h₁ := r.mapsTrack_track s F.toGraphIso H.1 γ
  have h₂ := r'.mapsTrack_track s' F'.toGraphIso H'.1 γ
  obtain ⟨e₁, he₁⟩ := hF (tip_fst_eq F H.1 a) (r.track γ) (s.track γ) h₁
  obtain ⟨e₂, he₂⟩ := hF' (tip_fst_eq F' H'.1 a) (r'.track γ) (s'.track γ) h₂
  rw [H.2 γ (tip_fst_eq F H.1 a) h₁, H'.2 γ (tip_fst_eq F' H'.1 a) h₂, he₁, he₂,
    hj.2 γ (eqToIso (e₁.trans (e.trans e₂.symm))) ⟨_, rfl⟩]
  simp

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
