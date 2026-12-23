/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Colours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Cutting

/-!
# Colours at the marked points of parts

A coloured upright graph lies on some components of the manifold of another one, and graphs with cut
arcs that refine both are embedded in the same way.  Then the isomorphisms of the colours of the
strands agree with those at the marked points.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Part.strandIso_trans_colourIso`: they agree.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT (transIso)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- An isomorphism, seen over `1`, before one over another element. -/
theorem compIso_unitIso_symm {a b c : G} {X Y Z : C} (h₁ : 1 = a) (h : a * b = c) (hb : b = c)
    (y : X ≅ Y) (m : Y ≅ (T.F b).obj Z) : T.compIso h (y ≪≫ (T.unitIso.app Y).symm ≪≫
      (T.congrIso h₁).app Y) m = y ≪≫ m ≪≫ (T.congrIso hb).app Z := by
  subst h₁ hb
  have h' : T.unitIso.inv.app Y ≫ (T.F 1).map m.hom ≫ (T.mulIso h).hom.app Z = m.hom :=
    congrArg Iso.hom (T.unitIso_compIso h m)
  ext
  simp [compIso, transIso, congrIso, h']

/-- Isomorphisms over `1` of colours that agree after isomorphisms over other elements. -/
theorem iso_eq_of_compIso {a₀ a₁ b₀ b₁ c₀ c₁ l : G} {X₀ X₁ U₀ U₁ Q₀ Q₁ : C} (h₀ : 1 = a₀)
    (h₁ : 1 = a₁) (hc₀ : a₀ * b₀ = c₀) (hc₁ : a₁ * b₁ = c₁) (hl : c₁ * l = c₀) (hb : b₁ * l = b₀)
    {y₀ : X₀ ≅ U₀} {y₁ : X₁ ≅ U₁} {m₀ : U₀ ≅ (T.F b₀).obj Q₀} {m₁ : U₁ ≅ (T.F b₁).obj Q₁}
    {n : Q₁ ≅ (T.F l).obj Q₀} {θ : U₀ ≅ U₁} {e : X₁ = X₀}
    (H : T.compIso hl (T.compIso hc₁ (y₁ ≪≫ (T.unitIso.app U₁).symm ≪≫ (T.congrIso h₁).app U₁) m₁)
      n = eqToIso e ≪≫ T.compIso hc₀ (y₀ ≪≫ (T.unitIso.app U₀).symm ≪≫ (T.congrIso h₀).app U₀) m₀)
    (hθ : T.compIso hb (θ ≪≫ m₁) n = m₀) : θ ≪≫ y₁.symm = y₀.symm ≪≫ eqToIso e.symm := by
  subst e
  obtain rfl : b₀ = c₀ := by rw [← hc₀, ← h₀, one_mul]
  obtain rfl : b₁ = c₁ := by rw [← hc₁, ← h₁, one_mul]
  rw [T.compIso_unitIso_symm h₀ hc₀ rfl, T.compIso_unitIso_symm h₁ hc₁ rfl, ← hθ] at H
  have key : y₁ ≪≫ T.compIso hb m₁ n = (y₀ ≪≫ θ) ≪≫ T.compIso hb m₁ n := by
    refine Eq.trans ?_ (H.trans ?_) <;> ext <;> simp [compIso, transIso, congrIso]
  have h := congrArg (· ≪≫ (T.compIso hb m₁ n).symm) key
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at h
  rw [h]
  ext
  simp

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Colours

open CutGraph.Embedding

variable {V V' W W' : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Υ : UprightGraph W}
  {A : CutGraph V'} {B : CutGraph W'} {F : Γ.Embedding Υ} {F' : A.Embedding B} {j₀ : V.W → V'.W}
  {j₁ : W.W → W'.W} {R₀ : A.toUpright.Refinement Γ j₀} {R₁ : B.toUpright.Refinement Υ j₁}
  {g : C(↥Γ.supportᶜ, X)} {h : C(↥Υ.supportᶜ, X)} {g₀ : C(↥A.supportᶜ, X)} {g₁ : C(↥B.supportᶜ, X)}
  {hs : ∀ v ∉ A.support, F'.map v ∉ B.support}
  {hg' : ∀ v, g₁ (F'.offMap hs v) = g₀ v} {u₀ : A.Colouring S φ g₀} {u₁ : B.Colouring S φ g₁}
  (hu : F'.TracksAgree hs hg' u₀ u₁) (hF : Refines F F' R₀ R₁)
  (hg : UprightGraph.Refinement.Agree F.map h g)
  (hR₀ : UprightGraph.Refinement.Agree j₀ (A.uprightMap g₀) g)
  (hR₁ : UprightGraph.Refinement.Agree j₁ (B.uprightMap g₁) h)
  {v : Υ.Colouring φ h S} {u : Γ.Colouring φ g S} (E : F.ColouringIso hg v u)
  (K₀ : R₀.ColouringIso hR₀ u₀.toUpright u) (K₁ : R₁.ColouringIso hR₁ u₁.toUpright v)

/-- The square of the colours of a strand, for any names of the strands and arcs. -/
theorem compIso_strandIso {r : A.Strand} {s : B.Strand} (hrs : F'.strand r = s) {q : Γ.Arc}
    (hq : R₀.arc r = q) {p : Υ.Arc} (hp : F.arc q = p) (hps : R₁.arc s = p) :
    S.action.compIso (hu.arcElem_mul hF hg hR₀ hR₁ hrs hq hp hps _ _)
      ((hu.strandIso hF hg hR₀ hR₁ E K₀ K₁ r ≪≫ eqToIso (congrArg u₁.colour hrs)) ≪≫
        R₁.arcIso hR₁ K₁.iso hps) (F.arcIso hg E.iso hp) = R₀.arcIso hR₀ K₀.iso hq := by
  subst hrs hq hp
  rw [eqToIso_refl, Iso.trans_refl]
  exact hu.compIso_strandIso hF hg hR₀ hR₁ E K₀ K₁ r

end Colours

variable {M M' L L' : LabelledSurface S φ}

namespace CutBordism

variable (B : CutBordism M M')

theorem colourIso_congr {r s : B.graph.Strand} (h : r = s) (hr : r.1.1 ∈ B.graph.cut)
    (hs : s.1.1 ∈ B.graph.cut) (e) : eqToIso (congrArg B.colouring.colour h) ≪≫ B.colourIso s hs =
      B.colourIso r hr ≪≫ eqToIso e := by
  subst h
  simp

theorem upright_colourIso (a : Marks M M') : B.upright.colourIso a =
    (eqToIso (congrArg markColour (B.mark_strandAt a).symm) ≪≫
      (B.colourIso _ (B.strandAt_mem a)).symm) ≪≫ (S.action.unitIso.app _).symm ≪≫
        (S.action.congrIso (B.between_tileClass a).symm).app _ :=
  (Iso.trans_assoc _ _ _).symm

end CutBordism

namespace UprightBordism.Part

variable {P₀ : UprightBordism M M'} {P : UprightBordism L L'} {i : M.M → L.M} {i' : M'.M → L'.M}
  (E : P₀.Part P i i') {B₀ : CutBordism M M'} {B : CutBordism L L'}
  (R₀ : B₀.upright.Refinement P₀) (R : B.upright.Refinement P) {F' : B₀.graph.Embedding B.graph}
  (hF : CutGraph.Embedding.Refines E.embedding F' R₀.refines R.refines)

include hF in
/-- The surfaces are kept. -/
theorem map_place (m : M.M ⊕ M'.M) : F'.map (B₀.place m) = B.place (m.map i i') := by
  refine (congrArg F'.map (R₀.place_eq m).symm).trans ((hF.map_comp _).trans ?_)
  rw [E.place_eq]
  exact R.place_eq _

variable {hs : ∀ v ∉ B₀.graph.support, F'.map v ∉ B.graph.support}
  {hg : ∀ v, B.map (F'.offMap hs v) = B₀.map v}
  (hu : F'.TracksAgree hs hg B₀.colouring B.colouring)

/-- **The isomorphisms of the colours of cut strands** and of marked points agree. -/
theorem strandIso_trans_colourIso (r : B₀.graph.Strand) (h : r.1.1 ∈ B₀.graph.cut)
    (h' : (F'.strand r).1.1 ∈ B.graph.cut) (e : markColour (B₀.mark (⟨r.1.1, h⟩, r.1.2)) =
      markColour (B.mark (⟨(F'.strand r).1.1, h'⟩, (F'.strand r).1.2))) :
    hu.strandIso hF E.agree R₀.agree R.agree E.colouringIso R₀.colouringIso R.colouringIso r ≪≫
      B.colourIso (F'.strand r) h' = B₀.colourIso r h ≪≫ eqToIso e := by
  obtain ⟨a, rfl⟩ : ∃ a, B₀.strandAt a = r := ⟨_, B₀.strandAt_mark r h⟩
  obtain ⟨b, hb⟩ : ∃ b, B.strandAt b = F'.strand (B₀.strandAt a) := ⟨_, B.strandAt_mark _ h'⟩
  have h₀ := UprightCobordism.arc_arcAt R₀.refines R₀.place_eq a
  have h₁ := UprightCobordism.arc_arcAt R.refines R.place_eq b
  have hr : E.embedding.arc (P₀.arcAt a) = P.arcAt b :=
    (congrArg E.embedding.arc h₀.symm).trans ((hF.arc_strand _).symm.trans
      ((congrArg R.refines.arc hb.symm).trans h₁))
  have ht := E.markTile_eq hr (by
    rw [B.markEnd_eq, B₀.markEnd_eq]
    obtain ⟨h, he⟩ := B.graph.strand_eq_iff.1 hb.symm
    exact (he (h ▸ B.strandAt_mem b)).symm)
  have hm : ∀ s (_ : B.strandAt b = s) (h' : s.1.1 ∈ B.graph.cut),
      B.mark (⟨s.1.1, h'⟩, s.1.2) = b := by
    rintro _ rfl h'
    exact B.mark_strandAt b
  have e' : markColour b = markColour a := by
    rw [← hm _ hb h', ← e]
    exact congrArg markColour (B₀.mark_strandAt a)
  have hl := hu.arcElem_mul hF E.agree R₀.agree R.agree hb.symm h₀ hr h₁
    (P.colouring.track _) (P₀.colouring.track _)
  have k₀ := UprightCobordism.between_mul_arcElem (φ := φ) R₀.refines R₀.place_eq R₀.agree a
    (B₀.upright.colouring.track _) (P₀.colouring.track _)
  have k₁ := UprightCobordism.between_mul_arcElem (φ := φ) R.refines R.place_eq R.agree b
    (B.upright.colouring.track _) (P.colouring.track _)
  have hab : between φ (markTrack b) (P.tileClass b) (P.colouring.track _) *
      E.embedding.arcElem E.agree φ hr (P.colouring.track _) (P₀.colouring.track _) =
        between φ (markTrack a) (P₀.tileClass a) (P₀.colouring.track _) := by
    rw [← k₀, ← k₁, mul_assoc]
    refine congrArg₂ (· * ·) ?_ hl
    exact (B.between_tileClass b).trans (B₀.between_tileClass a).symm
  have key := E.compIso_colourIso a b ht hr e' hab
  rw [← R.compIso_colourIso b, ← R₀.compIso_colourIso a, B.upright_colourIso,
    B₀.upright_colourIso] at key
  have fin : ∀ {U₀ U₁ U₁' X₀ X₁ X₁' Y₀ Y₁ : C} {θ : U₀ ≅ U₁} {hU : U₁ = U₁'} {c : U₁ ≅ X₁}
      {c' : U₁' ≅ X₁'} {c₀ : U₀ ≅ X₀} {hX : X₁ = X₁'} {h₁ : Y₁ = X₁'} {h₀ : Y₀ = X₀} {h : Y₀ = Y₁}
      (e : X₀ = X₁), eqToIso hU ≪≫ c' = c ≪≫ eqToIso hX →
        (θ ≪≫ eqToIso hU) ≪≫ (eqToIso h₁ ≪≫ c'.symm).symm =
          (eqToIso h₀ ≪≫ c₀.symm).symm ≪≫ eqToIso h → θ ≪≫ c = c₀ ≪≫ eqToIso e := by
    rintro U₀ U₁ _ X₀ X₁ _ _ _ θ rfl c c' c₀ rfl rfl rfl rfl e hc H
    obtain rfl : c' = c := by simpa using hc
    have := congrArg Iso.hom H
    ext
    simpa using this
  exact fin e (B.colourIso_congr hb.symm h' (B.strandAt_mem b)
    (congrArg markColour ((hm _ hb h').trans (B.mark_strandAt b).symm)))
      (S.action.iso_eq_of_compIso _ _ _ _ _ _ key (compIso_strandIso hu hF E.agree R₀.agree R.agree
        E.colouringIso R₀.colouringIso R.colouringIso hb.symm h₀ hr h₁))

end UprightBordism.Part

end FurtherTheorems.GraphHQFT

end
