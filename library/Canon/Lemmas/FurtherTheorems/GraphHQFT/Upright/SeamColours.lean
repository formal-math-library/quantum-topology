/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.LeftDual
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Composition
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Gluing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Groupoid

/-!
# The colours of glued upright graphs

Let an upright graph be composed of two, with coupons, the joins, where their arcs go on in one
another.  If the joins are erased in a refinement of it, then what is left is glued from refinements
of the two.  Here the colours are compared: they agree at the marked points, also at those of the
surface between the two graphs.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Composition.gluing`: the coloured graph without the joins
  is glued from two.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.exists_through`: the colours at an erased join.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ C) [F.Monoidal]

/-- A tensor product of one isomorphism determines it. -/
theorem eq_of_tensorIso_eq {m n : ℕ} (hm : m = 1) (h : m = n) {X : Fin m → C} {Y : Fin n → C}
    {f f' : ∀ i, X i ≅ F.obj (Y (i.cast h))} (H : tensorIso F h f = tensorIso F h f') (i) :
    f i = f' i := by
  subst hm h
  rw [Subsingleton.elim i 0]
  ext
  have h₁ := tensorIso_one F (Y := Y) f
  rw [H] at h₁
  exact (cancel_epi (ρ_ (X 0)).hom).1 (h₁.symm.trans (tensorIso_one F (Y := Y) f'))

end FurtherTheory.GraphHQFT

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a : G} {X Y Z : C}

/-- An isomorphism in the category is one over the neutral element. -/
def plain (f : X ≅ Y) : (⟨X⟩ : T.Total) ⟶ ⟨Y⟩ :=
  T.arrow (f ≪≫ (T.unitIso.app Y).symm)

/-- It is composed with isomorphisms over the elements of the group as in the category. -/
theorem plain_comp (f : X ≅ Y) (g : Y ≅ (T.F a).obj Z) :
    T.plain f ≫ T.arrow g = T.arrow (f ≪≫ g) := by
  rw [plain, T.arrow_comp (one_mul a), one_compIso, Iso.trans_assoc, Iso.trans_assoc,
    Iso.symm_self_id_assoc]

/-- An isomorphism in the category after one over an element of the group. -/
theorem arrow_trans_mapIso {b : G} {V : C} (f : X ≅ (T.F a).obj Y) (g : Y ≅ Z)
    (k : Z ≅ (T.F b).obj V) :
    T.arrow (f ≪≫ (T.F a).mapIso g) ≫ T.arrow k = T.arrow f ≫ T.arrow (g ≪≫ k) := by
  rw [T.arrow_comp rfl, T.arrow_comp rfl, ← transIso_compIso, transIso_leftUnitor]

/-- Two ways around a hexagon of isomorphisms whose corners are joined to its middle. -/
theorem exists_through {U' U V' V : Bool → T.Total} {Y Z : T.Total} (σ : U' false ⟶ U' true)
    {m : ∀ e, U' e ⟶ U e} {f : ∀ e, U e ⟶ Y} {a' : ∀ e, U' e ⟶ V' e} {a : ∀ e, U e ⟶ V e}
    {r : ∀ e, V' e ⟶ V e} {g : ∀ e, V' e ⟶ Z} (h₁ : σ ≫ a' true ≫ g true = a' false ≫ g false)
    (h₂ : σ ≫ m true ≫ f true = m false ≫ f false) (h : ∀ e, m e ≫ a e = a' e ≫ r e) :
    ∃ w : Y ⟶ Z, ∀ e, f e ≫ w = a e ≫ inv (r e) ≫ g e := by
  have key : ∀ e, m e ≫ a e ≫ inv (r e) ≫ g e = a' e ≫ g e := fun e => by
    rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id_assoc]
  refine ⟨inv (m false ≫ f false) ≫ a' false ≫ g false, fun e => ?_⟩
  rw [← cancel_epi (m e), key]
  cases e
  · rw [← Category.assoc, IsIso.hom_inv_id_assoc]
  · rw [← h₁, ← h₂, ← cancel_epi σ]
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- Through the middle of the hexagon to an object beyond it. -/
theorem comp_eq_of_through {U V V' Y Z A A' : T.Total} {f : U ⟶ Y} {w : Y ⟶ Z} {a : U ⟶ V}
    {r : V' ⟶ V} {g : V' ⟶ Z} {k : Z ⟶ A'} {s : A' ⟶ A} {c : V ⟶ A} {p : Y ⟶ A} {p' : Y ⟶ A'}
    (hw : f ≫ w = a ≫ inv r ≫ g) (hp : f ≫ p = a ≫ c) (h : g ≫ k ≫ s = r ≫ c)
    (hs : p' ≫ s = p) : w ≫ k = p' := by
  rw [← cancel_mono s, ← cancel_epi f, hs, hp, Category.assoc, ← Category.assoc, hw]
  simp [h]

/-- Isomorphisms to a quotient, seen from an object above all. -/
theorem compIso_eq_of_comp {U V' P Q A A' : C} {u v v' p q r s t m n : G}
    {f' : U ≅ (T.F u).obj V'} {e : V' ≅ (T.F v).obj Q} {f : U ≅ (T.F p).obj Q}
    {r' : V' ≅ (T.F v').obj P} {g : U ≅ (T.F q).obj P} {k : Q ≅ (T.F r).obj A'}
    {l : A' ≅ (T.F s).obj A} {c : P ≅ (T.F t).obj A} {x : U ≅ (T.F m).obj A}
    {x' : U ≅ (T.F n).obj A'} {h₁ : u * v = p} (hf : T.compIso h₁ f' e = f) {h₂ : u * v' = q}
    (hg : T.compIso h₂ f' r' = g) {h₃ : n * s = m} (hx : T.compIso h₃ x' l = x)
    (h : T.arrow e ≫ T.arrow k ≫ T.arrow l = T.arrow r' ≫ T.arrow c)
    (H : ∀ h₄ : q * t = m, T.compIso h₄ g c = x) (h₅ : p * r = n) : T.compIso h₅ f k = x' := by
  have h₄ : q * t = m := by
    have h' : v * (r * s) = v' * t := congrArg Total.Hom.elem h
    rw [← h₂, mul_assoc, ← h', ← mul_assoc, h₁, ← mul_assoc, h₅, h₃]
  refine T.arrow_inj ((cancel_mono (T.arrow l)).1 ?_)
  rw [T.arrow_comp h₃ x', hx, ← H h₄, ← T.arrow_comp h₅, ← T.arrow_comp h₄, ← hf, ← hg,
    ← T.arrow_comp h₁, ← T.arrow_comp h₂]
  simp [h]

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace UprightGraph

section Join

variable {V V' W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V}
  {Υ : UprightGraph V'} {j : V.W → W.W} {j' : V'.W → W.W} {R : Γ'.Refinement Γ j}
  {E : Γ'.Refinement Υ j'} {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)}
  {h : C(↥Υ.supportᶜ, X)} {hg : Refinement.Agree j g' g}
  {hh : Refinement.Agree j' g' h} {u' : Γ'.Colouring φ g' S} {u : Γ.Colouring φ g S}
  {v : Υ.Colouring φ h S} (Φ : R.ColouringIso hg u' u) (Ψ : E.ColouringIso hh u' v)

/-- **The colours at an erased join.**  Let the morphism of a coupon with one input and one output
be the isomorphism through the object `Y`, and let this coupon be erased in a refinement.  Then `Y`
is isomorphic to the colour of the arc that is left, in the same way on both sides. -/
theorem exists_through {c : Γ.Coupon} (hs : Γ.size c = 1) (hc : R.coupon c ∉ range E.coupon)
    {Y : C} {a : G} (ε : ∀ top i, (S.action.F (elem φ (a := ⟨c, i⟩) (u.couponTrack c)
      (u.track (Γ.leg top ⟨c, i⟩)))).obj (u.colour (Γ.leg top ⟨c, i⟩)) ≅ (S.action.F a).obj Y)
    (hu : u.hom c = (throughIso fun i => ε false i ≪≫ (ε true i).symm).hom)
    (i : Fin (Γ'.size (R.coupon c))) {q : Υ.Arc}
    (hq : ∀ top, E.arc (Γ'.leg top ⟨R.coupon c, i⟩) = q) :
    ∃ w : (⟨Y⟩ : S.action.Total) ⟶ ⟨v.colour q⟩, ∀ top,
      S.action.arrow (ε top (i.cast (R.size_eq c))) ≫ w =
        S.action.arrow (Iso.refl ((S.action.F _).obj _)) ≫
          inv (S.action.arrow (R.arcIso hg Φ.iso (R.arc_leg top c i))) ≫
            S.action.arrow (E.arcIso hh Ψ.iso (hq top)) := by
  have h₁ := Φ.hom_comp c
  rw [Ψ.hom_inserted _ hc, hu] at h₁
  have h₂ : E.insertedIso hh Ψ.iso hc ≪≫ R.baseIso hg Φ.iso c true =
      R.baseIso hg Φ.iso c false ≪≫ (S.action.F _).mapIso
        (throughIso fun i => ε false i ≪≫ (ε true i).symm) := Iso.ext h₁
  have h₃ := eq_of_tensorIso_eq _ ((R.size_eq c).trans hs) _
    ((tensorIso_trans _ _ _ _ _).symm.trans (h₂.trans (tensorIso_map _ _ _ _ _))) i
  rw [E.slotIso_congr hh Ψ.iso hc i _ _ (hq false) (hq true)] at h₃
  refine S.action.exists_through
    (S.action.plain (E.slotIso hh (τ' := u'.couponTrack) Ψ.iso hc i (hq false) (hq true)))
    (m := fun top => S.action.arrow (S.action.moveIso
      (R.elem_mul_arcElem hg φ top c i (u'.couponTrack _) _ _ _).symm
        (R.arcIso hg Φ.iso (R.arc_leg top c i))))
    (a' := fun top => S.action.arrow (Iso.refl ((S.action.F _).obj _))) ?_ ?_ fun top => ?_
  · rw [S.action.arrow_comp (E.elem_mul_arcElem_inserted hh φ hc i i (hq true) (hq false) _ _ _ _),
      S.action.plain_comp, S.action.arrow_comp rfl, Refinement.slotIso,
      Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  · rw [← Category.assoc, S.action.plain_comp, h₃, S.action.arrow_trans_mapIso, Iso.trans_assoc,
      Iso.symm_self_id, Iso.trans_refl]
  · rw [S.action.arrow_comp rfl, S.action.arrow_comp (R.elem_mul_arcElem hg φ top c i _ _ _ _),
      S.action.compIso_moveIso]

end Join

section Side

variable {V V' W W' U : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Γ' : UprightGraph V'}
  {Υ : UprightGraph W} {Υ' : UprightGraph W'} {Θ : UprightGraph U} {j₀ : V.W → V'.W}
  {j : W.W → W'.W} {j' : U.W → W'.W} {R₀ : Γ'.Refinement Γ j₀} {R : Υ'.Refinement Υ j}
  {E : Υ'.Refinement Θ j'} {A : Γ.Portion Υ} {D : Γ'.Embedding Θ} {g : C(↥Γ.supportᶜ, X)}
  {g' : C(↥Γ'.supportᶜ, X)} {h : C(↥Υ.supportᶜ, X)} {h' : C(↥Υ'.supportᶜ, X)}
  {f : C(↥Θ.supportᶜ, X)} {hR₀ : Refinement.Agree j₀ g' g}
  {hR : Refinement.Agree j h' h} {hE : Refinement.Agree j' h' f}
  {hA : Refinement.Agree A.map h g} {hD : Refinement.Agree D.map f g'}
  {u : Γ.Colouring φ g S} {u' : Γ'.Colouring φ g' S} {v : Υ.Colouring φ h S}
  {v' : Υ'.Colouring φ h' S} {t : Θ.Colouring φ f S} {Φ₀ : R₀.ColouringIso hR₀ u' u}
  {Φ : R.ColouringIso hR v' v} {Ψ : E.ColouringIso hE v' t} {α : A.ColouringIso hA v u}
  {κ : D.ColouringIso hD t u'}

/-- The equation of the isomorphisms of colours for any names of the arcs. -/
theorem arrow_arcIso_comp {π : Γ'.Arc → Υ'.Arc} (hπ : ∀ r, R.arc (π r) = A.arc (R₀.arc r))
    (hρ : ∀ r, E.arc (π r) = D.arc r) (H : ∀ r, S.action.arrow (E.arcIso hE Ψ.iso (hρ r)) ≫
      S.action.arrow (κ.iso r) ≫ S.action.arrow (Φ₀.iso r) =
        S.action.arrow (R.arcIso hR Φ.iso (hπ r)) ≫ S.action.arrow (α.iso _)) {r r' q s p}
    (h₁ : π r = r') (h₂ : E.arc r' = q) (h₃ : D.arc r = q) (h₄ : R₀.arc r = s) (h₅ : R.arc r' = p)
    (h₆ : A.arc s = p) : S.action.arrow (E.arcIso hE Ψ.iso h₂) ≫
      S.action.arrow (D.arcIso hD κ.iso h₃) ≫ S.action.arrow (R₀.arcIso hR₀ Φ₀.iso h₄) =
        S.action.arrow (R.arcIso hR Φ.iso h₅) ≫ S.action.arrow (A.arcIso hA α.iso h₆) := by
  subst h₁ h₃ h₄ h₆
  exact H r

end Side

end UprightGraph

section Gluing

variable {M N L : LabelledSurface S φ} {P₀ P₀' : UprightBordism M N} {P₁ P₁' : UprightBordism N L}
  {P P' Q : UprightBordism M L} (F : P₀.Composition P₁ P) {R₀ : P₀'.Refinement P₀}
  {R₁ : P₁'.Refinement P₁} {R : P'.Refinement P} {E : P'.Refinement Q}
  (D : P₀'.toUprightCobordism.Gluing P₁'.toUprightCobordism Q.toUprightCobordism)
  (κ₀ : D.left.ColouringIso D.map_left Q.colouring P₀'.colouring)
  (κ₁ : D.right.ColouringIso D.map_right Q.colouring P₁'.colouring)
  {π₀ : P₀'.graph.Arc → P'.graph.Arc} {π₁ : P₁'.graph.Arc → P'.graph.Arc}
  (hπ₀ : ∀ r, R.refines.arc (π₀ r) = F.left.arc (R₀.refines.arc r))
  (hπ₁ : ∀ r, R.refines.arc (π₁ r) = F.right.arc (R₁.refines.arc r))
  (hρ₀ : ∀ r, E.refines.arc (π₀ r) = D.left.arc r)
  (hρ₁ : ∀ r, E.refines.arc (π₁ r) = D.right.arc r)
  (hκ₀ : ∀ r, S.action.arrow (E.refines.arcIso E.agree E.colouringIso.iso (hρ₀ r)) ≫
    S.action.arrow (κ₀.iso r) ≫ S.action.arrow (R₀.colouringIso.iso r) =
      S.action.arrow (R.refines.arcIso R.agree R.colouringIso.iso (hπ₀ r)) ≫
        S.action.arrow (F.isoLeft.iso _))
  (hκ₁ : ∀ r, S.action.arrow (E.refines.arcIso E.agree E.colouringIso.iso (hρ₁ r)) ≫
    S.action.arrow (κ₁.iso r) ≫ S.action.arrow (R₁.colouringIso.iso r) =
      S.action.arrow (R.refines.arcIso R.agree R.colouringIso.iso (hπ₁ r)) ≫
        S.action.arrow (F.isoRight.iso _))
  (hl : ∀ a, π₀ (P₀'.arcAt (.inl a)) = P'.arcAt (.inl a))
  (hr' : ∀ a, π₁ (P₁'.arcAt (.inr a)) = P'.arcAt (.inr a))
  (hj₀ : ∀ a i, π₀ (P₀'.arcAt (.inr a)) =
    P'.graph.leg (!N.sign a) ⟨R.refines.coupon (F.join a), i⟩)
  (hj₁ : ∀ a i, π₁ (P₁'.arcAt (.inl a)) =
    P'.graph.leg (N.sign a) ⟨R.refines.coupon (F.join a), i⟩)
  (hE : ∀ a, R.refines.coupon (F.join a) ∉ range E.refines.coupon)

/-- **The colours of the graph glued from two**, from those of the composed graph: all isomorphisms
are over those of the graph that refines both. -/
def UprightBordism.Composition.gluing : P₀'.Gluing P₁' Q where
  toGluing := D
  isoLeft := κ₀
  isoRight := κ₁
  colour_inl a hr := by
    have h₀ := UprightCobordism.arc_arcAt R₀.refines R₀.place_eq (.inl a)
    have h := UprightCobordism.arc_arcAt R.refines R.place_eq (.inl a)
    have h' : F.left.arc (P₀.arcAt (.inl a)) = P.arcAt (.inl a) := by rw [← h₀, ← hπ₀, hl, h]
    exact S.action.compIso_eq_of_comp (E.compIso_colourIso _) (R.compIso_colourIso _)
      (R₀.compIso_colourIso _) (UprightGraph.arrow_arcIso_comp hπ₀ hρ₀ hκ₀ (hl a) _ hr h₀ h h')
      (F.colour_inl a h')
  colour_inr a hr := by
    have h₁ := UprightCobordism.arc_arcAt R₁.refines R₁.place_eq (.inr a)
    have h := UprightCobordism.arc_arcAt R.refines R.place_eq (.inr a)
    have h' : F.right.arc (P₁.arcAt (.inr a)) = P.arcAt (.inr a) := by rw [← h₁, ← hπ₁, hr', h]
    exact S.action.compIso_eq_of_comp (E.compIso_colourIso _) (R.compIso_colourIso _)
      (R₁.compIso_colourIso _) (UprightGraph.arrow_arcIso_comp hπ₁ hρ₁ hκ₁ (hr' a) _ hr h₁ h h')
      (F.colour_inr a h')
  colour_seam a hr b h₀ h₁ := by
    obtain ⟨g, ε, hε₀, hε₁, hu⟩ := F.exists_hom_eq a
    have hc : F.join a ∉ range (Sum.elim F.left.coupon F.right.coupon) := fun h =>
      (F.range_join ▸ mem_range_self a : F.join a ∈ (range (Sum.elim _ _))ᶜ) h
    let i : Fin (P'.graph.size (R.refines.coupon (F.join a))) := ⟨0, P'.graph.size_pos _⟩
    have hq₀ := (congrArg E.refines.arc (hj₀ a i)).symm.trans (hρ₀ _)
    have hq₁ := (congrArg E.refines.arc (hj₁ a i)).symm.trans ((hρ₁ _).trans hr)
    have hq : ∀ top, E.refines.arc (P'.graph.leg top ⟨_, i⟩) = D.left.arc (P₀'.arcAt (.inr a)) := by
      intro top
      rcases Bool.eq_or_eq_not top (N.sign a) with rfl | rfl
      exacts [hq₁, hq₀]
    obtain ⟨w, hw⟩ := UprightGraph.exists_through R.colouringIso E.colouringIso
      (F.isComposed.size_join _ hc) (hE a) ε hu i hq
    obtain ⟨e₀, h₂, h₃⟩ := hε₀ (i.cast (R.refines.size_eq _))
    obtain ⟨e₁, h₄, h₅⟩ := hε₁ (i.cast (R.refines.size_eq _))
    have key₀ : w ≫ S.action.arrow (κ₀.iso _) = S.action.arrow (P₀'.colourIso (.inr a)) :=
      S.action.comp_eq_of_through (hw _)
        ((S.action.arrow_comp h₂ _ _).trans
          ((congrArg _ h₃).trans (S.action.arrow_comp rfl _ _).symm))
        (UprightGraph.arrow_arcIso_comp hπ₀ hρ₀ hκ₀ (hj₀ a i) _ rfl _ _ e₀)
        ((S.action.arrow_comp _ _ _).trans (congrArg _ (R₀.compIso_colourIso (.inr a))))
    have key₁ : w ≫ S.action.arrow (D.right.arcIso D.map_right κ₁.iso hr) =
        S.action.arrow (P₁'.colourIso (.inl a)) :=
      S.action.comp_eq_of_through (hw _)
        ((S.action.arrow_comp h₄ _ _).trans
          ((congrArg _ h₅).trans (S.action.arrow_comp rfl _ _).symm))
        (UprightGraph.arrow_arcIso_comp hπ₁ hρ₁ hκ₁ (hj₁ a i) _ hr _ _ e₁)
        ((S.action.arrow_comp _ _ _).trans (congrArg _ (R₁.compIso_colourIso (.inl a))))
    obtain ⟨f, rfl⟩ := S.action.exists_arrow_eq w
      (mul_right_cancel ((congrArg GroupAction.Total.Hom.elem key₀).trans h₀.symm))
    rw [S.action.arrow_comp h₀] at key₀
    rw [S.action.arrow_comp h₁] at key₁
    exact ⟨f, S.action.arrow_inj key₀, S.action.arrow_inj key₁⟩

end Gluing

end FurtherTheorems.GraphHQFT

end
