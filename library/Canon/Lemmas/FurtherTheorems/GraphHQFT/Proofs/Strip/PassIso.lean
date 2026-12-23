/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GCentre.EnhancedBraiding
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry

/-!
# Strands behind faces under isomorphisms of coloured graphs

The way of a strand behind a face is natural: the isomorphisms of the colours of an isomorphism of
coloured `G`-graphs pass behind the face.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.pass_comp`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An isomorphism that carries two tracks of a stratum carries the detour between them. -/
theorem GGraph.Iso.mapsDetour_trans_symm {P Q : GGraph X x} (f : P.Iso Q) {p q : P.Point}
    {p' q' : Q.Point} {e : P.graph.Stratum} {e' : Q.graph.Stratum} {δ : P.Track p e}
    {ρ : P.Track q e} {δ' : Q.Track p' e'} {ρ' : Q.Track q' e'} (hδ : f.MapsTrack δ δ')
    (hρ : f.MapsTrack ρ ρ') :
    f.MapsDetour (p := p) (p' := q) (q := p') (q' := q') (δ.trans ρ.symm) (δ'.trans ρ'.symm) := by
  have hp := f.eq_of_mapsTrack hδ
  have hq := f.eq_of_mapsTrack hρ
  obtain ⟨β, hβ⟩ : ∃ β : Q.Detour p' q',
      β = (Path.Homotopic.Quotient.map (δ.trans ρ.symm) f.mapCompl).cast hp hq := ⟨_, rfl⟩
  have h := (f.mapsDetour_iff hp hq).2 hβ
  have h' := f.mapsTrack_of_mapsDetour h hρ
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h'
  rw [f.mapsTrack_unique hδ h', Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  exact h

variable {k : Type w} [Field k] {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}

/-- Isomorphisms of colours that agree along isomorphisms over an element pass behind a face. -/
theorem _root_.DefectTQFT.IsGCentreConstruction.pass_comp (hS : IsGCentreConstruction γ S) {g : G}
    {A : C} (hA : γ.component g A) {U V U' V' : γ.GCentre} {u : U ≅ U'} {v : V ≅ V'}
    {i : U ≅ (S.action.F g⁻¹).obj V} {i' : U' ≅ (S.action.F g⁻¹).obj V'} {e e' : Bool} (he : e' = e)
    (h : u ≪≫ i' = i ≪≫ (S.action.F g⁻¹).mapIso v) :
    (A ◁ (signedIso (S.action.F g⁻¹) i' (rfl : e' = e')).hom.f ≫
        (hS.enhancedBraiding hA (signed e' V')).inv) ≫
      (signedIso (𝟭 _) (Y := V) v.symm he).hom.f ▷ A =
    A ◁ (signedIso (𝟭 _) (Y := U) u.symm he).hom.f ≫
      A ◁ (signedIso (S.action.F g⁻¹) i (rfl : e = e)).hom.f ≫
        (hS.enhancedBraiding hA (signed e V)).inv := by
  have h₁ : transIso (Functor.leftUnitor _) (F' := 𝟭 _) i' v.symm =
      transIso (Functor.rightUnitor _) (F := 𝟭 _) u.symm i := by
    rw [transIso_leftUnitor, transIso_rightUnitor]
    have h := congrArg Iso.hom h
    simp only [Iso.trans_hom, Functor.mapIso_hom] at h
    ext1
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Iso.eq_inv_comp, reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h₂ := signedIso_transIso (Functor.leftUnitor (S.action.F g⁻¹)) (F' := 𝟭 _) i' v.symm
    (rfl : e' = e') he he
  have h₃ := signedIso_transIso (Functor.rightUnitor (S.action.F g⁻¹)) (F := 𝟭 _) u.symm i he
    (rfl : e = e) he
  rw [h₁, h₃, transIso_leftUnitor, transIso_rightUnitor] at h₂
  have h₄ : (signedIso (𝟭 _) (Y := U) u.symm he).hom.f ≫
      (signedIso (S.action.F g⁻¹) i (rfl : e = e)).hom.f =
        (signedIso (S.action.F g⁻¹) i' (rfl : e' = e')).hom.f ≫
          ((S.action.F g⁻¹).map (signedIso (𝟭 _) (Y := V) v.symm he).hom).f :=
    congrArg (fun f => f.hom.f) h₂
  have h₅ : (hS.enhancedBraiding hA (signed e' V')).inv ≫
      (signedIso (𝟭 _) (Y := V) v.symm he).hom.f ▷ A =
        A ◁ ((S.action.F g⁻¹).map (signedIso (𝟭 _) (Y := V) v.symm he).hom).f ≫
          (hS.enhancedBraiding hA (signed e V)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hS.enhancedBraiding_naturality_left hA _
  rw [Category.assoc, h₅, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h₄,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- **The way of a strand behind a face is natural** for isomorphisms of coloured graphs. -/
theorem ColouredXGraph.Iso.pass_comp {P Q : ColouredXGraph S φ} (f : P.Iso Q)
    (hS : IsGCentreConstruction γ S) {p q : P.Point} {p' q' : Q.Point} {r : Fin P.graph.arcs}
    {r' : Fin Q.graph.arcs} (hr : r' = f.arc r) {δ : P.Track p (.inl r)} {ρ : P.Track q (.inl r)}
    {δ' : Q.Track p' (.inl r')} {ρ' : Q.Track q' (.inl r')} (hδ : f.MapsTrack δ δ')
    (hρ : f.MapsTrack ρ ρ') {e e' : Bool} (he : e' = e) (A : C) :
    Q.pass hS δ' ρ' e' A ≫
        (signedIso (𝟭 _) (Y := P.colouring.colour ρ) (f.colourIso hr ρ ρ' hρ).symm he).hom.f ▷ A =
      A ◁ (signedIso (𝟭 _) (Y := P.colouring.colour δ) (f.colourIso hr δ δ' hδ).symm he).hom.f ≫
        P.pass hS δ ρ e A := by
  have hβ := f.mapsDetour_trans_symm hδ hρ
  have hP : (Path.Homotopic.Quotient.trans δ ρ.symm).trans ρ = δ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hQ : (Path.Homotopic.Quotient.trans δ' ρ'.symm).trans ρ' = δ' := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have key : ∀ (g g' : G) (_ : g = g') (hg hg'),
      (open scoped Classical in if h : γ.component g' A then
        A ◁ (signedIso (S.action.F g'⁻¹) (Q.colouring.iso (p := p') (q := q') (δ'.trans ρ'.symm) ρ'
          δ' hQ g'⁻¹ hg') (rfl : e' = e')).hom.f ≫ (hS.enhancedBraiding h _).inv else 0) ≫
        (signedIso (𝟭 _) (Y := P.colouring.colour ρ) (f.colourIso hr ρ ρ' hρ).symm he).hom.f ▷ A =
      A ◁ (signedIso (𝟭 _) (Y := P.colouring.colour δ) (f.colourIso hr δ δ' hδ).symm he).hom.f ≫
        (open scoped Classical in if h : γ.component g A then
          A ◁ (signedIso (S.action.F g⁻¹) (P.colouring.iso (p := p) (q := q) (δ.trans ρ.symm) ρ δ
            hP g⁻¹ hg) (rfl : e = e)).hom.f ≫ (hS.enhancedBraiding h _).inv else 0) := by
    rintro g _ rfl hg hg'
    by_cases hA : γ.component g A
    swap
    · rw [dif_neg hA, dif_neg hA, Limits.zero_comp, Limits.comp_zero]
    rw [dif_pos hA, dif_pos hA]
    have h₁ := f.colourIso_detour hr _ _ hβ ρ ρ' hρ δ δ' hP hQ hδ g⁻¹ hg hg'
    exact hS.pass_comp hA he h₁
  exact key _ _ (congrArg _ (f.elem_eq_of_mapsDetour φ hβ).symm) (inv_inv _).symm (inv_inv _).symm

/-- The way of a strand behind a face to an end, where its colour is compared with another one. -/
theorem ColouredXGraph.Iso.pass_comp_end {P Q : ColouredXGraph S φ} (f : P.Iso Q)
    (hS : IsGCentreConstruction γ S) {p q : P.Point} {p' q' : Q.Point} {r : Fin P.graph.arcs}
    {r' : Fin Q.graph.arcs} {hr : r' = f.arc r} {δ : P.Track p (.inl r)} {ρ : P.Track q (.inl r)}
    {δ' : Q.Track p' (.inl r')} {ρ' : Q.Track q' (.inl r')} {hρ : f.MapsTrack ρ ρ'}
    {T U : γ.GCentre} {c : T ≅ P.colouring.colour ρ} {c' : T ≅ Q.colouring.colour ρ'}
    (hc : c' = c ≪≫ f.colourIso hr ρ ρ' hρ) (hδ : f.MapsTrack δ δ') (j : T ≅ U) {e e' : Bool}
    (he : e' = e) (A : C) :
    (Q.pass hS δ' ρ' e' A ≫
        (signedIso (𝟭 _) (Y := U) (c'.symm ≪≫ j) (rfl : e' = e')).hom.f ▷ A) ≫
      (signedIso (𝟭 _) (Y := U) (eqToIso rfl : U ≅ U) he).hom.f ▷ A =
    A ◁ (signedIso (𝟭 _) (Y := P.colouring.colour δ) (f.colourIso hr δ δ' hδ).symm he).hom.f ≫
      P.pass hS δ ρ e A ≫
        (signedIso (𝟭 _) (Y := U) (c.symm ≪≫ j) (rfl : e = e)).hom.f ▷ A := by
  have key : ∀ {U V W : γ.GCentre} (u : U ≅ V) (v : V ≅ W) {e e' e'' : Bool} (h₁ : e = e')
      (h₂ : e' = e''), signedIso (𝟭 _) (Y := W) (u ≪≫ v) (h₁.trans h₂) =
        signedIso (𝟭 _) (Y := V) u h₁ ≪≫ signedIso (𝟭 _) (Y := W) v h₂ := fun u v _ _ _ h₁ h₂ =>
    (congrArg (signedIso _ · _) (transIso_id u v).symm).trans
      ((signedIso_transIso _ _ _ h₁ h₂ _).trans (transIso_id _ _))
  have h₁ : (signedIso (𝟭 _) (Y := U) (c'.symm ≪≫ j) (rfl : e' = e')).hom ≫
      (signedIso (𝟭 _) (Y := U) (eqToIso rfl : U ≅ U) he).hom =
        (signedIso (𝟭 _) (Y := P.colouring.colour ρ) (f.colourIso hr ρ ρ' hρ).symm he).hom ≫
          (signedIso (𝟭 _) (Y := U) (c.symm ≪≫ j) (rfl : e = e)).hom := by
    refine congrArg Iso.hom ((key _ _ rfl he).symm.trans (Eq.trans ?_ (key _ _ he rfl)))
    refine congrArg (signedIso _ · _) ?_
    rw [hc]
    ext1
    simp
  have h₂ := f.pass_comp hS hr hδ hρ he A
  have h₃ := congrArg (fun m => m.f ▷ A) h₁
  rw [Category.assoc, ← comp_whiskerRight]
  refine (congrArg (Q.pass hS δ' ρ' e' A ≫ ·) h₃).trans ?_
  rw [← reassoc_of% h₂]
  exact congrArg (Q.pass hS δ' ρ' e' A ≫ ·) (comp_whiskerRight _ _ _)

end FurtherTheory.GraphHQFT

end
