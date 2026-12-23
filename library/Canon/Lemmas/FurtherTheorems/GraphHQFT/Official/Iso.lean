/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Elements

/-!
# The colours of a refinement along systems of tracks

A `G`-graph and a refinement have the colours of systems of tracks.  Then the isomorphisms between
the colours along all tracks are given by one isomorphism for every arc.

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.arcIso`: the isomorphism for an arc.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- A comparison of objects, moved along isomorphisms on both sides. -/
theorem compIso_square {X Y X' Y' U V : C} {b c d e g l m n q : G} {f : X ≅ (T.F c).obj U}
    {κ : U ≅ (T.F m).obj V} {E : X ≅ (T.F g).obj Y} {f' : Y ≅ (T.F d).obj V} (e₁ : c * m = g * d)
    {β : X' ≅ (T.F b).obj X} (e₂ : b * c = l) (h : l * m = n) {δ : Y ≅ (T.F e).obj Y'}
    {f'' : Y' ≅ (T.F q).obj V} (e₃ : e * q = d) (H : T.compIso e₁ f κ = T.compIso rfl E f')
    (H' : f' = T.compIso e₃ δ f'') (hp : b * g * e * q = n) :
    T.compIso h (T.compIso e₂ β f) κ =
      T.compIso hp (T.compIso rfl (T.compIso rfl β E) δ) f'' := by
  subst H' e₂ e₃ h
  rw [T.compIso_assoc _ _ _ _ _ e₁ (by rw [← e₁, mul_assoc]), H,
    ← T.compIso_assoc β E _ rfl (by rw [mul_assoc, ← e₁, mul_assoc]),
    ← T.compIso_assoc _ δ f'' rfl hp]

/-- Comparisons with moved objects, followed by a moved comparison. -/
theorem compIso_moveIso_eq {X X' U U' : C} {a a' b b' c d d' e g l : G}
    {f : X ≅ (T.F a).obj ((T.F d).obj U)} {f' : X' ≅ (T.F a').obj ((T.F d').obj U')}
    {E : X' ≅ (T.F g).obj X} {κ : U' ≅ (T.F e).obj U} {p : X ≅ (T.F b).obj U}
    {p' : X' ≅ (T.F b').obj U'} (h₁ : a * d = b) (H₁ : T.compIso h₁ f (Iso.refl _) = p)
    (h₂ : a' * d' = b') (H₂ : T.compIso h₂ f' (Iso.refl _) = p') (h₃ : b' * e = g * b)
    (H₃ : T.compIso h₃ p' κ = T.compIso rfl E p) (h₄ : c * d = d' * e) (h₅ : a' * c = l)
    (h₆ : g * a = l) : T.compIso h₅ f' (T.moveIso h₄ κ) = T.compIso h₆ E f := by
  subst H₁ H₂ h₁ h₂ h₆
  refine T.compIso_left_inj (b := d) (mul_assoc _ _ _) (Iso.refl _) ?_
  rw [T.compIso_assoc _ _ _ h₅ _ h₄ (by rw [← mul_assoc, h₃]), T.compIso_moveIso h₄ κ h₄ rfl,
    ← T.compIso_assoc _ _ _ rfl h₃ rfl, H₃, T.compIso_assoc _ _ _ rfl _ rfl rfl]

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  {F : FurtherTheorems.GraphHQFT.Refinement P.toGGraph Q.toGGraph} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {a : Colouring S φ P.toGGraph}
  {b : Colouring S φ Q.toGGraph} (E : F.ColouringIso a b)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  (f : a.toPrecolouring.Frame τ U)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  (f' : b.toPrecolouring.Frame τ' U') (h : ∀ c, IsUprightAt P.graph c)
  (h' : ∀ c, IsUprightAt Q.graph c)

/-- The colours of an arc of the refinement and of the arc of the graph along their tracks. -/
theorem exists_arcIso (r' : Fin Q.graph.arcs) :
    ∃ κ : U' r' ≅ (S.action.F ((F.toUpright h h').arcElem (F.agree h h') φ (r' := r') rfl
      (follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
        ((τ (F.arc r')).trans (UprightGraph.startClass h (F.arc r'))))).obj (U (F.arc r')),
      ∀ {q : Q.Point} (γ' : Q.Track q (.inl r')) {p : P.Point} (γ : P.Track p (.inl (F.arc r')))
        (g : G) (hg : F.Follows φ γ' γ g),
        S.action.compIso (F.quot_mul_arcElem h h' rfl hg (τ' r') (τ (F.arc r')))
          (f'.iso γ' _ rfl) κ = S.action.compIso rfl (E.iso γ' γ g hg) (f.iso γ _ rfl) := by
  obtain ⟨q₀, ⟨γ₀'⟩⟩ := Q.exists_track (.inl r')
  obtain ⟨p₀, ⟨γ₀⟩⟩ := P.exists_track (.inl (F.arc r'))
  obtain ⟨g₀, hg₀⟩ := F.exists_follows φ γ₀' γ₀
  refine ⟨S.action.leftDivIso (F.quot_mul_arcElem h h' rfl hg₀ (τ' r') (τ (F.arc r')))
    (f'.iso γ₀' _ rfl) (S.action.compIso rfl (E.iso γ₀' γ₀ g₀ hg₀) (f.iso γ₀ _ rfl)), ?_⟩
  intro q γ' p γ g hg
  let β : Q.Detour q q₀ := γ'.trans γ₀'.symm
  let δ : P.Detour p₀ p := γ₀.trans γ.symm
  have hβ : β.trans γ₀' = γ' := MappedGraph.trans_symm_trans _ _
  have hδ : δ.trans γ = γ₀ := MappedGraph.trans_symm_trans _ _
  have e₁ := F.quot_mul_arcElem h h' rfl hg₀ (τ' r') (τ (F.arc r'))
  have e₂ := MappedGraph.elem_mul_quot φ β γ₀' (τ' r')
  have e₃ := MappedGraph.elem_mul_quot φ δ γ (τ (F.arc r'))
  rw [hβ] at e₂
  rw [hδ] at e₃
  have e₄ : quot φ (MappedGraph.image γ') (τ' r') *
      (F.toUpright h h').arcElem (F.agree h h') φ (r' := r') rfl
        (follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
          ((τ (F.arc r')).trans (UprightGraph.startClass h (F.arc r'))) =
      GGraph.elem φ β * g₀ * quot φ (MappedGraph.image γ₀) (τ (F.arc r')) :=
    (congrArg (· * _) e₂.symm).trans ((mul_assoc _ _ _).trans
      ((congrArg (GGraph.elem φ β * ·) e₁).trans (mul_assoc _ _ _).symm))
  have h₁ : F.Follows φ γ' γ₀ (GGraph.elem φ β * g₀) := F.follows_of_eq h h' rfl e₄
  obtain rfl : g = GGraph.elem φ β * g₀ * GGraph.elem φ δ := by
    refine mul_right_cancel (b := quot φ (MappedGraph.image γ) (τ (F.arc r'))) ?_
    refine (F.quot_mul_arcElem h h' rfl hg (τ' r') (τ (F.arc r'))).symm.trans (e₄.trans ?_)
    rw [mul_assoc _ (GGraph.elem φ δ), e₃]
  have h₂ := E.iso_detour β γ₀' γ' hβ γ₀ g₀ _ rfl hg₀ h₁
  have h₃ := E.iso_detour' γ' δ γ γ₀ hδ _ _ rfl h₁ hg
  rw [← S.action.compIso_rfl] at h₂ h₃
  rw [h₃, h₂, ← f'.compIso_iso β γ₀' γ' hβ _ _ _ rfl rfl rfl e₂]
  exact S.action.compIso_square e₁ e₂ _ e₃ (S.action.compIso_leftDivIso _ _ _)
    (f.compIso_iso δ γ γ₀ hδ _ _ _ rfl rfl rfl e₃).symm _

/-- The isomorphism of the colours of an arc of the refinement and of the arc of the graph. -/
def ColouringIso.arcIso (r' : Fin Q.graph.arcs) :
    U' r' ≅ (S.action.F ((F.toUpright h h').arcElem (F.agree h h') φ (r' := r') rfl
      (follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
        ((τ (F.arc r')).trans (UprightGraph.startClass h (F.arc r'))))).obj (U (F.arc r')) :=
  (exists_arcIso E f f' h h' r').choose

theorem ColouringIso.compIso_arcIso {q : Q.Point} {r' : Fin Q.graph.arcs}
    (γ' : Q.Track q (.inl r')) {p : P.Point} {r : Fin P.graph.arcs} (hr : F.arc r' = r)
    (γ : P.Track p (.inl r)) (g : G) (hg : F.Follows φ γ' γ g) {d' d : G}
    (hd' : quot φ (MappedGraph.image γ') (τ' r') = d') (hd : quot φ (MappedGraph.image γ) (τ r) = d)
    (e : d' * (F.toUpright h h').arcElem (F.agree h h') φ (r' := r') hr
      (follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
        ((τ r).trans (UprightGraph.startClass h r)) = g * d) :
    S.action.compIso e (f'.iso γ' d' hd') ((F.toUpright h h').arcIso (F.agree h h')
      (ρ' := fun r' => follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
      (ρ := fun r => (τ r).trans (UprightGraph.startClass h r)) (E.arcIso f f' h h') hr) =
        S.action.compIso rfl (E.iso γ' γ g hg) (f.iso γ d hd) := by
  subst hr hd' hd
  exact (exists_arcIso E f f' h h' r').choose_spec γ' γ g hg

end FurtherTheorems.GraphHQFT.Refinement

end
