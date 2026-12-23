/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Colours

/-!
# Equal coloured `G`-graphs

Two coloured `G`-graphs with the same ribbon graph are equal if they have the same base points,
classes of maps and colours.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.mk_eq_mk`: equal coloured `G`-graphs.
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_mk_eq_mk`: their ends.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.eq_of_carries`: equal identifications of an end.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Colourings with the same colours are equal. -/
theorem Colouring.ext_of_heq {P : GGraph X x} {u v : Colouring S φ P}
    (hc : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)),
      u.colour γ = v.colour γ)
    (hi : ∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r))
      (γ' : P.Track p (.inl r)) (hγ a ha), HEq (u.iso β γ γ' hγ a ha) (v.iso β γ γ' hγ a ha))
    (hh : ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
      HEq (u.hom γ) (v.hom γ)) : u = v := by
  obtain ⟨⟨c, _, i, _, _⟩, h, _⟩ := u
  obtain ⟨⟨c', _, i', _, _⟩, h', _⟩ := v
  obtain rfl : @c = @c' := by
    funext p r γ
    exact hc γ
  obtain rfl : @i = @i' := by
    funext p q r β γ γ' hγ a ha
    exact eq_of_heq (hi β γ γ' hγ a ha)
  obtain rfl : @h = @h' := by
    funext p c γ
    exact eq_of_heq (hh γ)
  rfl

section Mk

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {A A' : Set W.W} {h₁ h₂ h₁' h₂'}
  {m : BasedMap.HomotopyClass X x ↥Γ.supportᶜ (Subtype.val ⁻¹' (boundaryPoints W ∪ A))}
  {m' : BasedMap.HomotopyClass X x ↥Γ.supportᶜ (Subtype.val ⁻¹' (boundaryPoints W ∪ A'))}
  {u : Colouring S φ ⟨W, Γ, A, h₁, h₂, m⟩} {u' : Colouring S φ ⟨W, Γ, A', h₁', h₂', m'⟩}

/-- **Equal coloured `G`-graphs**: the base points, the classes of maps and the colours are the
same. -/
theorem ColouredXGraph.mk_eq_mk (hA : A = A')
    (hm : m'.comap (.id _) (fun _ h => hA ▸ h) = m)
    (hc : ∀ {p : ↥Γ.supportᶜ} (hp hp') {r : Fin Γ.arcs}
      (γ : Path.Homotopic.Quotient p (Γ.copy (.inl r))),
      u.colour (p := ⟨p, hp⟩) γ = u'.colour (p := ⟨p, hp'⟩) γ)
    (hi : ∀ {p q : ↥Γ.supportᶜ} (hp hp' hq hq') {r : Fin Γ.arcs} (β : Path.Homotopic.Quotient p q)
      (γ : Path.Homotopic.Quotient q (Γ.copy (.inl r)))
      (γ' : Path.Homotopic.Quotient p (Γ.copy (.inl r))) (hγ hγ' a ha ha'),
      HEq (u.iso (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) β γ γ' hγ a ha)
        (u'.iso (p := ⟨p, hp'⟩) (q := ⟨q, hq'⟩) β γ γ' hγ' a ha'))
    (hh : ∀ {p : ↥Γ.supportᶜ} (hp hp') {c : Fin Γ.coupons}
      (γ : Path.Homotopic.Quotient p (Γ.copy (.inr c))),
      HEq (u.hom (p := ⟨p, hp⟩) γ) (u'.hom (p := ⟨p, hp'⟩) γ)) :
    (⟨⟨W, Γ, A, h₁, h₂, m⟩, u⟩ : ColouredXGraph S φ) = ⟨⟨W, Γ, A', h₁', h₂', m'⟩, u'⟩ := by
  subst hA
  obtain rfl : m = m' := hm.symm.trans (Quotient.inductionOn m' fun _ => rfl)
  exact congrArg _ (Colouring.ext_of_heq (fun {p r} γ => hc p.2 p.2 γ)
    (fun {p q r} β γ γ' hγ a ha => hi p.2 p.2 q.2 q.2 β γ γ' hγ hγ a ha ha)
    fun {p c} γ => hh p.2 p.2 γ)

variable {M N : ColouredSurface S φ}

/-- The ends of equal coloured `G`-graphs correspond to each other. -/
theorem ColouredCobordism.exists_mk_eq_mk
    (e : (⟨⟨W, Γ, A, h₁, h₂, m⟩, u⟩ : ColouredXGraph S φ) = ⟨⟨W, Γ, A', h₁', h₂', m'⟩, u'⟩)
    {P : ColouredCobordism M N} {j : P.space.W → W.W} {s t}
    (H : P.CarriesEnds ⟨⟨⟨W, Γ, A, h₁, h₂, m⟩, u⟩, s, t⟩ j
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    ∃ s' t', (⟨⟨⟨W, Γ, A, h₁, h₂, m⟩, u⟩, s, t⟩ : ColouredCobordism M N) =
      ⟨⟨⟨W, Γ, A', h₁', h₂', m'⟩, u'⟩, s', t'⟩ ∧
        P.CarriesEnds ⟨⟨⟨W, Γ, A', h₁', h₂', m'⟩, u'⟩, s', t'⟩ j
          fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e := by
  cases e
  exact ⟨s, t, rfl, H⟩

end Mk

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {r s : M.EndIso P o}

/-- Identifications of an end with the same map and the same isomorphisms of colours are equal. -/
theorem eq_of_carries
    (h : r.Carries s (.refl M rfl) id fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) : r = s := by
  have hf : r.toDiffeomorph = s.toDiffeomorph :=
    Diffeomorph.ext fun m => injective_endIncl P.space o (h.1 m).symm
  have ht := tip_eq hf
  obtain ⟨f, hp, hb, hm, tip, ha, hd, hs, hc, F, hF⟩ := r
  obtain ⟨f', hp', hb', hm', tip', ha', hd', hs', hc', F', hF'⟩ := s
  obtain rfl : f = f' := hf
  obtain rfl : tip = tip' := ht
  have e : @F = @F' := by
    funext p q a γ τ hγ
    have key : ∀ (γ' : M.Track p a) (e : γ = γ') (h'),
        eqToIso (congrArg M.colour e) ≪≫ F' γ' τ h' = F' γ τ hγ := by
      rintro _ rfl h'
      exact Iso.refl_trans _
    have e := (MarkedSurface.IsoOnto.track_refl (U := univ) rfl γ).symm
    exact ((Iso.trans_refl _).symm.trans (h.2 γ τ hγ τ (e ▸ hγ) (Iso.refl _) ⟨rfl, rfl⟩).symm).trans
      (key _ e _)
  subst e
  rfl

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
