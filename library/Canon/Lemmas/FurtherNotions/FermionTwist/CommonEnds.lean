import Canon.Lemmas.Supergeometry.Line.Cancel

/-!
# Maps of glued bordisms at the common ends

Compatible maps of two bordisms and of the bordism that is glued from them agree on the objects.

## Main results

* `Supermanifold.LineBordism.IsGluing.onTarget_eq_onSource`: the maps of the parts agree on the
  common object.
* `Supermanifold.LineBordism.IsGluing.onTarget_eq_onTarget`,
  `Supermanifold.LineBordism.IsGluing.onSource_eq_onSource`: they agree with the map of the glued
  bordism on the other objects.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

variable {S : Supermanifold.{0}}

/-- An injective isometric germ can be cancelled. -/
theorem Germ.eq_of_comp_eq {L : Supermanifold.{0}} {Z Y : LineFamily S} {A : Set L.space}
    {B : Set Z.total.space} {C : Set Y.total.space} {g : Germ B C}
    (hg : LineFamily.IsIsometricGerm (.id S) Z Y g) (hi : Function.Injective g.toFun)
    {k k' : Germ A B} (h : g.comp k = g.comp k') : k = k' := by
  have hpt (x : A) : k.toFun x = k'.toFun x := hi ((Germ.toFun_comp g k x).symm.trans
    ((congrArg (fun k => Germ.toFun k x) h).trans (Germ.toFun_comp g k' x)))
  obtain ⟨σ, rfl, hσ⟩ := hg
  obtain ⟨κ, rfl⟩ := Quot.exists_rep k
  obtain ⟨κ', rfl⟩ := Quot.exists_rep k'
  obtain ⟨U, hU, hU', hA, e⟩ := Germ.mk_eq_mk_iff.1 h
  have hκ : U ≤ κ.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU hx)).1
  have hκ' : U ≤ κ'.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU' hx)).1
  have hk : ∀ x, κ.1.map.comp (L.inclusion hκ) x ∈ σ.1.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU x.2)).2
  have hk' : ∀ x, κ'.1.map.comp (L.inclusion hκ') x ∈ σ.1.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU' x.2)).2
  let l := (κ.1.map.comp (L.inclusion hκ)).lift hk
  let l' := (κ'.1.map.comp (L.inclusion hκ')).lift hk'
  have e' : σ.1.map.comp l = σ.1.map.comp l' :=
    (σ.1.comp_map_comp_inclusion κ.1 hU hκ hk).symm.trans
      (e.trans (σ.1.comp_map_comp_inclusion κ'.1 hU' hκ' hk'))
  have key (k : Hom (L.sub U) (Z.total.sub σ.1.domain)) :
      (hσ.restrict (le_refl σ.1.domain)).map.comp k = σ.1.map.comp k :=
    (Hom.comp_assoc _ _ _).trans (congrArg σ.1.map.comp
      (incl_comp_injective (congrArg (Hom.comp · k) (incl_comp_inclusion le_rfl))))
  refine Quot.sound (LocalHom.agreeNear_of_agreeAt hκ hκ' hA fun x hx => ?_)
  have hx' : l x = l' x := Subtype.ext (congrArg Subtype.val (hpt ⟨x.1, hx⟩) :)
  obtain ⟨V, hV, e⟩ := (hσ.restrict le_rfl).agreeAt_of_comp_eq
    ((key l).trans (e'.trans (key l').symm)) hx'
  refine ⟨V, hV, ?_⟩
  rw [← incl_comp_lift _ hk, ← incl_comp_lift _ hk']
  exact congrArg (Z.total.incl σ.1.domain).comp e

namespace LineBordism

variable {S' : Supermanifold.{0}} {f : Hom S' S} {Y₀' Y₁' Y₂' : LineObject S'}
  {Y₀ Y₁ Y₂ : LineObject S} {B₁' : LineBordism Y₀' Y₁'} {B₂' : LineBordism Y₁' Y₂'}
  {B' : LineBordism Y₀' Y₂'} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
  {B : LineBordism Y₀ Y₂} {g₁' : Germ B₁'.core B'.core} {g₂' : Germ B₂'.core B'.core}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

/-- The maps of two bordisms that belong to a map of the glued bordism agree on the object in the
middle. -/
theorem IsGluing.onTarget_eq_onSource (g' : IsGluing g₁' g₂') (g : IsGluing g₁ g₂)
    {φ₁ : Map f B₁' B₁} {φ₂ : Map f B₂' B₂} {φ : Map f B' B}
    (h₁ : φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily)
    (h₂ : φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily) : φ₁.onTarget = φ₂.onSource := by
  refine B₂.eq_of_incoming_comp (Germ.eq_of_comp_eq g.1.2 (g.2.2.1.comp Sum.inr_injective) ?_)
  rw [← Germ.comp_assoc, ← g.2.1.2.2, Germ.comp_assoc, φ₁.outgoing_comp, ← Germ.comp_assoc, ← h₁,
    Germ.comp_assoc, g'.2.1.2.2, ← Germ.comp_assoc, h₂, Germ.comp_assoc, φ₂.incoming_comp]

theorem IsGluing.onTarget_eq_onTarget (g' : IsGluing g₁' g₂') (g : IsGluing g₁ g₂)
    {φ₂ : Map f B₂' B₂} {φ : Map f B' B} (h₂ : φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily) :
    φ₂.onTarget = φ.onTarget := by
  refine B.eq_of_outgoing_comp ?_
  rw [φ.outgoing_comp, ← g'.2.1.2.1, ← g.2.1.2.1, Germ.comp_assoc, φ₂.outgoing_comp,
    ← Germ.comp_assoc, ← h₂, Germ.comp_assoc]

theorem IsGluing.onSource_eq_onSource (g' : IsGluing g₁' g₂') (g : IsGluing g₁ g₂)
    {φ₁ : Map f B₁' B₁} {φ : Map f B' B} (h₁ : φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily) :
    φ₁.onSource = φ.onSource := by
  refine B.eq_of_incoming_comp ?_
  rw [φ.incoming_comp, ← g'.2.1.1, ← g.2.1.1, Germ.comp_assoc, φ₁.incoming_comp,
    ← Germ.comp_assoc, ← h₁, Germ.comp_assoc]

end LineBordism

end Supermanifold

end
