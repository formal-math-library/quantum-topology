/-
Towers of handles on top of towers of handles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds

/-!
# Composites of towers

A tower of handles on the last surface of another one is a tower on the first surface. It lies over
the same homomorphisms as its two parts, and its bends are those of the one part after those of the
other one.

## Main definitions

* `FurtherProofs.FloerNaturality.Tower.append`: a tower on top of another one.

## Main results

* `FurtherProofs.FloerNaturality.Tower.IsOver.append`,
  `FurtherProofs.FloerNaturality.Tower.IsOver.map`;
* `FurtherProofs.FloerNaturality.BendTheory.towerBend_append`.
-/

noncomputable section

open CategoryTheory Canon

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F₁ F : BasedSurface} {G G' H H' : Type*} [Group G] [Group G'] [Group H] [Group H']

namespace Tower

/-- The handles of a second tower after those of the first one. -/
def append (t : Tower F₀ F₁) : ∀ {F : BasedSurface}, Tower F₁ F → Tower F₀ F
  | _, .refl => t
  | _, .move g s => .move g (append t s)
  | _, .handle K e s => .handle K e (append t s)

variable {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H}

/-- A tower on top of another one lies over the same homomorphisms. -/
theorem IsOver.append {ρ₁ : FundamentalGroup F₁ F₁.point →* G} {t : Tower F₀ F₁}
    (ht : t.IsOver ι κ ρ₁) : ∀ {F : BasedSurface} {s : Tower F₁ F}
      {ρ : FundamentalGroup F F.point →* G}, s.IsOver ρ₁ κ ρ → (t.append s).IsOver ι κ ρ
  | _, .refl, ρ, hs => by
    obtain rfl : ρ = ρ₁ := hs
    exact ht
  | _, .move _ s, _, hs => IsOver.append ht (s := s) hs
  | _, .handle _ _ _, _, hs =>
    let ⟨ρ', h1, h2⟩ := hs
    ⟨ρ', IsOver.append ht h1, h2⟩

/-- Towers lie over the images of their homomorphisms. -/
theorem IsOver.map {α : G →* G'} {β : H →* H'} {κ' : G' →* H'} (h : κ'.comp α = β.comp κ) :
    ∀ {F : BasedSurface} {t : Tower F₀ F} {ρ : FundamentalGroup F F.point →* G},
      t.IsOver ι κ ρ → t.IsOver (α.comp ι) κ' (α.comp ρ)
  | _, .refl, _, ht => congrArg α.comp ht
  | _, .move _ t, _, ht => IsOver.map h (t := t) ht
  | _, .handle _ _ _, ρ, ht =>
    let ⟨ρ', h1, h2, h3⟩ := ht
    ⟨α.comp ρ', IsOver.map h h1, ⟨fun p q hp hq => congrArg α (h2.apply_eq p q hp hq),
      h2.bounds.mono fun x hx => by
        rw [MonoidHom.mem_ker] at hx ⊢
        rw [MonoidHom.comp_apply, hx, map_one]⟩,
      h3.mono fun x hx => by
        rw [← MonoidHom.comp_assoc, h, MonoidHom.comp_assoc]
        rw [MonoidHom.mem_ker] at hx ⊢
        rw [MonoidHom.comp_apply, hx, map_one]⟩

end Tower

namespace BendTheory

variable {C : Type u} [Category.{v} C] (T : BendTheory C)

/-- The pair of a tower on top of another one. -/
theorem towerPair_append (t : Tower F₀ F₁) (P : T.Pair F₀) : ∀ {F : BasedSurface}
    (s : Tower F₁ F), T.towerPair s (T.towerPair t P) = T.towerPair (t.append s) P
  | _, .refl => rfl
  | _, .move g s => congrArg (T.move g) (towerPair_append t P s)
  | _, .handle K e s => congrArg (T.bend K e) (towerPair_append t P s)

/-- A family of isomorphisms at equal pairs. -/
private theorem trans_eqToIso {F F' : BasedSurface} {f : T.Pair F → T.Pair F'}
    (φ : ∀ Q, T.obj Q ≅ T.obj (f Q)) {Q Q' : T.Pair F} (h : Q = Q') :
    φ Q ≪≫ eqToIso (congrArg T.obj (congrArg f h)) = eqToIso (congrArg T.obj h) ≪≫ φ Q' := by
  subst h
  simp

/-- **The bends of a tower on top of another one** are its bends after those of the other one. -/
theorem towerBend_append (t : Tower F₀ F₁) (P : T.Pair F₀) : ∀ {F : BasedSurface}
    (s : Tower F₁ F), (T.towerBend t P ≪≫ T.towerBend s (T.towerPair t P)) ≪≫
        eqToIso (congrArg T.obj (T.towerPair_append t P s)) = T.towerBend (t.append s) P
  | _, .refl => (Iso.trans_refl _).trans (Iso.trans_refl _)
  | _, .move g s => by
    show (_ ≪≫ _ ≪≫ T.map g rfl) ≪≫ eqToIso _ = T.towerBend (t.append s) P ≪≫ T.map g rfl
    rw [← towerBend_append t P s, Iso.trans_assoc, Iso.trans_assoc,
      T.trans_eqToIso (fun Q => T.map g rfl) (T.towerPair_append t P s)]
    simp only [Iso.trans_assoc]
  | _, .handle K e s => by
    show (_ ≪≫ _ ≪≫ T.bendIso K e _) ≪≫ eqToIso _ = T.towerBend (t.append s) P ≪≫ T.bendIso K e _
    rw [← towerBend_append t P s, Iso.trans_assoc, Iso.trans_assoc,
      T.trans_eqToIso (fun Q => T.bendIso K e Q) (T.towerPair_append t P s)]
    simp only [Iso.trans_assoc]

/-- The bends of two towers one after another, up to equal pairs. -/
theorem towerBend_trans {t : Tower F₀ F₁} {P : T.Pair F₀} {Q : T.Pair F₁} {s : Tower F₁ F}
    {Q' : T.Pair F} (h : T.towerPair t P = Q) (h' : T.towerPair s Q = Q')
    (h'' : T.towerPair (t.append s) P = Q') :
    (T.towerBend t P ≪≫ eqToIso (congrArg T.obj h)) ≪≫ T.towerBend s Q ≪≫
        eqToIso (congrArg T.obj h') =
      T.towerBend (t.append s) P ≪≫ eqToIso (congrArg T.obj h'') := by
  subst h h'
  rw [← T.towerBend_append]
  simp

end BendTheory

end FurtherProofs.FloerNaturality

end
