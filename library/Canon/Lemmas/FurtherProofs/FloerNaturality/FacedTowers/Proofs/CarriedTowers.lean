/-
Towers of exchanges, carried along diffeomorphisms of the first and of the last surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Faces

/-!
# Carried towers

A tower from one surface to another one is carried along diffeomorphisms of the two surfaces. The
new tower lies over the homomorphisms that are carried along, and its bends are those of the tower.

## Main definitions

* `FurtherProofs.FloerNaturality.Tower.carried`: the carried tower.

## Main results

* `FurtherProofs.FloerNaturality.Tower.IsOver.carried`,
  `FurtherProofs.FloerNaturality.Tower.Extends.carried`: homomorphisms and cocycles;
* `FurtherProofs.FloerNaturality.BendTheory.towerBend_carried`: the bends.
-/

noncomputable section

open CategoryTheory

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F₁ D D₁ : BasedSurface} {θ : Diffeo F F₁} {Θ : Diffeo D D₁} {t : Tower F D}

variable (θ Θ t) in
/-- The tower, carried along diffeomorphisms of the first and of the last surface. -/
def Tower.carried : Tower F₁ D₁ := .move Θ (Tower.append (.move θ.symm .refl) t)

/-- A carried tower lies over the homomorphisms that are carried along. -/
theorem Tower.IsOver.carried {X : Body F} {X₁ : Body F₁} [X.Normal] [X₁.Normal]
    (hX : X ≤ X₁.comap θ.loops) {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
    {p₁ q₁ : FundamentalGroup D₁ D₁.point →* FundamentalGroup F₁ F₁.point}
    (hp : p₁.comp Θ.loops = θ.loops.comp p) (hq : q₁.comp Θ.loops = θ.loops.comp q)
    (h : t.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' X)) (MonoidHom.snd _ _)
      (foldHom p q X)) : (t.carried θ Θ).IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' X₁))
        (MonoidHom.snd _ _) (foldHom p₁ q₁ X₁) := by
  let η := QuotientGroup.map X X₁ θ.loops hX
  have h1 := h.map (α := θ.loops.prodMap η) (β := η) (κ' := MonoidHom.snd _ _) rfl
  have h2 : (θ.loops.prodMap η).comp (foldHom p q X) = (foldHom p₁ q₁ X₁).comp Θ.loops :=
    MonoidHom.ext fun x => Prod.ext (DFunLike.congr_fun hp x).symm
      (congrArg (QuotientGroup.mk' X₁) (DFunLike.congr_fun hq x).symm)
  rw [h2] at h1
  refine Tower.IsOver.append (ρ₁ := (θ.loops.prodMap η).comp ((MonoidHom.id _).prod
    (QuotientGroup.mk' X))) ?_ h1
  refine MonoidHom.ext fun x => ?_
  have h3 : θ.loops (θ.symm.loops x) = x := DFunLike.congr_fun θ.symm.loops_symm_comp x
  exact Prod.ext h3 (congrArg (QuotientGroup.mk' X₁) h3)

/-- Local cocycles extend over a carried tower when they do so over the tower. -/
theorem Tower.Extends.carried {G : Type} [Group G] {ψ : D₁ → D₁ → G}
    (h : t.Extends fun x y => ψ (Θ x) (Θ y)) : (t.carried θ Θ).Extends ψ := by
  have key : ∀ {D : BasedSurface} {t : Tower F D} {φ : D → D → G}, t.Extends φ →
      (Tower.append (.move θ.symm .refl) t).Extends φ := fun {D t φ} h => by
    induction t with
    | refl => trivial
    | move g t ih => exact ih h
    | handle K e t ih =>
      obtain ⟨φ', u, h1, h2, h3⟩ := h
      exact ⟨φ', u, h1, h2, ih h3⟩
  exact key h

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C}

/-- The pair at the end of a carried tower. -/
theorem towerPair_carried {P : T.Pair F} {P₁ : T.Pair F₁} (e : T.move θ.symm P₁ = P) :
    T.towerPair (t.carried θ Θ) P₁ = T.move Θ (T.towerPair t P) := by
  subst e
  exact congrArg (T.move Θ) (T.towerPair_append (.move θ.symm .refl) P₁ t).symm

/-- The bends of a carried tower. -/
theorem towerBend_carried {P : T.Pair F} {P₁ : T.Pair F₁} (e : T.move θ.symm P₁ = P)
    {Q : T.Pair D₁} (h : T.towerPair (t.carried θ Θ) P₁ = Q)
    (h' : T.move Θ (T.towerPair t P) = Q) :
    T.towerBend (t.carried θ Θ) P₁ ≪≫ eqToIso (congrArg T.obj h) =
      T.map θ.symm e ≪≫ T.towerBend t P ≪≫ T.map Θ h' := by
  subst e
  have key : ∀ {A B : T.Pair D} (e : A = B) (h : T.move Θ B = Q) (h' : T.move Θ A = Q),
      eqToIso (congrArg T.obj e) ≪≫ T.map Θ rfl ≪≫ eqToIso (congrArg T.obj h) = T.map Θ h' := by
    rintro A _ rfl rfl _
    simp
  have key' : ∀ {A A₁ A₂ A₃ A₄ A₅ : C} {a : A ≅ A₁} {b : A₁ ≅ A₂} {c : A₂ ≅ A₃} {d : A₃ ≅ A₄}
      {e : A₄ ≅ A₅} {f : A₂ ≅ A₅}, c ≪≫ d ≪≫ e = f →
        (((a ≪≫ b) ≪≫ c) ≪≫ d) ≪≫ e = a ≪≫ b ≪≫ f := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl
    simp
  have h1 := T.towerBend_append (.move θ.symm .refl) P₁ t
  have h2 : T.towerBend (t.carried θ Θ) P₁ =
    T.towerBend (Tower.append (.move θ.symm .refl) t) P₁ ≪≫ T.map Θ rfl := rfl
  have h3 : T.towerBend (.move θ.symm .refl) P₁ = T.map θ.symm rfl := Iso.refl_trans _
  rw [h2, ← h1, h3]
  exact key' (key (T.towerPair_append (.move θ.symm .refl) P₁ t) h h')

end BendTheory

end FurtherProofs.FloerNaturality

end
