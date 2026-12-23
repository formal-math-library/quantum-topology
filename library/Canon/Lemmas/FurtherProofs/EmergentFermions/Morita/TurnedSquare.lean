/-
Squares with split ends whose sides are exchanged, and their composites.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SplitSquare

/-!
# Turned squares

A square whose ends are split can be turned: its sides are exchanged along the splittings. This is
natural. A square pasted from two turned squares is itself a turned square, whose ends are split as
composites.

* `FurtherProofs.EmergentFermions.turnSplit`: the turned square.
* `FurtherProofs.EmergentFermions.squareComm_turnSplit`: it is natural.
* `FurtherProofs.EmergentFermions.splitComposite_first`,
  `FurtherProofs.EmergentFermions.splitComposite_second`: the splitting of a composite, when the
  factors change.
* `FurtherProofs.EmergentFermions.turnSplit_composite`: the square pasted from two turned squares.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open CategoryTheory.Bicategory (pasteNat)

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E]

section Turn

variable {o p p' q q' r : E} {s : o ⟶ p} {B₁ : p ⟶ r} {p₁ : p ⟶ p'} {q₁ q₂ : p' ⟶ r} {B₂ : o ⟶ q}
  {g g₂ : o ⟶ q'} {r₁ : q' ⟶ q} {b : q ⟶ r}

/-- A square with split ends, turned. -/
def turnSplit (σ₁ : B₁ ≅ p₁ ≫ q₁) (N : g ≫ r₁ ≫ b ≅ (s ≫ p₁) ≫ q₁) (σ₂ : B₂ ≅ g ≫ r₁) :
    s ≫ B₁ ≅ B₂ ≫ b :=
  whiskerLeftIso s σ₁ ≪≫ (α_ _ _ _).symm ≪≫ N.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso σ₂.symm b

/-- Turning a square and inverting it gives it back. -/
theorem invertSquare_turnSplit (σ₁ : B₁ ≅ p₁ ≫ q₁) (N : g ≫ r₁ ≫ b ≅ (s ≫ p₁) ≫ q₁)
    (σ₂ : B₂ ≅ g ≫ r₁) :
    invertSquare (Bicategory.conjSquare (turnSplit σ₁ N σ₂) σ₂ σ₁) = N := by
  ext
  simp [turnSplit, Bicategory.conjSquare]

/-- Inverting a square and turning it gives it back. -/
theorem turnSplit_invertSquare (σ₁ : B₁ ≅ p₁ ≫ q₁) (S : s ≫ B₁ ≅ B₂ ≫ b) (σ₂ : B₂ ≅ g ≫ r₁) :
    turnSplit σ₁ (invertSquare (Bicategory.conjSquare S σ₂ σ₁)) σ₂ = S := by
  ext
  simp [turnSplit, Bicategory.conjSquare]

/-- The turned square does not depend on how the outer factors are written. -/
theorem core_turnSplit_conj (σ₁ : B₁ ≅ p₁ ≫ q₁) (N : g ≫ r₁ ≫ b ≅ (s ≫ p₁) ≫ q₁)
    (σ₂ : B₂ ≅ g ≫ r₁) (i : q₁ ≅ q₂) (j : g ≅ g₂) (N' : g₂ ≫ r₁ ≫ b ≅ (s ≫ p₁) ≫ q₂)
    (h : j.hom ▷ (r₁ ≫ b) ≫ N'.hom = N.hom ≫ (s ≫ p₁) ◁ i.hom) :
    turnSplit (σ₁ ≪≫ whiskerLeftIso p₁ i) N' (σ₂ ≪≫ whiskerRightIso j r₁) =
      turnSplit σ₁ N σ₂ := by
  have h' : (s ≫ p₁) ◁ i.hom ≫ N'.inv = N.inv ≫ j.hom ▷ (r₁ ≫ b) := by
    rw [← cancel_epi N.hom, Iso.hom_inv_id_assoc, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  have h₂ : N'.inv = (s ≫ p₁) ◁ i.inv ≫ N.inv ≫ j.hom ▷ (r₁ ≫ b) := by
    rw [← h', whiskerLeft_inv_hom_assoc]
  ext
  simp only [turnSplit, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerRightIso_inv, h₂]
  simp

variable {o₁ p₂ p₂' q₂ q₂' r₂ : E} {s' : o₁ ⟶ p₂} {B₁' : p₂ ⟶ r₂} {p₁' : p₂ ⟶ p₂'} {q₁' : p₂' ⟶ r₂}
  {B₂' : o₁ ⟶ q₂} {g' : o₁ ⟶ q₂'} {r₁' : q₂' ⟶ q₂} {b' : q₂ ⟶ r₂}
  {fo : o ⟶ o₁} {fp : p ⟶ p₂} {fp' : p' ⟶ p₂'} {fq : q ⟶ q₂} {fq' : q' ⟶ q₂'} {fr : r ⟶ r₂}

/-- **Turned squares are natural** if the squares and the splittings are. -/
theorem squareComm_turnSplit {σ₁ : B₁ ≅ p₁ ≫ q₁} {N : g ≫ r₁ ≫ b ≅ (s ≫ p₁) ≫ q₁}
    {σ₂ : B₂ ≅ g ≫ r₁} {σ₁' : B₁' ≅ p₁' ≫ q₁'} {N' : g' ≫ r₁' ≫ b' ≅ (s' ≫ p₁') ≫ q₁'}
    {σ₂' : B₂' ≅ g' ≫ r₁'} {T : fo ≫ s' ≅ s ≫ fp} {E₁ : fp ≫ B₁' ≅ B₁ ≫ fr}
    {E₂ : fo ≫ B₂' ≅ B₂ ≫ fq} {B : fq ≫ b' ≅ b ≫ fr} {P : fp ≫ p₁' ≅ p₁ ≫ fp'}
    {K : fp' ≫ q₁' ≅ q₁ ≫ fr} {G : fo ≫ g' ≅ g ≫ fq'} {R : fq' ≫ r₁' ≅ r₁ ≫ fq}
    (h₁ : SquareComm E₁ (pasteNat P K) σ₁.hom σ₁'.hom)
    (h₂ : SquareComm E₂ (pasteNat G R) σ₂.hom σ₂'.hom)
    (h : SquareComm (pasteNat G (pasteNat R B)) (pasteNat (pasteNat T P) K) N.hom N'.hom) :
    SquareComm (pasteNat T E₁) (pasteNat E₂ B) (turnSplit σ₁ N σ₂).hom
      (turnSplit σ₁' N' σ₂').hom :=
  (h₁.whiskerLeft T).comp ((SquareComm.associator_inv T P K).comp ((SquareComm.inv N N' h).comp
    ((SquareComm.associator_inv G R B).comp ((SquareComm.inv σ₂ σ₂' h₂).whiskerRight B))))

end Turn

/-- A square is a turned square if it satisfies the relation of the inverted one. -/
theorem core_eq_turnSplit {o p q r p' q' : E} {T : o ⟶ p} {W : p ⟶ r} {W' : o ⟶ q} {B : q ⟶ r}
    {cc : p ⟶ p'} {dd dY : p' ⟶ r} {l lY : o ⟶ q'} {gg : q' ⟶ q} {P : q' ⟶ r} {K : o ⟶ p'}
    (S : T ≫ W ≅ W' ≫ B) (σ₁ : W ≅ cc ≫ dd) (σ₂ : W' ≅ l ≫ gg) (e : P ≅ gg ≫ B)
    (f : T ≫ cc ≅ K) {R : l ≫ P ≅ K ≫ dd}
    (H : whiskerLeftIso l e ≪≫ invertSquare (Bicategory.conjSquare S σ₂ σ₁) ≪≫
      whiskerRightIso f dd = R) (i : lY ≅ l) (j : dY ≅ dd) {N : lY ≫ gg ≫ B ≅ (T ≫ cc) ≫ dY}
    (L : LegsComm (whiskerLeftIso lY e ≪≫ N ≪≫ whiskerRightIso f dY) R i.hom j.hom) :
    S = turnSplit (σ₁ ≪≫ whiskerLeftIso cc j.symm) N (σ₂ ≪≫ whiskerRightIso i.symm gg) := by
  subst H
  have hS := turnSplit_invertSquare σ₁ S σ₂
  generalize invertSquare (Bicategory.conjSquare S σ₂ σ₁) = Z at L hS
  unfold LegsComm at L
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at L
  rw [← whisker_exchange_assoc, cancel_epi, ← whisker_exchange, ← Category.assoc,
    ← Category.assoc, cancel_mono] at L
  rw [core_turnSplit_conj σ₁ Z σ₂ j.symm i.symm N, hS]
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi (i.hom ▷ (gg ≫ B)), hom_inv_whiskerRight_assoc,
    reassoc_of% L, whiskerLeft_hom_inv, Category.comp_id]

section Factors

/-- The splitting of a composite along changed factors, in one bicategory. -/
theorem core_splitFactors {o o₁ o₂ p p₁ q : E} {c : o ⟶ p} {X : p ⟶ q} {h h₂ : o ⟶ o₁}
    {g g₂ : o₁ ⟶ p} {H H₂ : p ⟶ p₁} {G G₂ : p₁ ⟶ q} {k k₂ : o₁ ⟶ o₂} {g₁ g₁₂ : o₂ ⟶ p₁}
    {l l₂ : o ⟶ o₂} (z : c ⟶ h ≫ g) (a : h ⟶ h₂) (b : g ⟶ g₂) (P : X ⟶ H ≫ G) (A : H ⟶ H₂)
    (B : G ⟶ G₂) (ν : g ≫ H ⟶ k ≫ g₁) (ν₂ : g₂ ≫ H₂ ⟶ k₂ ≫ g₁₂) (d : k ⟶ k₂) (e : g₁ ⟶ g₁₂)
    (hν : b ▷ H ≫ g₂ ◁ A ≫ ν₂ = ν ≫ d ▷ g₁ ≫ k₂ ◁ e) (κ : h ≫ k ⟶ l) (κ₂ : h₂ ≫ k₂ ⟶ l₂)
    (f : l ⟶ l₂) (hκ : a ▷ k ≫ h₂ ◁ d ≫ κ₂ = κ ≫ f) :
    (z ≫ a ▷ g ≫ h₂ ◁ b) ▷ X ≫ (h₂ ≫ g₂) ◁ (P ≫ A ▷ G ≫ H₂ ◁ B) ≫ (α_ _ _ _).hom ≫
        h₂ ◁ ((α_ _ _ _).inv ≫ ν₂ ▷ G₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ κ₂ ▷ (g₁₂ ≫ G₂) =
      (z ▷ X ≫ (h ≫ g) ◁ P ≫ (α_ _ _ _).hom ≫ h ◁ ((α_ _ _ _).inv ≫ ν ▷ G ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ κ ▷ (g₁ ≫ G)) ≫ f ▷ (g₁ ≫ G) ≫ l₂ ◁ (e ▷ G ≫ g₁₂ ◁ B) := by
  calc
    _ = 𝟙 _ ⊗≫ z ▷ X ⊗≫ a ▷ (g ≫ X) ⊗≫ h₂ ◁ (b ▷ X ≫ g₂ ◁ P) ⊗≫ h₂ ◁ g₂ ◁ A ▷ G ⊗≫
          h₂ ◁ ((g₂ ≫ H₂) ◁ B ≫ ν₂ ▷ G₂) ⊗≫ κ₂ ▷ (g₁₂ ≫ G₂) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ z ▷ X ⊗≫ (a ▷ (g ≫ X) ≫ h₂ ◁ g ◁ P) ⊗≫ h₂ ◁ (b ▷ H ≫ g₂ ◁ A ≫ ν₂) ▷ G ⊗≫
          ((h₂ ≫ k₂) ◁ g₁₂ ◁ B ≫ κ₂ ▷ (g₁₂ ≫ G₂)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange b P, whisker_exchange ν₂ B]; bicategory
    _ = 𝟙 _ ⊗≫ z ▷ X ⊗≫ h ◁ g ◁ P ⊗≫ (a ▷ (g ≫ H) ≫ h₂ ◁ ν) ▷ G ⊗≫ h₂ ◁ d ▷ g₁ ▷ G ⊗≫
          ((h₂ ≫ k₂) ◁ e ≫ κ₂ ▷ g₁₂) ▷ G ⊗≫ l₂ ◁ g₁₂ ◁ B ⊗≫ 𝟙 _ := by
      rw [hν, ← whisker_exchange a (g ◁ P), whisker_exchange κ₂ (g₁₂ ◁ B)]; bicategory
    _ = 𝟙 _ ⊗≫ z ▷ X ⊗≫ h ◁ g ◁ P ⊗≫ h ◁ ν ▷ G ⊗≫ (a ▷ k ≫ h₂ ◁ d ≫ κ₂) ▷ (g₁ ≫ G) ⊗≫
          l₂ ◁ e ▷ G ⊗≫ l₂ ◁ g₁₂ ◁ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange a ν, whisker_exchange κ₂ e]; bicategory
    _ = _ := by rw [hκ]; bicategory

variable (F : D ⥤ᵖ E) {p q p₁ : D} {o o₁ o₂ : E} {x : p ⟶ q} {h' h₂' : p ⟶ p₁} {g' g₂' : p₁ ⟶ q}
  (y : x ≅ h' ≫ g') {c : o ⟶ F.obj p} {h h₂ : o ⟶ o₁} {g g₂ : o₁ ⟶ F.obj p} (z : c ≅ h ≫ g)
  {k k₂ : o₁ ⟶ o₂} {g₁ g₁₂ : o₂ ⟶ F.obj p₁} (ν : k ≫ g₁ ≅ g ≫ F.map h') {l l₂ : o ⟶ o₂}
  (κ : h ≫ k ≅ l)

/-- The splitting of a composite along changed factors. -/
theorem core_splitComposite_factors (a' : h' ≅ h₂') (b' : g' ≅ g₂') (a : h ≅ h₂) (b : g ≅ g₂)
    (d : k ≅ k₂) (e : g₁ ≅ g₁₂) (ν₂ : k₂ ≫ g₁₂ ≅ g₂ ≫ F.map h₂')
    (hν : d.hom ▷ g₁ ≫ k₂ ◁ e.hom ≫ ν₂.hom = ν.hom ≫ b.hom ▷ F.map h' ≫ g₂ ◁ F.map₂ a'.hom)
    (f : l ≅ l₂) (κ₂ : h₂ ≫ k₂ ≅ l₂) (hκ : a.hom ▷ k ≫ h₂ ◁ d.hom ≫ κ₂.hom = κ.hom ≫ f.hom) :
    splitComposite (y ≪≫ whiskerRightIso a' g' ≪≫ whiskerLeftIso h₂' b')
        (z ≪≫ whiskerRightIso a g ≪≫ whiskerLeftIso h₂ b) ν₂ κ₂ =
      splitComposite y z ν κ ≪≫ whiskerRightIso f _ ≪≫
        whiskerLeftIso l₂ (whiskerRightIso e _ ≪≫ whiskerLeftIso g₁₂ (F.map₂Iso b')) := by
  have hν' : b.hom ▷ F.map h' ≫ g₂ ◁ F.map₂ a'.hom ≫ ν₂.inv =
      ν.inv ≫ d.hom ▷ g₁ ≫ k₂ ◁ e.hom := by
    rw [← cancel_epi ν.hom, Iso.hom_inv_id_assoc, ← cancel_mono ν₂.hom]
    simpa using hν.symm
  have h₀ := core_splitFactors (E := E) z.hom a.hom b.hom (F.map₂ y.hom ≫ (F.mapComp h' g').hom)
    (F.map₂ a'.hom) (F.map₂ b'.hom) ν.inv ν₂.inv d.hom e.hom hν' κ.hom κ₂.hom f.hom hκ
  ext
  simp only [splitComposite, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom]
  refine Eq.trans ?_ h₀
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The splitting of a composite when the second factors change. -/
theorem splitComposite_second (b' : g' ≅ g₂') (b : g ≅ g₂) (e : g₁ ≅ g₁₂)
    (ν₂ : k ≫ g₁₂ ≅ g₂ ≫ F.map h') (hν : k ◁ e.hom ≫ ν₂.hom = ν.hom ≫ b.hom ▷ F.map h') :
    splitComposite (y ≪≫ whiskerLeftIso h' b') (z ≪≫ whiskerLeftIso h b) ν₂ κ =
      splitComposite y z ν κ ≪≫
        whiskerLeftIso l (whiskerRightIso e _ ≪≫ whiskerLeftIso g₁₂ (F.map₂Iso b')) := by
  have H := core_splitComposite_factors F y z ν κ (Iso.refl h') b' (Iso.refl h) b (Iso.refl k) e ν₂
    (by simpa using hν) (Iso.refl l) κ (by simp)
  have e₁ : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c), whiskerRightIso (Iso.refl f) g = Iso.refl _ :=
    fun f g ↦ Iso.ext (id_whiskerRight f g)
  have e₂ : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), whiskerRightIso (Iso.refl f) g = Iso.refl _ :=
    fun f g ↦ Iso.ext (id_whiskerRight f g)
  simpa only [e₁, e₂, Iso.refl_trans] using H

/-- The splitting of a composite when the first factors change. -/
theorem splitComposite_first (a' : h' ≅ h₂') (a : h ≅ h₂) (d : k ≅ k₂)
    (ν₂ : k₂ ≫ g₁ ≅ g ≫ F.map h₂') (hν : d.hom ▷ g₁ ≫ ν₂.hom = ν.hom ≫ g ◁ F.map₂ a'.hom)
    (f : l ≅ l₂) (κ₂ : h₂ ≫ k₂ ≅ l₂) (hκ : a.hom ▷ k ≫ h₂ ◁ d.hom ≫ κ₂.hom = κ.hom ≫ f.hom) :
    splitComposite (y ≪≫ whiskerRightIso a' g') (z ≪≫ whiskerRightIso a g) ν₂ κ₂ =
      splitComposite y z ν κ ≪≫ whiskerRightIso f _ := by
  have H := core_splitComposite_factors F y z ν κ a' (Iso.refl g') a (Iso.refl g) d (Iso.refl g₁) ν₂
    (by simpa using hν) f κ₂ hκ
  have e₁ : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c), whiskerLeftIso f (Iso.refl g) = Iso.refl _ :=
    fun f g ↦ Iso.ext (Bicategory.whiskerLeft_id f g)
  have e₂ : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), whiskerLeftIso f (Iso.refl g) = Iso.refl _ :=
    fun f g ↦ Iso.ext (Bicategory.whiskerLeft_id f g)
  have e₃ : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), whiskerRightIso (Iso.refl f) g = Iso.refl _ :=
    fun f g ↦ Iso.ext (id_whiskerRight f g)
  have e₄ : F.map₂Iso (Iso.refl g') = Iso.refl _ := Iso.ext (F.map₂_id g')
  simpa only [e₁, e₂, e₃, e₄, Iso.trans_refl] using H

end Factors

/-- **The square pasted from two turned squares is a turned square.** -/
theorem turnSplit_composite (F : D ⥤ᵖ E) {r₀ r₁ r₂ r' s₀ s' : D} {o o₁ o₂ p q q' : E}
    {T : o ⟶ p} {c₁ : p ⟶ q} {c₂ : q ⟶ q'} {d₁ : q' ⟶ F.obj r'} {β : r' ⟶ s'} {e₁ : q ⟶ F.obj r₁}
    {γ : r₁ ⟶ r'} (ν₁ : c₂ ≫ d₁ ≅ e₁ ≫ F.map γ) {w : p ⟶ F.obj r₁} (z₁ : w ≅ c₁ ≫ e₁)
    {ψ : r₁ ⟶ s'} (y₁ : ψ ≅ γ ≫ β) {w' : o ⟶ F.obj r₀} {τ : r₀ ⟶ r₁}
    {ψ' : r₀ ⟶ s₀} {τ' : s₀ ⟶ s'} {c' : o ⟶ o₁} {e' : o₁ ⟶ F.obj r₀}
    (z₂ : w' ≅ c' ≫ e') {γ' : r₀ ⟶ r₂} {β' : r₂ ⟶ s₀} (y₂ : ψ' ≅ γ' ≫ β') {k : o₁ ⟶ o₂}
    {g₁ : o₂ ⟶ F.obj r₂} (ν₂ : k ≫ g₁ ≅ e' ≫ F.map γ') {cc : p ⟶ q'} (κ₁ : cc ≅ c₁ ≫ c₂)
    {l : o ⟶ o₂} (κ₂ : l ≅ c' ≫ k) (N₁ : c' ≫ e' ≫ F.map τ ≅ (T ≫ c₁) ≫ e₁)
    (N₂ : γ' ≫ β' ≫ τ' ≅ (τ ≫ γ) ≫ β)
    {σ₁ : w ≫ F.map ψ ≅ cc ≫ d₁ ≫ F.map β} (h₁ : splitComposite y₁ z₁ ν₁ κ₁.symm = σ₁)
    {σ₂ : w' ≫ F.map ψ' ≅ l ≫ g₁ ≫ F.map β'} (h₂ : splitComposite y₂ z₂ ν₂ κ₂.symm = σ₂)
    {lY : o ⟶ o₂} (i : lY ≅ l) {dY : q' ⟶ F.obj s'} (j : dY ≅ d₁ ≫ F.map β)
    {N : lY ≫ (g₁ ≫ F.map β') ≫ F.map τ' ≅ (T ≫ cc) ≫ dY}
    (L : LegsComm (whiskerLeftIso lY (whiskerLeftIso g₁ (F.mapComp β' τ') ≪≫ (α_ _ _ _).symm) ≪≫
        N ≪≫ whiskerRightIso (whiskerLeftIso T κ₁ ≪≫ (α_ T c₁ c₂).symm) dY)
      (whiskerRightIso κ₂ _ ≪≫ sqVPaste (pasteNat N₁ ν₁.symm) (pasteNat ν₂ (F.mapSquare N₂) ≪≫
        whiskerRightIso (whiskerLeftIso e' (F.mapComp τ γ) ≪≫ (α_ _ _ _).symm) (F.map β)))
      i.hom j.hom) :
    pasteNat (turnSplit z₁ N₁ z₂) (F.mapSquare (turnSplit y₁ N₂ y₂)) =
      turnSplit (σ₁ ≪≫ whiskerLeftIso cc j.symm) N (σ₂ ≪≫ whiskerRightIso i.symm _) := by
  subst h₁ h₂
  have H := invertSquare_splitComposite F ν₁ z₁ y₁ (turnSplit z₁ N₁ z₂) (turnSplit y₁ N₂ y₂) z₂ y₂
    ν₂ κ₁ κ₂
  rw [invertSquare_turnSplit, invertSquare_turnSplit] at H
  exact core_eq_turnSplit _ _ _ _ _ H i j L

end FurtherProofs.EmergentFermions

end
