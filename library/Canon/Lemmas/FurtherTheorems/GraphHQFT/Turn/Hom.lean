/-
The morphism of a coupon turned by half a turn.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Mate

/-!
# The morphism of a turned coupon

A coupon has a morphism between the products, with signs, of the colours of the arcs on its bases.
If there is one arc on each base, which passes upwards, and the coupon is turned by half a turn, the
mate of this morphism replaces it.

## Main definitions

* `FurtherTheorems.GraphHQFT.turnHom`: the morphism of a coupon that may be turned.

## Main results

* `FurtherTheorems.GraphHQFT.turnHom_natural`: it is compatible with isomorphisms of the colours.
-/

open CategoryTheory MonoidalCategory FurtherTheory.GraphHQFT

universe v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {C : Type u} [Category.{v} C]

section Square

/-- Naturality squares are composed. -/
theorem square_comp {F : C ⥤ C} {A A' A'' D D' D'' : C} {b : A ⟶ F.obj D} {b' : A' ⟶ F.obj D'}
    {b'' : A'' ⟶ F.obj D''} {f : A ⟶ A'} {g : A' ⟶ A''} {f' : D ⟶ D'} {g' : D' ⟶ D''}
    (h : f ≫ b' = b ≫ F.map f') (h' : g ≫ b'' = b' ≫ F.map g') :
    (f ≫ g) ≫ b'' = b ≫ F.map (f' ≫ g') := by
  rw [Category.assoc, h', reassoc_of% h, F.map_comp]

/-- Naturality squares of isomorphisms are inverted. -/
theorem square_inv {F : C ⥤ C} {A A' D D' : C} {b : A ⟶ F.obj D} {b' : A' ⟶ F.obj D'}
    {f : A ≅ A'} {f' : D ≅ D'} (h : f.hom ≫ b' = b ≫ F.map f'.hom) :
    f.inv ≫ b = b' ≫ F.map f'.inv := by
  rw [Iso.inv_comp_eq, reassoc_of% h, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

end Square

variable [MonoidalCategory C] [RightRigidCategory C]

section Turn

/-- The product of the colours `X b` of the arcs on the base `b` of a coupon, with the signs that
they have on the base `top`.  The arcs on `b` are attached with their ends `ε b`. -/
abbrev baseTensor {n : Bool → ℕ} (ε : ∀ b, Fin (n b) → Bool) (X : ∀ b, Fin (n b) → C)
    (b top : Bool) : C :=
  signedTensor (fun i => ε b i != top) (X b)

variable {n : Bool → ℕ} {ε : ∀ b, Fin (n b) → Bool} {X : ∀ b, Fin (n b) → C}

/-- The product for a base with one arc that passes upwards. -/
def soleBase {b : Bool} (h : n b = 1 ∧ ∀ i, ε b i = b) (top : Bool) :
    baseTensor ε X b top ≅ signed (b != top) (X b ⟨0, h.1 ▸ Nat.one_pos⟩) :=
  soleSigned h.1 (fun i => congrArg (· != top) (h.2 i)) (X b)

/-- The morphism of a coupon that is turned by half a turn if `b` is true. -/
def turnHom (f : baseTensor ε X false false ⟶ baseTensor ε X true true) :
    (b : Bool) → (b = true → ∀ t, n t = 1 ∧ ∀ i, ε t i = t) →
      (baseTensor ε X (b ^^ false) false ⟶ baseTensor ε X (b ^^ true) true)
  | false, _ => f
  | true, h => (soleBase (h rfl true) false).hom ≫
      mate ((soleBase (h rfl false) false).inv ≫ f ≫ (soleBase (h rfl true) true).hom) ≫
      (soleBase (h rfl false) true).inv

variable (F : C ⥤ C) [F.Monoidal] {m : Bool → ℕ} {δ : ∀ b, Fin (m b) → Bool}
  {Y : ∀ b, Fin (m b) → C} (hmn : ∀ b, m b = n b) (hε : ∀ b i, δ b i = ε b (i.cast (hmn b)))
  (w : ∀ b i, Y b i ≅ F.obj (X b (i.cast (hmn b))))

/-- The isomorphism of the products for corresponding bases. -/
abbrev baseTensorIso (b top : Bool) :
    baseTensor δ Y b top ≅ F.obj (baseTensor ε X b top) :=
  signedTensorIso F (hmn b) (fun i => congrArg (· != top) (hε b i)) (w b)

theorem baseTensorIso_soleBase {b : Bool} (h : n b = 1 ∧ ∀ i, ε b i = b)
    (h' : m b = 1 ∧ ∀ i, δ b i = b) (top : Bool) :
    (soleBase h' top).hom ≫ (signedIso F (w b ⟨0, h'.1 ▸ Nat.one_pos⟩) rfl).hom =
      (baseTensorIso F hmn hε w b top).hom ≫ F.map (soleBase h top).hom :=
  (signedTensorIso_soleSigned F h'.1 h.1 (hmn b) _ _ _ (w b)).symm

/-- Turning a coupon is compatible with isomorphisms of the colours. -/
theorem turnHom_natural {f : baseTensor ε X false false ⟶ baseTensor ε X true true}
    {g : baseTensor δ Y false false ⟶ baseTensor δ Y true true}
    (H : g ≫ (baseTensorIso F hmn hε w true true).hom =
      (baseTensorIso F hmn hε w false false).hom ≫ F.map f) :
    ∀ (b : Bool) (h : b = true → ∀ t, n t = 1 ∧ ∀ i, ε t i = t)
      (h' : b = true → ∀ t, m t = 1 ∧ ∀ i, δ t i = t),
    turnHom g b h' ≫ (baseTensorIso F hmn hε w (b ^^ true) true).hom =
      (baseTensorIso F hmn hε w (b ^^ false) false).hom ≫ F.map (turnHom f b h)
  | false, _, _ => H
  | true, h, h' => by
    have e (b top : Bool) := baseTensorIso_soleBase F hmn hε w (h rfl b) (h' rfl b) top
    refine square_comp (e true false)
      (square_comp (mate_natural F _ _ ?_) (square_inv (e false true)))
    exact square_comp (square_inv (e false false)) (square_comp H (e true true))

omit F in
/-- A turned coupon that carries an isomorphism of the colours carries its inverse. -/
theorem turnHom_iso (h : n false = n true)
    (hε : ∀ i, (ε false i != false) = (ε true (i.cast h) != true))
    (f : ∀ i, X false i ≅ X true (i.cast h)) (hb : true = true → ∀ t, n t = 1 ∧ ∀ i, ε t i = t)
    (hε' : ∀ i, (ε true i != false) = (ε false (i.cast h.symm) != true)) :
    turnHom (signedTensorIso (𝟭 C) h hε f).hom true hb =
      (signedTensorIso (𝟭 C) h.symm hε' fun i => (f (i.cast h.symm)).symm).hom := by
  have h₁ : (signedTensorIso (𝟭 C) h hε f).hom ≫ (soleBase (hb rfl true) true).hom =
      (soleBase (hb rfl false) false).hom ≫ _ :=
    signedTensorIso_soleSigned (𝟭 C) (e := false) (hb rfl false).1 (hb rfl true).1 h hε
      (fun i => by rw [(hb rfl false).2]; rfl) (fun i => by rw [(hb rfl true).2]; rfl) f
  have h₂ : (signedTensorIso (𝟭 C) h.symm hε' fun i => (f (i.cast h.symm)).symm).hom ≫
      (soleBase (hb rfl false) true).hom = (soleBase (hb rfl true) false).hom ≫ _ :=
    signedTensorIso_soleSigned (𝟭 C) (e := true) (hb rfl true).1 (hb rfl false).1 h.symm hε'
      (fun i => by rw [(hb rfl true).2]; rfl) (fun i => by rw [(hb rfl false).2]; rfl)
      fun i => (f (i.cast h.symm)).symm
  rw [← Iso.eq_comp_inv, Category.assoc] at h₂
  rw [h₂]
  refine congrArg (_ ≫ · ≫ _) ?_
  exact (congrArg mate ((Iso.inv_comp_eq _).2 h₁)).trans (mate_signedIso _)

/-- Replacing the factors by equal ones. -/
theorem signedTensorIso_eqToHom {m n : ℕ} (h : m = n) {ε' : Fin m → Bool} {ε : Fin n → Bool}
    (hε : ∀ i, ε' i = ε (i.cast h)) {Y Y' : Fin m → C} {X X' : Fin n → C}
    {f : ∀ i, Y i ≅ F.obj (X (i.cast h))} {f' : ∀ i, Y' i ≅ F.obj (X' (i.cast h))}
    (hY : ∀ i, Y i = Y' i) (hX : ∀ i, X i = X' i)
    (hf : ∀ i, (f i).hom ≫ F.map (eqToHom (hX _)) = eqToHom (hY i) ≫ (f' i).hom) :
    (signedTensorIso F h hε f).hom ≫ F.map (eqToHom (congrArg (signedTensor ε) (funext hX))) =
      eqToHom (congrArg (signedTensor ε') (funext hY)) ≫ (signedTensorIso F h hε f').hom := by
  obtain rfl : Y = Y' := funext hY
  obtain rfl : X = X' := funext hX
  obtain rfl : f = f' := funext fun i => Iso.ext (by simpa using hf i)
  simp

end Turn

end FurtherTheorems.GraphHQFT
