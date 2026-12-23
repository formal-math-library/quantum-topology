/-
Squares with two trivialised sides and splittings with a trivialised factor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CocycleIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Trivialisation

/-!
# Squares with two trivialised sides

Let two opposite sides of a square be isomorphic to identities. Then the square is a unit square
along an isomorphism between the other two sides. If a threefold splitting of a 1-morphism has
trivialised factors, then so does its twofold splitting, and the trivialisations determine it.

* `FurtherProofs.EmergentFermions.acrossIso`: the isomorphism of a square.
* `FurtherProofs.EmergentFermions.core_splitTrivFirst`,
  `FurtherProofs.EmergentFermions.core_splitTrivSecond`: splittings.
-/

universe w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

section Sides

variable {o o' : Q} {u w : o ⟶ o'} {t s : o ⟶ o} {t' s' : o' ⟶ o'} {S : t ≫ w ≅ u ≫ t'}
  {e : t ≅ 𝟙 o} {e' : t' ≅ 𝟙 o'}

/-- The isomorphism along which a square with two trivialised sides is a unit square. -/
def acrossIso (S : t ≫ w ≅ u ≫ t') (e : t ≅ 𝟙 o) (e' : t' ≅ 𝟙 o') : u ≅ w :=
  (ρ_ u).symm ≪≫ whiskerLeftIso u e'.symm ≪≫ S.symm ≪≫ whiskerRightIso e w ≪≫ λ_ w

/-- A square with two trivialised sides is a unit square. -/
theorem isUnitSquare_acrossIso : IsUnitSquare S.inv (acrossIso S e e').hom e e' :=
  core_isUnitSquare_mk S.inv e e'

/-- A square that commutes with a unit square along trivialised 2-morphisms is a unit square. -/
theorem core_isUnitSquare_of_legsComm {T : s ≫ w ≅ u ≫ s'} {κ : u ⟶ w} {f : s ≅ 𝟙 o}
    {f' : s' ≅ 𝟙 o'} {η : t ⟶ s} {θ : t' ⟶ s'} (h : LegsComm S T η θ) (hη : IsTriv η e f)
    (hθ : IsTriv θ e' f') (hT : IsUnitSquare T.inv κ f f') : IsUnitSquare S.inv κ e e' := by
  have h' : S.inv ≫ η ▷ w = u ◁ θ ≫ T.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← show _ = S.hom ≫ u ◁ θ from h, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  unfold IsUnitSquare IsTriv at *
  rw [← hη, ← hθ, comp_whiskerRight, whiskerLeft_comp, Category.assoc, reassoc_of% h', hT,
    Category.assoc]

/-- 2-morphisms that commute with two unit squares commute with the 2-morphisms along which these
are unit squares. -/
theorem core_acrossComm {u₂ w₂ : o ⟶ o'} {T : t ≫ w₂ ≅ u₂ ≫ t'} {κ : u ⟶ w} {κ₂ : u₂ ⟶ w₂}
    {η : u ⟶ u₂} {θ : w ⟶ w₂} (h : SquareComm S T η θ) (hS : IsUnitSquare S.inv κ e e')
    (hT : IsUnitSquare T.inv κ₂ e e') : κ ≫ θ = η ≫ κ₂ := by
  have h' : S.inv ≫ t ◁ θ = η ▷ t' ≫ T.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← show _ = S.hom ≫ η ▷ t' from h, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  unfold IsUnitSquare at *
  refine (cancel_epi (whiskerLeftIso u e' ≪≫ ρ_ u).hom).1 ?_
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← reassoc_of% hS, ← leftUnitor_naturality, ← whisker_exchange_assoc, reassoc_of% h', hT,
    ← whisker_exchange_assoc, rightUnitor_naturality_assoc]

end Sides

/-- An isomorphism as a square between identities is a unit square. -/
theorem core_isUnitSquare_isoSquare {o o' : Q} {f g : o ⟶ o'} (r : f ≅ g) :
    IsUnitSquare (isoSquare r).inv r.inv (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o')) := by
  simp [IsUnitSquare]

/-- The 2-morphism along which a trivialised square is a unit square is trivialised. -/
theorem core_isTriv_across {o : Q} {u w t t' : o ⟶ o} {S : t ≫ w ≅ u ≫ t'} {κ : u ⟶ w}
    {e : t ≅ 𝟙 o} {e' : t' ≅ 𝟙 o} {tu : u ≅ 𝟙 o} {tw : w ≅ 𝟙 o}
    (hS : IsTriv S.hom (trivComp e tw) (trivComp tu e')) (h : IsUnitSquare S.inv κ e e') :
    IsTriv κ tu tw := by
  have h' := IsTriv.inv hS
  unfold IsUnitSquare IsTriv at *
  refine (cancel_epi (whiskerLeftIso u e' ≪≫ ρ_ u).hom).1 ?_
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h' ⊢
  rw [← reassoc_of% h, h', ← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
    rightUnitor_naturality]

section Split

variable {o o' : Q}

/-- **A splitting with a trivialised first factor** is determined by its threefold splitting. -/
theorem core_splitTrivFirst {x xx : o ⟶ o} {f xf l r : o ⟶ o'} {s : xf ≅ x ≫ f} {sx : xx ≅ x ≫ x}
    {s₁ : l ≅ xx ≫ f} {s₂ : r ≅ x ≫ xf} {g : r ⟶ l} {κ : xf ⟶ f} {κx : xx ⟶ x} {κ₁ : l ⟶ xf}
    {κ₂ : r ⟶ xf} {e : x ≅ 𝟙 o} {d : xx ≅ 𝟙 o}
    (hc : g ≫ s₁.hom ≫ sx.hom ▷ f = s₂.hom ≫ x ◁ s.hom ≫ (α_ x x f).inv)
    (h₁ : κ₁ ≫ s.hom = s₁.hom ≫ κx ▷ f) (h₂ : κ₂ ≫ s.hom = s₂.hom ≫ x ◁ κ) (h : g ≫ κ₁ = κ₂)
    (hx : IsTriv κx d e) (hs : IsTriv sx.hom d (trivComp e e)) :
    κ = (s ≪≫ dropFirst e f).hom := by
  have hκ : κx = sx.hom ≫ x ◁ e.hom ≫ (ρ_ x).hom := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, ← rightUnitor_naturality,
      whisker_exchange_assoc, ← unitors_equal, leftUnitor_naturality]
    simpa only [IsTriv, Iso.trans_hom, whiskerRightIso_hom] using hx.trans hs.symm
  have h' : s₂.hom ≫ x ◁ κ = s₂.hom ≫ x ◁ (s ≪≫ dropFirst e f).hom := by
    rw [← h₂, ← h, Category.assoc, h₁, hκ]
    simp only [comp_whiskerRight]
    rw [reassoc_of% hc]
    simp
  exact core_whisker_injective e (Iso.refl (𝟙 o')) (congrArg (· ▷ 𝟙 o') ((cancel_epi s₂.hom).1 h'))

/-- **A splitting with a trivialised second factor** is determined by its threefold splitting. -/
theorem core_splitTrivSecond {y yy : o' ⟶ o'} {f fy l r : o ⟶ o'} {s : fy ≅ f ≫ y} {sy : yy ≅ y ≫ y}
    {s₁ : l ≅ fy ≫ y} {s₂ : r ≅ f ≫ yy} {g : r ≅ l} {κ : fy ⟶ f} {κy : yy ⟶ y} {κ₁ : l ⟶ fy}
    {κ₂ : r ⟶ fy} {e : y ≅ 𝟙 o'} {d : yy ≅ 𝟙 o'}
    (hc : g.hom ≫ s₁.hom ≫ s.hom ▷ y = s₂.hom ≫ f ◁ sy.hom ≫ (α_ f y y).inv)
    (h₁ : κ₁ ≫ s.hom = s₁.hom ≫ κ ▷ y) (h₂ : κ₂ ≫ s.hom = s₂.hom ≫ f ◁ κy) (h : g.hom ≫ κ₁ = κ₂)
    (hy : IsTriv κy d e) (hs : IsTriv sy.hom d (trivComp e e)) :
    κ = (s ≪≫ dropSecond f e).hom := by
  have hκ : κy = sy.hom ≫ e.hom ▷ y ≫ (λ_ y).hom := by
    rw [← cancel_mono e.hom]
    simpa only [IsTriv, Iso.trans_hom, whiskerRightIso_hom, Category.assoc] using hy.trans hs.symm
  have h' : (g ≪≫ s₁).hom ≫ κ ▷ y = (g ≪≫ s₁).hom ≫ (s ≪≫ dropSecond f e).hom ▷ y := by
    rw [Iso.trans_hom, Category.assoc, Category.assoc]
    rw [← h₁, ← Category.assoc, h, h₂, hκ]
    simp only [Iso.trans_hom, comp_whiskerRight]
    rw [reassoc_of% hc]
    simp
  exact core_whiskerRight_injective e ((cancel_epi (g ≪≫ s₁).hom).1 h')

end Split

end FurtherProofs.EmergentFermions

end
