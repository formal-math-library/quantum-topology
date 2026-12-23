/-
The unit equation of a module 2-functor at a tensor product.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitCells.Squares
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Unit

/-!
# The unit equation at a tensor product

A module 2-functor satisfies the unit equation at `(a, m)` if the middle triangles of the actions
lie over one another along its cells. With the associativity equation at `(a, b, I, m)`, the unit
equation at `(b, m)` gives that at `(a ⊗ b, m)`.

* `FurtherProofs.EmergentFermions.AssocNatural`: the naturality of associativity cells.
* `FurtherProofs.EmergentFermions.UnitAt`: the unit equation at one pair.
* `FurtherProofs.EmergentFermions.overCell_pentagonator`: the associativity equation.
* `FurtherProofs.EmergentFermions.UnitAt.tensor`: the unit equation at a tensor product.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open ModuleTwoFunctorData ActionData Pseudofunctor

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The associativity equation of a module 2-functor as a commuting pair of 2-morphisms between the
legs of pasted squares. -/
theorem core_legsComm_of_assoc {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ p₁ p₂ p₃ p₄ p₅ : B}
    {u₁ : o₁ ⟶ o₂} {u₂ : o₂ ⟶ o₃} {u₀ : o₁ ⟶ o₄} {u₃ : o₄ ⟶ o₅} {u₄ : o₅ ⟶ o₃}
    {v₁ : p₁ ⟶ p₂} {v₂ : p₂ ⟶ p₃} {v₀ v₀' : p₁ ⟶ p₄} {v₃ : p₄ ⟶ p₅} {v₄ : p₅ ⟶ p₃}
    {y : p₁ ⟶ o₁} {w₁ : p₂ ⟶ o₆} {w₂ : o₆ ⟶ o₂} {q₃ : p₃ ⟶ o₈} {q₂ : o₈ ⟶ o₇} {q₁ : o₇ ⟶ o₃}
    {k' : p₄ ⟶ o₄} {g₂' : p₅ ⟶ o₉} {g₁' : o₉ ⟶ o₅} {i : o₉ ⟶ o₇} {j : o₆ ⟶ o₈}
    {Q : p₃ ⟶ o₇}
    (Z₁ : v₁ ≫ w₁ ≫ w₂ ≅ y ≫ u₁) (Z₂ : j ≫ q₂ ≫ q₁ ≅ w₂ ≫ u₂) (N' : v₂ ≫ q₃ ≅ w₁ ≫ j)
    (Zχ₀ : v₀' ≫ k' ≅ y ≫ u₀) (ι₀ : v₀' ≅ v₀) (Z₃ : v₃ ≫ g₂' ≫ g₁' ≅ k' ≫ u₃)
    (Zχ₄ : i ≫ q₁ ≅ g₁' ≫ u₄) (P' : v₄ ≫ Q ≅ g₂' ≫ i) (f : q₃ ≫ q₂ ≅ Q)
    (σ : u₀ ≫ u₃ ≫ u₄ ⟶ u₁ ≫ u₂) (τ : v₀ ≫ v₃ ≫ v₄ ⟶ v₁ ≫ v₂)
    (h : 𝟙 (y ≫ u₀ ≫ u₃ ≫ u₄) ⊗≫ (Zχ₀.inv ≫ ι₀.hom ▷ k') ▷ (u₃ ≫ u₄) ⊗≫
        v₀ ◁ Z₃.inv ▷ u₄ ⊗≫ (v₀ ≫ v₃ ≫ g₂') ◁ Zχ₄.inv ⊗≫
        (v₀ ≫ v₃) ◁ (P'.inv ≫ v₄ ◁ f.inv) ▷ q₁ ⊗≫
        τ ▷ (q₃ ≫ q₂ ≫ q₁) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ q₃ ≫ q₂ ≫ q₁) =
      𝟙 _ ⊗≫ y ◁ σ ⊗≫ Z₁.inv ▷ u₂ ⊗≫ (v₁ ≫ w₁) ◁ Z₂.inv ⊗≫
        v₁ ◁ N'.inv ▷ (q₂ ≫ q₁) ⊗≫ 𝟙 _) :
    LegsComm
      (sqVPaste (whiskerRightIso ι₀.symm k' ≪≫ Zχ₀) (sqVPaste Z₃ (pasteNat P' Zχ₄)))
      (sqVPaste Z₁ (whiskerLeftIso v₂ (whiskerRightIso f.symm q₁ ≪≫ α_ _ _ _) ≪≫
        pasteNat N' Z₂)) τ σ := by
  let L := sqVPaste (whiskerRightIso ι₀.symm k' ≪≫ Zχ₀) (sqVPaste Z₃ (pasteNat P' Zχ₄))
  let R := sqVPaste Z₁ (whiskerLeftIso v₂ (whiskerRightIso f.symm q₁ ≪≫ α_ _ _ _) ≪≫
    pasteNat N' Z₂)
  have e : L.inv ≫ τ ▷ (Q ≫ q₁) = y ◁ σ ≫ R.inv := by
    calc
      _ = 𝟙 _ ⊗≫ (Zχ₀.inv ≫ ι₀.hom ▷ k') ▷ (u₃ ≫ u₄) ⊗≫
          v₀ ◁ Z₃.inv ▷ u₄ ⊗≫ (v₀ ≫ v₃ ≫ g₂') ◁ Zχ₄.inv ⊗≫
          (v₀ ≫ v₃) ◁ P'.inv ▷ q₁ ⊗≫ (τ ▷ Q ≫ (v₁ ≫ v₂) ◁ (f.inv ≫ f.hom)) ▷ q₁ ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        simp only [L, sqVPaste, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
          whiskerLeftIso_inv]
        bicategory
      _ = (𝟙 (y ≫ u₀ ≫ u₃ ≫ u₄) ⊗≫ (Zχ₀.inv ≫ ι₀.hom ▷ k') ▷ (u₃ ≫ u₄) ⊗≫
        v₀ ◁ Z₃.inv ▷ u₄ ⊗≫ (v₀ ≫ v₃ ≫ g₂') ◁ Zχ₄.inv ⊗≫
        (v₀ ≫ v₃) ◁ (P'.inv ≫ v₄ ◁ f.inv) ▷ q₁ ⊗≫
        τ ▷ (q₃ ≫ q₂ ≫ q₁) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ q₃ ≫ q₂ ≫ q₁)) ⊗≫ (v₁ ≫ v₂) ◁ f.hom ▷ q₁ := by
        rw [whiskerLeft_comp, ← Category.assoc (τ ▷ Q), ← whisker_exchange]
        bicategory
      _ = _ := by
        rw [h]
        simp only [R, sqVPaste, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
          whiskerLeftIso_inv]
        bicategory
  change τ ▷ (Q ≫ q₁) ≫ R.hom = L.hom ≫ y ◁ σ
  rw [← cancel_epi L.inv, reassoc_of% e]
  simp

/-- A unit prism, solved for one of its triangles. -/
theorem core_prism_solve {o p q r s t w : B} {l : o ⟶ p} {u : p ⟶ q}
    {k : q ⟶ r} {l' : p ⟶ s} {v : s ⟶ r} {a₁ : o ⟶ t} {a₂ : t ⟶ w} {a₃ : w ⟶ s} {f : w ⟶ r}
    {g : t ⟶ q} {h : o ⟶ q} (N : u ≫ k ≅ l' ≫ v) (π : a₁ ≫ a₂ ≫ a₃ ≅ l ≫ l') (e : a₃ ≫ v ≅ f)
    (n : g ≫ k ≅ a₂ ≫ f) (σ : a₁ ≫ g ≅ h) (μ : h ≅ l ≫ u)
    (hp : (a₁ ≫ a₂) ◁ e.inv ⊗≫ π.hom ▷ v = 𝟙 _ ⊗≫ a₁ ◁ n.inv ⊗≫ σ.hom ▷ k ⊗≫ μ.hom ▷ k ⊗≫
      l ◁ N.hom ⊗≫ 𝟙 _) :
    (α_ l u k).hom ≫ l ◁ N.hom ≫ (α_ l l' v).inv ≫ π.inv ▷ v ≫ (α_ a₁ (a₂ ≫ a₃) v).hom ≫
      a₁ ◁ (α_ a₂ a₃ v).hom ≫ a₁ ◁ a₂ ◁ e.hom ≫ a₁ ◁ n.inv ≫ (α_ a₁ g k).inv ≫ σ.hom ▷ k =
    μ.inv ▷ k := by
  have h' : μ.hom ▷ k ≫ (α_ l u k).hom ≫ l ◁ N.hom = σ.inv ▷ k ≫ (α_ a₁ g k).hom ≫ a₁ ◁ n.hom ≫
      a₁ ◁ a₂ ◁ e.inv ≫ a₁ ◁ (α_ a₂ a₃ v).inv ≫ (α_ a₁ (a₂ ≫ a₃) v).inv ≫ π.hom ▷ v ≫
      (α_ l l' v).hom := by
    rw [← cancel_epi (σ.hom ▷ k), ← cancel_epi (a₁ ◁ n.inv ≫ (α_ a₁ g k).inv),
      ← cancel_mono (α_ l l' v).inv]
    simpa [bicategoricalComp] using hp.symm
  rw [← cancel_epi (μ.hom ▷ k), reassoc_of% h']
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The right unit equation of an action, solved for the cell at a tensor product. -/
theorem mu_tensor (a b : C) (m : M) :
    (α_ (A.assocApp (MC.tensorObj a b) MC.tensorUnit.unit m) _ _).hom ≫
      _ ◁ (A.assocIdNat a b (A.unitApp m)).hom ≫ (α_ _ _ _).inv ≫
      (A.pentagonator a b MC.tensorUnit.unit m).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ A.mergeMap a (A.mu b m).inv ≫
      _ ◁ (A.assocNat (𝟙 a) (MC.tensorUnit.rApp b) (𝟙 m)).inv ≫ (α_ _ _ _).inv ≫
      (A.actComp _ _ (𝟙 m) (𝟙 m) ≪≫
        A.actHomIso (MC.twoUnitors.rightApp a b) (λ_ (𝟙 m))).hom ▷ A.assocApp a b m =
    (A.mu (MC.tensorObj a b) m).inv ▷ A.assocApp a b m :=
  core_prism_solve (A.assocIdNat a b (A.unitApp m))
    (A.pentagonator a b MC.tensorUnit.unit m)
    (A.actComp (𝟙 a) (𝟙 a) (A.assocApp b MC.tensorUnit.unit m)
      (A.actHom (𝟙 b) (A.unitApp m)) ≪≫ A.actHomIso (λ_ (𝟙 a)) (A.mu b m).symm)
    (A.assocNat (𝟙 a) (MC.tensorUnit.rApp b) (𝟙 m))
    (A.actComp (MC.assocApp a b MC.tensorUnit.unit)
        (MC.tensorHom (𝟙 a) (MC.tensorUnit.rApp b)) (𝟙 m) (𝟙 m) ≪≫
      A.actHomIso (MC.twoUnitors.rightApp a b) (λ_ (𝟙 m))) (A.mu (MC.tensorObj a b) m)
    (A.unitPrism₃ a b m)

variable {F : ModuleTwoFunctorData A B}

/-- The squares at two 1-morphisms and an identity paste. -/
theorem overCell_idSquare {c c' c'' : C} {f : c ⟶ c'} {g : c' ⟶ c''} {h : c ⟶ c''} (ζ : f ≫ g ≅ h)
    (m : M) :
    F.OverCell (F.compOver (idSquare F f m) (idSquare F g m))
      (idSquare F h m) (B.actComp f g (𝟙 _) (𝟙 _) ≪≫ B.actHomIso ζ (λ_ (𝟙 _))).hom
      (A.actComp f g (𝟙 _) (𝟙 _) ≪≫ A.actHomIso ζ (λ_ (𝟙 _))).hom := by
  have e₂ := congrArg (· ≫ (F.mapId m).hom) (mapId_inv_whisker_mapComp F.toPseudofunctor m)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at e₂
  have hh := ((overCell_idSquare_χNat F f m).whiskerRight (idSquare F g m)).comp
    (((overCell_idSquare_χNat F g m).whiskerLeft (F.χNat f (𝟙 m))).comp
      ((overCell_χNat_mergeAct F ζ.hom (λ_ (𝟙 m)).hom).comp
        (OverCell.inv (t := (B.actHomIso (Iso.refl h) (F.mapId m)).symm) (s := Iso.refl _)
          (overCell_idSquare_χNat F h m))))
  have e := map₂_mergeAct B.toActionData (𝟙 f) (F.mapId m).inv (𝟙 g) (F.mapId m).inv ζ.hom
    ((F.mapComp (𝟙 m) (𝟙 m)).inv ≫ F.map₂ (λ_ (𝟙 m)).hom)
  have e' := mergeAct_map₂ B.toActionData ((𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ ζ.hom)
    (((F.mapId m).inv ▷ 𝟙 _ ≫ F.map (𝟙 m) ◁ (F.mapId m).inv) ≫
      (F.mapComp (𝟙 m) (𝟙 m)).inv ≫ F.map₂ (λ_ (𝟙 m)).hom) (𝟙 h) (F.mapId m).hom
  rw [← e] at e'
  simp only [Category.assoc, e₂] at e'
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp] at e'
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp] at hh
  exact hh.of_eq e' (congrArg F.map₂ (Category.comp_id _))

section Act

variable {n n₁ n' : N} {m m₁ m' : M} {x : n ⟶ F.obj m} {x₁ : n₁ ⟶ F.obj m₁} {x' : n' ⟶ F.obj m'}

/-- The action on a square over a composite. -/
theorem overCell_actOver_mergeMap {p : n ⟶ n₁} {q : n₁ ⟶ n'} {r : n ⟶ n'} {y : m ⟶ m₁}
    {z : m₁ ⟶ m'} {w : m ⟶ m'} (a : C) {P : p ≫ x₁ ≅ x ≫ F.map y} {Q : q ≫ x' ≅ x₁ ≫ F.map z}
    {R : r ≫ x' ≅ x ≫ F.map w} {s : p ≫ q ⟶ r} {t : y ≫ z ⟶ w}
    (h : F.OverCell (F.compOver P Q) R s t) :
    F.OverCell (F.compOver (actOver F (𝟙 a) P) (actOver F (𝟙 a) Q))
      (actOver F (𝟙 a) R) (B.mergeMap a s) (A.mergeMap a t) := by
  have e : (idNat (𝟙 a)).symm = idNat (𝟙 a) := by rw [idNat_id_eq_refl]; rfl
  have h₁ := B.legsComm_actNat_sqVPaste (𝟙 a) (overCell_of_compOver_iff.1 h)
  rw [e] at h₁
  have h₂ := pasteNat_natural h₁
    (overCell_of_compOver_iff.1 (overCell_χNat_mergeAct F (λ_ (𝟙 a)).hom t))
  rw [pasteNat_sqVPaste] at h₂
  exact overCell_of_compOver_iff.2 h₂

/-- The action on a cell over a cell. -/
theorem overCell_actOver_map₂ (a : C) {q₁ q₂ : n ⟶ n'} {y₁ y₂ : m ⟶ m'}
    {Q : q₁ ≫ x' ≅ x ≫ F.map y₁} {Q' : q₂ ≫ x' ≅ x ≫ F.map y₂} {s : q₁ ⟶ q₂} {t : y₁ ⟶ y₂}
    (h : F.OverCell Q Q' s t) :
    F.OverCell (actOver F (𝟙 a) Q) (actOver F (𝟙 a) Q')
      (B.act.map₂ (f := 𝟙 a ×ₘ q₁) (g := 𝟙 a ×ₘ q₂) (𝟙 (𝟙 a) ×ₘ s))
      (A.act.map₂ (f := 𝟙 a ×ₘ y₁) (g := 𝟙 a ×ₘ y₂) (𝟙 (𝟙 a) ×ₘ t)) := by
  have h₁ := (B.actBy a).mapSquare_legsComm h
  rw [B.actBy_mapSquare, B.actBy_mapSquare] at h₁
  exact pasteNat_natural h₁ (F.χ.naturality_naturality
    (f := 𝟙 a ×ₘ y₁) (g := 𝟙 a ×ₘ y₂) (𝟙 (𝟙 a) ×ₘ t))

end Act

variable (ω : ∀ a b m, F.AssocCell a b m)

/-- The associativity cells are natural: the associativity squares lie over one another. -/
def AssocNatural : Prop :=
  ∀ {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m'),
    F.OverCell (F.compOver (F.χNat (MC.tensorHom f g) x) (ω a' b' m').symm)
      (F.compOver (ω a b m).symm (actOver F f (F.χNat g x)))
      (B.assocNat f g (F.map x)).hom (A.assocNat f g x).hom

/-- The unit equation at one pair. -/
def UnitAt {m : M} (γ : F.UnitCell m) (a : C) : Prop :=
  F.OverCell (F.compOver (ω a MC.tensorUnit.unit m).symm (actTriangle F a γ))
    (idSquare F (MC.tensorUnit.rApp a) m) (B.mu a (F.obj m)).inv (A.mu a m).inv

variable {ω} {n : N} {m m' : M} {x : n ⟶ F.obj m}

/-- The associativity squares at identities lie over one another. -/
theorem overCell_assocNat_id (hn : AssocNatural ω) (a : C) {b b' : C} (g : b ⟶ b') (m : M) :
    F.OverCell
      (F.compOver (idSquare F (MC.tensorHom (𝟙 a) g) m) (ω a b' m).symm)
      (F.compOver (ω a b m).symm (actOver F (𝟙 a) (idSquare F g m)))
      (B.assocNat (𝟙 a) g (𝟙 (F.obj m))).hom (A.assocNat (𝟙 a) g (𝟙 m)).hom := by
  have h₁ := overCell_idSquare_χNat F (MC.tensorHom (𝟙 a) g) m
  have h₂ : F.OverCell (F.χNat g (𝟙 m)) (idSquare F g m) _ (𝟙 _) :=
    OverCell.inv (t := (B.actHomIso (Iso.refl g) (F.mapId m)).symm) (s := Iso.refl _)
      (overCell_idSquare_χNat F g m)
  have e := (h₁.whiskerRight (ω a b' m).symm).comp
    ((hn (𝟙 a) g (𝟙 m)).comp ((overCell_actOver_map₂ a h₂).whiskerLeft (ω a b m).symm))
  refine e.of_eq ((whiskerRightIso (B.actHomIso (Iso.refl (MC.tensorHom (𝟙 a) g)) (F.mapId m))
    (B.assocApp a b' (F.obj m))).inv_comp_eq.2
      (assocNat_natural B.toActionData (𝟙 a) g (F.mapId m).hom).symm) (congrArg F.map₂ ?_)
  change 𝟙 (A.actHom (MC.tensorHom (𝟙 a) g) (𝟙 m)) ▷ A.assocApp a b' m ≫
    (A.assocNat (𝟙 a) g (𝟙 m)).hom ≫ A.assocApp a b m ◁ A.act.map₂ (𝟙 (𝟙 a ×ₘ A.actHom g (𝟙 m))) =
      (A.assocNat (𝟙 a) g (𝟙 m)).hom
  rw [A.act.map₂_id]
  simp

variable (ω) in
/-- The associativity square over a 1-morphism. -/
def assocOver (a b : C) {n : N} {m : M} (x : n ⟶ F.obj m) :
    B.assocApp a b n ≫ B.actHom (𝟙 a) (B.actHom (𝟙 b) x ≫ F.χApp b m) ≫ F.χApp a (A.actObj b m) ≅
      (B.actHom (𝟙 (MC.tensorObj a b)) x ≫ F.χApp (MC.tensorObj a b) m) ≫
        F.map (A.assocApp a b m) :=
  whiskerLeftIso _ (whiskerRightIso (B.mergeRight a _ _).symm _ ≪≫ α_ _ _ _) ≪≫
    pasteNat (B.assocIdNat a b x).symm (ω a b m).symm

/-- The pentagonators lie over one another. -/
theorem overCell_pentagonator (ha : F.AssocAxiom ω) (a b c : C) (m : M) :
    F.OverCell
      (F.compOver (idSquare F (MC.assocApp a b c) m)
        (F.compOver (ω a (MC.tensorObj b c) m).symm (actOver F (𝟙 a) (ω b c m).symm)))
      (F.compOver (ω (MC.tensorObj a b) c m).symm (assocOver ω a b (F.χApp c m)))
      (B.pentagonator a b c (F.obj m)).hom (A.pentagonator a b c m).hom := by
  refine overCell_compOver₃_iff.2 (core_legsComm_of_assoc _ _ _ _ _ _ _ _ _ _ _ ?_)
  have hE : (B.actNat (idNat (𝟙 a)) (ω b c m).symm).inv ≫
      B.actHom (𝟙 a) (B.assocApp b c (F.obj m)) ◁ (B.mergeRight a _ _).inv =
      (B.actIso3 (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))) (ω b c m).symm).inv := by
    rw [← B.actBy_mapSquare, ← B.actBy_mapComp]
    exact congrArg Iso.inv (Iso.ext (B.actBy_mapSquare_merge a (ω b c m).symm) :
      whiskerLeftIso _ ((B.actBy a).mapComp _ _).symm ≪≫ (B.actBy a).mapSquare _ = _)
  simp only [actIso3, Iso.trans_inv, Category.assoc, whiskerLeftIso_inv] at hE
  rw [hE]
  exact ha a b c m

/-- The associativity squares at a 1-morphism of the module lie over one another. -/
theorem overCell_assocIdNat (hn : AssocNatural ω) (a b : C) (y : m ⟶ m') :
    F.OverCell
      (F.compOver (F.χNat (𝟙 (MC.tensorObj a b)) y) (ω a b m').symm)
      (F.compOver (ω a b m).symm (actOver F (𝟙 a) (F.χNat (𝟙 b) y)))
      (B.assocIdNat a b (F.map y)).hom (A.assocIdNat a b y).hom := by
  have h₁ : F.OverCell (F.χNat (𝟙 (MC.tensorObj a b)) y)
      (F.χNat (MC.tensorHom (𝟙 a) (𝟙 b)) y)
      (B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.map y))).hom
      (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl y)).hom := by
    have e := F.χ.naturality_naturality
      (show (𝟙 (MC.tensorObj a b) ×ₘ y : (MC.tensorObj a b, m) ⟶ (MC.tensorObj a b, m')) ⟶
        MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ y from (MC.tensorIdIso a b).symm.hom ×ₘ 𝟙 y)
    refine Eq.trans ?_ e
    refine congrArg (fun t => t ▷ _ ≫ _) ?_
    exact congrArg B.act.map₂ (Prod.ext rfl (F.map₂_id y).symm)
  exact (h₁.whiskerRight (ω a b m').symm).comp (hn (𝟙 a) (𝟙 b) y)

/-- The associativity squares at a triangle lie over one another. -/
theorem overCell_assocIdNat_actTriangle (hn : AssocNatural ω) (a b : C) {w : m ⟶ m'}
    {q : n ⟶ F.obj m'} (t : q ≅ x ≫ F.map w) :
    F.OverCell
      (F.compOver (actTriangle F (MC.tensorObj a b) t) (ω a b m').symm)
      (F.compOver (assocOver ω a b x) (actOver F (𝟙 a) (actTriangle F b t)))
      (B.assocIdNat a b q).hom (A.assocIdNat a b w).hom := by
  have h := legsComm_trianglePaste
    (t := B.actComp (𝟙 (MC.tensorObj a b)) (𝟙 _) x (F.map w) ≪≫ B.actHomIso (λ_ (𝟙 _)) t.symm)
    (t' := B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) x) (B.actHom (𝟙 b) (F.map w)) ≪≫
      B.actHomIso (λ_ (𝟙 a)) (B.actComp (𝟙 b) (𝟙 b) x (F.map w) ≪≫ B.actHomIso (λ_ (𝟙 b)) t.symm))
    (s := B.assocIdNat a b q) (B.legsComm_assocIdNat_sqVPaste a b t.inv)
    (overCell_compOver_compOver_iff.1 (overCell_assocIdNat hn a b w))
  refine overCell_compOver_compOver_iff.2 ?_
  have e : actOver F (𝟙 a) (actTriangle F b t) = trianglePaste
    (B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) x) (B.actHom (𝟙 b) (F.map w)) ≪≫
      B.actHomIso (λ_ (𝟙 a)) (B.actComp (𝟙 b) (𝟙 b) x (F.map w) ≪≫
        B.actHomIso (λ_ (𝟙 b)) t.symm)).symm (actOver F (𝟙 a) (F.χNat (𝟙 b) w)) ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (B.mergeRight a _ _) _) _ := by
    let tb := B.actComp (𝟙 b) (𝟙 b) x (F.map w) ≪≫ B.actHomIso (λ_ (𝟙 b)) t.symm
    have e₁ : (B.actBy a).map₂Iso tb.symm ≪≫ (B.actBy a).mapComp _ _ =
        (B.actComp (𝟙 a) (𝟙 a) _ _ ≪≫ B.actHomIso (λ_ (𝟙 a)) tb).symm :=
      Iso.ext_inv (B.actBy_triangle_inv a tb.symm)
    refine (congrArg (fun n => pasteNat n (F.χNat (𝟙 a) (A.actHom (𝟙 b) w))) ?_).trans
      (pasteNat_trianglePaste (B.actComp (𝟙 a) (𝟙 a) _ _ ≪≫ B.actHomIso (λ_ (𝟙 a)) tb).symm
        (B.actNat (idNat (𝟙 a)) (F.χNat (𝟙 b) w)) (B.mergeRight a (B.actHom (𝟙 b) x) (F.χApp b m))
        (F.χNat (𝟙 a) (A.actHom (𝟙 b) w)))
    rw [← e₁, ← B.actBy_mapSquare, ← B.actBy_mapSquare, ← B.actBy_mapComp]
    exact mapSquare_trianglePaste (B.actBy a) tb.symm (F.χNat (𝟙 b) w)
  rw [e]
  unfold assocOver
  erw [sqVPaste_conj]
  exact h

/-- **The unit equation at a tensor product** follows from that at its second factor. -/
theorem UnitAt.tensor (hn : AssocNatural ω) (ha : F.AssocAxiom ω) {γ : F.UnitCell m} {b : C}
    (h : UnitAt ω γ b) (a : C) : UnitAt ω γ (MC.tensorObj a b) := by
  have h₁ := OverCell.associator_hom (ω (MC.tensorObj a b) MC.tensorUnit.unit m).symm
    (actTriangle F (MC.tensorObj a b) γ) (ω a b m).symm
  have h₂ := (overCell_assocIdNat_actTriangle hn a b γ).whiskerLeft
    (ω (MC.tensorObj a b) MC.tensorUnit.unit m).symm
  have h₃ := OverCell.associator_inv (ω (MC.tensorObj a b) MC.tensorUnit.unit m).symm
    (assocOver ω a b (F.χApp MC.tensorUnit.unit m)) (actOver F (𝟙 a) (actTriangle F b γ))
  have h₄ := (OverCell.inv (overCell_pentagonator ha a b MC.tensorUnit.unit m)).whiskerRight
    (actOver F (𝟙 a) (actTriangle F b γ))
  have h₅ := OverCell.associator_hom (idSquare F (MC.assocApp a b MC.tensorUnit.unit) m)
    (F.compOver (ω a (MC.tensorObj b MC.tensorUnit.unit) m).symm
      (actOver F (𝟙 a) (ω b MC.tensorUnit.unit m).symm)) (actOver F (𝟙 a) (actTriangle F b γ))
  have h₆ := (OverCell.associator_hom (ω a (MC.tensorObj b MC.tensorUnit.unit) m).symm
    (actOver F (𝟙 a) (ω b MC.tensorUnit.unit m).symm)
    (actOver F (𝟙 a) (actTriangle F b γ))).whiskerLeft
      (idSquare F (MC.assocApp a b MC.tensorUnit.unit) m)
  have h₇ := ((overCell_actOver_mergeMap a h).whiskerLeft
    (ω a (MC.tensorObj b MC.tensorUnit.unit) m).symm).whiskerLeft
      (idSquare F (MC.assocApp a b MC.tensorUnit.unit) m)
  have h₈ := (OverCell.inv (overCell_assocNat_id hn a (MC.tensorUnit.rApp b) m)).whiskerLeft
      (idSquare F (MC.assocApp a b MC.tensorUnit.unit) m)
  have h₉ := OverCell.associator_inv (idSquare F (MC.assocApp a b MC.tensorUnit.unit) m)
    (idSquare F (MC.tensorHom (𝟙 a) (MC.tensorUnit.rApp b)) m) (ω a b m).symm
  have h₁₀ := (overCell_idSquare (F := F) (MC.twoUnitors.rightApp a b) m).whiskerRight
    (ω a b m).symm
  have e := h₁.comp (h₂.comp (h₃.comp (h₄.comp (h₅.comp (h₆.comp (h₇.comp (h₈.comp
    (h₉.comp h₁₀))))))))
  refine OverCell.cancel_right ((A.isEquivalence_assocApp a b m).map' F.toPseudofunctor)
    (Q := (ω a b m).symm) ?_
  rw [← mu_tensor, ← mu_tensor]
  exact e

end FurtherProofs.EmergentFermions
