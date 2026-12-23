/-
The absorption of an endofunctor next to composites of endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ThroughPassComposite

/-!
# Absorption next to composites

Let `M` be a module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. An
endofunctor `T` of `M` over the endofunctors of `M` is exchanged with `F (H (G - ▷ m))` in two ways,
for each pair of endofunctors `F` and `H`. They are composed from those with `F` and with `H`.

* `FurtherProofs.EmergentFermions.absorbSplit_compOver`: the composite.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E] {F : D ⥤ᵖ E}
  {z z' : E} {a a' : D}

/-- A square reads as the square with an end replaced. -/
theorem readsOver_changeEnd {e : z ⟶ F.obj a} {e' e₂' : z' ⟶ F.obj a'} {u : z ⟶ z'} {p : a ⟶ a'}
    (n : u ≫ e' ≅ e ≫ F.map p) (j : e' ≅ e₂') :
    ReadsOver F n (Iso.refl _) (Iso.refl _) (Iso.refl _) j (whiskerLeftIso u j.symm ≪≫ n) := by
  have e : F.map₂Iso (Iso.refl p) = Iso.refl _ := Iso.ext (F.map₂_id p)
  unfold ReadsOver
  rw [e]
  simp [Reads, readComp]

/-- The image of an identity is left out. -/
theorem core_comp_map₂_id {b b' : D} {o : E} {f : b ⟶ b'} {g : F.obj b' ⟶ o} {c : F.obj b ⟶ o}
    (t : c ≅ F.map f ≫ g) :
    (t ≪≫ whiskerRightIso (F.map₂Iso (Iso.refl f)) g).hom = t.hom := by
  have e : F.map₂Iso (Iso.refl f) = Iso.refl _ := Iso.ext (F.map₂_id f)
  rw [e]
  simp

/-- Squares may be replaced by equal ones. -/
theorem overCell_congr {e : z ⟶ F.obj a} {e' : z' ⟶ F.obj a'} {u v : z ⟶ z'} {p q : a ⟶ a'}
    {n n' : u ≫ e' ≅ e ≫ F.map p} {l l' : v ≫ e' ≅ e ≫ F.map q} {t : u ⟶ v} {s : p ⟶ q}
    (h : F.OverCell n l t s) (hn : n = n') (hl : l = l') : F.OverCell n' l' t s :=
  hn ▸ hl ▸ h

/-- A square reads, along isomorphisms of its sides, as the inverse of its conjugate. -/
theorem readsOver_conjSymm {e : z ⟶ F.obj a} {e' e₂' : z' ⟶ F.obj a'} {u u₀ : z ⟶ z'}
    {p p₀ : a ⟶ a'} (n : u ≫ e' ≅ e ≫ F.map p) (eu : u ≅ u₀) (ep : p ≅ p₀) (j : e' ≅ e₂') :
    ReadsOver F n eu ep (Iso.refl _) j
      (whiskerLeftIso e (F.map₂Iso ep.symm) ≪≫ n.symm ≪≫ readComp eu j).symm := by
  simp only [ReadsOver, Reads, readComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, id_whiskerRight, Category.id_comp,
    Category.assoc]
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)
  (T : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (n : M) (F H : LinearModuleEnd k A)
  (m : M)

/-- The exchange square reads as the inverse of the splitting. -/
theorem readsOver_absorbSplit :
    ReadsOver T.toPseudofunctor (exchangeSquare T (throughPass hG F m) n)
      (ρ_ (F.1.χApp (G.obj (T.obj n)) m)) (ρ_ (F.1.χApp (G.obj n) m)) (Iso.refl _)
      (exchangeSplit T F (through hG m) n) (absorbSplit hG T n F m).symm :=
  readsOver_conjSymm (F := T.toPseudofunctor) _ _ _ _

/-- The exchange with a composite, split after the images of the exchange with `G - ▷ m`. -/
def splitBoth (x : M) :
    F.1.map (H.1.map (T.χApp (through hG m) x)) ≫
        T.χApp ((OppEnd.monoidal k A).tensorObj F H) ((through hG m).1.obj x) ≅
      F.1.map (H.1.map (T.χApp (through hG m) x) ≫ T.χApp H ((through hG m).1.obj x)) ≫
        T.χApp F (H.1.obj ((through hG m).1.obj x)) :=
  whiskerLeftIso _ (exchangeSplit T F H ((through hG m).1.obj x)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (F.1.mapComp _ _).symm _

/-- **The exchange with a composite of two endofunctors is composed from those with the
endofunctors.** -/
theorem absorbSplit_compOver :
    whiskerLeftIso _ (splitBoth hG T F H m n).symm ≪≫
        (absorbSplit hG T n ((OppEnd.monoidal k A).tensorObj F H) m).symm =
      T.toPseudofunctor.compOver (absorbSplit hG T n F (H.1.obj m)).symm
        (exchangeImage T F (absorbSplit hG T n H m).symm) := by
  have h := overCell_congr (F := T.toPseudofunctor)
    (exchangeSquare_map₂ T (throughPassComp hG F H m).hom n)
    (exchangeSquare_comp T (throughPass hG ((OppEnd.monoidal k A).tensorObj F H) m)
      ((OppEnd.monoidal k A).assocApp F H (through hG m)) n)
    (exchangeSquare_comp T (throughPass hG F (H.1.obj m))
      ((OppEnd.monoidal k A).tensorHom (𝟙 F) (throughPass hG H m)) n)
  have h₁ : ReadsOver T.toPseudofunctor
      (exchangeSquare T (throughPass hG ((OppEnd.monoidal k A).tensorObj F H) m) n)
      (ρ_ (((OppEnd.monoidal k A).tensorObj F H).1.χApp (G.obj (T.obj n)) m))
      (ρ_ (((OppEnd.monoidal k A).tensorObj F H).1.χApp (G.obj n) m)) (Iso.refl _)
      (exchangeSplitLeft T F H (through hG m) n) _ :=
    ((readsOver_absorbSplit hG T n ((OppEnd.monoidal k A).tensorObj F H) m).trans
      (F := T.toPseudofunctor) (readsOver_changeEnd (F := T.toPseudofunctor) _
        (splitBoth hG T F H m n))).congr (F := T.toPseudofunctor) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _) rfl
  have h₂ := h₁.compOver (F := T.toPseudofunctor)
    (readsOver_exchangeSquare_assoc T F H (through hG m) n)
  have h₃ := readsOver_absorbSplit hG T n F (H.1.obj m)
  have h₄ := (readsOver_exchangeSquare_left T F (throughPass hG H m) n).trans
    (F := T.toPseudofunctor) (readsOver_exchangeImage T F (readsOver_absorbSplit hG T n H m))
  have h₅ := h₃.compOver (F := T.toPseudofunctor) (h₄.congr (F := T.toPseudofunctor)
    (L' := exchangeSplit T F (through hG (H.1.obj m)) n)
    (R' := exchangeSplitRight T F H (through hG m) n) rfl rfl
      (core_comp_map₂_id (F := F.1.toPseudofunctor) _) rfl)
  have h₆ := h₂.overCell (F := T.toPseudofunctor) h₅ h (reads_throughPassComp hG F H m (T.obj n))
    (reads_throughPassComp hG F H m n)
  exact eq_of_overCell (((OverCell.rightUnitor_inv (F := T.toPseudofunctor) _).comp h₆).of_eq
    (Iso.inv_hom_id _) (congrArg T.map₂ (Iso.inv_hom_id _)))

end FurtherProofs.EmergentFermions

end
