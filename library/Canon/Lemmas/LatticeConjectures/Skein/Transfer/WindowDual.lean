import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Caps
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Rotate

/-!
# The nested cups of a word of points

A word of points stands beside its partners in the opposite order with nested cups between them,
and these are cups of a matched word.

## Main definitions

* `LatticeConjectures.Modular.nestedInsert`: the nested cups of a word round a further word.
* `LatticeConjectures.Skein.pointCupAt`: the cup at a point and its partner.

## Main results

* `LatticeConjectures.Modular.isCups_nestedInsert`: nested cups are cups of a matched word.
-/

universe w v u t

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace LatticeConjectures.Modular

variable {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C] {obj : α → C} {σ : α → α}
  (cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a))

/-- A word and its partners in the opposite order, inserted by nested cups round `acc`, which
ends behind the partners. -/
def nestedInsert : ∀ w acc : List α,
    wordObj obj acc ⟶ wordObj obj w ⊗ wordObj obj ((w.map σ).reverseAux acc)
  | [], _ => (λ_ _).inv
  | a :: w, acc => (λ_ _).inv ≫ cup a ▷ _ ≫ (α_ _ _ _).hom ≫ obj a ◁ nestedInsert w (σ a :: acc) ≫
      (α_ _ _ _).inv

/-- The nested cups of a word are the cups of a matched word in front of `acc`. -/
theorem exists_isCups_nestedInsert : ∀ w acc : List α,
    ∃ (m : List α) (f : 𝟙_ C ⟶ wordObj obj m) (e : w ++ (w.map σ).reverseAux acc = m ++ acc),
      IsCups σ cup m f ∧
        nestedInsert cup w acc ≫ (appendIso obj w ((w.map σ).reverseAux acc)).inv ≫
            eqToHom (congrArg (wordObj obj) e) = prefixWith f acc
  | [], acc => ⟨[], 𝟙 _, rfl, IsCups.nil, by
      rw [prefixWith_nil]
      exact (congrArg ((λ_ _).inv ≫ ·) (Category.comp_id _)).trans (Iso.inv_hom_id _)⟩
  | a :: w, acc => by
    obtain ⟨m, f, e, hf, h⟩ := exists_isCups_nestedInsert w (σ a :: acc)
    have e' : (a :: w) ++ ((a :: w).map σ).reverseAux acc = (a :: (m ++ [σ a])) ++ acc := by
      simpa using e
    refine ⟨a :: (m ++ σ a :: []), archHom σ cup a f (𝟙 _), e', IsCups.arch a hf IsCups.nil, ?_⟩
    have hk : prefixWith f [σ a] ▷ wordObj obj acc ≫ (appendIso obj (m ++ [σ a]) acc).inv ≫
        eqToHom (congrArg (wordObj obj) (List.append_assoc m [σ a] acc)) =
        (appendIso obj [σ a] acc).inv ≫ prefixWith f ([σ a] ++ acc) := by
      rw [← cancel_epi (appendIso obj [σ a] acc).hom, Iso.hom_inv_id_assoc,
        ← Category.assoc, ← prefixWith_append f [σ a] acc]
      simp
    have hm : eqToHom (congrArg (wordObj obj) e') =
        obj a ◁ (eqToHom (congrArg (wordObj obj) e) ≫
          eqToHom (congrArg (wordObj obj) (List.append_assoc m [σ a] acc).symm)) := by
      rw [eqToHom_trans,
        whiskerLeft_wordObj_eqToHom a (e.trans (List.append_assoc m [σ a] acc).symm)]
      rfl
    rw [hm]
    change ((λ_ _).inv ≫ cup a ▷ _ ≫ (α_ _ _ _).hom ≫ obj a ◁ nestedInsert cup w (σ a :: acc) ≫
      (α_ _ _ _).inv) ≫ ((α_ _ _ _).hom ≫ obj a ◁ (appendIso obj w _).inv) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% h, archHom]
    conv_rhs => rw [prefixWith]
    rw [appendIso_cons_inv]
    simp only [comp_whiskerRight, Category.assoc, whiskerLeft_id]
    congr 2
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp]
    refine congrArg (fun k => (α_ _ _ _).hom ≫ obj a ◁ k) ?_
    rw [← cancel_mono (eqToHom (congrArg (wordObj obj) (List.append_assoc m [σ a] acc))),
      Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      Category.id_comp, comp_whiskerRight, Category.assoc, hk, appendIso_singleton_inv]
    simp only [List.cons_append, List.nil_append]
    monoidal

/-- The nested cups of a word are the cups of the word followed by its partners. -/
theorem isCups_nestedInsert (w : List α) :
    IsCups σ cup (w ++ (w.map σ).reverseAux [])
      (nestedInsert cup w [] ≫ (appendIso obj w ((w.map σ).reverseAux [])).inv) := by
  obtain ⟨m, f, e, hf, h⟩ := exists_isCups_nestedInsert cup w ([] : List α)
  have hm := (hf.join IsCups.nil).cast e.symm
  rw [Modular.join, Category.id_comp, ← h] at hm
  simpa using hm

end LatticeConjectures.Modular

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {M : Type w} {S : M → C}
  {α : Type t} {pt : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

variable (θ S) in
/-- The cup at a point and its partner. -/
def pointCupAt (a : α) : 𝟙_ C ⟶ pointColour S (pt a) ⊗ pointColour S (pt (σ a)) :=
  pointCup θ S (pt a) ≫ pointColour S (pt a) ◁ eqToHom (congrArg (pointColour S) (hσ a)).symm

end LatticeConjectures.Skein
