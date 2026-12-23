import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.FurtherTheorems.MonoidalTower.DeloopedBordisms

/-!
# Completions of deloopings

A map of `Γ`-objects that is a completion at every `⟨m⟩` stays one when delooped, in the old
directions and at fixed values of the indices of the new ones.

## Main results

* `FurtherTheorems.MonoidalTower.isCompletion_of_iso`
* `FurtherTheorems.MonoidalTower.isCompletion_whiskerLeft_iteratedDeloopingMap`
-/

open CategoryTheory Opposite Simplicial HigherCat

universe u v w

namespace FurtherTheorems.MonoidalTower

variable {n d : ℕ}

/-- A map isomorphic to a completion is a completion. -/
theorem isCompletion_of_iso {X Y X' Y' : NUpleSimplicialSpace.{u} n} {c : X ⟶ Y} {c' : X' ⟶ Y'}
    (a : X ≅ X') (b : Y ≅ Y') (h : c ≫ b.hom = a.hom ≫ c') (hc : IsCompletion c) :
    IsCompletion c' := by
  have hX := hc.1.of_iso a
  have hY := hc.2.1.of_iso b
  cases n with
  | zero =>
    obtain rfl : a.inv ≫ c ≫ b.hom = c' := by rw [h, Iso.inv_hom_id_assoc]
    exact ⟨hX, hY, .comp (isWeakEquivalence_of_isIso _)
      (.comp hc.2.2 (isWeakEquivalence_of_isIso _))⟩
  | succ n =>
    exact hc.of_levelwise_square h (fun _ => isWeakEquivalence_of_isIso _)
      (fun _ => isWeakEquivalence_of_isIso _) hX.kanComplex_level hY.1.kanComplex_level

/-- The functor forgetting the first entry of a multi-index. -/
def tailFunctor (n : ℕ) : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ

section

variable {C : Type w} [Category.{v} C] (T : C ⥤ (Fin (n + 1) → SimplexCategory))
  {l : SimplexCategory} (e : T ⋙ Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0 ≅
    (Functor.const C).obj l)

/-- Along multi-indices with the constant first entry `l` a simplicial object is read at `l`. -/
def joinFirstIso (Z : SimplicialObject (NUpleSimplicialSpace.{u} n)) :
    T.op ⋙ (joinFirst n).obj Z ≅ (T ⋙ tailFunctor n).op ⋙ Z.obj (op l) :=
  NatIso.ofComponents (fun K => (Z.mapIso (e.app K.unop).symm.op).app
    (op ((tailFunctor n).obj (T.obj K.unop)))) fun {K K'} g => by
      have h1 := (Z.map (e.inv.app K'.unop).op).naturality ((tailFunctor n).map (T.map g.unop)).op
      have h2 : Z.map (T.map g.unop 0).op ≫ Z.map (e.inv.app K'.unop).op =
          Z.map (e.inv.app K.unop).op :=
        (Z.map_comp _ _).symm.trans (congrArg (fun f => Z.map (Quiver.Hom.op f))
          ((e.inv.naturality g.unop).symm.trans (Category.id_comp _)))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f.app _ ≫ _) h2)))

/-- The identification is natural in the simplicial object. -/
theorem joinFirstIso_naturality {Z Z' : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (φ : Z ⟶ Z') : Functor.whiskerLeft T.op ((joinFirst n).map φ) ≫ (joinFirstIso T e Z').hom =
      (joinFirstIso T e Z).hom ≫ Functor.whiskerLeft (T ⋙ tailFunctor n).op (φ.app (op l)) := by
  ext K : 2
  exact (NatTrans.congr_app (φ.naturality (e.inv.app K.unop).op) _).symm

end

variable {F G : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}

/-- **Completions of deloopings.** The deloopings of a completion of `Γ`-objects are completions in
the old directions, at fixed values of the new indices. -/
theorem isCompletion_whiskerLeft_iteratedDeloopingMap {α : F ⟶ G}
    (hα : ∀ m, IsCompletion (α.app m)) : ∀ (k : ℕ)
    (T : (Fin d → SimplexCategory) ⥤ (Fin (d + k) → SimplexCategory))
    (_ : ∀ i : Fin (d + k), (i : ℕ) < k → ∃ l, Nonempty
      (T ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) i ≅ (Functor.const _).obj l))
    (_ : ∀ j : Fin d, Nonempty (T ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) (j.addNat k) ≅
      Pi.eval (fun _ : Fin d => SimplexCategory) j)) (m : SegalGamma),
    IsCompletion (Functor.whiskerLeft T.op ((iteratedDeloopingMap α k).app m))
  | 0, T, _, h, m => by
    let e : T ≅ 𝟭 _ := NatIso.pi' fun j => (h j).some
    exact isCompletion_of_iso (Functor.isoWhiskerRight (NatIso.op e) (F.obj m))
      (Functor.isoWhiskerRight (NatIso.op e) (G.obj m))
      (NatTrans.ext (funext fun K => ((α.app m).naturality (e.hom.app K.unop).op).symm)) (hα m)
  | k + 1, T, h0, h, m => by
    obtain ⟨l, ⟨e⟩⟩ := h0 0 (Nat.succ_pos k)
    have ih := isCompletion_whiskerLeft_iteratedDeloopingMap hα k (T ⋙ tailFunctor (d + k))
      (fun i hi => h0 i.succ (Nat.succ_lt_succ hi)) h (Nat.mul l.len m)
    exact isCompletion_of_iso (joinFirstIso T e _).symm (joinFirstIso T e _).symm
      ((Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
        (joinFirstIso_naturality T e (Functor.whiskerLeft (SegalGamma.ofSimplex ⋙
          SegalGamma.smashRight.obj m) (iteratedDeloopingMap α k))).symm))) ih

end FurtherTheorems.MonoidalTower
