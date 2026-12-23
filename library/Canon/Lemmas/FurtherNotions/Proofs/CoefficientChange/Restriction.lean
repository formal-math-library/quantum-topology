/-
Restriction of the coefficients of a cocone of values of discs along a braided functor.
-/
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.Labels

/-!
# Restriction of coefficients

A braided monoidal functor `H : A ⥤ B` which respects the twists makes every cocone of values of
discs with coefficients in `B` one with coefficients in `A`: a family of discs has the value at the
images of its labels.  Factorisation homology is the universal cocone, so this is how a functor of
coefficients acts on factorisation homology.

## Main definitions

* `FurtherNotions.CoefficientChange.restrict`: the restricted cocone.
-/

open CategoryTheory Limits MonoidalCategory Canon
open Functor.LaxMonoidal
open FactorizationHomology.Bridge.DiscSystem (piMap)

noncomputable section

namespace FurtherNotions.CoefficientChange

universe w v u u' uE uM

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v} B] {r : ℕ}

/-- Changing one entry before applying the functor or after it. -/
def updateIso (H : A ⥤ B) (X : Fin r → A) (i : Fin r) :
    H ⋙ DiscTuple.update ((piMap H r).obj X) i ≅ DiscTuple.update X i ⋙ piMap H r :=
  have h (a : A) (j : Fin r) : (H ⋙ DiscTuple.update ((piMap H r).obj X) i).obj a j =
      (DiscTuple.update X i ⋙ piMap H r).obj a j := by
    by_cases h : j = i
    · subst h; simp [DiscTuple.update]
    · simp [DiscTuple.update, h]
  NatIso.ofComponents (fun a => Pi.isoMk fun j => eqToIso (h a j)) fun {a b} f => by
    funext j
    change (H ⋙ DiscTuple.update ((piMap H r).obj X) i).map f j ≫ eqToHom (h b j) =
      eqToHom (h a j) ≫ H.map ((DiscTuple.update X i).map f j)
    by_cases h : j = i
    · subst h
      simp only [DiscTuple.update, Functor.comp_map, dif_pos, Functor.map_comp, eqToHom_map,
        Category.assoc]
      erw [eqToHom_trans, eqToHom_trans_assoc]
      rfl
    · simp only [DiscTuple.update, Functor.comp_map, h, dif_neg, not_false_eq_true, eqToHom_map]
      erw [eqToHom_trans, eqToHom_trans]
      rfl

variable {E : Type uE} [Category.{v} E] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  [MonoidalCategory A] [MonoidalCategory B] {k : Type w} [CommRing k] [BraidedCategory A]
  [BraidedCategory B] [BalancedBraided A] [BalancedBraided B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B] [Preadditive E] [Linear k E]

/-- **Restriction of the coefficients** of a cocone along a braided monoidal functor which respects
the twists: a family of discs with labels in `A` has the value of the family with the images of the
labels. -/
def restrict {H : A ⥤ B} [H.Braided] [H.Additive] [H.Linear k] [PreservesColimitsOfSize.{v, v} H]
    (hH : ∀ a : A, H.map (BalancedBraided.twist a).hom = (BalancedBraided.twist (H.obj a)).hom)
    (τ : DiscCocone k B E o) : DiscCocone k A E o where
  value := value H τ.value
  relabel σ := relabel H (τ.relabel σ)
  fuse := fuse H τ.fuse
  unit := unit H τ.unit
  preservesColimits {r} e X i :=
    have := τ.preservesColimits e ((piMap H r).obj X) i
    preservesColimits_of_natIso
      (F := H ⋙ DiscTuple.update ((piMap H r).obj X) i ⋙ (τ.value r).obj ⟨e⟩)
      (Functor.isoWhiskerRight (updateIso H X i) ((τ.value r).obj ⟨e⟩))
  additive {r} e X i := by
    have := τ.additive e ((piMap H r).obj X) i
    exact Functor.additive_of_iso
      (F := H ⋙ DiscTuple.update ((piMap H r).obj X) i ⋙ (τ.value r).obj ⟨e⟩)
      (Functor.isoWhiskerRight (updateIso H X i) ((τ.value r).obj ⟨e⟩))
  linear {r} e X i := by
    have := τ.additive e ((piMap H r).obj X) i
    have := τ.linear e ((piMap H r).obj X) i
    exact Functor.linear_of_iso
      (F := H ⋙ DiscTuple.update ((piMap H r).obj X) i ⋙ (τ.value r).obj ⟨e⟩) k
      (Functor.isoWhiskerRight (updateIso H X i) ((τ.value r).obj ⟨e⟩))
  relabel_one e X := τ.relabel_one e ((piMap H _).obj X)
  relabel_mul σ σ' e X := τ.relabel_mul σ σ' e ((piMap H _).obj X)
  fuse_relabel {r} σ e X :=
    have h (Y : Fin (r + 2) → A) : μ H (Y 0) (Y 1) ≫ ((mergeIso H r).app Y).symm.hom 0 =
        𝟙 (H.obj (Y 0)) ⊗ₘ 𝟙 (H.obj (Y 1)) :=
      (Functor.Monoidal.μIso H (Y 0) (Y 1)).hom_inv_id.trans (id_tensorHom_id _ _).symm
    Compatible.eq (f := compIso _ (Iso.refl ((piMap H _).obj X)))
      (f' := ((mergeIso H r).app X).symm)
      (.trans (compatible_relabel _ _ _) (compatible_fuse _ _ (h X) fun i => rfl))
      (.trans (compatible_cast (f' := Iso.refl _) _ rfl rfl fun i => rfl)
        (.trans (compatible_fuse (f' := ((mergeIso H r).app _).symm) _ _ (h _) fun i => rfl)
        (.trans (compatible_cast _ _ _ (Fin.cases
            ((Category.comp_id _).trans (Category.id_comp _).symm)
            fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
          (compatible_relabel _ _ _))))
      rfl (τ.fuse_relabel σ e ((piMap H _).obj X))
  unit_relabel {r} σ e X :=
    have h (Y : Fin r → A) : ε H ≫ ((addUnitIso H r).app Y).symm.hom 0 = 𝟙 (𝟙_ B) :=
      (Functor.Monoidal.εIso H).hom_inv_id
    Compatible.eq (f := compIso _ (Iso.refl ((piMap H _).obj X)))
      (f' := ((addUnitIso H r).app X).symm)
      (.trans (compatible_relabel _ _ _) (compatible_unit _ _ (h X) fun i => rfl))
      (.trans (compatible_cast (f' := Iso.refl _) _ rfl rfl fun i => rfl)
        (.trans (compatible_unit (f' := ((addUnitIso H r).app _).symm) _ _ (h _) fun i => rfl)
        (.trans (compatible_cast _ _ _ (Fin.cases
            ((Category.comp_id _).trans (Category.id_comp _).symm)
            fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
          (compatible_relabel _ _ _))))
      rfl (τ.unit_relabel σ e ((piMap H _).obj X))
  fuse_fuse e a b c d T :=
    Compatible.eq (f := consIso (Iso.refl _) (consIso (Iso.refl _) (consIso (Iso.refl _)
      (consIso (Iso.refl _) (Iso.refl _)))))
    (.trans (compatible_fuse_cons _ _ _ _ _) (.trans (compatible_swapOuter _ _ _ _ _)
      (.trans (compatible_relabel _ _ _) (compatible_fuse_cons _ _ _ _ _))))
    (.trans (compatible_reverseFour _ _ _ _ _ _) (.trans (compatible_relabel _ _ _)
      (.trans (compatible_fuse_cons _ _ _ _ _) (.trans (compatible_swapOuter _ _ _ _ _)
      (.trans (compatible_relabel _ _ _) (.trans (compatible_fuse_cons _ _ _ _ _)
      (.trans (compatible_swapFirst _ _ _ _) (compatible_relabel _ _ _))))))))
    rfl (τ.fuse_fuse e (H.obj a) (H.obj b) (H.obj c) (H.obj d) ((piMap H _).obj T))
  unit_unit e T :=
    Compatible.eq (f := Iso.refl ((piMap H _).obj T))
    (.trans (compatible_unit_cons _ _ _) (compatible_unit_cons _ _ _))
    (.trans (compatible_cast _ rfl rfl fun _ => rfl) (.trans (compatible_unit_cons _ _ _)
      (.trans (compatible_unit_cons _ _ _) (.trans (compatible_swapFirst _ _ _ _)
      (compatible_relabel _ _ _)))))
    rfl (τ.unit_unit e ((piMap H _).obj T))
  fuse_unit e a b T :=
    Compatible.eq (f := consIso (Iso.refl _) (consIso (Iso.refl _) (Iso.refl ((piMap H _).obj T))))
    (.trans (compatible_fuse_cons _ _ _ _ _) (.trans (compatible_unit_cons _ _ _)
      (.trans (compatible_swapFirst _ _ _ _) (compatible_relabel _ _ _))))
    (.trans (compatible_swapFirst _ _ _ _) (.trans (compatible_relabel _ _ _)
      (.trans (compatible_unit_cons _ _ _) (.trans (compatible_swapOuter _ _ _ _ _)
      (.trans (compatible_relabel _ _ _) (compatible_fuse_cons _ _ _ _ _))))))
    rfl (τ.fuse_unit e (H.obj a) (H.obj b) ((piMap H _).obj T))
  fuse_assoc e a b c T :=
    Compatible.eq (f := consIso (Iso.refl _) (consIso (Iso.refl _) (consIso (Iso.refl _)
      (Iso.refl ((piMap H _).obj T)))))
    (.trans (compatible_fuse_cons _ _ _ _ _) (.trans (compatible_fuse_cons _ _ _ _ _)
      (compatible_mapIso_cons _ _ _ _ _)))
    (.trans (compatible_transport _ _) (.trans (compatible_rotateThree _ _ _ _ _)
      (.trans (compatible_relabel _ _ _) (.trans (compatible_fuse_cons _ _ _ _ _)
      (.trans (compatible_swapFirst _ _ _ _) (.trans (compatible_relabel _ _ _)
      (compatible_fuse_cons _ _ _ _ _)))))))
    (congrArg (consIso · _) (Iso.ext (by simp)))
    (τ.fuse_assoc e (H.obj a) (H.obj b) (H.obj c) ((piMap H _).obj T))
  fuse_unit_left e a T :=
    Compatible.eq (f := consIso (Iso.refl _) (Iso.refl ((piMap H _).obj T)))
    (.trans (compatible_unit_cons _ _ _) (.trans (compatible_fuse_cons _ _ _ _ _)
      (compatible_mapIso_cons _ _ _ _ _)))
    (compatible_transport _ _)
    (congrArg (consIso · _) (Iso.ext (by simp)))
    (τ.fuse_unit_left e (H.obj a) ((piMap H _).obj T))
  fuse_unit_right e a T :=
    Compatible.eq (f := consIso (Iso.refl _) (Iso.refl ((piMap H _).obj T)))
    (.trans (compatible_unit_cons _ _ _) (.trans (compatible_swapFirst _ _ _ _)
      (.trans (compatible_relabel _ _ _) (.trans (compatible_fuse_cons _ _ _ _ _)
      (compatible_mapIso_cons _ _ _ _ _)))))
    (compatible_transport _ _)
    (congrArg (consIso · _) (Iso.ext (by simp)))
    (τ.fuse_unit_right e (H.obj a) ((piMap H _).obj T))
  fuse_braiding e a b T :=
    Compatible.eq (f := consIso (Iso.refl _) (consIso (Iso.refl _) (Iso.refl ((piMap H _).obj T))))
    (.trans (compatible_fuse_cons _ _ _ _ _) (compatible_mapIso_cons _ _ _ _ _))
    (.trans (compatible_transport _ _) (.trans (compatible_swapFirst _ _ _ _)
      (.trans (compatible_relabel _ _ _) (compatible_fuse_cons _ _ _ _ _))))
    (congrArg (consIso · _) (Iso.ext (by
      simp [← cancel_mono (μ H b a), ← Functor.map_braiding, ← H.map_comp])))
    (τ.fuse_braiding e (H.obj a) (H.obj b) ((piMap H _).obj T))
  turn_twist e a T :=
    Compatible.eq (f := consIso (Iso.refl _) (Iso.refl ((piMap H _).obj T)))
    (compatible_transport _ _) (compatible_mapIso_cons _ _ _ _ _)
    (congrArg (consIso · _) (Iso.ext (by simp [← hH])))
    (τ.turn_twist e (H.obj a) ((piMap H _).obj T))

end FurtherNotions.CoefficientChange

end
