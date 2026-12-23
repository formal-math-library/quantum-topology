import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Homotopy categories of pairs of Segal spaces

Two maps out of a Segal space that together are a levelwise weak homotopy equivalence to the
product of two Segal spaces give an equivalence from its homotopy category to the product of
theirs.  No completeness is needed, since an edge of objects is an isomorphism in the homotopy
category.

## Main results

* `HigherCat.isEquivalence_prod'_hoCat_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

open NUpleSimplicialSpace

variable {P A B : NUpleSimplicialSpace.{u} (0 + 1)} (kP : ∀ K, SSet.KanComplex (P.obj K))
  (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
  (α : P ⟶ A) (β : P ⟶ B) (h : ∀ K, IsWeakEquivalence ((lift α β).app K))

include kP kA kB h in
/-- The arrows between two objects of a Segal space equivalent to a product are, up to homotopy,
the pairs of arrows between their images. -/
theorem isWeakEquivalence_lift_homSpaceMap_pair (t t' : P.Obj) :
    IsWeakEquivalence (lift ((homSpaceMap α t t').app (op (zeroIndex 0)))
      ((homSpaceMap β t t').app (op (zeroIndex 0)))) := by
  have key : ∀ (p : P ⟶ A) (q : P ⟶ B), lift α β ≫ fst A B = p → lift α β ≫ snd A B = q →
      IsWeakEquivalence (lift ((homSpaceMap p t t').app (op (zeroIndex 0)))
        ((homSpaceMap q t t').app (op (zeroIndex 0)))) := by
    rintro p q rfl rfl
    have kAB : ∀ K, SSet.KanComplex ((A ⊗ B).obj K) := fun K =>
      have := kA K
      have := kB K
      kanComplex_tensor _ _
    have h₁ := isWeakEquivalence_homSpaceMapOfEq_app (lift α β) (x := t) (x' := t') rfl rfl kP kAB
      h (op (zeroIndex 0))
    rw [homSpaceMapOfEq_rfl] at h₁
    have : IsIso (lift ((homSpaceMap (fst A B) (objMap (lift α β) t) (objMap (lift α β) t')).app
        (op (zeroIndex 0))) ((homSpaceMap (snd A B) (objMap (lift α β) t)
          (objMap (lift α β) t')).app (op (zeroIndex 0)))) :=
      isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app A B) _ _ _
    have h₂ := h₁.comp (isWeakEquivalence_of_isIso
      (lift ((homSpaceMap (fst A B) (objMap (lift α β) t) (objMap (lift α β) t')).app
          (op (zeroIndex 0)))
        ((homSpaceMap (snd A B) (objMap (lift α β) t) (objMap (lift α β) t')).app
          (op (zeroIndex 0)))))
    rw [comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app, ← homSpaceMap_comp,
      ← homSpaceMap_comp] at h₂
    exact h₂
  exact key α β (lift_fst α β) (lift_snd α β)

include kP kA kB h in
/-- **A Segal space that is a product up to equivalence has the product as homotopy category.** -/
theorem isEquivalence_prod'_hoCat_map (hP : IsSegalSpace P.zeroSlice)
    (hA : IsSegalSpace A.zeroSlice) (hB : IsSegalSpace B.zeroSlice) :
    ((hoCat.map α).prod' (hoCat.map β)).IsEquivalence := by
  have hbij : ∀ x y : P.Obj, Function.Bijective (SSet.mapπ₀
      (lift ((homSpaceMap α x y).app (op (zeroIndex 0)))
        ((homSpaceMap β x y).app (op (zeroIndex 0))))) := fun x y =>
    (isWeakEquivalence_lift_homSpaceMap_pair kP kA kB α β h x y).bijective_mapπ₀
  refine { faithful := ⟨fun {p q} f g hfg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hP f
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hP g
    have h₁ := congrArg Prod.fst hfg
    have h₂ := congrArg Prod.snd hfg
    simp only [Functor.prod'_map] at h₁ h₂
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at h₁ h₂
    have e₁ := hoCat.π₀_mk_eq_of_homMk_eq hA h₁
    have e₂ := hoCat.π₀_mk_eq_of_homMk_eq hB h₂
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
      ((hbij x y).1 (π₀_mk_prod_eq e₁ e₂)))
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hA (x := objMap α x) (y := objMap α y) φ.1
    obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hB (x := objMap β x) (y := objMap β y) φ.2
    obtain ⟨c, hc⟩ := (hbij x y).2
      (SSet.π₀.mk (X := (A.homSpace _ _).obj _ ⊗ (B.homSpace _ _).obj _) (a, b))
    obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    refine ⟨hoCat.homMk e, Prod.ext ?_ ?_⟩
    · refine (hoCat.map_map_homMk α e).trans (Eq.trans ?_ ha)
      exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
        (congrArg (SSet.mapπ₀ (fst _ _)) hc))
    · refine (hoCat.map_map_homMk β e).trans (Eq.trans ?_ hb)
      exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
        (congrArg (SSet.mapπ₀ (snd _ _)) hc))
  · obtain ⟨a, ha⟩ := hoCat.mk_bijective.2 v.1
    obtain ⟨b, hb⟩ := hoCat.mk_bijective.2 v.2
    obtain ⟨c, hc⟩ := (h (op (zeroIndex 1))).bijective_mapπ₀.2
      (SSet.π₀.mk (X := A.obj _ ⊗ B.obj _) (a, b))
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have h₁ : SSet.π₀.mk (objMap α x) = SSet.π₀.mk a := congrArg (SSet.mapπ₀ (fst _ _)) hc
    have h₂ : SSet.π₀.mk (objMap β x) = SSet.π₀.mk b := congrArg (SSet.mapπ₀ (snd _ _)) hc
    have := kA (op (zeroIndex 1))
    have := kB (op (zeroIndex 1))
    obtain ⟨ea⟩ := nonempty_edge_of_π₀_mk_eq _ h₁
    obtain ⟨eb⟩ := nonempty_edge_of_π₀_mk_eq _ h₂
    exact ⟨hoCat.mk x, ⟨((hoCat.nonempty_iso_of_edge ea).some ≪≫ eqToIso ha).prod
      ((hoCat.nonempty_iso_of_edge eb).some ≪≫ eqToIso hb)⟩⟩

end HigherCat

end
