import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalEquivalentObj
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The homotopy category of an n-fold Segal space

The homotopy category `hoCat X` is given by generators and relations. For an (n+1)-fold Segal
space `X`, complete or not, these have the expected solution: the morphisms from `x` to `y` are
exactly the classes of the objects of the n-fold Segal space of arrows from `x` to `y`, up to
equivalence of objects one level down, and two classes compose through the composition
witnesses. Hence the relation `IsEquivalentObj X` is isomorphism in the homotopy category.

## Main results

* `HigherCat.hoCat.homMk_eq_homMk_iff`: two arrows have one class exactly when they are
  equivalent.
* `HigherCat.hoCat.bijective_homMk`: the morphisms are the classes of arrows.
* `HigherCat.isEquivalentObj_iff_nonempty_iso`: equivalence of objects is isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat (exists_compSpace_π₀_mk_eq exists_compSpace_idHom_left
  quot_mk_homSpace_eq_of_π₀_mk_eq quot_mk_compComposite_eq_of isEquivalentObj_trans_and_of_map
  π₀_mk_compComposite_assoc equivalence_isEquivalentObj IsNFoldSegal.isSegalSpace_zeroSlice)

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The identity arrow is a right unit, on path components, for the composition of an (n+1)-fold
Segal space. -/
theorem exists_compSpace_idHom_right (hX : IsNFoldSegal X) {a b : X.Obj}
    (p : (X.homSpace a b).Obj) :
    ∃ t : (X.compSpace a b b).Obj,
      (SSet.π₀.mk (objMap (X.compFirst a b b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) = SSet.π₀.mk p ∧
      (SSet.π₀.mk (objMap (X.compSecond a b b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero b))) =
          SSet.π₀.mk (X.idHom b) ∧
      (SSet.π₀.mk (objMap (X.compComposite a b b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) = SSet.π₀.mk p := by
  obtain ⟨t, e₁, e₂, e₃⟩ := SegalComposition.id_right (IsNFoldSegal.isSegalSpace_zeroSlice hX)
    (x := X.objZero a) (y := X.objZero b) (SSet.π₀.mk p)
  exact ⟨t, e₁, e₂.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint b)).symm, e₃⟩

/-- The classes of arrows of an (n+1)-fold Segal space form a category: composition through the
witnesses is an operation on classes, unital and associative. -/
theorem exists_comp_classes (hX : IsNFoldSegal X) :
    ∃ comp : ∀ {x y z : X.Obj}, Quot (IsEquivalentObj (X.homSpace x y)) →
        Quot (IsEquivalentObj (X.homSpace y z)) → Quot (IsEquivalentObj (X.homSpace x z)),
      (∀ (x y z : X.Obj) (t : (X.compSpace x y z).Obj),
        comp (Quot.mk _ (objMap (X.compFirst x y z) t))
            (Quot.mk _ (objMap (X.compSecond x y z) t)) =
          Quot.mk _ (objMap (X.compComposite x y z) t)) ∧
      (∀ (x y : X.Obj) (f : Quot (IsEquivalentObj (X.homSpace x y))),
        comp (Quot.mk _ (X.idHom x)) f = f ∧ comp f (Quot.mk _ (X.idHom y)) = f) ∧
      ∀ (x y z w : X.Obj) (f : Quot (IsEquivalentObj (X.homSpace x y)))
        (g : Quot (IsEquivalentObj (X.homSpace y z)))
        (h : Quot (IsEquivalentObj (X.homSpace z w))), comp (comp f g) h = comp f (comp g h) := by
  obtain ⟨hT, hR⟩ := isEquivalentObj_trans_and_of_map.{u} n
  have hs := fun {x y : X.Obj} {p q : (X.homSpace x y).Obj} =>
    quot_mk_homSpace_eq_of_π₀_mk_eq hX (x := x) (y := y) (p := p) (q := q)
  have hex : ∀ {x y z : X.Obj} (f : Quot (IsEquivalentObj (X.homSpace x y)))
      (g : Quot (IsEquivalentObj (X.homSpace y z))), ∃ t : (X.compSpace x y z).Obj,
        Quot.mk _ (objMap (X.compFirst x y z) t) = f ∧
          Quot.mk _ (objMap (X.compSecond x y z) t) = g := by
    intro x y z f g
    obtain ⟨p, rfl⟩ := Quot.exists_rep f
    obtain ⟨q, rfl⟩ := Quot.exists_rep g
    obtain ⟨t, e₁, e₂⟩ := exists_compSpace_π₀_mk_eq hX p q
    exact ⟨t, hs e₁, hs e₂⟩
  choose w hw₁ hw₂ using @hex
  have spec : ∀ {x y z : X.Obj} (t : (X.compSpace x y z).Obj)
      {f : Quot (IsEquivalentObj (X.homSpace x y))} {g : Quot (IsEquivalentObj (X.homSpace y z))},
      Quot.mk _ (objMap (X.compFirst x y z) t) = f →
      Quot.mk _ (objMap (X.compSecond x y z) t) = g →
      Quot.mk (IsEquivalentObj (X.homSpace x z)) (objMap (X.compComposite x y z) (w f g)) =
        Quot.mk _ (objMap (X.compComposite x y z) t) := fun t f g h₁ h₂ =>
    quot_mk_compComposite_eq_of hT @hR hX (w f g) t ((hw₁ f g).trans h₁.symm)
      ((hw₂ f g).trans h₂.symm)
  refine ⟨fun {x y z} f g => Quot.mk _ (objMap (X.compComposite x y z) (w f g)),
    fun x y z t => spec t rfl rfl, fun x y f => ⟨?_, ?_⟩, fun x y z u f g h => ?_⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep f
    obtain ⟨t, h₁, h₂, h₃⟩ := exists_compSpace_idHom_left hX p
    exact (spec t (hs h₁) (hs h₂)).trans (hs h₃)
  · obtain ⟨p, rfl⟩ := Quot.exists_rep f
    obtain ⟨t, h₁, h₂, h₃⟩ := exists_compSpace_idHom_right hX p
    exact (spec t (hs h₁) (hs h₂)).trans (hs h₃)
  · obtain ⟨p, rfl⟩ := Quot.exists_rep f
    obtain ⟨q, rfl⟩ := Quot.exists_rep g
    obtain ⟨r, rfl⟩ := Quot.exists_rep h
    obtain ⟨tP, eP₁, eP₂⟩ := exists_compSpace_π₀_mk_eq hX p q
    obtain ⟨tR, eR₁, eR₂⟩ := exists_compSpace_π₀_mk_eq hX q r
    obtain ⟨tQ, eQ₁, eQ₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite x y z) tP) r
    obtain ⟨tS, eS₁, eS₂⟩ := exists_compSpace_π₀_mk_eq hX p (objMap (X.compComposite y z u) tR)
    have key := π₀_mk_compComposite_assoc hX tP tQ tR tS eQ₁ (eP₂.trans eR₁.symm)
      (eQ₂.trans eR₂.symm) (eS₁.trans eP₁.symm) eS₂
    have hP := spec tP (hs eP₁) (hs eP₂)
    have hR' := spec tR (hs eR₁) (hs eR₂)
    refine (spec tQ ((hs eQ₁).trans hP.symm) (hs eQ₂)).trans ((hs key).symm.trans ?_)
    exact (spec tS (hs eS₁) ((hs eS₂).trans hR'.symm)).symm

/-- Two arrows of an (n+1)-fold Segal space give one morphism of the homotopy category exactly
when they are equivalent objects of the space of arrows. -/
theorem hoCat.homMk_eq_homMk_iff (hX : IsNFoldSegal X) {x y : X.Obj}
    (a b : (X.homSpace x y).Obj) :
    hoCat.homMk a = hoCat.homMk b ↔ IsEquivalentObj (X.homSpace x y) a b := by
  refine ⟨fun hab => ?_, hoCat.homMk_eq_of_isEquivalentObj⟩
  obtain ⟨comp, hc, hid, hassoc⟩ := exists_comp_classes hX
  let act : hoCat X ⥤ Type u :=
    hoCat.lift (fun q => Quot (IsEquivalentObj (X.homSpace x q)))
      (fun q r c => ↾(fun w => comp w c))
      (fun q => ConcreteCategory.hom_ext _ _ fun w => (hid x q w).2)
      (fun p q r t => ConcreteCategory.hom_ext _ _ fun w => by
        refine (hassoc _ _ _ _ w _ _).trans ?_
        rw [hc]
        rfl)
  have key : ∀ c : (X.homSpace x y).Obj,
      act.map (hoCat.homMk c) (Quot.mk _ (X.idHom x)) = Quot.mk _ c := fun c =>
    (types_congr_hom (hoCat.lift_map_homMk _ _ _ _ c) _).trans (hid x y (Quot.mk _ c)).1
  exact ((equivalence_isEquivalentObj (hX.homSpace x y)).quot_mk_eq_iff a b).1
    ((key a).symm.trans ((types_congr_hom (congrArg act.map hab) _).trans (key b)))

/-- The morphisms of the homotopy category of an (n+1)-fold Segal space from `x` to `y` are the
classes of the objects of the space of arrows from `x` to `y` up to equivalence. -/
theorem hoCat.bijective_homMk (hX : IsNFoldSegal X) (x y : X.Obj) :
    Function.Bijective (Quot.lift (fun a : (X.homSpace x y).Obj => hoCat.homMk a)
      fun _ _ => hoCat.homMk_eq_of_isEquivalentObj) := by
  refine ⟨fun u v h => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep u
    obtain ⟨b, rfl⟩ := Quot.exists_rep v
    exact Quot.sound ((hoCat.homMk_eq_homMk_iff hX a b).1 h)
  · obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (IsNFoldSegal.isSegalSpace_zeroSlice hX) f
    exact ⟨Quot.mk _ a, rfl⟩

/-- Two objects of an (n+1)-fold Segal space are equivalent exactly when they are isomorphic in
the homotopy category. -/
theorem isEquivalentObj_iff_nonempty_iso (hX : IsNFoldSegal X) (x y : X.Obj) :
    IsEquivalentObj X x y ↔ Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  constructor
  · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
    refine ⟨⟨hoCat.homMk (objMap (X.compFirst x y x) t),
      hoCat.homMk (objMap (X.compSecond x y x) t), ?_, ?_⟩⟩
    · rw [hoCat.homMk_comp, hoCat.homMk_congr h3, hoCat.homMk_idHom]
    · rw [hoCat.homMk_congr (h2.trans h1'.symm), hoCat.homMk_congr (h1.trans h2'.symm),
        hoCat.homMk_comp, hoCat.homMk_congr h3', hoCat.homMk_idHom]
  · rintro ⟨i⟩
    obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq (IsNFoldSegal.isSegalSpace_zeroSlice hX) i.hom
    obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq (IsNFoldSegal.isSegalSpace_zeroSlice hX) i.inv
    obtain ⟨t, e₁, e₂⟩ := exists_compSpace_π₀_mk_eq hX a b
    obtain ⟨t', e₁', e₂'⟩ := exists_compSpace_π₀_mk_eq hX b a
    have h₁ := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₁
    have h₂ := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₂
    have h₁' := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₁'
    have h₂' := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₂'
    refine ⟨Quot.mk _ a, Quot.mk _ b, ⟨t, h₁, h₂, Quot.sound ?_⟩, ⟨t', h₁', h₂', Quot.sound ?_⟩⟩
    · rw [← hoCat.homMk_eq_homMk_iff hX, ← hoCat.homMk_comp, hoCat.homMk_congr h₁,
        hoCat.homMk_congr h₂, ha, hb, i.hom_inv_id, hoCat.homMk_idHom]
    · rw [← hoCat.homMk_eq_homMk_iff hX, ← hoCat.homMk_comp, hoCat.homMk_congr h₁',
        hoCat.homMk_congr h₂', ha, hb, i.inv_hom_id, hoCat.homMk_idHom]

end HigherCat
