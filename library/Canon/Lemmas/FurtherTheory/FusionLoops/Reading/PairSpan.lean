import Canon.Lemmas.FurtherTheory.FusionLoops.Arrows.CompositionFunctor
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Pair spans

* `nonempty_iso_of_homMk_eq`: Arrows of one class give isomorphic objects of the space of arrows.
* `homMk_comp_of_witness`: an arrow whose point is the long side of a witness over two others is
  their composite.
* `IsPairSpan`: the two legs of a span of fold Segal spaces are jointly a levelwise weak
  equivalence to the product of two complete spaces.
* `homSpace`: the spaces of arrows between two objects of the apex of a pair span form a pair span.
* `isPairSpan_comp`: the two short sides of the witnesses over three objects form a pair span.
* `isEquivalence`: the functor to pairs of a pair span is an equivalence.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

noncomputable section

universe v

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}

variable {hX : IsCompleteNFoldSegal X} {x y z : X.Obj}

/-- Arrows of one class give isomorphic objects of the space of arrows. -/
theorem nonempty_iso_of_homMk_eq (hX : IsCompleteNFoldSegal X) {a a' : (X.homSpace x y).Obj}
    (e : hoCat.homMk a = hoCat.homMk a') : Nonempty (hoCat.mk a ≅ hoCat.mk a') :=
  hoCat.nonempty_iso_of_isEquivalentObj ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX x y) a a').2 (π₀_mk_eq_of_homMk_eq hX e))

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

/-- An arrow whose point is the long side of a witness over two others is their composite. -/
theorem homMk_comp_of_witness {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)}
    (hV : IsCompleteNFoldSegal V) {x y z : V.Obj} {p : (V.homSpace x y).Obj}
    {q : (V.homSpace y z).Obj} {r : (V.homSpace x z).Obj} (w : hoCat (V.compSpace x y z))
    (h₁ : (hoCat.map (V.compFirst x y z)).obj w ≅ hoCat.mk p)
    (h₂ : (hoCat.map (V.compSecond x y z)).obj w ≅ hoCat.mk q)
    (h₃ : (hoCat.map (V.compComposite x y z)).obj w ≅ hoCat.mk r) :
    hoCat.homMk p ≫ hoCat.homMk q = hoCat.homMk r := by
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 w
  have e : ∀ {p q : V.Obj} {a b : (V.homSpace p q).Obj}, (hoCat.mk a ≅ hoCat.mk b) →
      hoCat.homMk a = hoCat.homMk b := fun i => hoCat.homMk_eq_of_isEquivalentObj
    (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hV _ _) i)
  rw [← e h₁, ← e h₂, ← e h₃]
  exact hoCat.homMk_comp t

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory _root_.HigherCat
  HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

/-- The two legs of a span of fold Segal spaces are jointly a levelwise weak equivalence to the
product of two complete spaces. -/
structure IsPairSpan {n : ℕ} {P A B : NUpleSimplicialSpace.{v} n} (α : P ⟶ A) (β : P ⟶ B) :
    Prop where
  /-- The apex satisfies the Segal conditions. -/
  segal : IsNFoldSegal P
  /-- The target of the first leg is complete. -/
  fst_complete : IsCompleteNFoldSegal A
  /-- The target of the second leg is complete. -/
  snd_complete : IsCompleteNFoldSegal B
  /-- The legs are jointly an equivalence at each level. -/
  weak : ∀ k, IsWeakEquivalence ((lift α β).app k)

/-- An equivalence to a product of complete spaces gives one on the spaces of arrows between two
objects. -/
theorem isWeakEquivalence_lift_homSpaceMap {n : ℕ} {P A B : NUpleSimplicialSpace.{v} (n + 1)}
    (hP : IsNFoldSegal P) (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B)
    (e : P ⟶ A ⊗ B) (he : ∀ k, IsWeakEquivalence (e.app k)) (t t' : P.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (lift ((homSpaceMap (e ≫ fst A B) t t').app k)
      ((homSpaceMap (e ≫ snd A B) t t').app k)) := by
  have kAB : ∀ k, SSet.KanComplex ((A ⊗ B).obj k) := fun k =>
    have : SSet.KanComplex (A.obj k) := hA.1.kanComplex_level k
    have : SSet.KanComplex (B.obj k) := hB.1.kanComplex_level k
    kanComplex_tensor _ _
  have h₁ := isWeakEquivalence_homSpaceMapOfEq_app e (x := t) (x' := t') rfl rfl hP.kanComplex_level
    kAB he k
  rw [homSpaceMapOfEq_rfl] at h₁
  have : IsIso (lift ((homSpaceMap (fst A B) (objMap e t) (objMap e t')).app k)
      ((homSpaceMap (snd A B) (objMap e t) (objMap e t')).app k)) :=
    isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app A B) _ _ _
  have h₂ := h₁.comp (isWeakEquivalence_of_isIso
    (lift ((homSpaceMap (fst A B) (objMap e t) (objMap e t')).app k)
      ((homSpaceMap (snd A B) (objMap e t) (objMap e t')).app k)))
  rw [comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app, ← homSpaceMap_comp,
    ← homSpaceMap_comp] at h₂
  exact h₂

/-- The spaces of arrows between two objects of the apex of a pair span form a pair span. -/
theorem IsPairSpan.homSpace {n : ℕ} {P A B : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A}
    {β : P ⟶ B} (h : IsPairSpan α β) (t t' : P.Obj) :
    IsPairSpan (homSpaceMap α t t') (homSpaceMap β t t') := by
  refine ⟨h.segal.homSpace t t', isCompleteNFoldSegal_homSpace h.fst_complete _ _,
    isCompleteNFoldSegal_homSpace h.snd_complete _ _, fun k => ?_⟩
  have key : ∀ (p : P ⟶ A) (q : P ⟶ B), lift α β ≫ fst A B = p → lift α β ≫ snd A B = q →
      IsWeakEquivalence ((lift (homSpaceMap p t t') (homSpaceMap q t t')).app k) := by
    rintro p q rfl rfl
    exact isWeakEquivalence_lift_homSpaceMap h.segal h.fst_complete h.snd_complete (lift α β)
      h.weak t t' k
  exact key α β (lift_fst α β) (lift_snd α β)

/-- The two short sides of the witnesses over three objects form a pair span. -/
theorem isPairSpan_comp {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    IsPairSpan (X.compFirst x y z) (X.compSecond x y z) :=
  ⟨hX.1.compSpace x y z, isCompleteNFoldSegal_homSpace hX x y, isCompleteNFoldSegal_homSpace hX y z,
    isWeakEquivalence_compEdges hX x y z⟩

variable {n : ℕ} {P A B : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A} {β : P ⟶ B}

/-- The functor to pairs of a pair span is an equivalence. -/
theorem IsPairSpan.isEquivalence (h : IsPairSpan α β) :
    (Functor.prod' (hoCat.map α) (hoCat.map β)).IsEquivalence := by
  have h' := isEquivalence_pairFunctor h.segal h.fst_complete h.snd_complete (lift α β) h.weak
  rwa [lift_fst, lift_snd] at h'

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops
