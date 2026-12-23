import Canon.Lemmas.Links2.Proofs.TensorMorita.Balanced
import Canon.Lemmas.Links2.Proofs.TensorMorita.Rebracketing
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ZigzagLaws
import Canon.TensorCat.TC.Adjunction

/-!
# The first triangle of an adjunction of bimodule categories

For bimodule categories `F` from `A` to `B` and `G` from `B` to `A` with composites `GF` and `FG`, a
unit and a counit, the conditions `Canon.IsBimoduleZigzagLeft` on a balanced functor
`T : GF × F → F` say two things: on `(m ⊠ n, x)` it is `m ◁ ε (n ⊠ x)`, compatibly with all the
structure, and the identity of `F` is induced by the unit from the action of `A` to `T`.

## Main results

* `Published2.Links.TensorMorita.isRebracketing_of_left`: the first part.
* `Published2.Links.TensorMorita.isInducedFunctorIso_of_left`: the second part.
* `Published2.Links.TensorMorita.isBimoduleZigzagLeft`: the two parts suffice.
-/

noncomputable section

universe w v u

namespace Published2.Links.TensorMorita

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open FinBimodCat (toOtherFunctor)

section Square

variable {C : Type u} [Category.{v} C] {U V W X Y Z : C}

private theorem comp_inv_iff (t : W ≅ X) {p : U ⟶ V} {q : V ⟶ X} {r : U ⟶ Y} {s : Y ⟶ W} :
    p ≫ q ≫ t.inv = r ≫ s ↔ p ≫ q = r ≫ s ≫ t.hom := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]

private theorem inv_inv_comp_iff (i : U ≅ V) (j : V ≅ W) (t : X ≅ Y) {f : U ⟶ Y} {g : W ⟶ X} :
    j.inv ≫ i.inv ≫ f = g ≫ t.hom ↔ f ≫ t.inv = i.hom ≫ j.hom ≫ g := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, Iso.comp_inv_eq, Category.assoc, Category.assoc]

private theorem inv_comp_iff (i : U ≅ V) (t : X ≅ Y) (a : X ≅ Z) {f : U ⟶ Z} {g : V ⟶ Y} :
    i.inv ≫ f = g ≫ t.inv ≫ a.hom ↔ f ≫ a.inv ≫ t.hom = i.hom ≫ g := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, ← Iso.comp_inv_eq, ← Category.assoc,
    Iso.eq_comp_inv]

private theorem naturality_iff (t : U ≅ V) (s : W ≅ X) {f : U ⟶ W} {g : V ⟶ X} :
    g ≫ s.inv = t.inv ≫ f ↔ f ≫ s.hom = t.hom ≫ g := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, eq_comm]

private theorem balancing_iff (d : U ≅ V) (v : U ≅ W) (u : Y ≅ X) {a : W ⟶ X} {b : V ⟶ Y}
    {z : Y ⟶ Y} (hz : z = 𝟙 Y) :
    a ≫ u.inv ≫ z = v.inv ≫ d.hom ≫ b ↔ d.inv ≫ v.hom ≫ a = b ≫ u.hom := by
  rw [hz, Category.comp_id, Iso.eq_inv_comp, Iso.inv_comp_eq, ← Category.assoc, Iso.comp_inv_eq,
    Category.assoc]

private theorem leftAction_iff (i : U ≅ V) (d : V ≅ W) (v : W ≅ X) (w : U ≅ Y) {a : X ⟶ Y}
    {z : Y ⟶ Y} (hz : z = 𝟙 Y) :
    a ≫ z ≫ w.inv = v.inv ≫ d.inv ≫ i.inv ↔ i.hom ≫ d.hom ≫ v.hom ≫ a = w.hom := by
  rw [hz, Category.id_comp, Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp,
    Iso.eq_inv_comp, Iso.eq_inv_comp]

private theorem rightAction_iff (i : U ≅ V) (v : V ≅ W) (w : U ≅ X) (μ : X ≅ W) {z : X ⟶ X}
    (hz : z = 𝟙 X) {z' : V ⟶ V} (hz' : z' = 𝟙 V) :
    μ.inv ≫ z ≫ w.inv = v.inv ≫ z' ≫ i.inv ↔ i.hom ≫ v.hom = w.hom ≫ μ.hom := by
  rw [hz, hz', Category.id_comp, Category.id_comp, Iso.comp_inv_eq, Category.assoc,
    Iso.eq_inv_comp, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]

end Square

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular preservesFiniteColimits_tensorLeft
  preservesFiniteColimits_tensorRight

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}
  {F : FinBimodCat k A B} {G : FinBimodCat k B A} {GF : FinBimodCat k A A} {FG : FinBimodCat k B B}
  {cGF : FinBimodCat.Composite F G GF} {cFG : FinBimodCat.Composite G F FG}
  {η : FinBimodCat.regular A ⟶ GF} {ε : FG ⟶ FinBimodCat.regular B}
  {T : Canon.BimoduleBalancedFunctor k A.toOther.carrier A.toOther.carrier B.toOther.carrier
    GF.toOther.carrier F.toOther.carrier F.toOther.carrier}

/-- In the first triangle, the balanced functor is `(m ⊠ n, x) ↦ m ◁ ε (n ⊠ x)`. -/
theorem isRebracketing_of_left {iso : _} {triangle : _}
    (h : Canon.IsBimoduleZigzagLeft (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) T iso triangle) :
    IsRebracketing A.carrier B.carrier cGF.functor (balanced T)
      (balanced (cFG.toOther.postcomp (toOtherFunctor ε)))
      (FinBimodCat.Composite.rightUnit F).functor iso where
  naturality_fst f n x := h.iso_naturality_left f n x
  naturality_snd m _ _ g x := h.iso_naturality_middle m g x
  naturality_trd m n _ _ u := h.iso_naturality_right m n u
  balancing_fst m β n x :=
    (comp_inv_iff (((MonoidalRightAction.curriedAction B.carrier F.carrier).mapIso
      ((cFG.toOther.postcomp (toOtherFunctor ε)).leftIso β n x)).app m)).2
      (h.iso_balance_fst m β n x)
  balancing_snd m n γ x := (h.iso_balance_snd m n γ x).symm
  left α m n x :=
    (inv_inv_comp_iff (T.leftIso α ((cGF.functor.functor.obj m).obj n) x)
      ((T.toFunctor.mapIso (cGF.toOther.leftIso α m n)).app x)
      (BimoduleCategory.middleAssocIso α m _)).2
      (h.iso_leftAction α m n x)
  right m n x d :=
    (inv_comp_iff (T.rightIso ((cGF.functor.functor.obj m).obj n) x d)
      (((MonoidalRightAction.curriedAction B.carrier F.carrier).mapIso
      ((cFG.toOther.postcomp (toOtherFunctor ε)).rightIso n x d)).app m) (αᵣ m _ d)).2
      (h.iso_rightAction m n x d)

/-- In the first triangle, the unit induces the identity from the action of `A` to the balanced
functor. -/
theorem isInducedFunctorIso_of_left {iso : _} {triangle : _}
    (h : Canon.IsBimoduleZigzagLeft (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) T iso triangle) :
    IsInducedFunctorIso (FinBimodCat.Composite.leftUnit F).functor (balanced T) η (𝟙 F) (𝟙 F)
      (fun c x => (triangle c x).symm) := by
  refine ⟨?_, fun (c : A.carrier) β x => ?_, fun a (c : A.carrier) x => ?_,
    fun (c : A.carrier) x b => ?_⟩
  · intro (c : A.carrier) (c' : A.carrier) x x' (f : c ⟶ c') g
    have h₁ := (naturality_iff (triangle c x) (triangle c' x)).2 (h.triangle_naturality_left f x)
    have h₂ := (naturality_iff (triangle c' x) (triangle c' x')).2
      (h.triangle_naturality_right c' g)
    change (f ⊵ₗ x ≫ c' ⊴ₗ g) ≫ (triangle c' x').inv = (triangle c x).inv ≫
      (T.toFunctor.map (η.toFunctor.map f)).app x ≫ (T.toFunctor.obj (η.toFunctor.obj c')).map g
    rw [Category.assoc]
    erw [h₂, reassoc_of% h₁]
  · exact (balancing_iff
      ((T.toFunctor.mapIso (Functor.RightLinear.μᵣIso η.toFunctor c β)).app x).symm
      (triangle _ x) (triangle c (β ⊙ₗ x)) ((T.toFunctor.obj _).map_id _)).2
      (h.triangle_balance c β x)
  · exact (leftAction_iff (T.leftIso a (η.toFunctor.obj c) x)
      ((T.toFunctor.mapIso (Functor.LeftLinear.μₗIso η.toFunctor a c)).app x) (triangle _ x)
      (((MonoidalLeftAction.curriedAction A.carrier F.carrier).obj a).mapIso (triangle c x))
      rfl).2 (h.triangle_leftAction a c x)
  · exact (rightAction_iff (T.rightIso (η.toFunctor.obj c) x b) (triangle c (x ⊙ᵣ b))
      (((MonoidalRightAction.curriedAction B.carrier F.carrier).obj b).mapIso (triangle c x))
      (BimoduleCategory.middleAssocIso c x b) rfl ((T.toFunctor.obj _).map_id _)).2
      (h.triangle_rightAction c x b)

/-- A balanced functor that is `(m ⊠ n, x) ↦ m ◁ ε (n ⊠ x)`, and to which the unit induces the
identity from the action of `A`, gives the first triangle. -/
theorem isBimoduleZigzagLeft {iso : _} {e : _}
    (h : IsRebracketing A.carrier B.carrier cGF.functor (balanced T)
      (balanced (cFG.toOther.postcomp (toOtherFunctor ε)))
      (FinBimodCat.Composite.rightUnit F).functor iso)
    (he : IsInducedFunctorIso (FinBimodCat.Composite.leftUnit F).functor (balanced T) η (𝟙 F)
      (𝟙 F) e) :
    Canon.IsBimoduleZigzagLeft (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) T iso (fun c x => (e c x).symm) := by
  obtain ⟨hn, hb, hl, hr⟩ := he
  refine ⟨h.naturality_fst, h.naturality_snd, h.naturality_trd, fun m β n x => ?_,
    fun m n γ x => (h.balancing_snd m n γ x).symm, fun α m n x => ?_, fun m n x d => ?_,
    fun {c c'} f x => ?_, fun c {x x'} g => ?_, fun c β x => ?_, fun a c x => ?_, fun c x b => ?_⟩
  · exact (comp_inv_iff (((MonoidalRightAction.curriedAction B.carrier F.carrier).mapIso
      ((cFG.toOther.postcomp (toOtherFunctor ε)).leftIso β n x)).app m)).1
      (h.balancing_fst m β n x)
  · exact (inv_inv_comp_iff (T.leftIso α ((cGF.functor.functor.obj m).obj n) x)
      ((T.toFunctor.mapIso (cGF.toOther.leftIso α m n)).app x)
      (BimoduleCategory.middleAssocIso α m _)).1 (h.left α m n x)
  · exact (inv_comp_iff (T.rightIso ((cGF.functor.functor.obj m).obj n) x d)
      (((MonoidalRightAction.curriedAction B.carrier F.carrier).mapIso
        ((cFG.toOther.postcomp (toOtherFunctor ε)).rightIso n x d)).app m) (αᵣ m _ d)).1
      (h.right m n x d)
  · refine (naturality_iff (e c x).symm (e c' x).symm).1 ?_
    have h₁ : (f ⊵ₗ x ≫ c' ⊴ₗ 𝟙 x) ≫ (e c' x).hom = (e c x).hom ≫
        (T.toFunctor.map (η.toFunctor.map f)).app x ≫
          (T.toFunctor.obj (η.toFunctor.obj c')).map (𝟙 x) :=
      hn f (𝟙 x)
    rw [MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h₁
    erw [(T.toFunctor.obj (η.toFunctor.obj c')).map_id, Category.comp_id] at h₁
    exact h₁
  · refine (naturality_iff (e c x).symm (e c x').symm).1 ?_
    have h₁ : (𝟙 c ⊵ₗ x ≫ c ⊴ₗ g) ≫ (e c x').hom = (e c x).hom ≫
        (T.toFunctor.map (η.toFunctor.map (𝟙 c))).app x ≫
          (T.toFunctor.obj (η.toFunctor.obj c)).map g :=
      hn (𝟙 c) g
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp] at h₁
    erw [η.toFunctor.map_id, T.toFunctor.map_id, Category.id_comp] at h₁
    exact h₁
  · exact (balancing_iff
      ((T.toFunctor.mapIso (Functor.RightLinear.μᵣIso η.toFunctor c β)).app x).symm
      (e _ x).symm (e c (β ⊙ₗ x)).symm ((T.toFunctor.obj _).map_id _)).1 (hb c β x)
  · exact (leftAction_iff (T.leftIso a (η.toFunctor.obj c) x)
      ((T.toFunctor.mapIso (Functor.LeftLinear.μₗIso η.toFunctor a c)).app x) (e _ x).symm
      (((MonoidalLeftAction.curriedAction A.carrier F.carrier).obj a).mapIso (e c x).symm)
      rfl).1 (hl a c x)
  · exact (rightAction_iff (T.rightIso (η.toFunctor.obj c) x b) (e c (x ⊙ᵣ b)).symm
      (((MonoidalRightAction.curriedAction B.carrier F.carrier).obj b).mapIso (e c x).symm)
      (BimoduleCategory.middleAssocIso c x b) rfl ((T.toFunctor.obj _).map_id _)).1 (hr c x b)

end Published2.Links.TensorMorita
