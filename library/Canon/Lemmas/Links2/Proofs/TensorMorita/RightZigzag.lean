import Canon.Lemmas.Links2.Proofs.TensorMorita.Balanced
import Canon.Lemmas.Links2.Proofs.TensorMorita.Rebracketing
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ZigzagLaws
import Canon.TensorCat.TC.Adjunction

/-!
# The second triangle of an adjunction of bimodule categories

For bimodule categories `F` from `A` to `B` and `G` from `B` to `A` with composites `GF` and `FG`, a
unit and a counit, the conditions `Canon.IsBimoduleZigzagRight` on a balanced functor
`T : G × GF → G` say two things: on `(n, m ⊠ x)` it is `ε (n ⊠ m) ▷ x`, compatibly with all the
structure, and the identity of `G` is induced by the unit from the action of `A` to `T`.

## Main results

* `Published2.Links.TensorMorita.isRebracketing_of_right`: the first part.
* `Published2.Links.TensorMorita.isInducedFunctorIso_of_right`: the second part.
* `Published2.Links.TensorMorita.isBimoduleZigzagRight`: the two parts suffice.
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

private theorem naturality_iff (t : U ≅ V) (s : W ≅ X) {f : U ⟶ W} {g : V ⟶ X} :
    g ≫ s.inv = t.inv ≫ f ↔ f ≫ s.hom = t.hom ≫ g := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, eq_comm]

private theorem balancing_fst_iff (v : U ≅ V) (l : W ≅ X) (u : X ≅ Y) {b : V ⟶ Y} {β : U ⟶ W} :
    b ≫ u.inv ≫ l.inv = v.inv ≫ β ↔ v.hom ≫ b = β ≫ l.hom ≫ u.hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc b, ← Category.assoc v.hom, Iso.comp_inv_eq,
    ← Category.assoc v.hom, Iso.comp_inv_eq, Category.assoc]

private theorem balancing_snd_iff (v : U ≅ V) (u : W ≅ X) (a : Y ≅ X) (r : Y ≅ V) {b : U ⟶ W} :
    r.inv ≫ a.hom ≫ u.inv = v.inv ≫ b ↔ b ≫ u.hom ≫ a.inv ≫ r.hom = v.hom := by
  rw [Iso.eq_inv_comp, ← Category.assoc r.inv, ← Category.assoc v.hom, Iso.comp_inv_eq,
    ← Category.assoc v.hom, ← Iso.eq_comp_inv, ← Category.assoc, ← Category.assoc,
    ← Iso.eq_comp_inv, eq_comm]

private theorem left_iff (w : U ≅ V) (a : X ≅ V) (l : X ≅ Y) (i : U ≅ W) (v : W ≅ Y) :
    l.inv ≫ a.hom ≫ w.inv = v.inv ≫ i.inv ↔ w.hom ≫ a.inv ≫ l.hom = i.hom ≫ v.hom := by
  simpa [Iso.ext_iff] using Iso.symm_eq_iff (α := w ≪≫ a.symm ≪≫ l) (β := i ≪≫ v)

private theorem right_iff (w : U ≅ V) (μ : V ≅ W) (i : U ≅ X) (j : X ≅ Y) (v : Y ≅ W) :
    μ.inv ≫ w.inv = v.inv ≫ j.inv ≫ i.inv ↔ w.hom ≫ μ.hom = i.hom ≫ j.hom ≫ v.hom := by
  simpa [Iso.ext_iff] using Iso.symm_eq_iff (α := w ≪≫ μ) (β := i ≪≫ j ≪≫ v)

private theorem triangle_balancing_iff (v : U ≅ V) (l : W ≅ X) (u : X ≅ Y) (a : Y ≅ V)
    {β : U ⟶ W} {z : U ⟶ U} (hz : z = 𝟙 U) :
    a.inv ≫ u.inv ≫ l.inv = v.inv ≫ z ≫ β ↔ β ≫ l.hom ≫ u.hom ≫ a.hom = v.hom := by
  rw [hz, Category.id_comp, Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq,
    Iso.comp_inv_eq, Iso.comp_inv_eq, Category.assoc, Category.assoc, eq_comm]

private theorem triangle_left_iff (i : U ≅ V) (v : V ≅ W) (w : U ≅ X) (μ : W ≅ X) {z : X ⟶ X}
    (hz : z = 𝟙 X) {z' : V ⟶ V} (hz' : z' = 𝟙 V) :
    μ.hom ≫ z ≫ w.inv = v.inv ≫ z' ≫ i.inv ↔ i.hom ≫ v.hom = w.hom ≫ μ.inv := by
  simpa [Iso.ext_iff, hz, hz', eq_comm] using Iso.symm_eq_iff (α := i ≪≫ v) (β := w ≪≫ μ.symm)

private theorem triangle_right_iff (i : U ≅ V) (d : V ≅ W) (v : W ≅ X) (w : U ≅ Y) {a : X ⟶ Y}
    {z : Y ⟶ Y} (hz : z = 𝟙 Y) :
    a ≫ z ≫ w.inv = v.inv ≫ d.inv ≫ i.inv ↔ i.hom ≫ d.hom ≫ v.hom ≫ a = w.hom := by
  rw [hz, Category.id_comp, Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp,
    Iso.eq_inv_comp, Iso.eq_inv_comp]

end Square

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular preservesFiniteColimits_tensorLeft
  preservesFiniteColimits_tensorRight

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}
  {F : FinBimodCat k A B} {G : FinBimodCat k B A} {GF : FinBimodCat k A A} {FG : FinBimodCat k B B}
  {cGF : FinBimodCat.Composite F G GF} {cFG : FinBimodCat.Composite G F FG}
  {η : FinBimodCat.regular A ⟶ GF} {ε : FG ⟶ FinBimodCat.regular B}
  {T : Canon.BimoduleBalancedFunctor k B.toOther.carrier A.toOther.carrier A.toOther.carrier
    G.toOther.carrier GF.toOther.carrier G.toOther.carrier}

/-- In the second triangle, the balanced functor is `(n, m ⊠ x) ↦ ε (n ⊠ m) ▷ x`. -/
theorem isRebracketing_of_right {iso : _} {triangle : _}
    (h : Canon.IsBimoduleZigzagRight (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) T iso triangle) :
    IsRebracketing B.carrier A.carrier (balanced (cFG.toOther.postcomp (toOtherFunctor ε)))
      (FinBimodCat.Composite.leftUnit G).functor cGF.functor (balanced T)
      (fun n' m n => (iso n' m n).symm) where
  naturality_fst {a b} f m n :=
    (naturality_iff (iso a m n) (iso b m n)).2 (h.iso_naturality_left f m n)
  naturality_snd n' {a b} g n :=
    (naturality_iff (iso n' a n) (iso n' b n)).2 (h.iso_naturality_middle n' g n)
  naturality_trd n' m {a b} u :=
    (naturality_iff (iso n' m a) (iso n' m b)).2 (h.iso_naturality_right n' m u)
  balancing_fst n' c m n :=
    (balancing_fst_iff (iso (n' ⊙ᵣ c) m n) ((T.toFunctor.obj n').mapIso (cGF.toOther.leftIso c m n))
      (iso n' (c ⊙ₗ m) n)).2 (h.iso_balance_fst n' c m n)
  balancing_snd n' m d n :=
    (balancing_snd_iff (iso n' (m ⊙ᵣ d) n) (iso n' m (d ⊙ₗ n)) (αₗ _ d n)
      (((MonoidalLeftAction.curriedAction B.carrier G.carrier).mapIso
      ((cFG.toOther.postcomp (toOtherFunctor ε)).rightIso n' m d)).app n)).2
      (h.iso_balance_snd n' m d n)
  left d n' m n :=
    (left_iff (((MonoidalLeftAction.curriedAction B.carrier G.carrier).obj d).mapIso (iso n' m n))
      (αₗ d _ n) (((MonoidalLeftAction.curriedAction B.carrier G.carrier).mapIso
      ((cFG.toOther.postcomp (toOtherFunctor ε)).leftIso d n' m)).app n)
      (T.leftIso d n' _) (iso (d ⊙ₗ n') m n)).2 (h.iso_leftAction d n' m n)
  right n' m n c :=
    (right_iff (((MonoidalRightAction.curriedAction A.carrier G.carrier).obj c).mapIso (iso n' m n))
      (BimoduleCategory.middleAssocIso _ n c) (T.rightIso n' _ c)
      ((T.toFunctor.obj n').mapIso (cGF.toOther.rightIso m n c)) (iso n' m (n ⊙ᵣ c))).2
      (h.iso_rightAction n' m n c)

/-- In the second triangle, the unit induces the identity from the action of `A` to the balanced
functor. -/
theorem isInducedFunctorIso_of_right {iso : _} {triangle : _}
    (h : Canon.IsBimoduleZigzagRight (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) T iso triangle) :
    IsInducedFunctorIso (FinBimodCat.Composite.rightUnit G).functor (balanced T) (𝟙 G) η (𝟙 G)
      (fun n c => (triangle n c).symm) := by
  refine ⟨?_, fun n β (c : A.carrier) => ?_, fun d n (c : A.carrier) => ?_,
    fun n (c : A.carrier) c' => ?_⟩
  · intro n n' (c : A.carrier) (c' : A.carrier) g (f : c ⟶ c')
    have h₁ := (naturality_iff (triangle n c) (triangle n' c)).2 (h.triangle_naturality_left g c)
    have h₂ := (naturality_iff (triangle n' c) (triangle n' c')).2
      (h.triangle_naturality_right n' f)
    change (g ⊵ᵣ c ≫ n' ⊴ᵣ f) ≫ (triangle n' c').inv = (triangle n c).inv ≫
      (T.toFunctor.map g).app (η.toFunctor.obj c) ≫ (T.toFunctor.obj n').map (η.toFunctor.map f)
    rw [Category.assoc]
    erw [h₂, reassoc_of% h₁]
  · exact (triangle_balancing_iff (triangle (n ⊙ᵣ β) c)
      ((T.toFunctor.obj n).mapIso (Functor.LeftLinear.μₗIso η.toFunctor β c)) (triangle n (β ⊗ c))
      (αᵣ n β c) (congrArg (fun t => t.app (η.toFunctor.obj c)) (T.toFunctor.map_id (n ⊙ᵣ β)))).2
      (h.triangle_balance n β c)
  · exact (triangle_left_iff (T.leftIso d n (η.toFunctor.obj c)) (triangle (d ⊙ₗ n) c)
      (((MonoidalLeftAction.curriedAction B.carrier G.carrier).obj d).mapIso (triangle n c))
      (BimoduleCategory.middleAssocIso d n c) rfl
      (congrArg (fun t => t.app (η.toFunctor.obj c)) (T.toFunctor.map_id (d ⊙ₗ n)))).2
      (h.triangle_leftAction d n c)
  · exact (triangle_right_iff (T.rightIso n (η.toFunctor.obj c) c')
      ((T.toFunctor.obj n).mapIso (Functor.RightLinear.μᵣIso η.toFunctor c c'))
      (triangle n (c ⊗ c'))
      (((MonoidalRightAction.curriedAction A.carrier G.carrier).obj c').mapIso (triangle n c))
      rfl).2 (h.triangle_rightAction n c c')

/-- A balanced functor that is `(n, m ⊠ x) ↦ ε (n ⊠ m) ▷ x`, and to which the unit induces the
identity from the action of `A`, gives the second triangle. -/
theorem isBimoduleZigzagRight {iso : _} {e : _}
    (h : IsRebracketing B.carrier A.carrier (balanced (cFG.toOther.postcomp (toOtherFunctor ε)))
      (FinBimodCat.Composite.leftUnit G).functor cGF.functor (balanced T) iso)
    (he : IsInducedFunctorIso (FinBimodCat.Composite.rightUnit G).functor (balanced T) (𝟙 G) η
      (𝟙 G) e) :
    Canon.IsBimoduleZigzagRight (C := A.carrier) (D := B.carrier) (M := F.carrier)
      (N := G.carrier) (P := GF.carrier) (Q := FG.carrier) cGF.toOther cFG.toOther
      (toOtherFunctor η) (toOtherFunctor ε) T (fun n' m n => (iso n' m n).symm)
      (fun n c => (e n c).symm) := by
  obtain ⟨hn, hb, hl, hr⟩ := he
  refine ⟨fun {a b} f m n => ?_, fun n' {a b} f n => ?_, fun n' m {a b} f => ?_,
    fun n' c m n => ?_, fun n' m d n => ?_, fun d n' m n => ?_, fun n' m n c => ?_,
    fun {n n'} g c => ?_, fun n {c c'} f => ?_, fun n β (c : A.carrier) => ?_,
    fun d n (c : A.carrier) => ?_, fun n (c : A.carrier) c' => ?_⟩
  · exact (naturality_iff (iso a m n).symm (iso b m n).symm).1 (h.naturality_fst f m n)
  · exact (naturality_iff (iso n' a n).symm (iso n' b n).symm).1 (h.naturality_snd n' f n)
  · exact (naturality_iff (iso n' m a).symm (iso n' m b).symm).1 (h.naturality_trd n' m f)
  · exact (balancing_fst_iff (iso (n' ⊙ᵣ c) m n).symm
      ((T.toFunctor.obj n').mapIso (cGF.toOther.leftIso c m n)) (iso n' (c ⊙ₗ m) n).symm).1
      (h.balancing_fst n' c m n)
  · exact (balancing_snd_iff (iso n' (m ⊙ᵣ d) n).symm (iso n' m (d ⊙ₗ n)).symm (αₗ _ d n)
      (((MonoidalLeftAction.curriedAction B.carrier G.carrier).mapIso
        ((cFG.toOther.postcomp (toOtherFunctor ε)).rightIso n' m d)).app n)).1
      (h.balancing_snd n' m d n)
  · exact (left_iff (((MonoidalLeftAction.curriedAction B.carrier G.carrier).obj d).mapIso
        (iso n' m n).symm) (αₗ d _ n)
      (((MonoidalLeftAction.curriedAction B.carrier G.carrier).mapIso
        ((cFG.toOther.postcomp (toOtherFunctor ε)).leftIso d n' m)).app n)
      (T.leftIso d n' _) (iso (d ⊙ₗ n') m n).symm).1 (h.left d n' m n)
  · exact (right_iff (((MonoidalRightAction.curriedAction A.carrier G.carrier).obj c).mapIso
        (iso n' m n).symm) (BimoduleCategory.middleAssocIso _ n c) (T.rightIso n' _ c)
      ((T.toFunctor.obj n').mapIso (cGF.toOther.rightIso m n c)) (iso n' m (n ⊙ᵣ c)).symm).1
      (h.right n' m n c)
  · refine (naturality_iff (e n c).symm (e n' c).symm).1 ?_
    have h₁ : (g ⊵ᵣ c ≫ n' ⊴ᵣ 𝟙 c) ≫ (e n' c).hom = (e n c).hom ≫
        (T.toFunctor.map g).app (η.toFunctor.obj c) ≫
          (T.toFunctor.obj n').map (η.toFunctor.map (𝟙 c)) :=
      hn g (𝟙 c)
    rw [MonoidalRightAction.actionHomRight_id, Category.comp_id] at h₁
    erw [η.toFunctor.map_id, (T.toFunctor.obj n').map_id, Category.comp_id] at h₁
    exact h₁
  · refine (naturality_iff (e n c).symm (e n c').symm).1 ?_
    have h₁ : (𝟙 n ⊵ᵣ c ≫ n ⊴ᵣ f) ≫ (e n c').hom = (e n c).hom ≫
        (T.toFunctor.map (𝟙 n)).app (η.toFunctor.obj c) ≫
          (T.toFunctor.obj n).map (η.toFunctor.map f) :=
      hn (𝟙 n) f
    rw [MonoidalRightAction.id_actionHomLeft, Category.id_comp] at h₁
    erw [T.toFunctor.map_id, Category.id_comp] at h₁
    exact h₁
  · exact (triangle_balancing_iff (e (n ⊙ᵣ β) c).symm
      ((T.toFunctor.obj n).mapIso (Functor.LeftLinear.μₗIso η.toFunctor β c))
      (e n (β ⊗ c : A.carrier)).symm
      (αᵣ n β c) (congrArg (fun t => t.app (η.toFunctor.obj c)) (T.toFunctor.map_id (n ⊙ᵣ β)))).1
      (hb n β c)
  · exact (triangle_left_iff (T.leftIso d n (η.toFunctor.obj c)) (e (d ⊙ₗ n) c).symm
      (((MonoidalLeftAction.curriedAction B.carrier G.carrier).obj d).mapIso (e n c).symm)
      (BimoduleCategory.middleAssocIso d n c) rfl
      (congrArg (fun t => t.app (η.toFunctor.obj c)) (T.toFunctor.map_id (d ⊙ₗ n)))).1
      (hl d n c)
  · exact (triangle_right_iff (T.rightIso n (η.toFunctor.obj c) c')
      ((T.toFunctor.obj n).mapIso (Functor.RightLinear.μᵣIso η.toFunctor c c'))
      (e n (c ⊗ c' : A.carrier)).symm
      (((MonoidalRightAction.curriedAction A.carrier G.carrier).obj c').mapIso (e n c).symm) rfl).1
      (hr n c c')

end Published2.Links.TensorMorita
