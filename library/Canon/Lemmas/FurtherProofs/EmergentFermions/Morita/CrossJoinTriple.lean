/-
The half-braiding at a product of three actions.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CocycleIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CrossJoinNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.JoinPass

/-!
# Half-braidings at products of three actions

Let `M` be a module 2-category over `C` and let `Y` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. At a product of three actions the half-braiding is
composed of those at the factors, whether the first two or the last two are joined first.

* `FurtherProofs.EmergentFermions.joinAlong`: the half-braiding at a tensor product, before one at
  a third action.
* `FurtherProofs.EmergentFermions.legsComm_crossJoin`: the two ways to join three actions agree.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {a b c d : Q}

/-- Commuting 2-morphisms between the legs of squares, with other first ends. -/
theorem core_legsFurther {x₀ x y : a ⟶ b} {x' : c ⟶ d} {u v : a ⟶ c} {u' v' : b ⟶ d}
    {U : u ≫ x' ≅ x ≫ u'} {V : v ≫ x' ≅ x₀ ≫ v'} {U₁ : u ≫ x' ≅ y ≫ u'} {V₁ : v ≫ x' ≅ y ≫ v'}
    {r : x₀ ≅ x} {p : x ⟶ y} {q : x₀ ⟶ y} {s : u ⟶ v} {t : u' ⟶ v'}
    (h : LegsComm U (conjSquare V r (Iso.refl x')) s t) (hU : SquareComm U U₁ p (𝟙 x'))
    (hV : SquareComm V V₁ q (𝟙 x')) (e : r.hom ≫ p = q) : LegsComm U₁ V₁ s t := by
  subst e
  unfold SquareComm at hU hV
  unfold LegsComm at h ⊢
  simp only [Bicategory.whiskerLeft_id, Category.id_comp] at hU hV
  rw [hU, hV]
  simp only [conjSquare, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_inv,
    Iso.symm_hom, Bicategory.whiskerLeft_id, Category.id_comp, comp_whiskerRight] at h ⊢
  rw [reassoc_of% h, Category.assoc, whisker_exchange]

/-- Squares with further and further ends, the second end of which stays. -/
theorem core_squareFurther {x₁ x₂ x₃ x₄ : a ⟶ b} {z : c ⟶ d} {e : Q} {y₂ : c ⟶ e}
    {y₃ : e ⟶ d} {u : a ⟶ c} {v : b ⟶ d} {n₁ : u ≫ z ≅ x₁ ≫ v} {n₂ : u ≫ y₂ ≫ y₃ ≅ x₂ ≫ v}
    {n₃ : u ≫ y₂ ≫ y₃ ≅ x₃ ≫ v} {n₄ : u ≫ y₂ ≫ y₃ ≅ x₄ ≫ v} {p₁ : x₁ ⟶ x₂} {p₂ : x₂ ⟶ x₃}
    {p₃ : x₃ ⟶ x₄} {q : z ⟶ y₂ ≫ y₃} (h₁ : SquareComm n₁ n₂ p₁ q)
    (h₂ : SquareComm n₂ n₃ p₂ (𝟙 y₂ ▷ y₃)) (h₃ : SquareComm n₃ n₄ p₃ (𝟙 (y₂ ≫ y₃))) :
    SquareComm n₁ n₄ (p₁ ≫ p₂ ≫ p₃) q := by
  simpa using h₁.comp (h₂.comp h₃)

/-- A square followed by an isomorphism of its first end. -/
theorem core_squareEnd {x y : a ⟶ b} {z : c ⟶ d} {u : a ⟶ c} {v : b ⟶ d} (n : u ≫ z ≅ x ≫ v)
    (e : x ≅ y) : SquareComm n (n ≪≫ whiskerRightIso e v) e.hom (𝟙 z) := by
  simp [SquareComm]

/-- Two squares, the last ends of which end with the image of an identity. -/
theorem core_squareLast {R : Type u₂} [Bicategory.{w₂, v₂} R] (T : R ⥤ᵖ Q) {o p : R}
    {x₁ x₂ x₃ : a ⟶ b} {y : c ⟶ T.obj o} {z : o ⟶ p} {z₀ : c ⟶ T.obj p} {u : a ⟶ c}
    {v : b ⟶ T.obj p} {n₁ : u ≫ z₀ ≅ x₁ ≫ v} {n₂ : u ≫ y ≫ T.map z ≅ x₂ ≫ v}
    {n₃ : u ≫ y ≫ T.map z ≅ x₃ ≫ v} {p₁ : x₁ ⟶ x₂} {p₂ : x₂ ⟶ x₃} {q : z₀ ⟶ y ≫ T.map z}
    (h₁ : SquareComm n₁ n₂ p₁ q) (h₂ : SquareComm n₂ n₃ p₂ (y ◁ T.map₂ (𝟙 z))) :
    SquareComm n₁ n₃ (p₁ ≫ p₂) q := by
  simpa using h₁.comp h₂

/-- The cocycle law between further ends. -/
theorem core_cocycleEnds {x₀ x₁ : a ⟶ d} {y : a ⟶ b} {z : b ⟶ d} {y₁ : b ⟶ c} {y₂ : c ⟶ d}
    {y₀ : a ⟶ c} {z₀ : b ⟶ d} {r : x₀ ⟶ x₁} {p : x₁ ⟶ y₀ ≫ y₂} {p' : y₀ ⟶ y ≫ y₁} {q : x₀ ⟶ y ≫ z₀}
    {q' : z₀ ⟶ z} (μ : z ≅ y₁ ≫ y₂)
    (h : r ≫ p ≫ p' ▷ y₂ = q ≫ y ◁ (q' ≫ μ.hom) ≫ (α_ y y₁ y₂).inv) :
    r ≫ p ≫ p' ▷ y₂ ≫ (α_ y y₁ y₂ ≪≫ whiskerLeftIso y μ.symm).hom = q ≫ y ◁ q' := by
  rw [← Category.assoc p, ← Category.assoc r, h]
  simp

variable {P : Type u₂} [Bicategory.{w₂, v₂} P] (G : P ⥤ᵖ Q)

/-- Commuting 2-morphisms between the legs of composites of squares, the factors of which are
read. -/
theorem core_threeSquares {w₀ w₁ w₂ w₃ : P} {d₀ d₁ d₂ d₃ e₁ : Q} {E : P}
    {h₀ h₀' : G.obj w₀ ⟶ d₀} {h₁ : G.obj w₁ ⟶ d₁} {h₂ : G.obj w₂ ⟶ d₂} {h₃ : G.obj w₃ ⟶ d₃}
    {l : G.obj E ⟶ e₁} {f₁ f₁' : w₀ ⟶ w₁} {f₂ : w₁ ⟶ w₂} {f₃ : w₂ ⟶ w₃} {g₀ : w₀ ⟶ w₀}
    {g₁ g₁' : w₀ ⟶ E} {g₂ : E ⟶ w₃} {u₁ u₁' : d₀ ⟶ d₁} {u₂ : d₁ ⟶ d₂} {u₃ : d₂ ⟶ d₃} {v₀ : d₀ ⟶ d₀}
    {v₁ v₁' : d₀ ⟶ e₁} {v₂ : e₁ ⟶ d₃}
    {n₁ : G.map f₁ ≫ h₁ ≅ h₀ ≫ u₁} {n₁' : G.map f₁' ≫ h₁ ≅ h₀ ≫ u₁'} {n₂ : G.map f₂ ≫ h₂ ≅ h₁ ≫ u₂}
    {n₃ : G.map f₃ ≫ h₃ ≅ h₂ ≫ u₃} {m₀ : G.map g₀ ≫ h₀' ≅ h₀ ≫ v₀} {m₁ : G.map g₁ ≫ l ≅ h₀' ≫ v₁}
    {m₁' : G.map g₁' ≫ l ≅ h₀' ≫ v₁'} {m₂ : G.map g₂ ≫ h₃ ≅ l ≫ v₂} {r : h₀' ≅ h₀}
    {r₁ : f₁ ≅ f₁'} {r₁' : u₁ ≅ u₁'} {s₀ : g₀ ≅ 𝟙 w₀} {s₀' : v₀ ≅ 𝟙 d₀} {s₁ : g₁ ≅ g₁'}
    {s₁' : v₁ ≅ v₁'} {J : f₁' ≫ f₂ ≫ f₃ ≅ g₁' ≫ g₂} {J' : u₁' ≫ u₂ ≫ u₃ ≅ v₁' ≫ v₂}
    (k₁ : LegsComm n₁ n₁' (G.map₂ r₁.hom) r₁'.hom)
    (k₀ : LegsComm m₀ (underUnit G r) (G.map₂ s₀.hom) s₀'.hom)
    (k₂ : LegsComm m₁ m₁' (G.map₂ s₁.hom) s₁'.hom)
    (h : LegsComm (underComp G n₁ (underComp G n₂ n₃)) (underComp G m₀ (underComp G m₁ m₂))
      (G.map₂ (whiskerRightIso r₁ _ ≪≫ J ≪≫
        (readComp s₀ (whiskerRightIso s₁ _) ≪≫ λ_ _).symm).hom)
      (whiskerRightIso r₁' _ ≪≫ J' ≪≫ (readComp s₀' (whiskerRightIso s₁' _) ≪≫ λ_ _).symm).hom) :
    LegsComm (underComp G n₁' (underComp G n₂ n₃))
      (conjSquare (underComp G m₁' m₂) r (Iso.refl _)) (G.map₂ J.hom) J'.hom := by
  have hr : ∀ {p q : P} {p' q' : Q} {i : G.obj p ⟶ p'} {j : G.obj q ⟶ q'} {f : p ⟶ q} {u : p' ⟶ q'}
      (n : G.map f ≫ j ≅ i ≫ u), LegsComm n n (G.map₂ (𝟙 f)) (𝟙 u) := fun n => by
    rw [G.map₂_id]
    exact LegsComm.refl n
  have a₁ := LegsComm.inv (G.map₂Iso (whiskerRightIso r₁ (f₂ ≫ f₃)))
    (whiskerRightIso r₁' (u₂ ≫ u₃)) ((underComp_legsComm k₁ (hr (underComp G n₂ n₃))).of_eq
      (congrArg G.map₂ (by simp)) (by simp))
  have a₂ := (underComp_legsComm k₀ (underComp_legsComm k₂ (hr m₂))).comp
    (underComp_underUnit_left r (underComp G m₁' m₂))
  refine (a₁.comp (h.comp a₂)).of_eq ?_ ?_
  · simp only [PrelaxFunctor.map₂Iso_inv, ← G.map₂_comp]
    exact congrArg G.map₂ (by simp [readComp])
  · simp [readComp]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A))) (a b c : C) (m : M)

/-- The half-braiding at a tensor product, followed by one at a third action. -/
def joinAlong :
    X.obj.1.map ((pairTrans A a b).app (A.actObj c m)) ≫ crossApp X (MC.tensorObj a b)
        (A.actObj c m) ≫ (A.actBy (MC.tensorObj a b)).map (crossApp X c m) ≅
      (crossApp X a (A.actObj b (A.actObj c m)) ≫ (A.actBy a).map
        (crossApp X b (A.actObj c m) ≫ (A.actBy b).map (crossApp X c m))) ≫
          (pairTrans A a b).app (A.actObj c (X.obj.1.obj m)) :=
  conjSquare (pasteNat (crossJoin X a b (A.actObj c m)) (assocInvIdNat A a b (crossApp X c m)).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((A.actBy a).mapComp _ _).symm) (Iso.refl _)

/-- Joining three commutes with the naturality squares of the half-braiding. -/
theorem legsComm_threeSquares : LegsComm
    (underComp (P := M) (D := M) X.obj.1.toPseudofunctor
      (rightSquare k (evalModule k A) X.braiding.squares (pairPass k A a b) ((comm k A).obj c) m)
      (underComp (P := M) (D := M) X.obj.1.toPseudofunctor
        (natSquare k (evalModule k A) X.braiding.squares (pairPass k A (MC.tensorObj a b) c) m)
        (crossAction X (MC.assocApp a b c) m)))
    (conjSquare (underComp (P := M) (D := M) X.obj.1.toPseudofunctor
      (leftSquare k (evalModule k A) X.braiding.squares ((comm k A).obj a) (pairPass k A b c) m)
      (natSquare k (evalModule k A) X.braiding.squares (pairPass k A a (MC.tensorObj b c)) m))
      (regroupIso k (evalModule k A) X.braiding.squares ((comm k A).obj a) ((comm k A).obj b)
        ((comm k A).obj c) m) (Iso.refl _))
    (X.obj.1.map₂ (joinCell A a b c m).hom) (joinCell A a b c (X.obj.1.obj m)).hom := by
  let B := evalModule k A
  let S := (OppEnd.monoidal k B).toTensorAssociator
  let H := X.braiding
  let P := (comm k A).obj
  have h : LegsComm
      (natSquare k B H.squares (S.tensorHom (pairPass k A a b) (𝟙 (P c)) ≫
        pairPass k A (MC.tensorObj a b) c ≫ (comm k A).map (MC.assocApp a b c)) m)
      (natSquare k B H.squares (S.assocApp (P a) (P b) (P c) ≫
        S.tensorHom (𝟙 (P a)) (pairPass k A b c) ≫ pairPass k A a (MC.tensorObj b c)) m)
      (X.obj.1.map₂ (joinPassApp k A a b c m).hom) (joinPassApp k A a b c (X.obj.1.obj m)).hom :=
    natSquare_map₂ k B H (joinPass k A a b c).hom m
  have e₁ := (natSquare_eq_underComp k B H (S.tensorHom (pairPass k A a b) (𝟙 (P c)))
    (pairPass k A (MC.tensorObj a b) c ≫ (comm k A).map (MC.assocApp a b c)) m).trans
    (congrArg (underComp (P := M) (D := M) _ _) (natSquare_eq_underComp k B H
      (pairPass k A (MC.tensorObj a b) c) ((comm k A).map (MC.assocApp a b c)) m))
  have e₂ := (natSquare_eq_underComp k B H (S.assocApp (P a) (P b) (P c))
    (S.tensorHom (𝟙 (P a)) (pairPass k A b c) ≫ pairPass k A a (MC.tensorObj b c)) m).trans
    (congrArg (underComp (P := M) (D := M) _ _) (natSquare_eq_underComp k B H
      (S.tensorHom (𝟙 (P a)) (pairPass k A b c)) (pairPass k A a (MC.tensorObj b c)) m))
  rw [e₁, e₂] at h
  exact core_threeSquares (P := M) (Q := M) X.obj.1.toPseudofunctor
    (r₁ := OppEnd.readRight k B (pairPass k A a b) (P c) m)
    (r₁' := OppEnd.readRight k B (pairPass k A a b) (P c) (X.obj.1.obj m))
    (s₀ := OppEnd.readAssoc k B (P a) (P b) (P c) m)
    (s₀' := OppEnd.readAssoc k B (P a) (P b) (P c) (X.obj.1.obj m))
    (s₁ := OppEnd.readLeft k B (P a) (pairPass k A b c) m)
    (s₁' := OppEnd.readLeft k B (P a) (pairPass k A b c) (X.obj.1.obj m))
    (OppEnd.core_legsConj (Q := M) (X.obj.1.toPseudofunctor.map₂Iso
      (OppEnd.readRight k B (pairPass k A a b) (P c) m)) _ _)
    (core_legsComm_underUnit (P := M) (D := M) (natSquare_eq_underUnit k B H (P a) (P b) (P c) m))
    (OppEnd.core_legsConj (Q := M) (X.obj.1.toPseudofunctor.map₂Iso
      (OppEnd.readLeft k B (P a) (pairPass k A b c) m)) _ _) h

/-- The naturality square of the half-braiding at a tensor product, split. -/
theorem squareComm_crossJoin : SquareComm
    (natSquare k (evalModule k A) X.braiding.squares (pairPass k A a b) m) (crossJoin X a b m)
    (splitIso k (evalModule k A) (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b))
      m).hom (𝟙 _) :=
  core_squareEnd (Q := M) _ _

/-- The square of joining the first two of three actions, split. -/
theorem squareComm_joinAlong : SquareComm
    (rightSquare k (evalModule k A) X.braiding.squares (pairPass k A a b) ((comm k A).obj c) m)
    (joinAlong X a b c m)
    ((splitIso k (evalModule k A) (X.braiding.monoidality
        ((OppEnd.monoidal k (evalModule k A)).tensorObj ((comm k A).obj a) ((comm k A).obj b))
        ((comm k A).obj c)) m).hom ≫
      (splitIso k (evalModule k A) (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b))
        (A.actObj c m)).hom ▷ (A.actBy a).map ((A.actBy b).map (crossApp X c m)) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ ((A.actBy a).mapComp _ _).symm).hom)
    (splitIso k (evalModule k A) (X.braiding.monoidality ((comm k A).obj (MC.tensorObj a b))
      ((comm k A).obj c)) m).hom :=
  core_squareFurther (Q := M)
    (rightSquare_split k (evalModule k A) X.braiding (pairPass k A a b) ((comm k A).obj c) m)
    ((squareComm_crossJoin X a b (A.actObj c m)).whiskerRight
      (assocInvIdNat A a b (crossApp X c m)).symm)
    (conjSquare_squareComm _ _ (Iso.refl _))

/-- The square of joining the last two of three actions, split. -/
theorem squareComm_joinLast : SquareComm
    (leftSquare k (evalModule k A) X.braiding.squares ((comm k A).obj a) (pairPass k A b c) m)
    (pasteNat (crossObject X a ((pairTrans A b c).app m))
      ((A.actBy a).mapSquare (crossJoin X b c m)))
    ((splitIso k (evalModule k A) (X.braiding.monoidality ((comm k A).obj a)
        ((OppEnd.monoidal k (evalModule k A)).tensorObj ((comm k A).obj b) ((comm k A).obj c)))
          m).hom ≫
      crossApp X a (A.actObj b (A.actObj c m)) ◁ (A.actBy a).map₂ (splitIso k (evalModule k A)
        (X.braiding.monoidality ((comm k A).obj b) ((comm k A).obj c)) m).hom)
    (splitIso k (evalModule k A) (X.braiding.monoidality ((comm k A).obj a)
      ((comm k A).obj (MC.tensorObj b c))) m).hom :=
  core_squareLast (Q := M) (A.actBy a)
    (leftSquare_split k (evalModule k A) X.braiding ((comm k A).obj a) (pairPass k A b c) m)
    ((SquareComm.map (A.actBy a) (squareComm_crossJoin X b c m)).whiskerLeft
      (crossObject X a ((pairTrans A b c).app m)))

/-- **The half-braiding at a product of three actions** does not depend on the two that are joined
first. -/
theorem legsComm_crossJoin : LegsComm
    (underComp (P := M) (D := M) X.obj.1.toPseudofunctor (joinAlong X a b c m)
      (underComp (P := M) (D := M) X.obj.1.toPseudofunctor (crossJoin X (MC.tensorObj a b) c m)
        (crossAction X (MC.assocApp a b c) m)))
    (underComp (P := M) (D := M) X.obj.1.toPseudofunctor
      (pasteNat (crossObject X a ((pairTrans A b c).app m))
        ((A.actBy a).mapSquare (crossJoin X b c m)))
      (crossJoin X a (MC.tensorObj b c) m))
    (X.obj.1.map₂ (joinCell A a b c m).hom) (joinCell A a b c (X.obj.1.obj m)).hom :=
  core_legsFurther (Q := M) (legsComm_threeSquares X a b c m)
    (core_underComp_squareComm (P := M) (D := M) X.obj.1.toPseudofunctor
      ((squareComm_joinAlong X a b c m).sqVPaste
        (core_underComp_squareComm (P := M) (D := M) X.obj.1.toPseudofunctor
          ((squareComm_crossJoin X (MC.tensorObj a b) c m).sqVPaste (SquareComm.refl _)))))
    (core_underComp_squareComm (P := M) (D := M) X.obj.1.toPseudofunctor
      ((squareComm_joinLast X a b c m).sqVPaste (squareComm_crossJoin X a (MC.tensorObj b c) m)))
    (core_cocycleEnds (Q := M) ((A.actBy a).mapComp _ _)
      ((cocycle_iff k (evalModule k A) X.braiding.squares X.braiding.monoidality ((comm k A).obj a)
        ((comm k A).obj b) ((comm k A).obj c)).1 (X.braiding.cocycle ((comm k A).obj a)
          ((comm k A).obj b) ((comm k A).obj c)) m))

end FurtherProofs.EmergentFermions

end
