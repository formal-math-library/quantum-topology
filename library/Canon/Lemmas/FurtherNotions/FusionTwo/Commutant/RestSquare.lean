/-
The exchange of a restored endofunctor with the endofunctors, next to the actions.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.BraidingActionSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestObject

/-!
# The exchange of a restored endofunctor

Let `M` be a module 2-category over `C`, and `X` an endofunctor of `M` over the endofunctors of `M`
that is half-braided with all such endofunctors `Y`. The half-braidings with the actions of objects
of `C` make `X` an endofunctor of `M` over `C`, the restored endofunctor. Endofunctors `G` of `M`
exchange with it, as they do with `X`. This exchange is a square next to each `Y` that exchanges
with the restored endofunctor by the half-braiding of `X`.

* `FurtherNotions.FusionTwo.RestExchange`: such exchanges with `Y`.
* `FurtherNotions.FusionTwo.restPass`: the exchange with `G`, next to `Y`.
* `FurtherNotions.FusionTwo.restPass_naturality`, `FurtherNotions.FusionTwo.restPass_square`: it is natural
  in the object and in `Y`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Exchanging a square that is natural gives a natural square. -/
theorem core_restNatural {a b c d e f a' b' c' d' e' f' : Q} {v : a ⟶ b} {l' : b ⟶ c} {r' : c ⟶ d}
    {l : a ⟶ e} {r : e ⟶ f} {p : f ⟶ d} {v₁ : a' ⟶ b'} {l₁' : b' ⟶ c'} {r₁' : c' ⟶ d'}
    {l₁ : a' ⟶ e'} {r₁ : e' ⟶ f'} {p₁ : f' ⟶ d'} {K : v ≫ l' ≫ r' ≅ (l ≫ r) ≫ p}
    {K₁ : v₁ ≫ l₁' ≫ r₁' ≅ (l₁ ≫ r₁) ≫ p₁} {x : e ⟶ d} {x₁ : e' ⟶ d'} {y : a ⟶ c} {y₁ : a' ⟶ c'}
    {s : x ≅ r ≫ p} {s₁ : x₁ ≅ r₁ ≫ p₁} {t : y ≅ v ≫ l'} {t₁ : y₁ ≅ v₁ ≫ l₁'} {ka : a ⟶ a'}
    {kb : b ⟶ b'} {kc : c ⟶ c'} {kd : d ⟶ d'} {ke : e ⟶ e'} {kf : f ⟶ f'} {T : ka ≫ v₁ ≅ v ≫ kb}
    {B₁ : kb ≫ l₁' ≅ l' ≫ kc} {B₂ : kc ≫ r₁' ≅ r' ≫ kd} {A₁ : ka ≫ l₁ ≅ l ≫ ke}
    {A₂ : ke ≫ r₁ ≅ r ≫ kf} {S : kf ≫ p₁ ≅ p ≫ kd} {N₁ : ke ≫ x₁ ≅ x ≫ kd}
    {N₂ : ka ≫ y₁ ≅ y ≫ kc}
    (h : SquareComm (pasteNat T (pasteNat B₁ B₂)) (pasteNat (pasteNat A₁ A₂) S) K.hom K₁.hom)
    (h₁ : SquareComm N₁ (pasteNat A₂ S) s.hom s₁.hom)
    (h₂ : SquareComm N₂ (pasteNat T B₁) t.hom t₁.hom) :
    SquareComm (pasteNat A₁ N₁) (pasteNat N₂ B₂)
      (Bicategory.conjSquare (invertSquare K) t.symm s.symm).hom
      (Bicategory.conjSquare (invertSquare K₁) t₁.symm s₁.symm).hom :=
  (h₁.whiskerLeft A₁).comp (((SquareComm.associator_inv A₁ A₂ S).comp
    ((SquareComm.inv K K₁ h).comp (SquareComm.associator_inv T B₁ B₂))).comp
      ((SquareComm.inv t t₁ h₂).whiskerRight B₂))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The exchange of the restored endofunctor with `Y` is the half-braiding. -/
abbrev RestExchange (Y : LinearModuleEnd k (evalModule k A)) : Type _ :=
  ∀ m : M, Y.1.χApp (restObj X) m ≅ (X.braiding.app Y).hom.trans.app m

variable {X} {Y Y' : LinearModuleEnd k (evalModule k A)} (r : RestExchange X Y)
  (r' : RestExchange X Y') (G : LinearModuleEnd k A)

/-- The square of the half-braiding with an endofunctor, with the exchange in its place. -/
def restSquare (m : M) :
    G.1.map (Y.1.χApp (restObj X) m) ≫ Y.1.χApp G (X.obj.1.obj m) ≫ Y.1.map (X.obj.1.χApp G m) ≅
      (X.obj.1.χApp G (Y.1.obj m) ≫ X.obj.1.map (Y.1.χApp G m)) ≫
        Y.1.χApp (restObj X) (G.1.obj m) :=
  whiskerRightIso (G.1.map₂Iso (r m)) _ ≪≫ actionSquare (X.braiding.app Y).hom G m ≪≫
    whiskerLeftIso _ (r (G.1.obj m)).symm

/-- The exchange of the restored endofunctor with an endofunctor, next to `Y`. -/
def restPass (m : M) :
    X.obj.1.χApp G (Y.1.obj m) ≫ Y.1.χApp ((OppEnd.monoidal k A).tensorObj (restObj X) G) m ≅
      Y.1.χApp ((OppEnd.monoidal k A).tensorObj G (restObj X)) m ≫ Y.1.map (X.obj.1.χApp G m) :=
  Bicategory.conjSquare (invertSquare (restSquare r G m)) (exchangeSplit Y.1 G (restObj X) m).symm
    (exchangeSplit Y.1 (restObj X) G m).symm

section Natural

variable {m m' : M} (x : m ⟶ m')

/-- The square is natural in the object if the exchange is. -/
theorem restSquare_naturality (hr : ∀ {m m' : M} (x : m ⟶ m'), SquareComm
      (exchangeNat Y.1 (restObj X) x) ((X.braiding.app Y).hom.trans.naturality x) (r m).hom
        (r m').hom) :
    SquareComm
      (pasteNat (G.1.toPseudofunctor.mapSquare (exchangeNat Y.1 (restObj X) x))
        (pasteNat (exchangeNat Y.1 G (X.obj.1.map x))
          (Y.1.toPseudofunctor.mapSquare (exchangeNat X.obj.1 G x))))
      (pasteNat (pasteNat (exchangeNat X.obj.1 G (Y.1.map x))
          (X.obj.1.toPseudofunctor.mapSquare (exchangeNat Y.1 G x)))
        (exchangeNat Y.1 (restObj X) (G.1.map x)))
      (restSquare r G m).hom (restSquare r G m').hom := by
  have h := actionSquare_naturality (P := Y.1.comp X.obj.1) (Q := X.obj.1.comp Y.1)
    (X.braiding.app Y).hom G x
  rw [exchangeNat_composite, exchangeNat_composite] at h
  exact ((SquareComm.map G.1.toPseudofunctor (hr x)).whiskerRight _).comp
    (h.comp ((SquareComm.inv _ _ (hr (G.1.map x))).whiskerLeft _))

/-- The exchange with an endofunctor is natural in the object if that with `Y` is. -/
theorem restPass_naturality (hr : ∀ {m m' : M} (x : m ⟶ m'), SquareComm
      (exchangeNat Y.1 (restObj X) x) ((X.braiding.app Y).hom.trans.naturality x) (r m).hom
        (r m').hom) :
    SquareComm
      (pasteNat (exchangeNat X.obj.1 G (Y.1.map x))
        (exchangeNat Y.1 ((OppEnd.monoidal k A).tensorObj (restObj X) G) x))
      (pasteNat (exchangeNat Y.1 ((OppEnd.monoidal k A).tensorObj G (restObj X)) x)
        (Y.1.toPseudofunctor.mapSquare (exchangeNat X.obj.1 G x)))
      (restPass r G m).hom (restPass r G m').hom :=
  core_restNatural (Q := M) (restSquare_naturality r G x hr)
    (exchangeSplit_naturality Y.1 (restObj X) G x) (exchangeSplit_naturality Y.1 G (restObj X) x)

end Natural

section Action

variable {r r'} {φ : Y ⟶ Y'} (hφ : ∀ m, SquareComm (actionSquare φ.hom (restObj X) m)
  (natSquare k (evalModule k A) X.braiding.squares φ m) (r m).hom (r' m).hom) (m : M)

include hφ

/-- The square is natural in `Y` if the exchange is. -/
theorem restSquare_square :
    SquareComm
      (pasteNat (G.1.toPseudofunctor.mapSquare (actionSquare φ.hom (restObj X) m))
        (pasteNat (actionSquare φ.hom G (X.obj.1.obj m))
          (φ.hom.trans.naturality (X.obj.1.χApp G m)).symm))
      (pasteNat (pasteNat (exchangeNat X.obj.1 G (φ.hom.trans.app m))
          (X.obj.1.toPseudofunctor.mapSquare (actionSquare φ.hom G m)))
        (actionSquare φ.hom (restObj X) (G.1.obj m)))
      (restSquare r G m).hom (restSquare r' G m).hom :=
  ((SquareComm.map G.1.toPseudofunctor (hφ m)).whiskerRight _).comp
    ((squareComm_natSquare X.braiding.squares φ G m).comp
      ((SquareComm.inv _ _ (hφ (G.1.obj m))).whiskerLeft _))

/-- The exchange with an endofunctor is natural in `Y` if that with the restored endofunctor is. -/
theorem restPass_square :
    SquareComm
      (pasteNat (exchangeNat X.obj.1 G (φ.hom.trans.app m))
        (actionSquare φ.hom ((OppEnd.monoidal k A).tensorObj (restObj X) G) m))
      (pasteNat (actionSquare φ.hom ((OppEnd.monoidal k A).tensorObj G (restObj X)) m)
        (φ.hom.trans.naturality (X.obj.1.χApp G m)).symm)
      (restPass r G m).hom (restPass r' G m).hom :=
  core_restNatural (Q := M) (restSquare_square G hφ m)
    (actionSquare_split φ.hom (restObj X) G m) (actionSquare_split φ.hom G (restObj X) m)

end Action

end FurtherNotions.FusionTwo

end
