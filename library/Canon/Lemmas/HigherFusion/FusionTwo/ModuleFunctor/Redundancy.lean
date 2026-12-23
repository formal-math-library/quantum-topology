/-
Two clauses of module 2-functors and module transformations follow from the others.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Module.PrismCancel
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.ActionFaces

/-!
# Redundant clauses of module 2-functors and module transformations

The unit cells `γ` of a module 2-functor form a modification if the associativity cells `ω` do,
and the equation of a module transformation at the unit follows from its equation at
`(a, b, m)`. In both cases the unit axiom at `(I, m)` writes the cell `I ▷ γ_m`, whiskered by
equivalences, as a composite of cells that satisfy the modification law
(`CategoryTheory.Bicategory.SquareComm.of_unitAxiom`), and the action of `I` is faithful on
2-morphisms (`HigherFusion.ActionData.squareComm_of_merge`).

## Main results

* `HigherFusion.ModuleTwoFunctorData.unitCell_naturality`: `γ` is a modification.
* `HigherFusion.ModuleTwoFunctor.transformation_unit`: the equation at the unit.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B]

/-- The unit equation solved for its third cell. -/
theorem core_unitAxiom_solve {P E H K Q R S : B} {e : P ⟶ E} {h : E ⟶ H} {k : H ⟶ K} {a : P ⟶ Q}
    {c : Q ⟶ R} {d : R ⟶ H} {u : R ⟶ S} {x : S ⟶ K} {v : Q ⟶ S} {r : P ⟶ S} {g : E ⟶ K}
    (ω : e ≫ h ≅ a ≫ c ≫ d) (χ : u ≫ x ≅ d ≫ k) (T : c ≫ u ≅ v) (μ : r ≅ a ≫ v)
    (N : h ≫ k ⟶ g) (Y : e ≫ g ⟶ r ≫ x)
    (h₀ : ω.hom ▷ k ⊗≫ (a ≫ c) ◁ χ.inv ⊗≫ a ◁ T.hom ▷ x ⊗≫ μ.inv ▷ x =
      𝟙 _ ⊗≫ e ◁ N ⊗≫ Y) :
    a ◁ T.hom ▷ x = 𝟙 _ ⊗≫ (a ≫ c) ◁ χ.hom ⊗≫ ω.inv ▷ k ⊗≫ e ◁ N ⊗≫ Y ⊗≫ μ.hom ▷ x ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (a ≫ c) ◁ (χ.hom ≫ χ.inv) ⊗≫ a ◁ T.hom ▷ x ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ c) ◁ χ.hom ⊗≫ (ω.inv ≫ ω.hom) ▷ k ⊗≫ (a ≫ c) ◁ χ.inv ⊗≫
          a ◁ T.hom ▷ x ⊗≫ (μ.inv ≫ μ.hom) ▷ x ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ c) ◁ χ.hom ⊗≫ ω.inv ▷ k ⊗≫ (ω.hom ▷ k ⊗≫ (a ≫ c) ◁ χ.inv ⊗≫
          a ◁ T.hom ▷ x ⊗≫ μ.inv ▷ x) ⊗≫ μ.hom ▷ x ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h₀]; bicategory

/-- If the other cells of two unit equations satisfy the modification law, so do the third
cells. -/
theorem SquareComm.of_unitAxiom {P E H K Q R S P' E' H' K' Q' R' S' : B} {lP : P ⟶ P'}
    {lE : E ⟶ E'} {lH : H ⟶ H'} {lK : K ⟶ K'} {lQ : Q ⟶ Q'} {lR : R ⟶ R'} {lS : S ⟶ S'}
    {e : P ⟶ E} {h : E ⟶ H} {k : H ⟶ K} {a : P ⟶ Q} {c : Q ⟶ R} {d : R ⟶ H} {u : R ⟶ S}
    {x : S ⟶ K} {v : Q ⟶ S} {r : P ⟶ S} {g : E ⟶ K} {e' : P' ⟶ E'} {h' : E' ⟶ H'}
    {k' : H' ⟶ K'} {a' : P' ⟶ Q'} {c' : Q' ⟶ R'} {d' : R' ⟶ H'} {u' : R' ⟶ S'} {x' : S' ⟶ K'}
    {v' : Q' ⟶ S'} {r' : P' ⟶ S'} {g' : E' ⟶ K'} {se : lP ≫ e' ≅ e ≫ lE}
    {sh : lE ≫ h' ≅ h ≫ lH} {sk : lH ≫ k' ≅ k ≫ lK} {sa : lP ≫ a' ≅ a ≫ lQ}
    {sc : lQ ≫ c' ≅ c ≫ lR} {sd : lR ≫ d' ≅ d ≫ lH} {su : lR ≫ u' ≅ u ≫ lS}
    {sx : lS ≫ x' ≅ x ≫ lK} {sv : lQ ≫ v' ≅ v ≫ lS} {sr : lP ≫ r' ≅ r ≫ lS}
    {sg : lE ≫ g' ≅ g ≫ lK} (ha : IsEquivalence a)
    (hx : ∃ i : Bicategory.Equivalence S' K', i.hom = x')
    {ω : e ≫ h ≅ a ≫ c ≫ d} {χ : u ≫ x ≅ d ≫ k} {T : c ≫ u ≅ v} {μ : r ≅ a ≫ v}
    {N : h ≫ k ⟶ g} {Y : e ≫ g ⟶ r ≫ x} {ω' : e' ≫ h' ≅ a' ≫ c' ≫ d'} {χ' : u' ≫ x' ≅ d' ≫ k'}
    {T' : c' ≫ u' ≅ v'} {μ' : r' ≅ a' ≫ v'} {N' : h' ≫ k' ⟶ g'} {Y' : e' ≫ g' ⟶ r' ≫ x'}
    (hω : SquareComm (pasteNat se sh) (pasteNat sa (pasteNat sc sd)) ω.hom ω'.hom)
    (hχ : SquareComm (pasteNat su sx) (pasteNat sd sk) χ.hom χ'.hom)
    (hμ : SquareComm sr (pasteNat sa sv) μ.hom μ'.hom)
    (hN : SquareComm (pasteNat sh sk) sg N N')
    (hY : SquareComm (pasteNat se sg) (pasteNat sr sx) Y Y')
    (h₀ : ω.hom ▷ k ⊗≫ (a ≫ c) ◁ χ.inv ⊗≫ a ◁ T.hom ▷ x ⊗≫ μ.inv ▷ x = 𝟙 _ ⊗≫ e ◁ N ⊗≫ Y)
    (h₀' : ω'.hom ▷ k' ⊗≫ (a' ≫ c') ◁ χ'.inv ⊗≫ a' ◁ T'.hom ▷ x' ⊗≫ μ'.inv ▷ x' =
      𝟙 _ ⊗≫ e' ◁ N' ⊗≫ Y') : SquareComm (pasteNat sc su) sv T.hom T'.hom := by
  obtain ⟨i, rfl⟩ := hx
  refine SquareComm.of_whiskerRight sx i.unit.symm
    (SquareComm.of_isEquivalence_whiskerLeft ha sa ?_)
  rw [core_unitAxiom_solve _ _ _ _ _ _ h₀, core_unitAxiom_solve _ _ _ _ _ _ h₀']
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | apply SquareComm.comp
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.leftUnitor_hom _
    | exact SquareComm.leftUnitor_inv _
    | exact SquareComm.rightUnitor_hom _
    | exact SquareComm.rightUnitor_inv _
    | exact SquareComm.refl _
    | exact hχ
    | exact SquareComm.inv _ _ hω
    | exact hN
    | exact hY
    | exact hμ
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight

end CategoryTheory.Bicategory

namespace HigherFusion.ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ActionData MC M)

/-- The action of an automorphism of the unit that is isomorphic to the identity is faithful on
2-morphisms. -/
theorem eq_of_map₂_unit {i j : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (w : i ≅ j)
    (e : i ≅ 𝟙 MC.tensorUnit.unit) {m m' : M} {f g : m ⟶ m'} {p q : f ⟶ g}
    (h : A.act.map₂ (f := i ×ₘ f) (g := j ×ₘ g) (w.hom ×ₘ p) =
      A.act.map₂ (f := i ×ₘ f) (g := j ×ₘ g) (w.hom ×ₘ q)) : p = q := by
  have key (p : f ⟶ g) : A.act.map₂ (f := 𝟙 _ ×ₘ f) (g := 𝟙 _ ×ₘ g)
      (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ p) =
        A.act.map₂ (f := 𝟙 _ ×ₘ f) (g := i ×ₘ f) (e.inv ×ₘ 𝟙 f) ≫
        A.act.map₂ (f := i ×ₘ f) (g := j ×ₘ g) (w.hom ×ₘ p) ≫
        A.act.map₂ (f := j ×ₘ g) (g := 𝟙 _ ×ₘ g) ((w.inv ≫ e.hom) ×ₘ 𝟙 g) := by
    rw [← A.act.map₂_comp, ← A.act.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hn (p : f ⟶ g) : A.act.map₂ (f := 𝟙 _ ×ₘ f) (g := 𝟙 _ ×ₘ g)
      (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ p) ▷ A.unitApp m' ≫ (A.unitNat g).hom =
        (A.unitNat f).hom ≫ A.unitApp m ◁ p := A.unit.hom.naturality_naturality p
  have hm : IsEquivalence (A.unitApp m) := (isEquivalence_app A.unit m).1
  refine hm.whiskerLeft_injective ?_
  rw [← cancel_epi (A.unitNat f).hom, ← hn p, ← hn q, key p, key q, h]

/-- A modification law is recovered from its image under the action of the unit. -/
theorem squareComm_of_actNat {i i' j j' u₀ v₀ : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit}
    {ν₁ : u₀ ≫ i' ≅ i ≫ v₀} {ν₂ : u₀ ≫ j' ≅ j ≫ v₀} {α : i ≅ j} {α' : i' ≅ j'}
    (hα : SquareComm ν₁ ν₂ α.hom α'.hom) (e : u₀ ≫ i' ≅ 𝟙 MC.tensorUnit.unit)
    {a b a' b' : M} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm (A.actNat ν₁ n₁) (A.actNat ν₂ n₂)
      (A.act.map₂ (f := i ×ₘ x) (g := j ×ₘ y) (α.hom ×ₘ σ))
      (A.act.map₂ (f := i' ×ₘ x') (g := j' ×ₘ y') (α'.hom ×ₘ σ'))) : SquareComm n₁ n₂ σ σ' := by
  refine A.eq_of_map₂_unit (whiskerLeftIso u₀ α' ≪≫ ν₂) e ?_
  have e₂ : A.act.map₂ (f := (u₀ ≫ i') ×ₘ (u ≫ x')) (g := (j ≫ v₀) ×ₘ (y ≫ v))
      ((u₀ ◁ α'.hom ≫ ν₂.hom) ×ₘ (u ◁ σ' ≫ n₂.hom)) =
        (A.act.mapComp (u₀ ×ₘ u) (i' ×ₘ x')).hom ≫ (A.actHom u₀ u ◁
          A.act.map₂ (f := i' ×ₘ x') (g := j' ×ₘ y') (α'.hom ×ₘ σ') ≫ (A.actNat ν₂ n₂).hom) ≫
          (A.act.mapComp (j ×ₘ y) (v₀ ×ₘ v)).inv := by
    have hw := A.act.map₂_whisker_left (u₀ ×ₘ u) (g := i' ×ₘ x') (h := j' ×ₘ y') (α'.hom ×ₘ σ')
    have hc : A.act.map₂ (f := (u₀ ≫ i') ×ₘ (u ≫ x')) (g := (j ≫ v₀) ×ₘ (y ≫ v))
        ((u₀ ◁ α'.hom ≫ ν₂.hom) ×ₘ (u ◁ σ' ≫ n₂.hom)) = _ ≫ _ :=
      A.act.map₂_comp (f := (u₀ ×ₘ u) ≫ (i' ×ₘ x')) (g := (u₀ ×ₘ u) ≫ (j' ×ₘ y'))
        (h := (j ×ₘ y) ≫ (v₀ ×ₘ v)) ((u₀ ×ₘ u) ◁ (α'.hom ×ₘ σ')) (ν₂.hom ×ₘ n₂.hom)
    rw [hc, hw]
    simp only [actNat, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have e₁ : A.act.map₂ (f := (u₀ ≫ i') ×ₘ (u ≫ x')) (g := (j ≫ v₀) ×ₘ (y ≫ v))
      ((ν₁.hom ≫ α.hom ▷ v₀) ×ₘ (n₁.hom ≫ σ ▷ v)) =
        (A.act.mapComp (u₀ ×ₘ u) (i' ×ₘ x')).hom ≫ ((A.actNat ν₁ n₁).hom ≫
          A.act.map₂ (f := i ×ₘ x) (g := j ×ₘ y) (α.hom ×ₘ σ) ▷ A.actHom v₀ v) ≫
          (A.act.mapComp (j ×ₘ y) (v₀ ×ₘ v)).inv := by
    have hw := A.act.map₂_whisker_right (f := i ×ₘ x) (g := j ×ₘ y) (α.hom ×ₘ σ) (v₀ ×ₘ v)
    have hc : A.act.map₂ (f := (u₀ ≫ i') ×ₘ (u ≫ x')) (g := (j ≫ v₀) ×ₘ (y ≫ v))
        ((ν₁.hom ≫ α.hom ▷ v₀) ×ₘ (n₁.hom ≫ σ ▷ v)) = _ ≫ _ :=
      A.act.map₂_comp (f := (u₀ ×ₘ u) ≫ (i' ×ₘ x')) (g := (i ×ₘ x) ≫ (v₀ ×ₘ v))
        (h := (j ×ₘ y) ≫ (v₀ ×ₘ v)) (ν₁.hom ×ₘ n₁.hom) ((α.hom ×ₘ σ) ▷ (v₀ ×ₘ v))
    rw [hc, hw]
    simp only [actNat, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  unfold SquareComm at hα h
  rw [← hα, ← h] at e₁
  exact e₂.trans e₁.symm

/-- The modification law of a 2-morphism out of a composite, merged under the action of the unit,
gives that of the 2-morphism. -/
theorem squareComm_of_merge {m₁ m₂ m₃ n₁ n₂ n₃ : M} {l₁ : m₁ ⟶ n₁} {l₂ : m₂ ⟶ n₂} {l₃ : m₃ ⟶ n₃}
    {y : m₁ ⟶ m₂} {z : m₂ ⟶ m₃} {t : m₁ ⟶ m₃} {y' : n₁ ⟶ n₂} {z' : n₂ ⟶ n₃} {t' : n₁ ⟶ n₃}
    {sy : l₁ ≫ y' ≅ y ≫ l₂} {sz : l₂ ≫ z' ≅ z ≫ l₃} {st : l₁ ≫ t' ≅ t ≫ l₃} (σ : y ≫ z ≅ t)
    (σ' : y' ≫ z' ≅ t')
    (h : SquareComm (pasteNat (A.actNat (idNat (𝟙 MC.tensorUnit.unit)) sy)
        (A.actNat (idNat (𝟙 MC.tensorUnit.unit)) sz)) (A.actNat (idNat (𝟙 MC.tensorUnit.unit)) st)
      (A.actComp (𝟙 _) (𝟙 _) y z ≪≫ A.actHomIso (λ_ (𝟙 MC.tensorUnit.unit)) σ).hom
      (A.actComp (𝟙 _) (𝟙 _) y' z' ≪≫ A.actHomIso (λ_ (𝟙 MC.tensorUnit.unit)) σ').hom) :
    SquareComm (pasteNat sy sz) st σ.hom σ'.hom := by
  let I := MC.tensorUnit.unit
  refine A.squareComm_of_actNat (α := λ_ (𝟙 I)) (α' := λ_ (𝟙 I))
    (SquareComm.leftUnitor_hom (idNat (𝟙 I))) (λ_ _ ≪≫ λ_ _) (SquareComm.of_comp_left ?_ h)
  exact SquareComm.inv _ _ (SquareComm.mapComp_hom A.act
    (Iso.prod (idNat (𝟙 I)) sy : (𝟙 I ×ₘ l₁) ≫ (𝟙 I ×ₘ y') ≅ (𝟙 I ×ₘ y) ≫ (𝟙 I ×ₘ l₂))
    (Iso.prod (idNat (𝟙 I)) sz : (𝟙 I ×ₘ l₂) ≫ (𝟙 I ×ₘ z') ≅ (𝟙 I ×ₘ z) ≫ (𝟙 I ×ₘ l₃)))

end HigherFusion.ActionData

namespace HigherFusion.ModuleTwoFunctorData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The squares of `χ` commute with squares in both variables. -/
theorem χNat_squareComm (D : ModuleTwoFunctorData A B) {c c₂ c' c₂' : C} {m m₂ m' m₂' : M}
    {p : c ⟶ c'} {q : m ⟶ m'} {p₂ : c₂ ⟶ c₂'} {q₂ : m₂ ⟶ m₂'} {f : c ⟶ c₂} {g : m ⟶ m₂}
    {f' : c' ⟶ c₂'} {g' : m' ⟶ m₂'} (σ : p ≫ f' ≅ f ≫ p₂) (τ : q ≫ g' ≅ g ≫ q₂) :
    SquareComm (pasteNat (B.actNat σ (D.toPseudofunctor.mapSquare τ)) (D.χNat p₂ q₂))
      (pasteNat (D.χNat p q) (D.toPseudofunctor.mapSquare (A.actNat σ τ)))
      (D.χNat f g).hom (D.χNat f' g').hom := by
  let Q : (p ×ₘ q : (c, m) ⟶ (c', m')) ≫ (f' ×ₘ g') ≅
      (f ×ₘ g) ≫ (p₂ ×ₘ q₂ : (c₂, m₂) ⟶ (c₂', m₂')) := Iso.prod σ τ
  have h := Pseudofunctor.StrongTrans.naturality_squareComm D.χ Q
  rw [Pseudofunctor.mapSquare_comp, Pseudofunctor.mapSquare_comp, prod_mapSquare, id_mapSquare] at h
  exact h

/-- The unit cells of a module 2-functor form a modification if its associativity cells do: the
unit axiom expresses the action of an object on them by cells that are natural. -/
theorem unitCell_naturality (D : ModuleTwoFunctorData A B) (ω : ∀ a b m, D.AssocCell a b m)
    (γ : ∀ m, D.UnitCell m)
    (hω : ∀ {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m'),
      B.actHom (MC.tensorHom f g) (D.map x) ◁ (ω a' b' m').hom ≫
          (pasteNat (B.assocNat f g (D.map x))
            (pasteNat (B.actNat (idNat f) (D.χNat g x)) (D.χNat f (A.actHom g x)))).hom =
        (pasteNat (D.χNat (MC.tensorHom f g) x)
            (D.toPseudofunctor.mapSquare (A.assocNat f g x))).hom ≫
          (ω a b m).hom ▷ D.map (A.actHom f (A.actHom g x)))
    (h : D.UnitAxiom ω γ) {m m' : M} (x : m ⟶ m') :
    B.actHom (𝟙 MC.tensorUnit.unit) (D.map x) ◁ (γ m').hom ≫
        (pasteNat (D.χNat (𝟙 MC.tensorUnit.unit) x)
          (D.toPseudofunctor.mapSquare (A.unitNat x))).hom =
      (B.unitNat (D.map x)).hom ≫ (γ m).hom ▷ D.map x := by
  let I := MC.tensorUnit.unit
  refine SquareComm.inv (γ m).symm (γ m').symm (B.squareComm_of_merge _ _ ?_)
  exact SquareComm.of_unitAxiom (isEquivalence_app B.assoc ((I, I), D.obj m)).1
    (D.χ_isEquivalence (I, m')) (hω (𝟙 I) (𝟙 I) x)
    (D.χNat_squareComm (idNat (𝟙 I)) (A.unitNat x)) (B.mu_naturality (𝟙 I) (D.map x))
    ((SquareComm.inv _ _ (SquareComm.mapComp_hom D.toPseudofunctor _ _)).comp
      (SquareComm.map D.toPseudofunctor (SquareComm.inv _ _ (A.mu_naturality (𝟙 I) x))))
    ((SquareComm.inv _ _ (D.χNat_squareComm (MC.tensorUnit.rNat (𝟙 I)) (idNat x))).comp
      ((B.actNat_squareComm _ _ _ (SquareComm.mapId_hom D.toPseudofunctor x)).whiskerRight _))
    (h I m) (h I m')

end HigherFusion.ModuleTwoFunctorData

namespace HigherFusion.ModuleTwoFunctor

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The equation of a module transformation at the unit follows from the others. -/
theorem transformation_unit (F G : ModuleTwoFunctor A B)
    (θ : F.toPseudofunctor ⟶ G.toPseudofunctor)
    (κ : ∀ (c : C) (m : M),
      F.χApp c m ≫ θ.app (A.actObj c m) ≅ B.actHom (𝟙 c) (θ.app m) ≫ G.χApp c m)
    (hκ : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m'),
      B.actHom f (F.map x) ◁ (κ c' m').hom ≫
          (pasteNat (B.actNat (idNat f) (θ.naturality x)) (G.χNat f x)).hom =
        (pasteNat (F.χNat f x) (θ.naturality (A.actHom f x))).hom ≫
          (κ c m).hom ▷ G.map (A.actHom f x))
    (h : ∀ (a b : C) (m : M),
      F.χApp (MC.tensorObj a b) m ◁ (θ.naturality (A.assocApp a b m)).inv ⊗≫
        (F.ω a b m).hom ▷ θ.app (A.actObj a (A.actObj b m)) ⊗≫
        (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁
          (κ a (A.actObj b m)).hom ⊗≫
        B.assocApp a b (F.obj m) ◁
          (B.actComp (𝟙 a) (𝟙 a) (F.χApp b m) (θ.app (A.actObj b m)) ≪≫
              B.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m) ≪≫
              (B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) (θ.app m)) (G.χApp b m)).symm).hom ▷
            G.χApp a (A.actObj b m) =
      𝟙 _ ⊗≫
        (κ (MC.tensorObj a b) m).hom ▷ G.map (A.assocApp a b m) ⊗≫
        B.actHom (𝟙 (MC.tensorObj a b)) (θ.app m) ◁ (G.ω a b m).hom ⊗≫
        ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (θ.app m))).hom ▷
              B.assocApp a b (G.obj m) ≫
            (B.assocNat (𝟙 a) (𝟙 b) (θ.app m)).hom) ▷
          (B.actHom (𝟙 a) (G.χApp b m) ≫ G.χApp a (A.actObj b m)) ⊗≫ 𝟙 _)
    (m : M) :
    (F.γ m).hom ▷ θ.app m ⊗≫
        F.χApp MC.tensorUnit.unit m ◁ (θ.naturality (A.unitApp m)).hom ⊗≫
        (κ MC.tensorUnit.unit m).hom ▷ G.map (A.unitApp m) =
      (B.unitNat (θ.app m)).inv ⊗≫
        B.actHom (𝟙 MC.tensorUnit.unit) (θ.app m) ◁ (G.γ m).hom ⊗≫ 𝟙 _ := by
  let I := MC.tensorUnit.unit
  have hχ {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
      SquareComm (pasteNat (B.actNat (idNat f).symm (θ.naturality x).symm) (κ c' m').symm)
        (pasteNat (κ c m).symm (θ.naturality (A.actHom f x)).symm)
        (F.χNat f x).hom (G.χNat f x).hom := by
    rw [← B.actNat_symm]
    exact (core_cube_iff _ _ _ _ _ _).1 (hκ f x)
  have hω : SquareComm
      (pasteNat (κ (MC.tensorObj I I) m).symm (θ.naturality (A.assocApp I I m)).symm)
      (pasteNat (B.assocIdNat I I (θ.app m))
        (pasteNat (B.actNat (idNat (𝟙 I)) (κ I m).symm) (κ I (A.actObj I m)).symm))
      (F.ω I I m).hom (G.ω I I m).hom := by
    have e : B.actNat (idNat (𝟙 I)) (κ I m).symm =
        (B.actNat (Iso.refl (𝟙 I ≫ 𝟙 I)) (κ I m)).symm := by
      rw [idNat_id_eq_refl, B.actNat_symm]; rfl
    rw [e]
    exact (core_assocPrism_iff _ _ _ _ _ (B.actNat (Iso.refl (𝟙 I ≫ 𝟙 I)) (κ I m))
      (B.assocIdNat I I (θ.app m))).1 (h I I m)
  refine (core_unitPrism_iff _ _ _ _ _).2 ?_
  refine SquareComm.inv (F.γ m).symm (G.γ m).symm (B.squareComm_of_merge _ _ ?_)
  have e : (idNat (𝟙 I)).symm = idNat (𝟙 I) := by rw [idNat_id_eq_refl]; rfl
  have hχ₁ := hχ (𝟙 I) (A.unitApp m)
  have hμ := B.face_mu I (θ.app m)
  rw [e] at hχ₁ hμ
  exact SquareComm.of_unitAxiom (isEquivalence_app B.assoc ((I, I), F.obj m)).1
    (G.χ_isEquivalence (I, m)) hω hχ₁ hμ
    ((SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _)).comp (θ.naturality_symm_map₂ _))
    ((SquareComm.inv _ _ (hχ (MC.tensorUnit.rApp I) (𝟙 m))).comp
      ((B.actNat_squareComm _ _ _ (θ.naturality_symm_mapId m)).whiskerRight _))
    (F.unit_axiom I m) (G.unit_axiom I m)

end HigherFusion.ModuleTwoFunctor
