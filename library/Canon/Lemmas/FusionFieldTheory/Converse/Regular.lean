import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.FusionFieldTheory.Converse.CentreAction
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ConjEnd
import Canon.Lemmas.TensorCat.TCSep.ZigzagSeparable

/-!
# Regularity in the centre from a factorization of the evaluation through a pairing

Let `C` and `D` be finite tensor categories with a product `E = C ⊠ D` and let `ev`, from `E` to
`Vect`, be semisimple and a retract of `E` as a left module category. If the category `C`, with
the actions of `C` from both sides, is the composite of `C ⊠ g` and `ev` for some bimodule
category `g` from `Cᵐᵒᵖ` to `D`, then the morphisms of the Drinfeld centre of `C` are von Neumann
regular, so that `C`, when semisimple, is separable.

In a duality of `C` with `D` the two-sided module category `C` factors through the evaluation in
this way. Only products of two factors occur, so no associativity constraint is used.

## Main results

* `FusionFieldTheory.exists_comp_comp_eq_of_equivalence`: regularity of the action of a morphism
  of a centre passes along an equivalence of bimodule categories.
* `FusionFieldTheory.exists_center_hom_of_evaluation`: a 3-morphism between the actions of
  `Y ⊠ 𝟙` and `X ⊠ 𝟙` on the two-sided module category `C` is the action of a morphism `Y ⟶ X`
  of the centre.
* `FusionFieldTheory.isSeparable_of_pairing_composite`: the separability criterion.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.FinTensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

variable {k : Type w} [Field k]

section Transfer

variable {A B : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k A B}

/-- The conjugate of the action of a central object is its action. -/
noncomputable def conjEndActIso (Φ : Bicategory.Equivalence M N) (z : Center A.carrier) :
    Φ.inv ≫ M.actCenterObj z ≫ Φ.hom ≅ N.actCenterObj z :=
  Bicategory.whiskerLeftIso Φ.inv (M.actCenterBraidIso z Φ.hom) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso Φ.counit (N.actCenterObj z) ≪≫ Bicategory.leftUnitor _

/-- The components of `conjEndActIso`. -/
theorem conjEndActIso_hom_app (Φ : Bicategory.Equivalence M N) (z : Center A.carrier)
    (n : N.carrier) : (conjEndActIso Φ z).hom.1.app n =
      δₗ Φ.hom.toFunctor z.1 (Φ.inv.toFunctor.obj n) ≫ z.1 ⊴ₗ Φ.counit.hom.1.app n := by
  simp [conjEndActIso, comp₁_obj, id₁_obj]
  rfl

/-- Conjugation by an equivalence carries the action of a morphism of the centre to its
action. -/
theorem conjEnd_map_actCenterMap (Φ : Bicategory.Equivalence M N) {z z' : Center A.carrier}
    (f : z ⟶ z') :
    (conjEnd Φ).map (M.actCenterMap f) ≫ (conjEndActIso Φ z').hom =
      (conjEndActIso Φ z).hom ≫ N.actCenterMap f :=
  BimoduleFunctor.hom_ext (by
    ext n
    change Φ.hom.toFunctor.map (f.f ⊵ₗ Φ.inv.toFunctor.obj n) ≫
        (conjEndActIso Φ z').hom.1.app n =
      (conjEndActIso Φ z).hom.1.app n ≫ f.f ⊵ₗ n
    rw [conjEndActIso_hom_app, conjEndActIso_hom_app]
    erw [δₗ_naturality_left_assoc, Category.assoc,
      MonoidalCategory.MonoidalLeftAction.action_exchange]
    rfl)

/-- If the action of a morphism of the centre on `M` is regular, so is its action on a bimodule
category equivalent to `M`. -/
theorem exists_comp_comp_eq_of_equivalence (Φ : Bicategory.Equivalence M N)
    {x y : DrinfeldCenter A.carrier} (φ : x ⟶ y)
    (h : ∃ ξ : M.actCenter.obj y ⟶ M.actCenter.obj x,
      M.actCenter.map φ ≫ ξ ≫ M.actCenter.map φ = M.actCenter.map φ) :
    ∃ ξ : N.actCenter.obj y ⟶ N.actCenter.obj x,
      N.actCenter.map φ ≫ ξ ≫ N.actCenter.map φ = N.actCenter.map φ := by
  obtain ⟨ξ, hξ⟩ := h
  have hw : (conjEnd Φ).map (M.actCenter.map φ) ≫ (conjEndActIso Φ y).hom =
      (conjEndActIso Φ x).hom ≫ N.actCenter.map φ :=
    conjEnd_map_actCenterMap Φ φ
  exact exists_comp_comp_eq_of_arrow_iso (conjEndActIso Φ x) (conjEndActIso Φ y) hw
    ⟨(conjEnd Φ).map ξ, by
      refine (congrArg (_ ≫ ·) ((conjEnd Φ).map_comp _ _).symm).trans
        (((conjEnd Φ).map_comp _ _).symm.trans ?_)
      exact congrArg (conjEnd Φ).map hξ⟩

end Transfer

section Exchange

/-- A commutative square conjugated by isomorphisms at its four corners. -/
theorem conj_square {V : Type*} [Category V] {a b c d a' b' c' d' : V} (ea : a ≅ a')
    (eb : b ≅ b') (ec : c ≅ c') (ed : d ≅ d') {f : a ⟶ b} {g : a ⟶ c} {g' : b ⟶ d} {f' : c ⟶ d}
    {F : a' ⟶ b'} {F' : c' ⟶ d'} (hF : f ≫ eb.hom = ea.hom ≫ F)
    (hF' : f' ≫ ed.hom = ec.hom ≫ F') (w : f ≫ g' = g ≫ f') :
    F ≫ eb.inv ≫ g' ≫ ed.hom = (ea.inv ≫ g ≫ ec.hom) ≫ F' := by
  rw [Category.assoc, Category.assoc, ← hF', ← reassoc_of% w, ← cancel_epi ea.hom,
    Iso.hom_inv_id_assoc, ← reassoc_of% hF, Iso.hom_inv_id_assoc]

/-- Conjugation of a value of a functor by values of isomorphisms and further isomorphisms. -/
theorem mapIso_trans_conj {U V : Type*} [Category U] [Category V] (F : U ⥤ V) {x x' y y' : U}
    {z z' : V} (a : x ≅ y) (b : F.obj y ≅ z) (a' : x' ≅ y') (b' : F.obj y' ≅ z') {g : x ⟶ x'}
    {H : z ⟶ z'} (w : F.map (a.inv ≫ g ≫ a'.hom) ≫ b'.hom = b.hom ≫ H) :
    (F.mapIso a ≪≫ b).inv ≫ F.map g ≫ (F.mapIso a' ≪≫ b').hom = H := by
  rw [← cancel_epi b.hom, ← w]
  simp

/-- Conjugation of a component of a natural square by values of an isomorphism and further
isomorphisms. -/
theorem trans_conj_square {U V : Type*} [Category U] [Category V] (F G : U ⥤ V) {x y : U}
    {z z' : V} (i : x ≅ y) (a : F.obj y ≅ z) (a' : G.obj y ≅ z') {f : F.obj x ⟶ G.obj x}
    {f' : F.obj y ⟶ G.obj y} (w : F.map i.hom ≫ f' = f ≫ G.map i.hom) :
    (F.mapIso i ≪≫ a).inv ≫ f ≫ (G.mapIso i ≪≫ a').hom = a.inv ≫ f' ≫ a'.hom := by
  rw [Iso.trans_hom, Functor.mapIso_hom, ← reassoc_of% w]
  simp

/-- A regular morphism and a quasi-inverse read through isomorphisms at their ends: the
conjugates satisfy the same equation. -/
theorem conj_comp_comp_eq {V : Type*} [Category V] {a b a' b' : V} (ea : a ≅ a') (eb : b ≅ b')
    {p : a ⟶ b} {q : b ⟶ a} {p' : a' ⟶ b'} {q' : b' ⟶ a'} (hp : p ≫ eb.hom = ea.hom ≫ p')
    (hq : q ≫ ea.hom = eb.hom ≫ q') (h : p ≫ q ≫ p = p) : p' ≫ q' ≫ p' = p' := by
  rw [← cancel_epi ea.hom, ← reassoc_of% hp, ← reassoc_of% hq, ← hp]
  simp only [← Category.assoc] at h ⊢
  rw [h]

end Exchange

section Family

variable {V : Type*} [Category V] [MonoidalCategory V] {x y : V}

/-- A natural family `g n : y ⊗ n ⟶ x ⊗ n` that moves through `(c ⊗ n) ⊗ d` as families of
isomorphisms `x ⊗ c ≅ c ⊗ x`, `y ⊗ c ≅ c ⊗ y` do, trivial at the unit, is `f ▷ n` for a morphism
`f` commuting with these isomorphisms. -/
theorem exists_hom_of_family (βx : ∀ c : V, x ⊗ c ≅ c ⊗ x) (βy : ∀ c : V, y ⊗ c ≅ c ⊗ y)
    (hx : (βx (𝟙_ V)).hom = (ρ_ x).hom ≫ (λ_ x).inv)
    (hy : (βy (𝟙_ V)).hom = (ρ_ y).hom ≫ (λ_ y).inv) (g : ∀ n : V, y ⊗ n ⟶ x ⊗ n)
    (hnat : ∀ {n n' : V} (u : n ⟶ n'), y ◁ u ≫ g n' = g n ≫ x ◁ u)
    (hlin : ∀ c d n : V,
      ((α_ y (c ⊗ n) d).inv ≫ (α_ y c n).inv ▷ d ≫ ((βy c).hom ▷ n) ▷ d ≫ (α_ c y n).hom ▷ d) ≫
          (c ◁ g n) ▷ d =
        g ((c ⊗ n) ⊗ d) ≫ (α_ x (c ⊗ n) d).inv ≫ (α_ x c n).inv ▷ d ≫ ((βx c).hom ▷ n) ▷ d ≫
          (α_ c x n).hom ▷ d) :
    ∃ f : y ⟶ x, (∀ c, f ▷ c ≫ (βx c).hom = (βy c).hom ≫ c ◁ f) ∧ ∀ n, g n = f ▷ n := by
  let f : y ⟶ x := (ρ_ y).inv ≫ g (𝟙_ V) ≫ (ρ_ x).hom
  have hf : g (𝟙_ V) = f ▷ 𝟙_ V := by
    rw [MonoidalCategory.whiskerRight_id, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hR : ∀ d : V, g d = f ▷ d := fun d => by
    let r : (𝟙_ V ⊗ 𝟙_ V) ⊗ d ≅ d := whiskerRightIso (λ_ (𝟙_ V)) d ≪≫ λ_ d
    let K : x ⊗ ((𝟙_ V ⊗ 𝟙_ V) ⊗ d) ≅ (𝟙_ V ⊗ (x ⊗ 𝟙_ V)) ⊗ d :=
      (α_ x (𝟙_ V ⊗ 𝟙_ V) d).symm ≪≫ whiskerRightIso ((α_ x (𝟙_ V) (𝟙_ V)).symm ≪≫
        whiskerRightIso (βx (𝟙_ V)) (𝟙_ V) ≪≫ α_ (𝟙_ V) x (𝟙_ V)) d
    have e : g ((𝟙_ V ⊗ 𝟙_ V) ⊗ d) = (((α_ y (𝟙_ V ⊗ 𝟙_ V) d).inv ≫
        (α_ y (𝟙_ V) (𝟙_ V)).inv ▷ d ≫ ((βy (𝟙_ V)).hom ▷ 𝟙_ V) ▷ d ≫
          (α_ (𝟙_ V) y (𝟙_ V)).hom ▷ d) ≫ (𝟙_ V ◁ g (𝟙_ V)) ▷ d) ≫ K.inv := by
      rw [Iso.eq_comp_inv, hlin (𝟙_ V) d (𝟙_ V)]
      simp [K]
    have n : g d = y ◁ r.inv ≫ g ((𝟙_ V ⊗ 𝟙_ V) ⊗ d) ≫ x ◁ r.hom := by
      rw [← hnat r.hom, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have hx' : (βx (𝟙_ V)).inv = (λ_ x).hom ≫ (ρ_ x).inv := by
      rw [← Category.comp_id (βx (𝟙_ V)).inv, Iso.inv_comp_eq, hx]
      simp
    rw [n, e, hf, hy]
    simp only [K, r, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Iso.trans_hom,
      whiskerRightIso_hom, hx']
    monoidal
  refine ⟨f, fun c => ?_, hR⟩
  have e := hlin c (𝟙_ V) (𝟙_ V)
  rw [hf, hR ((c ⊗ 𝟙_ V) ⊗ 𝟙_ V)] at e
  have e' := congrArg (fun t => y ◁ ((ρ_ c).inv ≫ (ρ_ (c ⊗ 𝟙_ V)).inv) ≫ t ≫
    (ρ_ _).hom ≫ c ◁ (ρ_ x).hom) e
  refine Eq.trans ?_ (e'.symm.trans ?_) <;> monoidal

end Family

section Evaluation

variable {C E : FinTensorCat.{w, w, w + 1} k} (P : Product C C.mop E)

/-- A 3-morphism between the actions of `Y ⊠ 𝟙` and `X ⊠ 𝟙` on the two-sided module category
`C`, read at each object through the comparison with the two-sided action. -/
theorem exists_family_of_evaluation {X Y : DrinfeldCenter C.carrier}
    (γ : P.evaluation.actCenter.obj (P.centerLift.obj Y) ⟶
      P.evaluation.actCenter.obj (P.centerLift.obj X)) :
    ∃ g : ∀ n : C.carrier, (DrinfeldCenter.forget C.carrier).obj Y ⊗ n ⟶
        (DrinfeldCenter.forget C.carrier).obj X ⊗ n,
      (∀ n : P.evaluation.carrier, γ.1.app n ≫
          (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier) n).hom =
        (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj Y, 𝟙_ C.mop.carrier) n).hom ≫
          ((g n) ▷ 𝟙_ C.carrier :
            ((DrinfeldCenter.forget C.carrier).obj Y ⊗ (n : C.carrier)) ⊗ 𝟙_ C.carrier ⟶ _)) ∧
      (∀ {n n' : C.carrier} (f : n ⟶ n'), (DrinfeldCenter.forget C.carrier).obj Y ◁ f ≫ g n' =
        g n ≫ (DrinfeldCenter.forget C.carrier).obj X ◁ f) ∧
      ∀ (c : C.carrier) (d : C.carrier) (n : C.carrier),
        ((α_ ((DrinfeldCenter.forget C.carrier).obj Y) (c ⊗ n) d).inv ≫
            (α_ ((DrinfeldCenter.forget C.carrier).obj Y) c n).inv ▷ d ≫
              ((DrinfeldCenter.halfBraiding Y c).hom ▷ n) ▷ d ≫
                (α_ c ((DrinfeldCenter.forget C.carrier).obj Y) n).hom ▷ d) ≫
            (c ◁ g n) ▷ d =
          g ((c ⊗ n) ⊗ d) ≫
            (α_ ((DrinfeldCenter.forget C.carrier).obj X) (c ⊗ n) d).inv ≫
              (α_ ((DrinfeldCenter.forget C.carrier).obj X) c n).inv ▷ d ≫
                ((DrinfeldCenter.halfBraiding X c).hom ▷ n) ▷ d ≫
                  (α_ c ((DrinfeldCenter.forget C.carrier).obj X) n).hom ▷ d := by
  let θ (Z : DrinfeldCenter C.carrier) (n : P.evaluation.carrier) :=
    P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj Z, 𝟙_ C.mop.carrier) n
  let h (n : P.evaluation.carrier) :
      (((DrinfeldCenter.forget C.carrier).obj Y ⊗ (n : C.carrier)) ⊗ 𝟙_ C.carrier : C.carrier) ⟶
        (((DrinfeldCenter.forget C.carrier).obj X ⊗ (n : C.carrier)) ⊗ 𝟙_ C.carrier : C.carrier) :=
    (θ Y n).inv ≫ γ.1.app n ≫ (θ X n).hom
  let g (n : C.carrier) := (ρ_ _).inv ≫ h n ≫ (ρ_ _).hom
  have hg : ∀ n : C.carrier, g n ▷ 𝟙_ C.carrier = h n := fun n => by simp [g]
  have hnat : ∀ {a b : P.evaluation.carrier} (u : a ⟶ b),
      ((((DrinfeldCenter.forget C.carrier).obj Y ◁ (u : (a : C.carrier) ⟶ b)) ▷ 𝟙_ C.carrier) ≫
          h b : ((DrinfeldCenter.forget C.carrier).obj Y ⊗ (a : C.carrier)) ⊗ 𝟙_ C.carrier ⟶ _) =
        h a ≫ ((DrinfeldCenter.forget C.carrier).obj X ◁ (u : (a : C.carrier) ⟶ b)) ▷
          𝟙_ C.carrier := fun {a b} u => by
    have hY := P.evaluationIso_naturality_right
      ((DrinfeldCenter.forget C.carrier).obj Y, 𝟙_ C.mop.carrier) u
    have hX := P.evaluationIso_naturality_right
      ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier) u
    exact conj_square (θ Y a) (θ Y b) (θ X a) (θ X b) hY hX (γ.1.naturality u)
  refine ⟨g, fun n => ?_, fun {n n'} f => ?_, fun c d n => ?_⟩
  · erw [hg n]
    exact (Iso.hom_inv_id_assoc (θ Y n) _).symm
  · refine MonoidalCategory.whiskerRight_iff _ _ |>.1 ?_
    refine (MonoidalCategory.comp_whiskerRight _ _ _).trans
      (Eq.trans ?_ (MonoidalCategory.comp_whiskerRight _ _ _).symm)
    rw [hg, hg]
    exact hnat (a := n) (b := n') f
  · let n₀ : P.evaluation.carrier := n
    let mY : C.mop.carrier := MonoidalOpposite.mop d
    let e : E.carrier := P.functor.obj (c, mY)
    let m' : P.evaluation.carrier := ((c ⊗ n) ⊗ d : C.carrier)
    let act (x : E.carrier) : P.evaluation.carrier ⥤ P.evaluation.carrier :=
      (MonoidalLeftAction.curriedAction E.carrier P.evaluation.carrier).obj x
    let i := P.evaluationIso (c, mY) n₀
    let wY (Z : DrinfeldCenter C.carrier) :=
      (act (P.functor.obj ((DrinfeldCenter.forget C.carrier).obj Z, 𝟙_ C.mop.carrier))).mapIso i ≪≫
        θ Z m'
    let tY (Z : DrinfeldCenter C.carrier) :=
      (act e).mapIso (θ Z n₀) ≪≫ P.evaluationIso (c, mY)
        (((DrinfeldCenter.forget C.carrier).obj Z ⊗ n) ⊗ 𝟙_ C.carrier : C.carrier)
    have hsq := conj_square (wY Y) (tY Y) (wY X) (tY X)
      ((δₗ_actCenter_evaluation P Y c mY n₀).trans (Category.assoc _ _ _).symm)
      ((δₗ_actCenter_evaluation P X c mY n₀).trans (Category.assoc _ _ _).symm)
      (γ.2.1 e n₀)
    have h₁ : (tY Y).inv ≫ (act e).map (γ.1.app n₀) ≫ (tY X).hom =
        ((c ◁ h n₀) ▷ d : (c ⊗ (((DrinfeldCenter.forget C.carrier).obj Y ⊗ n) ⊗ 𝟙_ C.carrier)) ⊗ d
          ⟶ _) := by
      exact mapIso_trans_conj (act e) _ _ _ _ (P.evaluationIso_naturality_right (c, mY) _)
    have h₂ : (wY Y).inv ≫ γ.1.app (e ⊙ₗ n₀) ≫ (wY X).hom = h m' := by
      exact trans_conj_square _ _ i _ _ (γ.1.naturality i.hom)
    have h₃ := (congrArg (_ ≫ ·) h₁.symm).trans (hsq.trans (congrArg (· ≫ _) h₂))
    rw [← hg n, ← hg ((c ⊗ n) ⊗ d)] at h₃
    refine MonoidalCategory.whiskerRight_iff _ _ |>.1 ?_
    dsimp [mY] at h₃
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc] at h₃ ⊢
    rw [← cancel_mono ((ρ_ _).hom ≫ (c ◁ (ρ_ _).inv) ▷ d)]
    simp only [Category.assoc]
    refine Eq.trans ?_ h₃
    monoidal

/-- A 3-morphism between the actions of `Y ⊠ 𝟙` and `X ⊠ 𝟙` on the two-sided module category
`C` is the action of a morphism `ψ : Y ⟶ X` of the centre. -/
theorem exists_center_hom_of_evaluation {X Y : DrinfeldCenter C.carrier}
    (γ : P.evaluation.actCenter.obj (P.centerLift.obj Y) ⟶
      P.evaluation.actCenter.obj (P.centerLift.obj X)) :
    ∃ ψ : Y ⟶ X, ∀ n : P.evaluation.carrier, γ.1.app n ≫
        (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ C.mop.carrier) n).hom =
      (P.evaluationIso ((DrinfeldCenter.forget C.carrier).obj Y, 𝟙_ C.mop.carrier) n).hom ≫
        (((DrinfeldCenter.forget C.carrier).map ψ ▷ (n : C.carrier)) ▷ 𝟙_ C.carrier :
          ((DrinfeldCenter.forget C.carrier).obj Y ⊗ (n : C.carrier)) ⊗ 𝟙_ C.carrier ⟶ _) := by
  obtain ⟨g, hγ, hnat, hlin⟩ := exists_family_of_evaluation P γ
  obtain ⟨f, hf, hg⟩ := exists_hom_of_family (DrinfeldCenter.halfBraiding X)
    (DrinfeldCenter.halfBraiding Y) (show Center C.carrier from X).2.β_unit_hom
    (show Center C.carrier from Y).2.β_unit_hom g hnat hlin
  refine ⟨DrinfeldCenter.homMk f hf, fun n => ?_⟩
  rw [hγ n, hg n]
  rfl

end Evaluation

section Criterion

variable {C D E E₀ : FinTensorCat.{w, w, w + 1} k} {P : Product C D E} {P₀ : Product C C.mop E₀}
  {ev : FinBimodCat k E (vect k)} [IsSemisimple ev.carrier] {g : FinBimodCat k C.mop D}
  {I : FinBimodCat k E₀ E} {Z : FinBimodCat k E₀ (vect k)}

/-- If `ev`, from `C ⊠ D` to `Vect`, is semisimple and a retract of `C ⊠ D` as a left module
category and the composite of `C ⊠ g` and `ev` is the category `C` acted on from both sides, then
every morphism of the Drinfeld centre of `C` is von Neumann regular. -/
theorem exists_comp_comp_eq_of_pairing_composite (R : LeftModuleRetract E.carrier ev.carrier)
    (eI : ExternalProduct (regular C) g P₀ P I) (cZ : Composite I ev Z)
    (Φ : Bicategory.Equivalence Z P₀.evaluation) {x y : DrinfeldCenter C.carrier} (φ : x ⟶ y) :
    ∃ ψ : y ⟶ x, φ ≫ ψ ≫ φ = φ := by
  -- the action of `φ ⊠ 𝟙` is regular on `ev`, hence on the composite, hence on `C`
  have h₁ := exists_comp_comp_eq_of_leftModuleRetract R (ev.actCenter.map (P.centerLift.map φ))
  obtain ⟨κ⟩ := eI.nonempty_actCenter_iso_actCenterRight
  have h₂ := cZ.exists_comp_comp_eq_actCenter (κ.app x) (κ.app y) (κ.hom.naturality φ) h₁
  obtain ⟨ξ, hξ⟩ := exists_comp_comp_eq_of_equivalence Φ (P₀.centerLift.map φ) h₂
  obtain ⟨ψ, hψ⟩ := exists_center_hom_of_evaluation P₀ ξ
  refine ⟨ψ, DrinfeldCenter.hom_ext ?_⟩
  let n : P₀.evaluation.carrier := 𝟙_ C.carrier
  have hφ : (P₀.evaluation.actCenter.map (P₀.centerLift.map φ)).1.app n ≫
      (P₀.evaluationIso ((DrinfeldCenter.forget C.carrier).obj y, 𝟙_ C.mop.carrier) n).hom =
    (P₀.evaluationIso ((DrinfeldCenter.forget C.carrier).obj x, 𝟙_ C.mop.carrier) n).hom ≫
      (((DrinfeldCenter.forget C.carrier).map φ ▷ (n : C.carrier)) ▷ 𝟙_ C.carrier :
        ((DrinfeldCenter.forget C.carrier).obj x ⊗ (n : C.carrier)) ⊗ 𝟙_ C.carrier ⟶ _) :=
    (P₀.evaluationIso_naturality_left
      (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map φ) (𝟙 (𝟙_ C.mop.carrier))) n).trans
      (congrArg (_ ≫ ·) (MonoidalCategory.tensorHom_id _ _))
  have h := conj_comp_comp_eq (V := C.carrier)
    (P₀.evaluationIso ((DrinfeldCenter.forget C.carrier).obj x, 𝟙_ C.mop.carrier) n)
    (P₀.evaluationIso ((DrinfeldCenter.forget C.carrier).obj y, 𝟙_ C.mop.carrier) n) hφ (hψ n)
    (congrArg (fun t => t.1.app n) hξ)
  simp only [Functor.map_comp]
  refine (MonoidalCategory.whiskerRight_iff _ _).1 ((MonoidalCategory.whiskerRight_iff _ _).1 ?_)
  simp only [MonoidalCategory.comp_whiskerRight]
  exact h

/-- **Separability from a factorization of the evaluation.** A semisimple `C` is separable if the
category `C`, acted on from both sides, is the composite of `C ⊠ g` and a semisimple `ev` that is
a retract of `C ⊠ D` as a left module category. -/
theorem isSeparable_of_pairing_composite [PerfectField k] [IsSemisimple C.carrier]
    (R : LeftModuleRetract E.carrier ev.carrier) (eI : ExternalProduct (regular C) g P₀ P I)
    (cZ : Composite I ev Z) (Φ : Bicategory.Equivalence Z P₀.evaluation) :
    IsSeparable k C.carrier := by
  have hC : IsSemisimple C.carrier := inferInstance
  have hm : IsMultifusion k C.carrier :=
    { C.isFiniteAbelian, hC with
      rigid := C.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  exact hm.isSeparable_of_regular_center
    fun φ => exists_comp_comp_eq_of_pairing_composite R eI cZ Φ φ

end Criterion

end FusionFieldTheory
