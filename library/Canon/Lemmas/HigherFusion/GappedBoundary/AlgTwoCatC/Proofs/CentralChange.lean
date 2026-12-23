/-
Equivalence of 1-morphisms under a change of a central functor.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactEquivalence
import Canon.Lemmas.Links2.CentralRestriction.Action
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.CenteredComposite

/-!
# Change of a central functor

The central functor of a central algebra may be replaced by an isomorphic one: centered bimodule
categories keep their underlying bimodule categories, and the isomorphism acts on their centered
structures.

* `PrTensor.CenteredBimod.changeLeft`, `PrTensor.CenteredBimod.changeRight`: the changed centered
  bimodule categories.
* `PrTensor.CenteredBimod.Composite.changeMiddle`, `PrTensor.CenteredBimod.Composite.changeEnds`:
  their composites.
* `HigherFusion.IsInvertibleBraidedCategory.AreEquivalentOne.change`: equivalence of 1-morphisms.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat.BimoduleCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

namespace PrTensor.CenteredBimod

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  {Φ : A.carrier × B.bop.carrier ⥤ Center D.carrier} [Φ.Monoidal] (φ : D.functor ≅ Φ)
  [NatTrans.IsMonoidal φ.hom] {h₁ : TensorCat.IsProdBraided Φ}
  {h₂ : IsCocontinuousBilinear k (Functor.curry.obj (Φ ⋙ Center.forget D.carrier))}

variable (h₁ h₂) in
/-- A centered bimodule category with the central functor on the left replaced. -/
def changeLeft (M : CenteredBimod D C) :
    CenteredBimod (⟨D.toTensCat, Φ, h₁, h₂⟩ : CentralAlg A B) C where
  toBimodCatB := M.toBimodCatB
  centering p m := ((MonoidalLeftAction.curriedAction D.carrier M.carrier).mapIso
    ((Center.forget D.carrier).mapIso (φ.symm.app p))).app m ≪≫ M.centering p m
  centering_naturality {p p' m m'} f g := by
    have h : (Φ.map f).f ≫ (φ.inv.app p').f = (φ.inv.app p).f ≫ (D.functor.map f).f :=
      congrArg Center.Hom.f (φ.inv.naturality f)
    change ((Φ.map f).f ⊙ₗₘ g) ≫ (φ.inv.app p').f ⊵ₗ m' ≫ (M.centering p' m').hom =
      ((φ.inv.app p).f ⊵ₗ m ≫ (M.centering p m).hom) ≫ _
    rw [Category.assoc, ← M.centering_naturality, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, Category.assoc, MonoidalLeftAction.action_exchange_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, h, MonoidalLeftAction.comp_actionHomLeft_assoc,
      Category.assoc]
  centering_left p c m := by
    change (φ.inv.app p).f ⊵ₗ (c ⊙ₗ m) ≫ (M.centering p (c ⊙ₗ m)).hom = _
    have h := actionHomLeft_comp_exchange (φ.inv.app p).f ((φ.inv.app p).comm c).symm
      (M.centering p m).hom
    rw [M.centering_left, reassoc_of% h]
    rfl
  centering_right p m d := by
    change (φ.inv.app p).f ⊵ₗ (m ⊙ᵣ d) ≫ (M.centering p (m ⊙ᵣ d)).hom = _
    rw [M.centering_right, reassoc_of% actionHomLeft_comp_middle_inv,
      ← MonoidalRightAction.comp_actionHomLeft_assoc]
    rfl
  centering_tensor p q m := by
    change (φ.inv.app (p ⊗ q)).f ⊵ₗ m ≫ (M.centering (p ⊗ q) m).hom = _
    have h : φ.inv.app (p ⊗ q) ≫ δ D.functor p q = δ Φ p q ≫ (φ.inv.app p ⊗ₘ φ.inv.app q) := by
      rw [← cancel_mono (μ D.functor p q), Category.assoc, Category.assoc, Functor.Monoidal.δ_μ,
        ← NatTrans.IsMonoidal.tensor (τ := φ.inv), Functor.Monoidal.δ_μ_assoc, Category.comp_id]
    rw [M.centering_tensor]
    exact actionHomLeft_comp_tensor _ _ _ _ _ (congrArg Center.Hom.f h) (M.centering q m).hom
      (M.centering p m).hom _

variable (h₁ h₂) in
/-- A centered bimodule category with the central functor on the right replaced. -/
def changeRight (M : CenteredBimod C D) :
    CenteredBimod C (⟨D.toTensCat, Φ, h₁, h₂⟩ : CentralAlg A B) where
  toBimodCatB := M.toBimodCatB
  centering p m := M.centering p m ≪≫
    ((MonoidalRightAction.curriedAction D.carrier M.carrier).mapIso
      ((Center.forget D.carrier).mapIso (φ.app p))).app m
  centering_naturality {p p' m m'} f g := by
    have h : (D.functor.map f).f ≫ (φ.hom.app p').f = (φ.hom.app p).f ≫ (Φ.map f).f :=
      congrArg Center.Hom.f (φ.hom.naturality f)
    change ((C.functor.map f).f ⊙ₗₘ g) ≫ (M.centering p' m').hom ≫ m' ⊴ᵣ (φ.hom.app p').f =
      ((M.centering p m).hom ≫ m ⊴ᵣ (φ.hom.app p).f) ≫ (g ⊙ᵣₘ (Φ.map f).f)
    rw [← Category.assoc, M.centering_naturality, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.actionHom_def, Category.assoc, Category.assoc, Category.assoc,
      ← MonoidalRightAction.actionHomRight_comp, h, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.action_exchange_assoc]
  centering_left p c m := by
    change (M.centering p (c ⊙ₗ m)).hom ≫ (c ⊙ₗ m) ⊴ᵣ (φ.hom.app p).f =
      (αₗ (C.functor.obj p).1 c m).inv ≫ ((C.functor.obj p).2.β c).hom ⊵ₗ m ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ c ⊴ₗ ((M.centering p m).hom ≫ m ⊴ᵣ (φ.hom.app p).f) ≫
          (middleAssocIso c m (Φ.obj p).1).inv
    rw [M.centering_left, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
    rw [actionHomRight_comp_middle_inv]
  centering_right p m d := by
    change (M.centering p (m ⊙ᵣ d)).hom ≫ (m ⊙ᵣ d) ⊴ᵣ (φ.hom.app p).f = _
    rw [M.centering_right]
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) (exchange_comp_actionHomRight (φ.hom.app p).f
      ((φ.hom.app p).comm d).symm (M.centering p m).hom)
  centering_tensor p q m := by
    change (M.centering (p ⊗ q) m).hom ≫ m ⊴ᵣ (φ.hom.app (p ⊗ q)).f = _
    have h : (μ D.functor p q).f ≫ (φ.hom.app (p ⊗ q)).f =
        ((φ.hom.app p).f ⊗ₘ (φ.hom.app q).f) ≫ (μ Φ p q).f ≫ 𝟙 (Φ.obj (p ⊗ q)).1 :=
      (congrArg Center.Hom.f (NatTrans.IsMonoidal.tensor (τ := φ.hom) p q)).trans
        (congrArg (_ ≫ ·) (Category.comp_id _).symm)
    rw [M.centering_tensor]
    refine (tensor_comp_actionHomRight _ _ _ _ _ _ h _ _ (M.centering q m).hom
      (M.centering p m).hom).trans ?_
    rw [MonoidalRightAction.actionHomRight_id, Category.comp_id]
    rfl

/-- An isomorphism of the acting object moves through a balancing. -/
theorem comp_balancing {S M N L : Type (u + 1)} [Category.{u} S] [MonoidalCategory S]
    [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction S M] [Category.{u} N]
    [Preadditive N] [Linear k N] [MonoidalLeftAction S N] [Category.{u} L] [Preadditive L]
    [Linear k L] (T : TensorCat.BalancedFunctor k S M N L) {d d' : S} (s : d ≅ d') {x m : M}
    {n y : N} {z : L} (a : x ⟶ m ⊙ᵣ d) (b : d ⊙ₗ n ⟶ y) (r : (T.functor.obj m).obj y ⟶ z) :
    (T.functor.map a).app n ≫ (T.balancing m d n).hom ≫ (T.functor.obj m).map b ≫ r =
      (T.functor.map (a ≫ m ⊴ᵣ s.hom)).app n ≫ (T.balancing m d' n).hom ≫
        (T.functor.obj m).map (s.inv ⊵ₗ n ≫ b) ≫ r := by
  have h := T.balancing_naturality (𝟙 m) s.hom (𝟙 n)
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  rw [T.functor.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% h,
    ← Functor.map_comp_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  simp

/-- Replacements of the central functor in the middle of a composite cancel. -/
def Composite.changeMiddle {M : CenteredBimod C D} {N : CenteredBimod D E} {P : CenteredBimod C E}
    (c : Composite M N P) : Composite (changeRight φ h₁ h₂ M) (changeLeft φ h₁ h₂ N) P :=
  .ofCenteringEq c.toComposite fun p (m : M.carrier) (n : N.carrier) =>
    (c.centering_eq p m n).trans (congrArg (_ ≫ ·) (comp_balancing c.toComposite.functor
      ((Center.forget D.carrier).mapIso (φ.app p)) (M.centering p m).hom (N.centering p n).hom _))

/-- A composite with the central functor replaced at both ends. -/
def Composite.changeEnds {N : CenteredBimod D C} {M : CenteredBimod C D} {Q : CenteredBimod D D}
    (c : Composite N M Q) : Composite (changeLeft φ h₁ h₂ N) (changeRight φ h₁ h₂ M)
      (changeLeft φ h₁ h₂ (changeRight φ h₁ h₂ Q)) :=
  .ofCenteringEq c.toComposite fun p (n : N.carrier) (m : M.carrier) => by
    let T := c.toComposite.functor
    have key {L : Type (u + 1)} [Category.{u} L] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₆ : L}
        {f : x₀ ⟶ x₁} {g : x₁ ⟶ x₂} {h : x₂ ⟶ x₃} {i : x₃ ⟶ x₄} {j : x₄ ⟶ x₅} {l : x₅ ⟶ x₆}
        {r : x₆ ⟶ x₇} {g' : x₀ ⟶ y₁} {f' : y₁ ⟶ x₂} {r' : x₅ ⟶ y₆} {l' : y₆ ⟶ x₇}
        (e : f ≫ g = g' ≫ f') (e' : r' ≫ l' = l ≫ r) :
        f ≫ (g ≫ h ≫ i ≫ j ≫ l) ≫ r = g' ≫ (f' ≫ h) ≫ i ≫ (j ≫ r') ≫ l' := by
      simp only [Category.assoc]
      rw [e', reassoc_of% e]
    have e := congrArg (fun t => t.app m)
      (T.functor.map_comp ((φ.inv.app p).f ⊵ₗ n) (N.centering p n).hom)
    have e' := (T.functor.obj n).map_comp (M.centering p m).hom (m ⊴ᵣ (φ.hom.app p).f)
    exact (congrArg (fun t => _ ≫ t ≫ _) (c.centering_eq p n m)).trans
      ((key (μₗ_naturality_left (T.functor.flip.obj m) (φ.inv.app p).f n)
        (δᵣ_naturality_right (T.functor.obj n) m (φ.hom.app p).f)).trans
          (congrArg₂ (fun s t => _ ≫ s ≫ _ ≫ t ≫ _) e.symm e'.symm))

/-- With the central functor replaced at both ends, an identity 2-morphism stays one. -/
theorem nonempty_equivalence_regular {Q : CenteredBimod D D}
    (e : Bicategory.Equivalence Q (regular D)) :
    Nonempty (Bicategory.Equivalence (changeLeft φ h₁ h₂ (changeRight φ h₁ h₂ Q))
      (regular (⟨D.toTensCat, Φ, h₁, h₂⟩ : CentralAlg A B))) := by
  let F := e.hom.toHom.toBimoduleFunctor.toFunctor
  have key {K L : Type (u + 1)} [Category.{u} K] [Category.{u} L] (F : K ⥤ L) {x₀ x₁ x₂ x₃ : K}
      {y₁ y₂ y₃ y₄ : L} {f : x₀ ⟶ x₁} {g : x₁ ⟶ x₂} {h : x₂ ⟶ x₃} {l : F.obj x₁ ⟶ y₂}
      {l' : F.obj x₀ ⟶ y₁} {f' : y₁ ⟶ y₂} {r : F.obj x₃ ⟶ y₄} {r' : F.obj x₂ ⟶ y₃} {h' : y₃ ⟶ y₄}
      {b : y₂ ⟶ y₃} {b' : y₁ ⟶ y₄} (e : F.map f ≫ l = l' ≫ f') (e' : F.map h ≫ r = r' ≫ h')
      (c : F.map g ≫ r' = l ≫ b) (d : f' ≫ b ≫ h' = b') : F.map (f ≫ g ≫ h) ≫ r = l' ≫ b' := by
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, e', reassoc_of% c,
      reassoc_of% e, d]
  let H : changeLeft φ h₁ h₂ (changeRight φ h₁ h₂ Q) ⟶
      regular (⟨D.toTensCat, Φ, h₁, h₂⟩ : CentralAlg A B) :=
    ⟨e.hom.toHom, fun p (q : Q.carrier) => key F (δₗ_naturality_left F (φ.inv.app p).f q)
      (δᵣ_naturality_right F q (φ.hom.app p).f) (e.hom.centering_comm p q)
        (PrTensorLemmas.halfBraiding_hom_eq_of_iso _ (φ.symm.app p) _).symm⟩
  have : H.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
    (HigherFusion.equivalenceOfCentered e).isEquivalence_functor
  exact ⟨(BraidedDualizability.exists_centeredEquivalence_hom_eq H).choose⟩

include φ in
/-- A 1-morphism equivalent to `D` is equivalent to `D` with its central functor replaced by an
isomorphic one. -/
theorem _root_.HigherFusion.IsInvertibleBraidedCategory.AreEquivalentOne.change
    (h : HigherFusion.IsInvertibleBraidedCategory.AreEquivalentOne C D) :
    HigherFusion.IsInvertibleBraidedCategory.AreEquivalentOne C
      (⟨D.toTensCat, Φ, h₁, h₂⟩ : CentralAlg A B) := by
  obtain ⟨M, N, P, Q, ⟨hM, hN, hP, hQ⟩, ⟨c⟩, e, ⟨d⟩, ⟨e'⟩⟩ := h
  exact ⟨changeRight φ h₁ h₂ M, changeLeft φ h₁ h₂ N, P,
    changeLeft φ h₁ h₂ (changeRight φ h₁ h₂ Q), ⟨hM, hN, hP, hQ⟩, ⟨c.changeMiddle φ⟩, e,
    ⟨d.changeEnds φ⟩, nonempty_equivalence_regular φ e'⟩

end PrTensor.CenteredBimod
