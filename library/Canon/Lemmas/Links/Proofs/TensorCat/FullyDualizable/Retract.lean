import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.TensorCat.Dual.ModuleRetract
import Canon.Lemmas.TensorCat.Dual.UnitProjective
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ZigzagLaws

/-!
# Adjoint bimodule categories and retracts

If the unit of an adjunction of bimodule categories takes the unit object to a projective object,
then the right adjoint is a retract of the tensor category that acts on it from the left, and all
its objects are projective.

## Main results

* `Published.Links.IsFullyDualizable.nonempty_leftModuleRetract_of_adjunction`
* `Published.Links.IsFullyDualizable.projective_of_hasAdjointChain`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

/-- Let `T` be a functor of two variables with values in a module category `M`, compatible with the
action in its first variable `m`. If `T (m, ω) ≅ m` and `T (m, p) ≅ F m ⊙ₗ x`, naturally and
compatibly with the actions, for a retract `ω` of an object `p`, then `M` is a retract of the
acting category. -/
noncomputable def leftModuleRetractOfFamily {E M P : Type*} [Category E] [MonoidalCategory E]
    [Category M] [MonoidalLeftAction E M] [Category P] (T : M ⥤ P ⥤ M)
    (l : ∀ (x : E) (m : M) (p : P), x ⊙ₗ (T.obj m).obj p ≅ (T.obj (x ⊙ₗ m)).obj p)
    (hl : ∀ (x : E) (m : M) {p p' : P} (f : p ⟶ p'),
      x ⊴ₗ (T.obj m).map f ≫ (l x m p').hom = (l x m p).hom ≫ (T.obj (x ⊙ₗ m)).map f)
    (F : M ⥤ E) [F.LeftLinear E] (n : M) {ω p : P} (r : Retract ω p)
    (u : ∀ m : M, (T.obj m).obj ω ≅ m)
    (hu : ∀ {m m' : M} (f : m ⟶ m'), (T.map f).app ω ≫ (u m').hom = (u m).hom ≫ f)
    (hu' : ∀ (x : E) (m : M), (l x m ω).hom ≫ (u (x ⊙ₗ m)).hom = x ⊴ₗ (u m).hom)
    (v : ∀ m : M, (T.obj m).obj p ≅ F.obj m ⊙ₗ n)
    (hv : ∀ {m m' : M} (f : m ⟶ m'),
      (T.map f).app p ≫ (v m').hom = (v m).hom ≫ F.map f ⊵ₗ n)
    (hv' : ∀ (x : E) (m : M), (l x m p).hom ≫ (v (x ⊙ₗ m)).hom ≫ δₗ F x m ⊵ₗ n ≫
      (αₗ x (F.obj m) n).hom = x ⊴ₗ (v m).hom) :
    LeftModuleRetract E M where
  functor := F
  point := n
  incl m := (u m).inv ≫ (T.obj m).map r.i ≫ (v m).hom
  retr m := (v m).inv ≫ (T.obj m).map r.r ≫ (u m).hom
  incl_naturality {m m'} f := by
    have h : f ≫ (u m').inv = (u m).inv ≫ (T.map f).app ω := by
      rw [Iso.comp_inv_eq, Category.assoc, hu, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, ← NatTrans.naturality_assoc, hv]
    simp only [Category.assoc]
  retr_naturality {m m'} f := by
    have h : F.map f ⊵ₗ n ≫ (v m').inv = (v m).inv ≫ (T.map f).app p := by
      rw [Iso.comp_inv_eq, Category.assoc, hv, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, ← NatTrans.naturality_assoc, hu]
    simp only [Category.assoc]
  incl_retr m := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, r.retract, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id]
  incl_linear x m := by
    have h : x ⊴ₗ (u m).inv ≫ (l x m ω).hom = (u (x ⊙ₗ m)).inv := by
      rw [← cancel_mono (u (x ⊙ₗ m)).hom, Category.assoc, hu', Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_inv_hom]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← hv', reassoc_of% hl, reassoc_of% h]
  retr_linear x m := by
    have h : δₗ F x m ⊵ₗ n ≫ (αₗ x (F.obj m) n).hom ≫ x ⊴ₗ (v m).inv =
        (v (x ⊙ₗ m)).inv ≫ (l x m p).inv := by
      rw [← cancel_epi (v (x ⊙ₗ m)).hom, Iso.hom_inv_id_assoc, ← cancel_epi (l x m p).hom,
        Iso.hom_inv_id, reassoc_of% hv', MonoidalLeftAction.actionHomRight_hom_inv]
    simp only [MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% h, ← hu', reassoc_of% hl, Iso.inv_hom_id_assoc]

variable {k : Type w} [Field k] {A E : Canon.FiniteTensorCat.{w, w, w + 1} k}
  {L : Canon.FiniteBimoduleCat.{w, w, w + 1} k A.carrier E.carrier}
  {M : Canon.FiniteBimoduleCat.{w, w, w + 1} k E.carrier A.carrier}

/-- Every object of a composite is a quotient of an object `l ⊠ m` with `m` projective. -/
theorem exists_epi_projective {P : Canon.FiniteBimoduleCat.{w, w, w + 1} k A.carrier A.carrier}
    (B : Canon.BimoduleBalancedFunctor k A.carrier E.carrier A.carrier L.carrier M.carrier
      P.carrier) (hB : B.toBalancedFunctor.IsRelativeTensor) (p : P.carrier) :
    ∃ (l : L.carrier) (m : M.carrier) (π : (B.toFunctor.obj l).obj m ⟶ p),
      Projective m ∧ Epi π :=
  (FinBimodCat.Composite.ofOther (A := FinTensorCat.ofOther A) (B := FinTensorCat.ofOther E)
    (C := FinTensorCat.ofOther A) (M := FinBimodCat.ofOther L) (N := FinBimodCat.ofOther M)
    (P := FinBimodCat.ofOther P) B hB).exists_epi_projective p

attribute [local instance] Canon.BimoduleCategory.regular

/-- If the unit of an adjunction between bimodule categories takes the unit object to a projective
object, then the right adjoint is a retract of the category acting from the left, and all its
objects are projective. -/
theorem nonempty_leftModuleRetract_of_adjunction (adj : Canon.BimoduleAdjunction L M)
    (hω : Projective (adj.unit.toFunctor.obj (𝟙_ A.carrier))) :
    Nonempty (LeftModuleRetract E.carrier M.carrier) ∧ ∀ m : M.carrier, Projective m := by
  obtain ⟨l, n, π, hn, hπ⟩ := exists_epi_projective adj.unitBalanced
    adj.unitBalanced_isRelativeTensor (adj.unit.toFunctor.obj (𝟙_ A.carrier))
  let r : Retract (adj.unit.toFunctor.obj (𝟙_ A.carrier))
      ((adj.unitBalanced.toFunctor.obj l).obj n) :=
    { i := Projective.factorThru (𝟙 _) π
      r := π
      retract := Projective.factorThru_comp _ _ }
  obtain ⟨z⟩ := adj.right_triangle
  have h : Canon.IsBimoduleZigzagRight _ _ _ _ _ _ _ := z.coherent
  let c := FinBimodCat.Composite.ofOther (A := FinTensorCat.ofOther E)
    (B := FinTensorCat.ofOther A) (C := FinTensorCat.ofOther E) (M := FinBimodCat.ofOther M)
    (N := FinBimodCat.ofOther L) (P := FinBimodCat.ofOther adj.counitSource) adj.counitBalanced
    adj.counitBalanced_isRelativeTensor
  let _ : (adj.counitBalanced.toFunctor.flip.obj l).LeftLinear E.carrier := c.leftLinear l
  let _ : (adj.counitBalanced.toFunctor.flip.obj l ⋙ adj.counit.toFunctor).LeftLinear E.carrier :=
    leftLinearComp (adj.counitBalanced.toFunctor.flip.obj l) adj.counit.toFunctor
  obtain ⟨R, hR⟩ : ∃ R : LeftModuleRetract E.carrier M.carrier, R.point = n := by
    refine ⟨leftModuleRetractOfFamily z.ext.toFunctor z.ext.leftIso z.ext.leftIso_naturality_right
      (adj.counitBalanced.toFunctor.flip.obj l ⋙ adj.counit.toFunctor) n r
      (fun m => z.triangle m (𝟙_ A.carrier) ≪≫ ρᵣ m) (fun {m m'} f => ?_) (fun x m => ?_)
      (fun m => z.iso m l n) (fun f => h.iso_naturality_left f l n) (fun x m => ?_), rfl⟩
    · have h₁ := h.triangle_naturality_left f (𝟙_ A.carrier)
      rw [Iso.trans_hom, reassoc_of% h₁, ← MonoidalRightAction.actionUnitIso_hom_naturality]
      simp only [Iso.trans_hom, Category.assoc]
    · have h₁ := h.triangle_leftAction x m (𝟙_ A.carrier)
      have h₂ := M.bimodule.triangle_right x m
      rw [Iso.trans_hom, reassoc_of% h₁, ← h₂, Iso.inv_hom_id_assoc, Iso.trans_hom,
        MonoidalLeftAction.actionHomRight_comp]
    · have h₁ := h.iso_leftAction x m l n
      have h₂ := Functor.LeftLinear.μₗ_comp_δₗ
        (adj.counitBalanced.toFunctor.flip.obj l ⋙ adj.counit.toFunctor) x m
      have h₃ := (MonoidalLeftAction.comp_actionHomLeft _ _ n).symm.trans
        ((congrArg (· ⊵ₗ n) h₂).trans (MonoidalLeftAction.id_actionHomLeft _ _))
      rw [← reassoc_of% h₁]
      erw [reassoc_of% h₃]
      exact (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)
  have : Projective R.point := hR ▸ hn
  have (m : M.carrier) : Projective (R.functor.obj m ⊙ₗ R.point) :=
    Ostrik.projective_actionObj (q := R.point) (R.functor.obj m)
  exact ⟨⟨R⟩, fun m => Retract.projective
    { i := R.incl m
      r := R.retr m
      retract := R.incl_retr m }⟩

/-- A bimodule functor with a chain of adjoints preserves projective objects. -/
theorem projective_of_hasAdjointChain
    {N N' : Canon.FiniteBimoduleCat.{w, w, w + 1} k A.carrier E.carrier}
    {F : Canon.BimoduleFunctor k A.carrier E.carrier N.carrier N'.carrier} (h : F.HasAdjointChain)
    (p : N.carrier) [hp : Projective p] : Projective (F.toFunctor.obj p) := by
  obtain ⟨R, L, rfl, h⟩ := h
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := h 0
  have : (L 0).toFunctor.IsLeftAdjoint := b.adj.isLeftAdjoint
  exact a.adj.map_projective p hp

end Published.Links.IsFullyDualizable
