/-
The internal Hom pairing of a finite bimodule category and its exactness.
-/
import Canon.Lemmas.Links2.Proofs.InternalHom.Pairing
import Canon.Lemmas.Links2.Proofs.ModuleCategory.DualOpHom
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Published2.InternalHom.Biexact

/-!
# The internal Hom of a finite bimodule category

For a finite bimodule category `M` over finite tensor categories `A` and `B` the proof chooses
internal Homs in `A`. It asks that they are right exact in each variable and pairs `M` with its dual
by them.

## Main results

* `Published2.Links.InternalHom.hasExactInternalHom_iff`: the internal Homs are right exact in each
  variable if and only if the official internal Hom is biexact.
* `Published2.Links.InternalHom.dualOpHomIso`: the pairing is the official one.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite Limits

noncomputable section

namespace Published2.Links.InternalHom

section

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction A M] [HasInternalHom A M]

/-- The bijections of the internal Hom are natural in its first argument. -/
theorem homEquiv_naturality_first {X : A} {m m' n : M} (f : m' ⟶ m) (g : X ⊙ₗ m ⟶ n) :
    (internalHomAdjunction A m').homEquiv X n (X ⊴ₗ f ≫ g) =
      (internalHomAdjunction A m).homEquiv X n g ≫ ((internalHomBifunctor A M).map f.op).app n := by
  have hev {p : M} (t : X ⊙ₗ p ⟶ n) :
      (internalHomAdjunction A p).homEquiv X n t ⊵ₗ p ≫ internalHomEv A p n = t :=
    ((internalHomAdjunction A p).homEquiv_counit X n _).symm.trans (Equiv.symm_apply_apply _ t)
  have key (t : X ⟶ (internalHomFunctor A m).obj n) (ht : t ⊵ₗ m ≫ internalHomEv A m n = g)
      (q : (internalHomFunctor A m).obj n ⟶ (internalHomFunctor A m').obj n)
      (hq : q ⊵ₗ m' ≫ internalHomEv A m' n =
        (internalHomFunctor A m).obj n ⊴ₗ f ≫ internalHomEv A m n) :
      (t ≫ q) ⊵ₗ m' ≫ internalHomEv A m' n = X ⊴ₗ f ≫ g := by
    rw [comp_actionHomLeft, Category.assoc, hq, ← action_exchange_assoc, ht]
  exact ext_ev ((hev _).trans (key _ (hev g) _ (bifunctor_map_ev f n)).symm)

/-- The internal Hom sends finite colimits in its first argument to limits, when the action
preserves them. -/
theorem preservesFiniteLimits_flip (hA : ∀ X : A, PreservesFiniteColimits (actionLeft M X))
    (n : M) : PreservesFiniteLimits ((internalHomBifunctor A M).flip.obj n) where
  preservesFiniteLimits J _ _ := by
    have : PreservesLimitsOfShape J ((internalHomBifunctor A M).flip.obj n ⋙ yoneda) :=
      preservesLimitsOfShape_of_evaluation _ J fun X =>
        have := hA X.unop
        have := preservesFiniteLimits_op (actionLeft M X.unop)
        preservesLimitsOfShape_of_natIso (F := (actionLeft M X.unop).op ⋙ yoneda.obj n)
          (NatIso.ofComponents
            (fun m => ((internalHomAdjunction A m.unop).homEquiv X.unop n).toIso)
            fun {m m'} f => by
              ext g
              exact homEquiv_naturality_first f.unop g)
    exact preservesLimitsOfShape_of_reflects_of_preserves _ yoneda

end

variable {k : Type v} [Field k] {A B : TensorCat.FinTensorCat.{v, v, u} k}
  (M : TensorCat.FinBimodCat k A B)

attribute [local instance] TensorCat.FinTensorCat.rigidCategory TensorCat.opLinear

/-- **The pairing of a finite bimodule category with its dual is the official one**: the balanced
functor `(m, op m₁) ↦ Hom(m₁, m)` of the proof (`TensorCat.FinBimodCat.dualOpHom`) is isomorphic to
that of the library (`Published2.InternalHom.pairing`). -/
def dualOpHomIso [M.HasExactInternalHom]
    (h : TensorCat.IsRightExactBilinear k (internalHomBifunctor A.carrier M.carrier).flip) :
    M.dualOpHom ≅ Published2.InternalHom.pairing k A.carrier B.carrier M.carrier h :=
  homPairingIso M.dualOpInternalHom M.isRightExactBilinear_ihomFunctor_dualOpInternalHom h

/-- **Exact internal Homs are biexact internal Homs**: for a finite bimodule category the chosen
internal Homs are right exact in each variable (`TensorCat.FinBimodCat.HasExactInternalHom`) if and
only if the official internal Hom is exact in each variable (`Published2.InternalHom.IsBiexact`),
since it is always left exact. -/
theorem hasExactInternalHom_iff :
    M.HasExactInternalHom ↔ Published2.InternalHom.IsBiexact A.carrier M.carrier := by
  have := TensorCat.actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  have hr (m : M.carrier) : PreservesFiniteLimits (internalHomFunctor A.carrier m) :=
    have := (internalHomAdjunction A.carrier m).rightAdjoint_preservesLimits
    ⟨fun _ => inferInstance⟩
  have hl := preservesFiniteLimits_flip (M := M.carrier) fun X : A.carrier =>
    TensorCat.preservesFiniteColimits_actionLeft M.carrier X
  have e := functorIso M.dualOpInternalHom
  refine ⟨fun h => ?_, fun h => ⟨⟨fun m => ?_, fun n => ?_⟩⟩⟩
  · have h' := h.isRightExactBilinear.of_iso e
    exact ⟨fun m => ⟨hr m, (h'.2 (op m)).2.2⟩, fun n => ⟨hl n, (h'.1 n).2.2⟩⟩
  · have := TensorCat.Ostrik.ihomFunctor_obj_additive (k := k) M.dualOpInternalHom m
    have : PreservesFiniteColimits ((internalHomBifunctor A.carrier M.carrier).flip.obj m) :=
      (h.exact_left m).2
    exact ⟨inferInstance, TensorCat.Ostrik.ihomFunctor_obj_linear _ m,
      preservesFiniteColimits_of_natIso (e.app m).symm⟩
  · have := TensorCat.Ostrik.ihomFunctor_flip_obj_additive (k := k) M.dualOpInternalHom n
    have : PreservesFiniteColimits ((flipFunctor _ _ _).obj
      (internalHomBifunctor A.carrier M.carrier).flip |>.obj n) := (h.exact_right n.unop).2
    exact ⟨inferInstance, TensorCat.Ostrik.ihomFunctor_flip_obj_linear _ n,
      preservesFiniteColimits_of_natIso (((flipFunctor _ _ _).mapIso e).app n).symm⟩

end Published2.Links.InternalHom

end
