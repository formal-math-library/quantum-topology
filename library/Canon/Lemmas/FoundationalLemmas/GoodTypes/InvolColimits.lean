import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.FoundationalLemmas.GoodTypes.InvolFamilies
import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservesEquivalent
import Canon.Lemmas.FoundationalLemmas.GoodTypes.TensorComparison
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Colimits in the involutions without fixed point with disjoint union

With disjoint union as tensor product, the types with an involution without fixed point have
the colimits of all small filtered categories, every tensor product preserves these, being left
adjoint to the diagonal, and the colimit of a small sifted shape is missing.

## Main results

* `FoundationalLemmas.GoodTypes.filteredColimits_deltaUnderlying_invol`.
* `FoundationalLemmas.GoodTypes.not_hasColimitsOfShape_deltaUnderlying_invol`.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.GoodTypes

namespace FreeInvol

/-- The disjoint union of two objects, as a functor of the pair. -/
def sum : FreeInvol × FreeInvol ⥤ FreeInvol where
  obj X :=
    { carrier := X.1.carrier ⊕ X.2.carrier
      flip := Sum.map X.1.flip X.2.flip
      flip_flip := fun x => by cases x <;> simp [X.1.flip_flip, X.2.flip_flip]
      flip_ne := fun x => by cases x <;> simp [X.1.flip_ne, X.2.flip_ne] }
  map f := ⟨Sum.map f.1.1 f.2.1, fun x => by
    cases x with
    | inl a => exact congrArg Sum.inl (f.1.2 a)
    | inr b => exact congrArg Sum.inr (f.2.2 b)⟩
  map_id X := Subtype.ext (funext fun x => by cases x <;> rfl)
  map_comp f g := Subtype.ext (funext fun x => by cases x <;> rfl)

/-- The disjoint union is left adjoint to the diagonal. -/
def sumAdjunction : sum ⊣ Functor.diag FreeInvol :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => (⟨f.1 ∘ Sum.inl, fun a => f.2 (Sum.inl a)⟩,
            ⟨f.1 ∘ Sum.inr, fun b => f.2 (Sum.inr b)⟩)
          invFun := fun g => ⟨Sum.elim g.1.1 g.2.1, fun x => by
            cases x with
            | inl a => exact g.1.2 a
            | inr b => exact g.2.2 b⟩
          left_inv := fun _ => Subtype.ext (funext fun x => by cases x <;> rfl)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => Subtype.ext (funext fun x => by cases x <;> rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

/-- A bijective morphism is an isomorphism. -/
theorem isIso_of_bijective {X Y : FreeInvol} (f : X ⟶ Y) (hf : Function.Bijective f.1) :
    IsIso f := by
  let e := Equiv.ofBijective f.1 hf
  refine ⟨⟨e.symm, fun y => hf.1 ?_⟩, Subtype.ext (funext e.symm_apply_apply),
    Subtype.ext (funext e.apply_symm_apply)⟩
  exact (e.apply_symm_apply _).trans
    ((congrArg Y.flip (e.apply_symm_apply y).symm).trans (f.2 _).symm)

/-- For a functor from pairs to families indexed by two distinct points, whose members are
isomorphic to the two projections, the disjoint union of the members is isomorphic to that of
the pair. -/
theorem nonempty_comp_sigma_iso {m : ℕ} {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁)
    (h : ∀ i, i = i₀ ∨ i = i₁) (Γ : FreeInvol × FreeInvol ⥤ (Fin m → FreeInvol))
    (a : Γ ⋙ Pi.eval (fun _ : Fin m => FreeInvol) i₀ ≅ CategoryTheory.Prod.fst FreeInvol FreeInvol)
    (b : Γ ⋙ Pi.eval (fun _ : Fin m => FreeInvol) i₁ ≅
      CategoryTheory.Prod.snd FreeInvol FreeInvol) :
    Nonempty (Γ ⋙ InvolFam.sigmaFunctor m ≅ sum) := by
  let θ : sum ⟶ Γ ⋙ InvolFam.sigmaFunctor m :=
    { app := fun X => ⟨Sum.elim (fun y => ⟨i₀, (a.inv.app X).1 y⟩) fun y => ⟨i₁, (b.inv.app X).1 y⟩,
        fun x => by
          cases x with
          | inl y => exact congrArg (Sigma.mk i₀) ((a.inv.app X).2 y)
          | inr y => exact congrArg (Sigma.mk i₁) ((b.inv.app X).2 y)⟩
      naturality := fun X Y f => Subtype.ext (funext fun x => by
        cases x with
        | inl y => exact congrArg (Sigma.mk i₀) (congrFun (congrArg Subtype.val
            (a.inv.naturality f)) y)
        | inr y => exact congrArg (Sigma.mk i₁) (congrFun (congrArg Subtype.val
            (b.inv.naturality f)) y)) }
  have : ∀ X, IsIso (θ.app X) := fun X => by
    refine isIso_of_bijective _ ⟨?_, fun ⟨i, y⟩ => ?_⟩
    · rintro (y | y) (z | z) hyz <;> obtain ⟨hi, hz⟩ := Sigma.ext_iff.1 hyz
      · exact congrArg Sum.inl (((congrFun (congrArg Subtype.val (a.inv_hom_id_app X)) y).symm.trans
          (congrArg (a.hom.app X).1 (eq_of_heq hz))).trans
            (congrFun (congrArg Subtype.val (a.inv_hom_id_app X)) z))
      · exact absurd hi hne
      · exact absurd hi.symm hne
      · exact congrArg Sum.inr (((congrFun (congrArg Subtype.val (b.inv_hom_id_app X)) y).symm.trans
          (congrArg (b.hom.app X).1 (eq_of_heq hz))).trans
            (congrFun (congrArg Subtype.val (b.inv_hom_id_app X)) z))
    · obtain rfl | rfl := h i
      · exact ⟨Sum.inl ((a.hom.app X).1 y), congrArg (Sigma.mk i)
          (congrFun (congrArg Subtype.val (a.hom_inv_id_app X)) y)⟩
      · exact ⟨Sum.inr ((b.hom.app X).1 y), congrArg (Sigma.mk i)
          (congrFun (congrArg Subtype.val (b.hom_inv_id_app X)) y)⟩
  have := NatIso.isIso_of_isIso_app θ
  exact ⟨(asIso θ).symm⟩

/-- The two projections of a pair are not naturally isomorphic. -/
theorem not_nonempty_fst_iso_snd : ¬ Nonempty
    (CategoryTheory.Prod.fst FreeInvol FreeInvol ≅ CategoryTheory.Prod.snd FreeInvol FreeInvol) :=
  fun ⟨e⟩ => ((e.inv.app (InvolShape.incl.obj (.of 0), InvolShape.incl.obj (.of 1))).1
    ((0 : Fin 1), false)).1.elim0

end FreeInvol

variable {V : SSet.{1}} {t : V ⟶ nerve InvolFam} {p : V ⟶ NDelta.{1} 1}
  {g : NDelta.{1} 1 ⟶ NFin.{1}} {m : ℕ} {i₀ i₁ : Fin m}

/-- In a pullback of the involutions without fixed point with disjoint union, along a map that
cuts `[2]` into two points, every tensor product preserves the colimits of the nerve of every
category: it is left adjoint to the diagonal. -/
theorem preservesColimitsOfShape_of_isMonoidalProduct_invol
    (sq : IsPullback t p InvolFam.proj g) (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{1}) ⊗ (deltaUnderlying 1 p : SSet.{1}) ⟶
      (deltaUnderlying 1 p : SSet.{1})} (hT : IsMonoidalProduct p T) (J : Type 1)
    [Category.{0} J] : PreservesColimitsOfShape (nerve J) T := by
  have := hT.1.isCoCartesianFibration.1
  obtain ⟨u, Γ, Φ, ⟨a⟩, ⟨b⟩, ⟨e⟩, hΦ⟩ := exists_functor_of_isMonoidalProduct
    (π := InvolFam.index) InvolFam.isCoCartesianFibration_proj InvolFam.underlyingIso
    (InvolFam.fibreIso m) (fun i _ => InvolFam.exists_iso_eval_of_isAssociatedFunctor m i)
    (fun {_} => InvolFam.exists_iso_sigma_of_isAssociatedFunctor m) sq hg hT
  have hne : i₀ ≠ i₁ := by
    rintro rfl
    exact FreeInvol.not_nonempty_fst_iso_snd ⟨a.symm ≪≫ b⟩
  obtain ⟨c⟩ := FreeInvol.nonempty_comp_sigma_iso hne hg.eq_or_eq Γ a b
  have : Limits.PreservesColimitsOfShape J FreeInvol.sum :=
    have := FreeInvol.sumAdjunction.leftAdjoint_preservesColimits
    inferInstance
  exact (preservesColimitsOfShape_iff_of_areNaturallyEquivalent hΦ).1
    (((preservesColimitsOfShape_nerve_nerveMap_iff (J := J) Φ).2
      (Limits.preservesColimitsOfShape_of_natIso (e ≪≫ c).symm)).iso_comp_iso _ u.symm)

/-- The underlying infinity-category of a pullback of the involutions without fixed point along
a map that sends `[1]` to `{*, 1}` does not have the colimits of the small sifted shape. -/
theorem not_hasColimitsOfShape_deltaUnderlying_invol {n : ℕ} {W : SSet.{1}}
    {s : W ⟶ nerve InvolFam} {q : W ⟶ NDelta.{1} n} {g' : NDelta.{1} n ⟶ NFin.{1}}
    (sq : IsPullback s q InvolFam.proj g')
    (hc : g'.app _ (NDelta.corolla n) = NFin.pt 1) :
    ¬ HasColimitsOfShape (nerve InvolShape) (deltaUnderlying n q : SSet.{1}) := fun h => by
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq hc
  exact not_hasColimitsOfShape_nerve_freeInvol (h.of_iso (e ≪≫ InvolFam.underlyingIso.symm))

/-- The underlying infinity-category of the monoidal infinity-category of involutions without
fixed point with disjoint union has the colimits of small filtered categories, and every tensor
product preserves them. -/
theorem filteredColimits_deltaUnderlying_invol (h : IsDeltaOfSymmetric InvolFam.proj p)
    (J : Type 1) [Category.{0} J] [Small.{0} J] [IsFiltered J] :
    HasColimitsOfShape (nerve J) (deltaUnderlying 1 p : SSet.{1}) ∧
      ∀ T, IsMonoidalProduct p T → PreservesColimitsOfShape (nerve J) T := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  exact ⟨(hasColimitsOfShape_nerve_freeInvol J).of_iso (InvolFam.underlyingIso ≪≫ e.symm),
    fun T hT => preservesColimitsOfShape_of_isMonoidalProduct_invol sq NDelta.cutsTwo_cut hT J⟩

end FoundationalLemmas.GoodTypes
