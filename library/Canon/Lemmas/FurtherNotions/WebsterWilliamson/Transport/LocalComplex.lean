import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Comparison
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.ConeComparison
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.LocalObjects
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.OperatorLift

/-!
# Functors and the complexes of graded pieces

Let a functor on complexes of sheaves with Frobenius maps lie over a functor on complexes of
sheaves. If the latter commutes with the derived sections supported in closed subsets and with the
restrictions to them, so does the former, and it takes complexes of graded pieces to such complexes.

The derived direct image commutes with the derived sections supported in closed subsets. For a map
`h`, whose direct image undoes the inverse image, followed by a proper map, it also commutes with
restriction to closed subsets, for complexes that come from the target of `h`. So it takes the
complex of graded pieces for preimages of closed subsets to the one for these subsets.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_localComplex_comparison`: functors.
* `FurtherNotions.WebsterWilliamson.nonempty_localComplex_iso`: direct images.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A conservative exact functor is conservative on derived categories. -/
instance {A' A : Type*} [Category* A'] [Category* A] [Abelian A'] [Abelian A] (U : A' ⥤ A)
    [HasDerivedCategory A'] [HasDerivedCategory A] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] [U.Additive] [U.ReflectsIsomorphisms] :
    U.mapDerivedPlus.ReflectsIsomorphisms where
  reflects f _ := (DerivedCategory.Plus.isIso_iff f).2 fun n ↦
    have : IsIso (U.map ((DerivedCategory.Plus.homologyFunctor A' n).map f)) :=
      (NatIso.isIso_map_iff (U.mapDerivedPlusHomologyIso n) f).1
        (inferInstanceAs (IsIso ((DerivedCategory.Plus.homologyFunctor A n).map
          (U.mapDerivedPlus.map f))))
    isIso_of_reflects_iso ((DerivedCategory.Plus.homologyFunctor A' n).map f) U

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X Y : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y}

section Forget

variable (Z : InvariantClosed φ)

/-- The map from the derived sections supported in an invariant closed subset. -/
abbrev supportMap : (kernel (restriction Z.compl)).rightDerivedFunctorPlus ⟶ 𝟭 _ :=
  derivedMap (kernel.ι (restriction Z.compl)) ≫ (rightDerivedIdIso _).hom

/-- The map to the restriction to an invariant closed subset. -/
abbrev restrictMap : 𝟭 _ ⟶ (restrict Z.toSet).rightDerivedFunctorPlus :=
  (rightDerivedIdIso _).inv ≫ derivedMap (restriction Z.toSet)

/-- The map from the derived sections supported in a closed subset, without Frobenius maps. -/
theorem exists_forget_supportMap :
    ∃ i : (kernel (restriction Z.compl)).rightDerivedFunctorPlus ⋙ forgetPlus φ ≅
        forgetPlus φ ⋙ supportPlus ℂ Z.1, ∀ E, (forgetPlus φ).map ((supportMap Z).app E) =
          i.hom.app E ≫ (supportPlusMap ℂ Z.1).app ((forgetPlus φ).obj E) := by
  obtain ⟨x, hx⟩ := exists_supportLift Z
  exact ⟨x.iso, fun E ↦ ((forgetPlus φ).map_comp _ _).trans (hx.iso E)⟩

/-- The map to the restriction to a closed subset, without Frobenius maps. -/
theorem exists_forget_restrictMap :
    ∃ j : (restrict Z.toSet).rightDerivedFunctorPlus ⋙ forgetPlus φ ≅
        forgetPlus φ ⋙ cutClosedPlus ℂ Z.1, ∀ E, (forgetPlus φ).map ((restrictMap Z).app E) ≫
          j.hom.app E = (cutClosedPlusMap ℂ Z.1).app ((forgetPlus φ).obj E) := by
  obtain ⟨x, hx⟩ := exists_restrictLift Z
  refine ⟨x.iso, fun E ↦ ?_⟩
  have h : (forgetPlus φ).map ((rightDerivedIdIso _).inv.app E) ≫
      (forgetPlus φ).map ((rightDerivedIdIso _).hom.app E) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  refine (congrArg (· ≫ _) ((forgetPlus φ).map_comp _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (hx.iso E)).trans ((Category.assoc _ _ _).symm.trans ?_)))
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

end Forget

section Over

variable {P : DerivedCategory.Plus (FrobeniusSheaf φ) ⥤ DerivedCategory.Plus (FrobeniusSheaf ψ)}
  {Q : DPlus ℂ X ⥤ DPlus ℂ Y} (d : P ⋙ forgetPlus ψ ≅ forgetPlus φ ⋙ Q)

include d

/-- A functor that lies over a functor `Q` on complexes of sheaves commutes with the derived
sections supported in a closed subset, if `Q` does. -/
theorem exists_support_comparison {W : InvariantClosed φ} {Z : InvariantClosed ψ}
    (h₁ : ∀ E, HasStalksInPlus (W.1 : Set X) E → HasStalksInPlus (Z.1 : Set Y) (Q.obj E))
    (h₂ : ∀ E, IsIso ((supportPlus ℂ Z.1).map (Q.map ((supportPlusMap ℂ W.1).app E)))) :
    ∃ b : P ⋙ (kernel (restriction Z.compl)).rightDerivedFunctorPlus ⟶
        (kernel (restriction W.compl)).rightDerivedFunctorPlus ⋙ P,
      (∀ E, b.app E ≫ P.map ((supportMap W).app E) = (supportMap Z).app (P.obj E)) ∧
        ∀ E, IsIso (b.app E) := by
  obtain ⟨i, hi⟩ := exists_forget_supportMap W
  obtain ⟨i', hi'⟩ := exists_forget_supportMap Z
  exact exists_iso_comparison_toId P _ _ d i hi i' hi' h₂ fun E ↦
    isIso_supportPlusMap _ (h₁ _ (hasStalksIn_supportPlus _ E))

/-- A functor that lies over a functor `Q` on complexes of sheaves commutes with restriction to a
closed subset, for complexes for which `Q` does. -/
theorem exists_restrict_comparison {W : InvariantClosed φ} {Z : InvariantClosed ψ}
    (h₁ : ∀ E, HasStalksInPlus (W.1 : Set X) E → HasStalksInPlus (Z.1 : Set Y) (Q.obj E)) :
    ∃ c : P ⋙ (restrict Z.toSet).rightDerivedFunctorPlus ⟶
        (restrict W.toSet).rightDerivedFunctorPlus ⋙ P,
      (∀ E, (restrictMap Z).app (P.obj E) ≫ c.app E = P.map ((restrictMap W).app E)) ∧
      ∀ E, IsIso ((cutClosedPlus ℂ Z.1).map (Q.map ((cutClosedPlusMap ℂ W.1).app
        ((forgetPlus φ).obj E)))) → IsIso (c.app E) := by
  obtain ⟨j, hj⟩ := exists_forget_restrictMap W
  obtain ⟨j', hj'⟩ := exists_forget_restrictMap Z
  exact exists_iso_comparison_fromId P _ _ d j hj j' hj' fun E ↦
    isIso_cutClosedPlusMap _ (h₁ _ (hasStalksIn_cutClosedPlus _ E))

/-- Let `P` lie over a functor that commutes with the derived sections supported in closed subsets
and with restriction to them, on a class of complexes that is closed under these operations. Then
`P` takes complexes of graded pieces to such complexes. -/
theorem exists_localComplex_comparison [P.Additive] {g : InvariantClosed ψ → InvariantClosed φ}
    (h₁ : ∀ Z E, HasStalksInPlus ((g Z).1 : Set X) E → HasStalksInPlus (Z.1 : Set Y) (Q.obj E))
    (h₂ : ∀ Z E, IsIso ((supportPlus ℂ Z.1).map (Q.map ((supportPlusMap ℂ (g Z).1).app E))))
    {S : DerivedCategory.Plus (FrobeniusSheaf φ) → Prop}
    (hs : ∀ Z E, S E → S ((kernel (restriction (g Z).compl)).rightDerivedFunctorPlus.obj E))
    (hr : ∀ Z E, S E → S ((restrict (g Z).toSet).rightDerivedFunctorPlus.obj E))
    (hi : ∀ Z E, S E → IsIso ((cutClosedPlus ℂ Z.1).map (Q.map ((cutClosedPlusMap ℂ (g Z).1).app
      ((forgetPlus φ).obj E)))))
    (L : List (InvariantClosed ψ × Bool)) :
    ∃ l : P ⋙ localComplex L ⟶
        localComplex (L.map fun Z ↦ (g Z.1, Z.2)) ⋙ P.mapHomologicalComplex _,
      ∀ E, S E → IsIso (l.app E) := by
  induction L with
  | nil => exact (exists_single_comparison P).imp fun l hl E _ ↦ hl E
  | cons x L h =>
    obtain ⟨l, hl⟩ := h
    obtain ⟨Z, _ | _⟩ := x
    · refine (exists_restrict_comparison d (h₁ Z)).elim fun c hc ↦ ?_
      refine (exists_coneFunctor_comparison_fromId l (derivedMap (restriction (g Z).toSet))
        (derivedMap (restriction Z.toSet)) (rightDerivedIdIso _) (rightDerivedIdIso _) c
          hc.1).elim fun m hm ↦ ?_
      exact (exists_shift_comparison m (-1)).imp fun m' hm' E hE ↦
        hm' E (hm E (hc.2 E (hi Z E hE)) (hl E hE) (hl _ (hr Z E hE)))
    · refine (exists_support_comparison d (h₁ Z) (h₂ Z)).elim fun b hb ↦ ?_
      exact (exists_coneFunctor_comparison_toId l (derivedMap (kernel.ι (restriction (g Z).compl)))
        (derivedMap (kernel.ι (restriction Z.compl))) (rightDerivedIdIso _) (rightDerivedIdIso _) b
          hb.1).imp fun m hm E hE ↦ hm E (hb.2 E) (hl _ (hs Z E hE)) (hl E hE)

end Over

section Direct

variable (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ)

include hf in
/-- The preimage of an invariant closed subset is invariant. -/
theorem preimage_preimage (Z : InvariantClosed ψ) :
    φ ⁻¹' (Z.1.preimage f.hom.continuous : Set X) = Z.1.preimage f.hom.continuous := by
  change (φ ≫ f) ⁻¹' (Z.1 : Set Y) = _
  rw [hf]
  exact congrArg (f ⁻¹' ·) Z.2

/-- The preimage of an invariant closed subset. -/
abbrev preimageClosed (Z : InvariantClosed ψ) : InvariantClosed φ :=
  ⟨Z.1.preimage f.hom.continuous, preimage_preimage f hf Z⟩

/-- The derived direct image of sheaves with Frobenius maps. -/
abbrev directPlus :
    DerivedCategory.Plus (FrobeniusSheaf φ) ⥤ DerivedCategory.Plus (FrobeniusSheaf ψ) :=
  (directImage f hf).rightDerivedFunctorPlus

end Direct

variable {I : TopCat.{0}} {h : X ⟶ I} {b : I ⟶ Y} (hf : φ ≫ h ≫ b = (h ≫ b) ≫ ψ)

/-- The derived sections of an inverse image that are supported in a preimage form an inverse
image. -/
theorem essImage_support (hl : PreservesLocal ℂ h) (Z : InvariantClosed ψ)
    (E : DerivedCategory.Plus (FrobeniusSheaf φ))
    (hE : (inverseImagePlus ℂ h).essImage ((forgetPlus φ).obj E)) :
    (inverseImagePlus ℂ h).essImage ((forgetPlus φ).obj
      ((kernel (restriction (preimageClosed _ hf Z).compl)).rightDerivedFunctorPlus.obj E)) := by
  obtain ⟨F, ⟨e⟩⟩ := hE
  refine (exists_forget_supportMap (preimageClosed _ hf Z)).elim fun i _ ↦ ?_
  exact (hl.nonempty_iso (Z.1.preimage b.hom.continuous) F).elim fun k ↦
    ⟨_, ⟨k ≪≫ (supportPlus ℂ _).mapIso e ≪≫ (i.app E).symm⟩⟩

/-- The restriction of an inverse image to a preimage is an inverse image. -/
theorem essImage_restrict (Z : InvariantClosed ψ) (E : DerivedCategory.Plus (FrobeniusSheaf φ))
    (hE : (inverseImagePlus ℂ h).essImage ((forgetPlus φ).obj E)) :
    (inverseImagePlus ℂ h).essImage ((forgetPlus φ).obj
      ((restrict (preimageClosed _ hf Z).toSet).rightDerivedFunctorPlus.obj E)) := by
  obtain ⟨F, ⟨e⟩⟩ := hE
  refine (exists_forget_restrictMap (preimageClosed _ hf Z)).elim fun j _ ↦ ?_
  let k := (respectsClosed_inverseImagePlus (R := ℂ) h (Z.1.preimage b.hom.continuous)).cutIso
  exact ⟨_, ⟨(k.app F).symm ≪≫ (cutClosedPlus ℂ _).mapIso e ≪≫ (j.app E).symm⟩⟩

/-- Let the unit of inverse and direct image along `h` be invertible, let the inverse image along
`h` respect sections supported in closed subsets, and let `b` be proper. Then the direct image along
`h ≫ b` takes the complex of graded pieces for preimages of closed subsets to the one for these
subsets, for complexes that are inverse images along `h`. -/
theorem nonempty_localComplex_iso [T2Space I] (hl : PreservesLocal ℂ h)
    (hh : IsIso (directImageAdjunction ℂ h).unit) (hb : IsClosedMap b)
    (hc : ∀ y, IsCompact (b ⁻¹' {y})) (L : List (InvariantClosed ψ × Bool))
    {E : DerivedCategory.Plus (FrobeniusSheaf φ)}
    (hE : (inverseImagePlus ℂ h).essImage ((forgetPlus φ).obj E)) :
    Nonempty ((localComplex L).obj ((directPlus _ hf).obj E) ≅
      ((directPlus _ hf).mapHomologicalComplex _).obj
        ((localComplex (L.map fun Z ↦ (preimageClosed _ hf Z.1, Z.2))).obj E)) :=
  (exists_localComplex_comparison (forgetPlusDirectImageIso _ hf) (g := preimageClosed _ hf)
    (fun Z _ ↦ hasStalksIn_directImagePlus _ Z.1)
    (fun Z ↦ isIso_supportPlus_map_directImage _ Z.1)
    (essImage_support hf hl) (essImage_restrict hf)
    (fun Z _ ↦ isIso_cutClosedPlus_map_directImage hh hb hc Z.1) L).elim fun _ hl ↦
      ⟨@asIso _ _ _ _ _ (hl E hE)⟩

end FurtherNotions.WebsterWilliamson
