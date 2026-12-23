import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.ConnectedFibres
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Restriction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single

/-!
# Descent of twisted constant sheaves

Let the inverse image of sheaves along a map `f` be fully faithful. A complex of sheaves with
Frobenius maps whose inverse image is the restriction of a twisted constant sheaf to the preimage of
a closed subset is the restriction of a twisted constant sheaf to this subset. So it can be checked
after `f`, and in a coordinate, that the derived sections of a twisted constant sheaf that are
supported in a closed subset are a twisted constant sheaf of this subset.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_iso_of_pullback_iso`
* `FurtherNotions.WebsterWilliamson.nonempty_support_restrict_iso_of_coordinate`
* `FurtherNotions.WebsterWilliamson.nonempty_support_restrict_iso_of_preimage`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Mate

variable {D E : Type*} [Category* D] [Category* E] {L : D ⥤ E} {R : E ⥤ D} (a : L ⊣ R)
  {P : D ⥤ D} {Q : E ⥤ E} (σ : R ⋙ P ⟶ Q ⋙ R)

/-- A map to a value of `P` can be recovered from the map to a value of `Q` that it gives. -/
theorem eq_of_map_comp_mate {V W : D} (h : IsIso (a.unit.app W)) (hσ : Mono (σ.app (L.obj W)))
    {u v : V ⟶ P.obj W} (huv : L.map u ≫ ((mateEquiv a a).symm σ).app W =
      L.map v ≫ ((mateEquiv a a).symm σ).app W) : u = v := by
  have h₁ := unit_mateEquiv_symm a a σ W
  have h₂ (x : V ⟶ P.obj W) := a.unit.naturality x
  have h₃ := congrArg (fun g ↦ a.unit.app V ≫ R.map g) huv
  dsimp at h₁ h₂ h₃
  simp only [Functor.map_comp, ← reassoc_of% h₂, ← h₁] at h₃
  exact (cancel_mono (P.map (a.unit.app W) ≫ σ.app (L.obj W))).1 h₃

end Mate

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

section Descent

variable {X Y : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y} {f : X ⟶ Y} (hf : φ ≫ f = f ≫ ψ)
  (hu : IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f).unit)

include hu

/-- If the inverse image of sheaves is fully faithful, that of sheaves with Frobenius maps is
faithful. -/
theorem faithful_frobeniusPullback : (frobeniusPullback f hf).Faithful where
  map_injective {V W u v} h := by
    have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ)
      f).faithful_L_of_mono_unit_app
    exact Endofunctor.Coalgebra.ext ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).map_injective
      (congrArg Endofunctor.Coalgebra.Hom.f h))

/-- If the inverse image of sheaves is fully faithful, that of sheaves with Frobenius maps is full.
-/
theorem full_frobeniusPullback : (frobeniusPullback f hf).Full where
  map_surjective {V W} g := by
    have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ)
      f).full_L_of_isSplitEpi_unit_app
    obtain ⟨g, hg⟩ := g
    obtain ⟨u, rfl⟩ := (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).map_surjective g
    refine ⟨⟨u, eq_of_map_comp_mate (TopCat.Sheaf.pullbackPushforwardAdjunction _ f)
      (pushforwardSquare f hf) (W := W.V) inferInstance ?_ ?_⟩, rfl⟩
    · have : IsIso (pushforwardSquare f hf) :=
        (eqToIso (congrArg (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)) hf.symm)).isIso_hom
      infer_instance
    · have h := (pullbackPushforward f hf).naturality u
      dsimp [frobeniusPullback, mapCoalgebra] at h hg ⊢
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
      exact (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans hg)

omit hu in
/-- The restriction of a twisted constant sheaf to a closed subset is a sheaf in one degree. -/
theorem exists_restrict_twistedConstant_iso (Z : InvariantClosed ψ) (k : ℤ) :
    ∃ G, Nonempty ((restrict Z.toSet).rightDerivedFunctorPlus.obj (twistedConstant ψ k) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj G)⟦k⟧) := by
  have : PreservesFiniteLimits (WebsterWilliamson.restrict Z.toSet.1) :=
    inferInstanceAs (PreservesFiniteLimits (cutClosed ℂ Z.1))
  have : PreservesFiniteColimits (WebsterWilliamson.restrict Z.toSet.1) :=
    inferInstanceAs (PreservesFiniteColimits (cutClosed ℂ Z.1))
  have : PreservesFiniteLimits (restrict Z.toSet) := preservesFiniteLimits_mapCoalgebra _ _
  have : PreservesFiniteColimits (restrict Z.toSet) := preservesFiniteColimits_mapCoalgebra _ _
  exact ⟨_, ⟨(restrict Z.toSet).rightDerivedPlusIsoOfExact.app _ ≪≫
    ((restrict Z.toSet).mapDerivedPlus.commShiftIso k).app _ ≪≫
      (shiftFunctor _ k).mapIso ((singlePlusIso (restrict Z.toSet)).app _)⟩⟩

/-- A complex whose inverse image is the restriction of a twisted constant sheaf to the preimage of
a closed subset is the restriction of a twisted constant sheaf to this subset. -/
theorem nonempty_iso_of_pullback_iso (Z : InvariantClosed ψ) (k : ℤ)
    {N : DerivedCategory.Plus (FrobeniusSheaf ψ)} (e : (pullbackPlus f hf).obj N ≅
      (restrict (preimageClosed f hf Z).toSet).rightDerivedFunctorPlus.obj (twistedConstant φ k)) :
    Nonempty (N ≅ (restrict Z.toSet).rightDerivedFunctorPlus.obj (twistedConstant ψ k)) := by
  have := full_frobeniusPullback hf hu
  have := faithful_frobeniusPullback hf hu
  obtain ⟨G, ⟨i⟩⟩ := exists_restrict_twistedConstant_iso Z k
  obtain ⟨j⟩ := nonempty_pullback_restrict_iso f hf Z (twistedConstant ψ k)
  obtain ⟨t⟩ := nonempty_pullback_twistedConstant_iso f hf k
  exact (nonempty_iso_of_mapDerivedPlus_iso (frobeniusPullback f hf) (e ≪≫
    (restrict (preimageClosed f hf Z).toSet).rightDerivedFunctorPlus.mapIso t.symm ≪≫ j ≪≫
      (pullbackPlus f hf).mapIso i)).map (· ≪≫ i.symm)

end Descent

variable {X Y C : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y} {σ : C ⟶ C} {f : X ⟶ Y}
  (hf : φ ≫ f = f ≫ ψ) {c : X ⟶ C} (hc : φ ≫ c = c ≫ σ) {O : InvariantClosed σ} {k l : ℤ}

/-- Let the derived sections of a twisted constant sheaf that are supported in a closed subset `O`
be a twisted constant sheaf on `O`. The same is true for the preimage `Z` of `O` under a map `c`,
and after restriction to a closed subset on which `c` preserves complexes without such sections. -/
theorem nonempty_support_restrict_iso_of_coordinate (h : Nonempty
      ((kernel (restriction O.compl)).rightDerivedFunctorPlus.obj (twistedConstant σ k) ≅
        (restrict O.toSet).rightDerivedFunctorPlus.obj (twistedConstant σ l)))
    {S T Z : InvariantClosed φ} (hZ : Z = preimageClosed c hc O) (hS : S.1 = Z.1 ⊓ T.1)
    (hT : PreservesLocal ℂ (closedIncl T.1 ≫ c)) :
    Nonempty ((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj
        ((restrict T.toSet).rightDerivedFunctorPlus.obj (twistedConstant φ k)) ≅
      (restrict S.toSet).rightDerivedFunctorPlus.obj (twistedConstant φ l)) := by
  subst hZ
  obtain ⟨h⟩ := h
  let Z := preimageClosed c hc O
  let s := (kernel (restriction Z.compl)).rightDerivedFunctorPlus
  let r (T : InvariantClosed φ) := (restrict T.toSet).rightDerivedFunctorPlus
  obtain ⟨a⟩ := nonempty_restrict_pullback_support_iso c hc O (twistedConstant σ k) T hT
  obtain ⟨t⟩ := nonempty_pullback_twistedConstant_iso c hc k
  obtain ⟨t'⟩ := nonempty_pullback_twistedConstant_iso c hc l
  obtain ⟨b⟩ := nonempty_pullback_restrict_iso c hc O (twistedConstant σ l)
  obtain ⟨d⟩ := nonempty_restrict_restrict_iso hS (twistedConstant φ l)
  exact ⟨s.mapIso ((r T).mapIso t.symm) ≪≫ a.symm ≪≫ (r T).mapIso ((pullbackPlus c hc).mapIso h ≪≫
    b.symm ≪≫ (r Z).mapIso t') ≪≫ d.symm⟩

/-- The same descends from the preimages under a map whose inverse image is fully faithful and
preserves complexes without derived sections supported in a closed subset. -/
theorem nonempty_support_restrict_iso_of_preimage
    (hu : IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f).unit)
    (hl : PreservesLocal ℂ f) {S T Z : InvariantClosed ψ} (h : Nonempty
      ((kernel (restriction (preimageClosed f hf Z).compl)).rightDerivedFunctorPlus.obj
          ((restrict (preimageClosed f hf T).toSet).rightDerivedFunctorPlus.obj
            (twistedConstant φ k)) ≅
        (restrict (preimageClosed f hf S).toSet).rightDerivedFunctorPlus.obj
          (twistedConstant φ l))) :
    Nonempty ((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj
        ((restrict T.toSet).rightDerivedFunctorPlus.obj (twistedConstant ψ k)) ≅
      (restrict S.toSet).rightDerivedFunctorPlus.obj (twistedConstant ψ l)) := by
  obtain ⟨h⟩ := h
  let s := (kernel (restriction (preimageClosed f hf Z).compl)).rightDerivedFunctorPlus
  obtain ⟨a⟩ := nonempty_pullback_support_iso f hf Z
    ((restrict T.toSet).rightDerivedFunctorPlus.obj (twistedConstant ψ k)) hl
  obtain ⟨b⟩ := nonempty_pullback_restrict_iso f hf T (twistedConstant ψ k)
  obtain ⟨t⟩ := nonempty_pullback_twistedConstant_iso f hf k
  exact nonempty_iso_of_pullback_iso hf hu S l (a ≪≫ s.mapIso (b.symm ≪≫
    (restrict (preimageClosed f hf T).toSet).rightDerivedFunctorPlus.mapIso t) ≪≫ h)

end FurtherNotions.WebsterWilliamson
