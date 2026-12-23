import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.InfinityCat.EquivalenceOnCompactGenerators
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Proofs.StableCoverEquivalence
import Canon.Lemmas.InfinityCat.Stable.Octahedron

/-!
# Equivalences recognised by corepresented evaluations

Let `F : C ⟶ D` and `G : D ⟶ M` be colimit preserving functors of cocomplete stable
infinity-categories, `G` detecting zero objects, let `S` be compact generators of `C` and let
`a i : P i ⟶ G (F (S i))` be classes with compact sources that detect zero objects of `M`.  If
`a i` corepresents `G` on maps out of `F (S i)` and `F ≫ G` on maps out of `S i`, then the images
of the generators are compact generators of `D` and `F` is bijective on maps out of the
generators, so `F` is an equivalence.  This is how sheaves given by evaluation at a point are
recognised as modules.

## Main results

* `InfinityCat.isEquivalence_of_corepresented`: the criterion.
-/

universe w u

open CategoryTheory Limits Pretriangulated Simplicial InfinityFoundations
open SSet (hoFunctor IsStableCategory)
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums CompactThick.sigmaRestrict)

noncomputable section

namespace InfinityCat

/-- An object is compact when a coproduct preserving functor is corepresented at it by an element
with compact source. -/
theorem factorsFiniteSums_of_corepresented {D M : Type u} [Category.{u} D] [Category.{u} M]
    [Preadditive D] [Preadditive M] (G : D ⥤ M) [G.Additive] [HasCoproducts.{w} M]
    [∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) G] {T : D} {P : M} (a : P ⟶ G.obj T)
    (h : ∀ N, Function.Injective fun g : T ⟶ N => a ≫ G.map g)
    (hP : CompactThick.factorsFiniteSums.{w} M P) : CompactThick.factorsFiniteSums.{w} D T := by
  intro J Y _ f
  obtain ⟨s, hs⟩ := hP (fun j => G.obj (Y j)) (a ≫ G.map f ≫ inv (sigmaComparison G Y))
  refine ⟨s, h _ ?_⟩
  rw [← cancel_mono (inv (sigmaComparison G Y))]
  dsimp only
  rw [Category.assoc, Category.assoc, G.map_comp, Category.assoc]
  refine Eq.trans ?_ hs
  have e := CategoryTheory.Triangulated.map_sigmaRestrict G Y s
  rw [← IsIso.eq_comp_inv] at e
  simp [e]

/-- **Recognition of an equivalence by corepresented evaluations.** -/
theorem isEquivalence_of_corepresented [UnivLE.{w, u}] {C D M : SSet.{u}} (F : C ⟶ D) (G : D ⟶ M)
    (hC : IsStableCategory C) (hD : IsStableCategory D) (hM : IsStableCategory M)
    (hCc : SSet.IsCocomplete.{w} C) (hDc : SSet.IsCocomplete.{w} D)
    (hMc : SSet.IsCocomplete.{w} M)
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G)
    [LocallySmall.{w} (hoFunctor.obj C)] [LocallySmall.{w} (hoFunctor.obj D)]
    {ι : Type w} (S : ι → hoFunctor.obj C) (P : ι → hoFunctor.obj M)
    (a : ∀ i, P i ⟶ (hoFunctor.map G).toFunctor.obj ((hoFunctor.map F).toFunctor.obj (S i)))
    (hS : letI := hoPreadditive hC; ∀ i, CompactThick.factorsFiniteSums.{w} _ (S i))
    (hP : letI := hoPreadditive hM; ∀ i, CompactThick.factorsFiniteSums.{w} _ (P i))
    (hSgen : ∀ X, (∀ i, Subsingleton (S i ⟶ X)) → IsZero X)
    (hPgen : ∀ X, (∀ i, Subsingleton (P i ⟶ X)) → IsZero X)
    (hcons : ∀ X, IsZero ((hoFunctor.map G).toFunctor.obj X) → IsZero X)
    (hGbij : ∀ i N, Function.Bijective
      fun g : (hoFunctor.map F).toFunctor.obj (S i) ⟶ N => a i ≫ (hoFunctor.map G).toFunctor.map g)
    (hFGbij : ∀ i Y, Function.Bijective fun g : S i ⟶ Y =>
      a i ≫ (hoFunctor.map G).toFunctor.map ((hoFunctor.map F).toFunctor.map g)) :
    IsEquivalence F := by
  let := hC.quasicategory
  let := hD.quasicategory
  let := hM.quasicategory
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hasZeroObject_hoFunctor hD.exists_zero
  let := hasZeroObject_hoFunctor hM.exists_zero
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := hoPreadditive hM
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := suspensionHasShift hM
  let := additive_shiftFunctor_hoFunctor hC
  let := additive_shiftFunctor_hoFunctor hD
  let := additive_shiftFunctor_hoFunctor hM
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  let := cofiberPretriangulated hM (suspensionShiftIso hM)
  have := isTriangulated_of_isCofiberTriangle hC (φ := suspensionShiftIso hC) fun _ => Iff.rfl
  have := isTriangulated_of_isCofiberTriangle hD (φ := suspensionShiftIso hD) fun _ => Iff.rfl
  have hhorn : ∀ d, Small.{w} ((Λ[2, 0] : SSet.{u}).obj d) := fun _ => inferInstance
  obtain ⟨hFs, hFt⟩ := exists_isTriangulated_suspension hC hD hF (hasColimitsOfShape_of_isCocomplete hCc hhorn)
  obtain ⟨hGs, hGt⟩ := exists_isTriangulated_suspension hD hM hG (hasColimitsOfShape_of_isCocomplete hDc hhorn)
  have hGS : ∀ S' : Type u, Small.{w} S' →
      PreservesColimitsOfShape (DiscreteDiagram.sset S') G := fun S' _ =>
    (preservesSmallColimits_iff _).1 hG _ fun _ => small_map (Equiv.refl S')
  have : HasCoproducts.{w} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts hCc
  have : HasCoproducts.{w} (hoFunctor.obj D) := DiscreteDiagram.hasCoproducts hDc
  have : HasCoproducts.{w} (hoFunctor.obj M) := DiscreteDiagram.hasCoproducts hMc
  have : ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map G).toFunctor :=
    DiscreteDiagram.preservesCoproducts G hDc hGS
  have hSc : ∀ i (n : ℤ), CompactThick.factorsFiniteSums.{w} _ ((S i)⟦n⟧) :=
    fun i n => ObjectProperty.le_shift _ n _ (hS i)
  have hTc : ∀ i (n : ℤ), CompactThick.factorsFiniteSums.{w} _
      (((hoFunctor.map F).toFunctor.obj (S i))⟦n⟧) :=
    fun i n => ObjectProperty.le_shift _ n _ (factorsFiniteSums_of_corepresented
      (hoFunctor.map G).toFunctor (a i) (fun N => (hGbij i N).1) (hP i))
  refine @isEquivalence_of_compact_generators C D _ _ _
    (inferInstanceAs (HasShift (hoFunctor.obj C) ℤ)) (inferInstanceAs (Preadditive (hoFunctor.obj C)))
    (inferInstanceAs (HasZeroObject (hoFunctor.obj C)))
    (inferInstanceAs (∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive))
    (inferInstanceAs (Pretriangulated (hoFunctor.obj C)))
    (inferInstanceAs (IsTriangulated (hoFunctor.obj C)))
    (inferInstanceAs (LocallySmall.{w} (hoFunctor.obj C)))
    (inferInstanceAs (HasShift (hoFunctor.obj D) ℤ)) (inferInstanceAs (Preadditive (hoFunctor.obj D)))
    (inferInstanceAs (HasZeroObject (hoFunctor.obj D)))
    (inferInstanceAs (∀ n : ℤ, (shiftFunctor (hoFunctor.obj D) n).Additive))
    (inferInstanceAs (Pretriangulated (hoFunctor.obj D)))
    (inferInstanceAs (IsTriangulated (hoFunctor.obj D)))
    (inferInstanceAs (LocallySmall.{w} (hoFunctor.obj D))) F hFs hFt hCc hDc
    (fun K hK => (preservesSmallColimits_iff _).1 hF K hK) ι S hSc
    (fun X hX => hSgen X fun i => ⟨fun f g => (cancel_epi
      ((shiftFunctorZero (hoFunctor.obj C) ℤ).hom.app (S i))).1
        ((hX i 0 _).trans (hX i 0 _).symm)⟩) (fun i Y => ?_) hTc fun X hX => ?_
  · exact (Function.Bijective.of_comp_iff' (hGbij i _) _).1 (hFGbij i Y)
  · refine hcons X (hPgen _ fun i => ⟨fun p q => ?_⟩)
    obtain ⟨f, rfl⟩ := (hGbij i X).2 p
    obtain ⟨g, rfl⟩ := (hGbij i X).2 q
    exact congrArg (fun h => a i ≫ (hoFunctor.map G).toFunctor.map h) (show f = g from
      (cancel_epi ((shiftFunctorZero (hoFunctor.obj D) ℤ).hom.app
        ((hoFunctor.map F).toFunctor.obj (S i)))).1 ((hX i 0 _).trans (hX i 0 _).symm))

end InfinityCat
