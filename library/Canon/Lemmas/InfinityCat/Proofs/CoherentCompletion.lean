import Canon.Lemmas.CategoryTheory.Triangulated.CoherentEquivalence
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.CompactOrthogonal
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# The completion of coherent objects, for quasicategories

Let `F : C ⟶ D` preserve small colimits between cocomplete stable quasicategories, with
triangulated homotopy categories on which it is exact, and let a class `K` of compact objects of
`C` be a coherent part for a t-structure on `D` (`CategoryTheory.Triangulated.IsCoherentPart`).
Then the compact objects of `C` are those of `K`, the objects with connective image are the
connective part of a t-structure with coconnective part closed under filtered colimits, `F` is
t-exact, and it is an equivalence on the objects in degrees at least `n`, for every `n`. The
example is `IndCoh ⟶ QCoh` on a quasi-compact separated derived scheme almost of finite type.

## Main results

* `InfinityCat.completion_of_isCoherentPart`
* `InfinityCat.isEquivalence_of_isCoherentPart`, `InfinityCat.exists_iso_of_isEquivalence`: `F`
  is an equivalence when the images of the generators are compact generators, and only if every
  compact object of `D` is such an image.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C D : SSet.QCat.{u}} [UnivLE.{w, u}]
  [HasShift (hoFunctor.obj C.obj) ℤ]
  [Preadditive (hoFunctor.obj C.obj)]
  [HasZeroObject (hoFunctor.obj C.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj C.obj)]
  [CategoryTheory.IsTriangulated (hoFunctor.obj C.obj)]
  [LocallySmall.{w} (hoFunctor.obj C.obj)]
  [HasCoproducts.{w} (hoFunctor.obj C.obj)]
  [HasShift (hoFunctor.obj D.obj) ℤ]
  [Preadditive (hoFunctor.obj D.obj)]
  [HasZeroObject (hoFunctor.obj D.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj D.obj)]
  [LocallySmall.{w} (hoFunctor.obj D.obj)]
  [HasCoproducts.{w} (hoFunctor.obj D.obj)]

/-- The clauses on ind-coherent completions: compact objects, t-structure, t-exactness, closure
under filtered colimits and equivalence of the parts bounded below. -/
theorem completion_of_isCoherentPart
    (φ : SuspensionIso C.obj (shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C.obj),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (ψ : SuspensionIso D.obj (shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)))
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hcC : SSet.IsCocomplete.{w} C.obj) (F : C ⟶ D)
    (hF : SSet.PreservesSmallColimits.{w} F.hom)
    [(hoFunctor.map F.hom).toFunctor.CommShift ℤ]
    [(hoFunctor.map F.hom).toFunctor.IsTriangulated]
    {ι : Type w} {G : ι → (hoFunctor.obj C.obj)}
    {K : ObjectProperty (hoFunctor.obj C.obj)} [K.IsTriangulated]
    [K.IsClosedUnderIsomorphisms] {t : TStructure (hoFunctor.obj D.obj)}
    {β : Type*} {h : β → (hoFunctor.obj D.obj) ⥤ AddCommGrpCat.{v}}
    [∀ j, (h j).IsHomological] (H : IsCoherentPart.{w} G K (hoFunctor.map F.hom).toFunctor t h)
    (hK : ∀ x, K (hoObj x) → SSet.IsCardinalCompact.{w} Cardinal.aleph0 x)
    (hret : ∀ {X Y}, Retract X Y → K Y →
      ∃ X', K X' ∧ Nonempty ((hoFunctor.map F.hom).toFunctor.obj X' ≅
        (hoFunctor.map F.hom).toFunctor.obj X)) :
    let P' := {y : D.obj _⦋0⦌ | t.le 0 (hoObj y)}
    let P := {x | F.hom.app (op ⦋0⦌) x ∈ P'}
    let Q := rightOrthogonal C.obj P
    let Q' := rightOrthogonal D.obj P'
    (∀ x, SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔ K (hoObj x)) ∧
      IsTStructure C.obj P Q ∧ IsTExact F.hom P Q P' Q' ∧
      IsClosedUnderFilteredColimits.{w} C.obj Q ∧
      ∀ n : ℤ, IsEquivalenceBetween F.hom (coconnectiveUpTo C.obj Q (-n))
        (coconnectiveUpTo D.obj Q' (-n)) := by
  intro P' P Q Q'
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have hF' := (preservesSmallColimits_iff F.hom).1 hF
  have : ∀ J : Type w,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F.hom).toFunctor :=
    DiscreteDiagram.preservesCoproducts F.hom hcC fun S _ =>
      hF' _ fun _ => small_map (β := S) (Equiv.refl _)
  have hL : (hoFunctor.map F.hom).toFunctor.IsLeftAdjoint :=
    isLeftAdjoint_of_compact_generators G (fun i => H.compact _ (H.mem i)) H.detect
  have : (Truncated.mapHomotopyCategory ((truncation 2).map F.hom)).IsLeftAdjoint := hL
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_of_isLeftAdjoint F
    (fun n => hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance)
    (fun n => hF' _ fun _ => inferInstance)
  let adjh := adj.homotopyCategoryAdjunction
  let tC := H.tStructure
  have hP : P = {x | tC.le 0 (hoObj x)} := Set.ext fun x => (H.le_iff (hoObj x) 0).symm
  have hQ : Q = {x | tC.ge 0 (hoObj x)} :=
    (congrArg (rightOrthogonal C.obj) hP).trans (rightOrthogonal_le_eq φ hC tC)
  have hQ' : Q' = {y | t.ge 0 (hoObj y)} := rightOrthogonal_le_eq ψ hD t
  refine ⟨fun x => ⟨fun hx => ?_, hK x⟩, ?_, ?_, ?_, fun n => ?_⟩
  · have hx' := @StableGeneration.factorsFiniteSums_of_isCardinalCompact C.obj _ _
      (inferInstanceAs (Preadditive (hoFunctor.obj C.obj)))
      (inferInstanceAs (HasZeroObject (hoFunctor.obj C.obj))) hcC x hx
    exact H.prop_of_compact adjh hret (X := hoObj x) hx'
  · rw [hP, hQ]
    exact isTStructure_of_homotopy φ hC tC hdist
  · rw [hQ, hQ']
    exact ⟨fun _ hx => hx, fun x hx => H.ge_map hx⟩
  · let S : Set (C.obj _⦋0⦌) :=
      {x | ∃ (i : ι) (k : ℕ), Nonempty (hoObj x ≅ (G i)⟦((k : ℤ) + 1)⟧)}
    have hS : ∀ x ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := fun x ⟨i, k, ⟨e⟩⟩ =>
      hK x (K.prop_of_iso e.symm (K.le_shift _ _ (H.mem i)))
    have hGe : Q = {y | ∀ x ∈ S, Subsingleton (hoObj x ⟶ hoObj y)} := by
      rw [hQ]
      ext y
      refine ⟨fun hy x ⟨i, k, ⟨e⟩⟩ => ?_, fun hy i k f => ?_⟩
      · have h₁ : tC.IsLE (hoObj x) (-1) := ⟨(tC.le (-1)).prop_of_iso e.symm
          (tC.le_monotone (by omega : (0 : ℤ) - ((k : ℤ) + 1) ≤ -1) _
            (tC.le_shift 0 ((k : ℤ) + 1) (0 - ((k : ℤ) + 1)) (by omega) _
              ((H.le_iff (G i) 0).2 (H.le_zero i))))⟩
        exact ⟨fun f g => (tC.zero_of_isLE_of_isGE f (-1) 0 (by omega) h₁ ⟨hy⟩).trans
          (tC.zero_of_isLE_of_isGE g (-1) 0 (by omega) h₁ ⟨hy⟩).symm⟩
      · refine (shiftFunctor _ (1 : ℤ)).map_injective ?_
        rw [Functor.map_zero]
        let e := (shiftFunctorAdd' _ (k : ℤ) 1 ((k : ℤ) + 1) rfl).app (G i)
        let e' := (shiftFunctorCompIsoId _ ((0 : ℤ) - 1) 1 (by omega)).app (hoObj y)
        have h₀ : e.hom ≫ (shiftFunctor _ (1 : ℤ)).map f ≫ e'.hom = 0 :=
          @Subsingleton.elim _ (hy ((G i)⟦((k : ℤ) + 1)⟧).as.as ⟨i, k, ⟨Iso.refl _⟩⟩) _ _
        rwa [← cancel_epi e.hom, ← cancel_mono e'.hom, comp_zero, zero_comp, Category.assoc]
    rw [hGe]
    exact isClosedUnderFilteredColimits_of_compact S hS
  · rw [hQ, hQ', coconnectiveUpTo_neg_ge_eq φ hC tC n, coconnectiveUpTo_neg_ge_eq ψ hD t n]
    refine adj.exists_isEquivalence_restrict _ _ (fun x hx => H.ge_map hx)
      (fun y hy => H.ge_obj adjh hy) (fun x hx => ?_) (fun y hy => ?_)
    · exact isInvertibleEdge_of_edge_eq
        (f := TwoCells.componentEdge (f := 𝟙 C) (g := F ≫ R) adj.unit adj.ι₀_unit adj.ι₁_unit x)
        rfl ((isInvertibleEdge_iff_isIso_class _).2 (H.isIso_unit_app adjh hx))
    · exact isInvertibleEdge_of_edge_eq
        (f := TwoCells.componentEdge (f := R ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit
          adj.ι₁_counit y)
        rfl ((isInvertibleEdge_iff_isIso_class _).2 (H.isIso_counit_app adjh hy))

/-- The functor is an equivalence when the images of the generators are compact and detect zero
objects. -/
theorem isEquivalence_of_isCoherentPart
    (hcC : SSet.IsCocomplete.{w} C.obj) (hcD : SSet.IsCocomplete.{w} D.obj) (F : C ⟶ D)
    (hF : SSet.PreservesSmallColimits.{w} F.hom)
    [(hoFunctor.map F.hom).toFunctor.CommShift ℤ]
    [(hoFunctor.map F.hom).toFunctor.IsTriangulated]
    {ι : Type w} {G : ι → (hoFunctor.obj C.obj)} {K : ObjectProperty (hoFunctor.obj C.obj)}
    [K.IsTriangulated] [K.IsClosedUnderIsomorphisms] {t : TStructure (hoFunctor.obj D.obj)}
    {β : Type*} {h : β → (hoFunctor.obj D.obj) ⥤ AddCommGrpCat.{v}}
    (H : IsCoherentPart.{w} G K (hoFunctor.map F.hom).toFunctor t h)
    (hc : ∀ i, SSet.IsCardinalCompact.{w} Cardinal.aleph0
      ((hoFunctor.map F.hom).toFunctor.obj (G i)).as.as)
    (hdetect : ∀ Y, (∀ (i : ι) (n : ℤ)
      (f : (hoFunctor.map F.hom).toFunctor.obj ((G i)⟦n⟧) ⟶ Y), f = 0) → IsZero Y) :
    IsEquivalence F.hom := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have hF' := (preservesSmallColimits_iff F.hom).1 hF
  have : ∀ J : Type w,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F.hom).toFunctor :=
    DiscreteDiagram.preservesCoproducts F.hom hcC fun S _ =>
      hF' _ fun _ => small_map (β := S) (Equiv.refl _)
  have : (hoFunctor.map F.hom).toFunctor.IsLeftAdjoint :=
    isLeftAdjoint_of_compact_generators G (fun i => H.compact _ (H.mem i)) H.detect
  have hc' : ∀ i, CompactThick.factorsFiniteSums.{w} (hoFunctor.obj D.obj)
      ((hoFunctor.map F.hom).toFunctor.obj (G i)) := fun i =>
    @StableGeneration.factorsFiniteSums_of_isCardinalCompact D.obj _ _
      (inferInstanceAs (Preadditive (hoFunctor.obj D.obj)))
      (inferInstanceAs (HasZeroObject (hoFunctor.obj D.obj))) hcD _ (hc i)
  exact isEquivalence_of_homotopyCategory F
    (fun n => hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance)
    (fun n => hF' _ fun _ => inferInstance)
    (H.isEquivalence_of_compact (Adjunction.ofIsLeftAdjoint _) hc' hdetect)

/-- If the functor is an equivalence, every compact object of its target is the image of an
object of `K`. -/
theorem exists_iso_of_isEquivalence
    (hcC : SSet.IsCocomplete.{w} C.obj) (hcD : SSet.IsCocomplete.{w} D.obj) (F : C ⟶ D)
    (hF : SSet.PreservesSmallColimits.{w} F.hom)
    [(hoFunctor.map F.hom).toFunctor.CommShift ℤ]
    [(hoFunctor.map F.hom).toFunctor.IsTriangulated]
    {ι : Type w} {G : ι → (hoFunctor.obj C.obj)} {K : ObjectProperty (hoFunctor.obj C.obj)}
    [K.IsTriangulated] [K.IsClosedUnderIsomorphisms] {t : TStructure (hoFunctor.obj D.obj)}
    {β : Type*} {h : β → (hoFunctor.obj D.obj) ⥤ AddCommGrpCat.{v}} [∀ j, (h j).IsHomological]
    (H : IsCoherentPart.{w} G K (hoFunctor.map F.hom).toFunctor t h)
    (hret : ∀ {X Y}, Retract X Y → K Y →
      ∃ X', K X' ∧ Nonempty ((hoFunctor.map F.hom).toFunctor.obj X' ≅
        (hoFunctor.map F.hom).toFunctor.obj X))
    (he : IsEquivalence F.hom) {y : D.obj _⦋0⦌}
    (hy : SSet.IsCardinalCompact.{w} Cardinal.aleph0 y) :
    ∃ x, K (hoObj x) ∧ Nonempty (hoObj (F.hom.app (op ⦋0⦌) x) ≅ hoObj y) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have hF' := (preservesSmallColimits_iff F.hom).1 hF
  have : ∀ J : Type w,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F.hom).toFunctor :=
    DiscreteDiagram.preservesCoproducts F.hom hcC fun S _ =>
      hF' _ fun _ => small_map (β := S) (Equiv.refl _)
  have := isEquivalence_hoFunctor_map he
  have hy' := @StableGeneration.factorsFiniteSums_of_isCardinalCompact D.obj _ _
    (inferInstanceAs (Preadditive (hoFunctor.obj D.obj)))
    (inferInstanceAs (HasZeroObject (hoFunctor.obj D.obj))) hcD _ hy
  obtain ⟨X, hX, e⟩ := H.exists_iso_of_compact
    (hoFunctor.map F.hom).toFunctor.asEquivalence.toAdjunction hret (Y := hoObj y) hy'
  exact ⟨X.as.as, hX, e⟩

end InfinityCat

end
