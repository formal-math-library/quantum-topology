import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.PushforwardArrows

/-!
# Conditions on composites along a base change

The conditions on composites at initial points of the commas of a structure map only look at the
composite, and commas pull back along left fibrations by trivial fibrations.  So they hold for
the base change of a structure map along a left fibration, for instance for the product of a map
of affines with a prestack.

## Main results

* `LanglandsSpectral.StructureArrows.trivialFibrations_underMap`: commas of a base change.
* `LanglandsSpectral.StructureArrows.exists_hasCartesianComposites_baseChange`.
* `LanglandsSpectral.StructureArrows.isWeakEquivalence_postcomp_of_underObjects`: the equivalence
  with the condition read on commas.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E D K K' T T' : SSet.{u}} {p : E ⟶ D} {s : D ⟶ E} {v : K ⟶ D} {C : K ⟶ E}
  {h : T ⟶ K} {h' : T' ⟶ K'} {f : K' ⟶ K} {g : T' ⟶ T}

/-- The comma of a base change maps to the comma, arrow by arrow. -/
def underMap (w : g ≫ h = h' ≫ f) (y : K' _⦋0⦌) :
    underObjects h' y ⟶ underObjects h (f.app _ y) :=
  underObjects.mk (underObjects.base h' y ≫ g) (underObjects.homotopy (𝟙 _) ≫ f)
    (by rw [reassoc_of% (underObjects.homotopy_ends _).1, const_comp])
    (by rw [reassoc_of% (underObjects.homotopy_ends _).2, Category.id_comp, Category.assoc, w])

/-- The point of an image. -/
theorem comp_underMap_base (w : g ≫ h = h' ≫ f) {y : K' _⦋0⦌} {Z : SSet.{u}}
    (c : Z ⟶ underObjects h' y) :
    (c ≫ underMap w y) ≫ underObjects.base h _ = (c ≫ underObjects.base h' y) ≫ g := by
  rw [underMap, Category.assoc, underObjects.mk_base, Category.assoc]

/-- The arrows of an image. -/
theorem homotopy_comp_underMap (w : g ≫ h = h' ≫ f) {y : K' _⦋0⦌} {Z : SSet.{u}}
    (c : Z ⟶ underObjects h' y) :
    underObjects.homotopy (c ≫ underMap w y) = underObjects.homotopy c ≫ f := by
  rw [underMap, underObjects.homotopy_comp, underObjects.homotopy_mk, ← Category.assoc,
    ← underObjects.homotopy_comp, Category.comp_id]

/-- **Commas pull back along left fibrations.** -/
theorem trivialFibrations_underMap (hf : SSet.leftFibrations f) (sq : IsPullback g h' h f)
    (y : K' _⦋0⦌) : SSet.trivialFibrations (underMap sq.w y) := by
  intro A Z i hi
  have : Mono i := hi
  refine ⟨fun {c c'} w => ?_⟩
  have hA : underObjects.homotopy c ≫ f = i ▷ Δ[1] ≫ underObjects.homotopy c' := by
    rw [← homotopy_comp_underMap sq.w, w.w, underObjects.homotopy_comp]
  obtain ⟨L, hLf, hLi, hL₀⟩ := hf.exists_homotopy_lift i (underObjects.homotopy c')
    (underObjects.homotopy c) (SSet.const y) hA
    (by rw [const_comp, (underObjects.homotopy_ends _).1])
    (by rw [comp_const, (underObjects.homotopy_ends _).1])
  let x : Z ⟶ T' := sq.lift (c' ≫ underObjects.base h _) (ι₁ ≫ L)
    (by rw [Category.assoc ι₁, hLf, (underObjects.homotopy_ends c').2])
  refine ⟨⟨⟨underObjects.mk x L hL₀ (sq.lift_snd _ _ _).symm, underObjects.hom_ext ?_ ?_,
    underObjects.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, underObjects.mk_base]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc i, sq.lift_fst, ← Category.assoc i, ← w.w, comp_underMap_base]
    · rw [Category.assoc i, sq.lift_snd, ← ι₁_comp_assoc, hLi, (underObjects.homotopy_ends c).2]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, hLi]
  · rw [comp_underMap_base, underObjects.mk_base, sq.lift_fst]
  · rw [homotopy_comp_underMap, underObjects.homotopy_mk, hLf]

/-- The arrows of a point of the comma, read by a structure map. -/
theorem first_structureUnder {mC : T ⟶ sectionArrows p C (v ≫ s)}
    {hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h} {y : K _⦋0⦌}
    (c : (Δ[0] : SSet.{u}) ⟶ underObjects h y) :
    underObjects.homotopy ((c ≫ structureUnder mC hmC y) ≫ pullback.snd _ _) =
      underObjects.homotopy c := by
  rw [structureUnder, Category.assoc, pullback.lift_snd, underObjects.homotopy_comp,
    underObjects.toArrowsUnder, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
    Category.comp_id]

variable {mC : T ⟶ sectionArrows p C (v ≫ s)} {hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h}
  {mC' : T' ⟶ sectionArrows p (f ≫ C) ((f ≫ v) ≫ s)}
  {hmC' : mC' ≫ sectionArrows.proj p (f ≫ C) ((f ≫ v) ≫ s) = h'}

/-- A composite of a base change is a composite of the image. -/
theorem isComposite_underMap (w : g ≫ h = h' ≫ f)
    (harr : sectionArrows.arrow mC' = sectionArrows.arrow (g ≫ mC)) {y : K' _⦋0⦌}
    (c : (Δ[0] : SSet.{u}) ⟶ underObjects h' y) {π : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ E}
    (hπ : IsComposite (c ≫ structureUnder mC' hmC' y) π) :
    IsComposite ((c ≫ underMap w y) ≫ structureUnder mC hmC (f.app _ y)) π where
  d₂ := by
    rw [hπ.d₂, first, first, first_structureUnder, first_structureUnder, homotopy_comp_underMap,
      Category.assoc]
  d₀ := by
    rw [hπ.d₀, second, second]
    simp only [structureUnder, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc c, sectionArrows.arrow_comp, harr, ← sectionArrows.arrow_comp,
      ← Category.assoc (c ≫ underObjects.base h' y), ← comp_underMap_base w]
    simp only [Category.assoc]
  comp := by
    rw [hπ.comp, first_structureUnder, first_structureUnder, homotopy_comp_underMap]
    simp only [Category.assoc]

/-- **Cartesian composites pull back along left fibrations.** -/
theorem exists_hasCartesianComposites_baseChange (hf : SSet.leftFibrations f)
    (sq : IsPullback g h' h f) (harr : sectionArrows.arrow mC' = sectionArrows.arrow (g ≫ mC))
    (y : K' _⦋0⦌)
    (hy : ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects h (f.app _ y),
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasCartesianComposites (u ≫ structureUnder mC hmC (f.app _ y))) :
    ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects h' y, IsStronglyInitial (SSet.yonedaEquiv u) ∧
      HasCartesianComposites (u ≫ structureUnder mC' hmC' y) := by
  obtain ⟨u, hu, huc⟩ := hy
  obtain ⟨c, hc⟩ := exists_vertex_app_eq_of_rlp (trivialFibrations_underMap hf sq y)
    (SSet.yonedaEquiv u)
  obtain ⟨u', hu'⟩ : ∃ u' : (Δ[0] : SSet.{u}) ⟶ underObjects h' y, u' ≫ underMap sq.w y = u :=
    ⟨SSet.yonedaEquiv.symm c, SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hc])⟩
  refine ⟨u', IsStronglyInitial.of_trivialFibrations (trivialFibrations_underMap hf sq y) ?_,
    fun π hπ => ?_⟩
  · rwa [← SSet.yonedaEquiv_comp, hu']
  · exact huc π (hu' ▸ isComposite_underMap sq.w harr u' hπ)

/-- **The equivalence with the condition read on commas.** -/
theorem isWeakEquivalence_postcomp_of_underObjects [InnerFibration p] [Quasicategory D]
    (hs : s ≫ p = 𝟙 D) {B : K ⟶ E} (hB : B ≫ p = v) (hv : SSet.leftFibrations v)
    (hBc : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (B.app _ e)) {P : SSet.{u}} {z : P ⟶ K}
    (hz : SSet.leftFibrations z) (m : P ⟶ sectionArrows p B (v ≫ s))
    (hm : m ≫ sectionArrows.proj p B (v ≫ s) = z) {S : SSet.{u}} (j : S ⟶ K)
    (hy : ∀ t : S _⦋0⦌, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects z (j.app _ t),
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasInitialComposites (u ≫ structureUnder m hm (j.app _ t))) :
    HigherCat.IsWeakEquivalence (mapOver.postcomp j m hm) := by
  refine isWeakEquivalence_postcomp hs hB hv hBc hz m hm j fun t => ?_
  obtain ⟨u, hu, huc⟩ := hy t
  let φ : underObjects z (j.app _ t) ≅ pullback z (underObjects.base (𝟙 K) (j.app _ t)) :=
    (underObjects.isPullback_toArrowsUnder z (j.app _ t)).flip.isoPullback
  refine ⟨SSet.yonedaEquiv (u ≫ φ.hom), ?_, ?_⟩
  · rw [SSet.yonedaEquiv_comp]
    exact (isStronglyInitial_app_iff_of_isIso φ.hom _).2 hu
  · rw [Equiv.symm_apply_apply]
    convert huc using 1
    rw [Category.assoc]
    congr 1
    refine pullback.hom_ext ?_ ?_
    · simp only [φ, structureUnder, Category.assoc, pullback.lift_fst, pullback.map,
        IsPullback.isoPullback_hom_fst_assoc]
    · simp only [φ, structureUnder, Category.assoc, pullback.lift_snd, pullback.map,
        Category.comp_id, IsPullback.isoPullback_hom_snd]

end LanglandsSpectral.StructureArrows

end
