import Canon.Lemmas.ComplementaryLemmas.RanSpace.ColimitOverTerminal
import Canon.Lemmas.FurtherTheory.Yoneda.PointedFibreMappingSpace
import Canon.Lemmas.InfinityCat.CoherentCoproductCocone
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Shapes
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.FurtherNotions.PrestackProduct.Pointwise
import Canon.Lemmas.Quasicategory.ShapeIso

/-!
# Colimit cocones and mapping spaces of diagrams

Let `i : K ⟶ L` be a map of simplicial sets whose target contracts onto a vertex `t`, as a cone
contracts onto its tip. A diagram `a` on `L` in an infinity-category is then a cocone with cone
point `a(t)` on its restriction to `K`. It is a colimit cocone exactly when restriction along `i`
is an equivalence from the transformations of `a` to the constant diagrams to those of the
restriction of `a`.

## Main results

* `InfinityCat.DiagramMaps.isIso_toFibre`: the transformations from a diagram to a constant one are
  the cocones with that cone point.
* `InfinityCat.DiagramMaps.isColimitCocone_iff_forall_isWeakEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.DiagramMaps

variable {K L C Z : SSet.{u}}

section Transformations

/-- A family of edges between diagrams, as a family of cylinders. -/
noncomputable def cylinder (φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C) : (L ⊗ Z) ⊗ Δ[1] ⟶ C :=
  (α_ L Z Δ[1]).hom ≫ MonoidalClosed.uncurry φ

/-- The end of the cylinders over a vertex of the interval at which the edges are constant. -/
theorem end_cylinder (φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C) {a : ((ihom L).obj C) _⦋0⦌}
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) (h : lift (𝟙 Z) (SSet.const v) ≫ φ = SSet.const a) :
    lift (𝟙 (L ⊗ Z)) (SSet.const v) ≫ cylinder φ = fst L Z ≫ SSet.homOfVertex a := by
  rw [← uncurry_const_homOfVertex, ← h, MonoidalClosed.uncurry_natural_left, cylinder,
    ← Category.assoc]
  congr 1

/-- The cylinders are natural in the parameters. -/
theorem cylinder_comp {Z' : SSet.{u}} (χ : Z' ⟶ Z) (φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C) :
    cylinder (χ ▷ Δ[1] ≫ φ) = (L ◁ χ) ▷ Δ[1] ≫ cylinder φ := by
  rw [cylinder, MonoidalClosed.uncurry_natural_left, cylinder, ← Category.assoc, ← Category.assoc]
  congr 1

/-- A family of edges is determined by its cylinders. -/
theorem cylinder_injective : Function.Injective (cylinder (Z := Z) (L := L) (C := C)) :=
  fun _ _ h => MonoidalClosed.uncurry_injective ((cancel_epi _).1 h)

/-- Restriction of the diagrams is restriction of the cylinders. -/
theorem cylinder_comp_pre (i : K ⟶ L) (φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C) :
    cylinder (φ ≫ (MonoidalClosed.pre i).app C) = (i ▷ Z) ▷ Δ[1] ≫ cylinder φ := by
  rw [cylinder, MonoidalClosed.uncurry_pre_app, cylinder, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Every family of cylinders comes from a family of edges between diagrams. -/
theorem exists_cylinder_eq (G : (L ⊗ Z) ⊗ Δ[1] ⟶ C) :
    ∃ φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C, cylinder φ = G :=
  ⟨MonoidalClosed.curry ((α_ L Z Δ[1]).inv ≫ G), by
    rw [cylinder, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]⟩

/-- The edges are constant over a vertex of the interval when their cylinders are. -/
theorem eq_const_of_cylinder (φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C) {a : ((ihom L).obj C) _⦋0⦌}
    (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (h : lift (𝟙 (L ⊗ Z)) (SSet.const v) ≫ cylinder φ = fst L Z ≫ SSet.homOfVertex a) :
    lift (𝟙 Z) (SSet.const v) ≫ φ = SSet.const a := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [uncurry_const_homOfVertex, ← h, MonoidalClosed.uncurry_natural_left, cylinder,
    ← Category.assoc]
  congr 1

variable {a b : ((ihom L).obj C) _⦋0⦌} {q : C _⦋0⦌}

/-- The cylinders of a family of edges that start at `a` start at `a`. -/
theorem ι₀_cylinder {φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C} (h : ι₀ ≫ φ = SSet.const a) :
    ι₀ ≫ cylinder φ = fst L Z ≫ SSet.homOfVertex a :=
  end_cylinder φ _ h

/-- The cylinders of a family of edges that end at a constant diagram end at its value. -/
theorem ι₁_cylinder {φ : Z ⊗ Δ[1] ⟶ (ihom L).obj C} (h : ι₁ ≫ φ = SSet.const b)
    (hb : SSet.homOfVertex b = SSet.const q) :
    ι₁ ≫ cylinder φ = snd L Z ≫ SSet.const q :=
  (end_cylinder φ _ h).trans (by rw [hb, comp_const, comp_const])

/-- The transformations from a diagram to a constant one, in the slice under the diagram. -/
noncomputable def toSlice (a : ((ihom L).obj C) _⦋0⦌) (hb : SSet.homOfVertex b = SSet.const q) :
    SSet.mapSpace ((ihom L).obj C) a b ⟶ altSlice (SSet.homOfVertex a) :=
  altSlice.lift (cylinder (mapSpaceEval _ a b)) (SSet.const q)
    (ι₀_cylinder MapSpace.ι₀_eval) (ι₁_cylinder MapSpace.ι₁_eval hb)

/-- The cone point of a transformation to a constant diagram is its value. -/
theorem toSlice_forget (hb : SSet.homOfVertex b = SSet.const q) :
    toSlice a hb ≫ altSlice.forget _ = SSet.const q :=
  altSlice.lift_forget' _ _ _ _

/-- The transformations from a diagram to a constant one are the cocones with that vertex. -/
noncomputable def toFibre (a : ((ihom L).obj C) _⦋0⦌) (hb : SSet.homOfVertex b = SSet.const q) :
    SSet.mapSpace ((ihom L).obj C) a b ⟶ fibre (altSlice.forget (SSet.homOfVertex a)) q :=
  Subcomplex.lift (toSlice a hb) (range_le_fibre _ _ _ (toSlice_forget hb))

/-- A transformation to a constant diagram is the cocone that it gives in the slice. -/
theorem toFibre_ι (hb : SSet.homOfVertex b = SSet.const q) :
    toFibre a hb ≫ (fibre _ q).ι = toSlice a hb :=
  Subcomplex.lift_ι _ _

/-- The cocones with cone point `q` are the transformations to the constant diagram at `q`. -/
instance isIso_toFibre (hb : SSet.homOfVertex b = SSet.const q) : IsIso (toFibre a hb) := by
  let F := fibre (altSlice.forget (SSet.homOfVertex a)) q
  obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq F.ι
  obtain rfl : v = SSet.const q := by
    rw [← altSlice.lift_forget' G v h₀ h₁, hG]
    exact fibre_ι_comp _ _
  obtain ⟨φ, rfl⟩ := exists_cylinder_eq G
  have h₁' : ι₁ ≫ cylinder φ = fst _ _ ≫ SSet.homOfVertex b := by
    rw [h₁, hb, comp_const, comp_const]
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq φ (eq_const_of_cylinder _ _ h₀)
    (eq_const_of_cylinder _ _ h₁')
  have key : θ ≫ toFibre a hb = 𝟙 _ := by
    rw [← cancel_mono F.ι, Category.assoc, toFibre_ι, toSlice, altSlice.comp_lift, Category.id_comp]
    refine Eq.trans ?_ hG
    congr 1
    rw [← cylinder_comp, ← hθ, MapSpace.family]
  refine ⟨θ, FurtherTheory.mapSpace_eq_of_family_eq (cylinder_injective ?_), key⟩
  rw [MapSpace.family_comp, hθ, MapSpace.family_id, cylinder_comp]
  have e : toFibre a hb ≫ altSlice.lift (cylinder φ) (SSet.const q) h₀ h₁ = toSlice a hb := by
    rw [hG, toFibre_ι]
  rw [altSlice.comp_lift] at e
  exact (altSlice.eq_of_lift_eq e).1

end Transformations

section Restriction

variable {a b : ((ihom L).obj C) _⦋0⦌} {q : C _⦋0⦌}

/-- Restriction of the transformations is restriction of their cocones. -/
theorem toSlice_restrictTo (i : K ⟶ L) (hb : SSet.homOfVertex b = SSet.const q) :
    toSlice a hb ≫ altSlice.restrictTo i (homOfVertex_pre_app_vertex i a).symm =
      mapSpaceMap ((MonoidalClosed.pre i).app C) a b ≫
        toSlice _ (by rw [homOfVertex_pre_app_vertex, hb, comp_const]) := by
  rw [toSlice, toSlice, altSlice.lift_restrictTo, altSlice.comp_lift]
  congr 1
  rw [← cylinder_comp, whiskerRight_mapSpaceMap_comp_eval, cylinder_comp_pre]

/-- Restriction of the transformations is restriction of the cocones with the same cone point. -/
theorem toFibre_fibreMap (i : K ⟶ L) (hb : SSet.homOfVertex b = SSet.const q) :
    toFibre a hb ≫ fibreMap (altSlice.restrictTo i (homOfVertex_pre_app_vertex i a).symm)
        (altSlice.restrictTo_forget _ _) q =
      mapSpaceMap ((MonoidalClosed.pre i).app C) a b ≫
        toFibre _ (by rw [homOfVertex_pre_app_vertex, hb, comp_const]) := by
  rw [← cancel_mono (fibre _ q).ι, Category.assoc, Category.assoc, toFibre_ι, ← toSlice_restrictTo,
    ← toFibre_ι, Category.assoc]
  rfl

end Restriction

section Criterion

variable [Quasicategory C]

/-- **Colimit cocones are seen by mapping spaces of diagrams.** Let `κ` contract `L` onto its vertex
`t`. A diagram `a` on `L` is a colimit cocone on its restriction along `i : K ⟶ L` exactly when, for
every object `q`, restriction along `i` is a weak equivalence from the transformations of `a` to the
constant diagram at `q` to those of its restriction. -/
theorem isColimitCocone_iff_forall_isWeakEquivalence (i : K ⟶ L) {t : L _⦋0⦌} {κ : L ⊗ Δ[1] ⟶ L}
    (κ₀ : ι₀ ≫ κ = 𝟙 L) (κ₁ : ι₁ ≫ κ = SSet.const t)
    (κt : (SSet.yonedaEquiv.symm t : Δ[0] ⟶ L) ▷ Δ[1] ≫ κ = SSet.const t)
    (a : ((ihom L).obj C) _⦋0⦌) :
    IsColimitCocone (i ▷ Δ[1] ≫ κ ≫ SSet.homOfVertex a) ((SSet.homOfVertex a).app _ t) ↔
      ∀ q : C _⦋0⦌, HigherCat.IsWeakEquivalence
        (mapSpaceMap ((MonoidalClosed.pre i).app C) a (diagramVertex (SSet.const q))) := by
  have ha := homOfVertex_pre_app_vertex i a
  let r := altSlice.restrictTo i ha.symm
  have h₀ : ι₀ ≫ κ ≫ SSet.homOfVertex a = SSet.homOfVertex a := by
    rw [← Category.assoc, κ₀, Category.id_comp]
  have h₁ : ι₁ ≫ κ ≫ SSet.homOfVertex a = SSet.const ((SSet.homOfVertex a).app _ t) := by
    rw [← Category.assoc, κ₁, const_comp]
  have hv := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ h₀ h₁).1
    (ComplementaryLemmas.RestrictionFamily.isColimitCocone_comp_of_contraction κ₀ κ₁ κt _)
  have hr := altSlice.restrictTo_app_coconeVertexOf i ha.symm _ _ h₀ h₁
  have hL := altSlice.leftFibrations_forget (SSet.homOfVertex a)
  have hK := altSlice.leftFibrations_forget
    (SSet.homOfVertex (((MonoidalClosed.pre i).app C).app _ a))
  have hrf := altSlice.restrictTo_forget i ha.symm
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := SSet.homOfVertex
    (((MonoidalClosed.pre i).app C).app _ a)) _ _
    (by rw [ι₀_comp_assoc, h₀, ha]) (by rw [ι₁_comp_assoc, h₁, comp_const]), ← hr]
  refine Iff.trans
    ⟨fun h => SSet.leftFibrations.isEquivalence_of_isStronglyInitial hL hK r hrf hv h,
      fun h => h.isStronglyInitial_app hv⟩ ?_
  refine (FurtherNotions.isEquivalence_iff_forall_fibreMap hL hK hrf).trans (forall_congr' fun q => ?_)
  have hb : SSet.homOfVertex (diagramVertex (SSet.const q : L ⟶ C)) = SSet.const q :=
    homOfVertex_diagramVertex_eq _
  have hb' : SSet.homOfVertex (((MonoidalClosed.pre i).app C).app _
      (diagramVertex (SSet.const q : L ⟶ C))) = SSet.const q := by
    rw [homOfVertex_pre_app_vertex, hb, comp_const]
  have e := toFibre_fibreMap (a := a) i hb
  have := underObjects.kanComplex_mapSpace a (diagramVertex (SSet.const q : L ⟶ C))
  have := underObjects.kanComplex_mapSpace (((MonoidalClosed.pre i).app C).app _ a)
    (((MonoidalClosed.pre i).app C).app _ (diagramVertex (SSet.const q : L ⟶ C)))
  rw [← SSet.isEquivalence_iff_isWeakEquivalence]
  constructor
  · intro h
    have h' := h.iso_comp_iso (asIso (toFibre a hb)) (asIso (toFibre _ hb')).symm
    rwa [asIso_hom, ← Category.assoc, e, Category.assoc, Iso.symm_hom, asIso_inv,
      IsIso.hom_inv_id, Category.comp_id] at h'
  · intro h
    have h' := h.iso_comp_iso (asIso (toFibre a hb)).symm (asIso (toFibre _ hb'))
    rwa [asIso_hom, ← e, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc] at h'

end Criterion

end InfinityCat.DiagramMaps
