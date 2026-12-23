import Canon.Lemmas.FurtherTheory.ProductTensor.BarMap
import Canon.Lemmas.FurtherTheory.ProductTensor.InvertibleEnds

/-!
# Splittings of bar constructions

If a right module splits over `A` into pieces, so does its bar construction with a left module.

## Main results

* `FurtherTheory.barSplitting`: the splitting of the bar construction.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.DiscreteDiagram FurtherTheory.DiscreteDiagram

noncomputable section

namespace FurtherTheory.Splitting

variable {J : Type u} {X S : SSet.{u}} {Y : J → SSet.{u}} {q : X ⟶ S} {q' : ∀ j, Y j ⟶ S}

/-- The splitting of a fibre given by one over the base. -/
def fibre (s : Splitting X Y) (hproj : ∀ j, s.proj j ≫ q' j = q) (hincl : ∀ j, s.incl j ≫ q = q' j)
    (hcyl : ∀ j, s.cyl j ≫ q = fst X Δ[1] ≫ q) (b : S _⦋0⦌) :
    Splitting (InfinityCat.fibre q b : SSet.{u}) fun j => InfinityCat.fibre (q' j) b where
  proj j := fibreMap (s.proj j) (hproj j) b
  incl j := fibreMap (s.incl j) (hincl j) b
  cyl j := Subcomplex.lift ((InfinityCat.fibre q b).ι ▷ Δ[1] ≫ s.cyl j) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hcyl, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  ι₀_cyl j := (cancel_mono (InfinityCat.fibre q b).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, s.ι₀_cyl]
    rfl)
  ι₁_cyl j := (cancel_mono (InfinityCat.fibre q b).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, s.ι₁_cyl, Category.comp_id,
      Category.id_comp])

end FurtherTheory.Splitting

namespace FurtherTheory

variable {J : Type u} {A M N E : SSet.{u}} {Y : J → SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {r' : ∀ j, Y j ⟶ A}

/-- The splitting of a bar construction given by one of the right module over `A`. -/
def barSplitting (l : N ⟶ A) (s : Splitting M Y) (hproj : ∀ j, s.proj j ≫ r' j = r)
    (hincl : ∀ j, s.incl j ≫ r = r' j) (hcyl : ∀ j, s.cyl j ≫ r = fst M Δ[1] ≫ r) :
    Splitting (pullback r l) fun j => pullback (r' j) l where
  proj j := moduleBarMap l (hproj j)
  incl j := moduleBarMap l (hincl j)
  cyl j := pullback.lift (pullback.fst r l ▷ Δ[1] ≫ s.cyl j) (fst _ _ ≫ pullback.snd r l) (by
    rw [Category.assoc, hcyl, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  ι₀_cyl j := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, s.ι₀_cyl, Category.assoc,
        moduleBarMap_fst, reassoc_of% moduleBarMap_fst]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.assoc, moduleBarMap_snd,
        moduleBarMap_snd]
  ι₁_cyl j := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, s.ι₁_cyl, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.id_comp]

/-- **Balanced functors are additive.**  A balanced functor on the bar construction of a module
that splits by linear functors is the sum of its restrictions to the pieces, if each object of the
underlying infinity-category of the module is the sum of its pieces. -/
theorem isAdditive_barSplitting [Quasicategory E] [Small.{w} J]
    (hr : IsCoCartesianFibration (r ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hr' : ∀ j, IsCoCartesianFibration (r' j ≫ p))
    (hrc' : ∀ j e, IsCoCartesianEdge (r' j ≫ p) e → IsCoCartesianEdge p ((r' j).app _ e))
    {l : N ⟶ A} (hl : IsLeftTensored p l) {s : Splitting M Y}
    (hproj : ∀ j, IsLinearFunctor p r (r' j) (s.proj j))
    (hincl : ∀ j, IsLinearFunctor p (r' j) r (s.incl j))
    (hcyl : ∀ j, s.cyl j ≫ r = fst M Δ[1] ≫ r)
    (hs : (s.fibre (q := r ≫ p) (q' := fun j => r' j ≫ p)
      (fun j => by rw [← Category.assoc, (hproj j).1])
      (fun j => by rw [← Category.assoc, (hincl j).1])
      (fun j => by rw [← Category.assoc, hcyl, Category.assoc]) (NDelta.pt fun _ => ⦋0⦌)).IsAdditive
        (𝟙 _)) {G : pullback r l ⟶ E} (hG : IsBalancedCocontinuous.{w} p r l G) :
    (barSplitting l s (fun j => (hproj j).1) (fun j => (hincl j).1) hcyl).IsAdditive G := by
  intro x
  have hb := (StableRelativeTensor.isCoCartesianFibration_and_components
    hl.isDeltaMonoidal.isCoCartesianFibration hr hl.isCoCartesianFibration hrc
    hl.isCoCartesianEdge_map hl.isIsofibration).1
  obtain ⟨hi, H, hH, hGH⟩ := hG
  let φ := barToBase p r l
  let o : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  obtain ⟨y, e, he⟩ := exists_isCoCartesianEdge_zero hb x
  refine ((barSplitting l s (fun j => (hproj j).1) (fun j => (hincl j).1)
    hcyl).isColimitCocone_iff_of_edge (e := e)
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ e.edge)) rfl (hi _ he)) fun j => ?_).2 ?_
  · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ _)) rfl (hi _
      (isCoCartesianEdge_moduleBarMap (hr' j) (hrc' j) hl (hincl j)
        (isCoCartesianEdge_moduleBarMap hr hrc hl (hproj j) he)))
  · let t := (barSplitting l s (fun j => (hproj j).1) (fun j => (hincl j).1) hcyl).fibre
      (q := φ) (q' := fun j => barToBase p (r' j) l) (fun j => moduleBarMap_toBase (hproj j).1)
      (fun j => moduleBarMap_toBase (hincl j).1) (fun j => by
        change pullback.lift _ _ _ ≫ pullback.fst r l ≫ r ≫ p = fst _ _ ≫ pullback.fst r l ≫ r ≫ p
        rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% hcyl j,
          whiskerRight_fst_assoc]) o
    have key := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hGH (t.ι₁_cocone y)).2 ?_
    · exact key
    let u := s.fibre (q := r ≫ p) (q' := fun j => r' j ≫ p)
      (fun j => by rw [← Category.assoc, (hproj j).1])
      (fun j => by rw [← Category.assoc, (hincl j).1])
      (fun j => by rw [← Category.assoc, hcyl, Category.assoc]) o
    let z := (barEnds p r l).app _ y
    have e₁ : t.cocone y ≫ barEnds p r l = u.cocone z.1 ≫ lift (𝟙 _) (SSet.const z.2) := by
      change mapFamily (fun j => (lift (SSet.const y) (𝟙 _) ≫ t.cyl j) ≫ barEnds p r l) =
        mapFamily fun j =>
          (lift (SSet.const z.1) (𝟙 _) ≫ u.cyl j) ≫ lift (𝟙 _) (SSet.const z.2)
      refine congrArg mapFamily (funext fun j => CartesianMonoidalCategory.hom_ext _ _
        ((cancel_mono (fibre (r ≫ p) o).ι).1 ?_) ((cancel_mono (fibre (l ≫ p) o).ι).1 ?_))
      · change lift (SSet.const y.1) (𝟙 _) ≫ pullback.lift _ _ _ ≫ pullback.fst r l =
          lift (SSet.const ((pullback.fst r l).app _ y.1)) (𝟙 _) ≫ s.cyl j
        rw [pullback.lift_fst, lift_whiskerRight_assoc, const_comp]
      · change lift (SSet.const y.1) (𝟙 _) ≫ pullback.lift _ _ _ ≫ pullback.snd r l =
          SSet.const ((pullback.snd r l).app _ y.1)
        rw [pullback.lift_snd, lift_fst_assoc, const_comp]
    have := hr.1
    have := InfinityCat.quasicategory_fibre (r ≫ p) o
    have key := (preservesSmallColimits_iff _).1 (hH.1 z.2) (sset J) (fun _ => ‹_›)
      _ _ (hs z.1)
    rw [← Category.assoc, e₁, Category.assoc]
    rw [Category.comp_id] at key
    convert key using 1
    exact congrArg (H.app _) (Prod.ext rfl (SSet.const_app_vertex z.2 z.1).symm)

end FurtherTheory
