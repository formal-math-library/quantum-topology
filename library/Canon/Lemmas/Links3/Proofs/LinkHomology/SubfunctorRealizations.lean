import Canon.Bridge.Proofs.LinkHomology.Realization
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CellularMap
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso
import Canon.Published3.Burnside.RefinementRestriction

/-!
# Realisations of subfunctors and quotients on the cube

Some proofs work with the refinement of the span data of a functor on the cube that an official
spatial refinement gives. A downward closed family of subsets gives a subfunctor and a quotient of
the span data, with maps of the realisations
(`Canon.LinkHomology.RealizationCohomology.CellularMap.incl` and `CellularMap.proj`). Under based
homeomorphisms of the realisations these are the official inclusion and projection.

## Main results

* `Published3.Links.SubfunctorRealizations.realizationHomeomorph`,
  `Published3.Links.SubfunctorRealizations.subHomeomorph`,
  `Published3.Links.SubfunctorRealizations.quotHomeomorph`: the homeomorphisms of the realisations
  of the functor, the subfunctor and the quotient.
* `Published3.Links.SubfunctorRealizations.realizationInclusion_subHomeomorph`: the inclusions.
* `Published3.Links.SubfunctorRealizations.realizationProjection_realizationHomeomorph`: the
  projections.
-/

open CategoryTheory Burnside HomotopyCoherentDiagram
open Canon.LinkHomology (BurnsideCubeFunctor CubeVertex IsChainBetween SphereWedge)
open Canon.LinkHomology.RealizationCohomology (CellularMap)
open Published3.BurnsideFunctor

namespace Published3.Links.SubfunctorRealizations

variable {n k : ℕ}

section Congr

variable {F G : BurnsideCubeFunctor n} (r : Canon.LinkHomology.SpatialRefinement F k)
  (r' : Canon.LinkHomology.SpatialRefinement G k) (o : ∀ v, F.obj v ≃ G.obj v)
  (α : ∀ {u v : CubeVertex n} (h : v < u), F.hom u v h ≃ G.hom u v h)

/-- Bijections of the elements of two functors on the cube give homeomorphisms of the spaces of the
diagrams of two refinements. -/
noncomputable def spaceCongr :
    ∀ x : Canon.LinkHomology.CubePlus n, r.diagram.space x ≃ₜ r'.diagram.space x
  | some v => SphereWedge.congr (o v)
  | none => @Homeomorph.refl _ (r.diagram.topologicalSpace none)

/-- Bijections of the elements and of the spans of two functors on the cube that carry the boxes of
two refinements to one another give a homeomorphism of the realisations. -/
noncomputable def realizationCongr
    (hsrc : ∀ {u v : CubeVertex n} (h : v < u) (a : F.hom u v h), G.src (α h a) = o u (F.src a))
    (htgt : ∀ {u v : CubeVertex n} (h : v < u) (a : F.hom u v h), G.tgt (α h a) = o v (F.tgt a))
    (hbox : ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n} (hc : IsChainBetween u c w)
      (t : Fin m → unitInterval) (a : F.hom u w hc.1),
      (r'.boxes hc t).box (α hc.1 a) = (r.boxes hc t).box a) :
    r.Realization ≃ₜ r'.Realization :=
  Canon.LinkHomology.HomotopyCoherentDiagram.hocolimCongr (spaceCongr r r' o)
    (by rintro (- | v) <;> rfl) (by
      rintro (- | u) (- | w) m c hc t p
      · exact absurd hc.1 Canon.LinkHomology.CubePlus.not_lt_star
      · exact absurd hc.1 Canon.LinkHomology.CubePlus.not_lt_star
      · rfl
      · exact (SphereWedge.boxMap_congr (k := k) F.tgt G.tgt
          (r.boxes (Canon.LinkHomology.CubePlus.isChainBetween_toVertex hc) t)
          (r'.boxes (Canon.LinkHomology.CubePlus.isChainBetween_toVertex hc) t) (o u) (o w)
          (α _) (hsrc _) (htgt _) (hbox _ t) p).symm)

end Congr

variable {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (R : SpatialRefinement L k) {P : ∀ v : Cube n, Set (L.obj ⟨v⟩).carrier}

/-- **Realisations.** The homeomorphism of the realisations of an official spatial refinement and of
its refinement of the span data. -/
noncomputable def realizationHomeomorph :
    R.toCubeRefinement.Realization ≃ₜ R.realization.space.right :=
  have : ∀ v : Cube n, Finite (L.obj ⟨v⟩).carrier := fun v => (L.obj ⟨v⟩).finite
  have : T2Space R.realization.space.right := Hocolim.t2Space _ CubePlus.eq_of_hom
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective R.realizationMap
    ⟨R.injective_realizationMap, R.surjective_realizationMap⟩) R.continuous_realizationMap

/-- The boxes of the restriction of a refinement are boxes of the refinement. -/
theorem box_refinementRestriction (hP : IsIntervalClosed L P) {u w : CubeVertex n} {m : ℕ}
    {c : Fin m → CubeVertex n} (hc : IsChainBetween u c w) (t : Fin m → unitInterval)
    (a : ((restriction L P hP).map (cubeArrow hc.1.le).toLoc).carrier) :
    ((refinementRestriction R hP).toCubeRefinement.boxes hc t).box a =
      (R.toCubeRefinement.boxes hc t).box a.1 :=
  (congrArg (fun e => boxOfConfig e a) (restrictConfig_relabel (P ⟨u⟩) (P ⟨w⟩) _ _
    (restrict_castHom_val hP _) _)).symm

/-- The spans of the span data lead from downward closed subsets only into them. -/
theorem isStable (hP : IsDownwardClosed (elementsIn L P)) :
    (toCubeFunctor L).IsStable fun v => P ⟨v⟩ :=
  fun a ha => isDownwardClosed_elementsIn_iff.1 hP _ a ha

variable (hP : IsDownwardClosed (elementsIn L P))

/-- **Subfunctors.** The homeomorphism of the realisations of the two subfunctors on downward closed
subsets. -/
noncomputable def subHomeomorph : (R.toCubeRefinement.sub (isStable hP)).Realization ≃ₜ
    (refinementRestriction R hP.isIntervalClosed).realization.space.right :=
  (realizationCongr (R.toCubeRefinement.sub (isStable hP))
    (refinementRestriction R hP.isIntervalClosed).toCubeRefinement (fun _ => Equiv.refl _)
    (fun _ => Equiv.subtypeEquivRight fun _ => (and_iff_left_of_imp
      (isDownwardClosed_elementsIn_iff.1 hP _ _)).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)
    fun hc t _ => box_refinementRestriction R hP.isIntervalClosed hc t _).trans
    (realizationHomeomorph _)

/-- **Quotients.** The homeomorphism of the realisations of the two quotients by the subfunctor on
downward closed subsets. -/
noncomputable def quotHomeomorph : (R.toCubeRefinement.quot (isStable hP)).Realization ≃ₜ
    (refinementRestriction R hP.isIntervalClosed_compl).realization.space.right :=
  (realizationCongr (R.toCubeRefinement.quot (isStable hP))
    (refinementRestriction R hP.isIntervalClosed_compl).toCubeRefinement (fun _ => Equiv.refl _)
    (fun _ => Equiv.subtypeEquivRight fun _ =>
      (and_iff_right_of_imp fun ha h => ha (isDownwardClosed_elementsIn_iff.1 hP _ _ h)).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)
    fun hc t _ => box_refinementRestriction R hP.isIntervalClosed_compl hc t _).trans
    (realizationHomeomorph _)

/-- **Inclusions.** The inclusion of the realisation of a subfunctor in the proofs is the official
one. -/
theorem realizationInclusion_subHomeomorph
    (z : (R.toCubeRefinement.sub (isStable hP)).Realization) :
    realizationInclusion R hP (subHomeomorph R hP z) =
      realizationHomeomorph R ((CellularMap.incl (isStable hP) R.toCubeRefinement).map z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨⟨x, C⟩, t, a⟩ | ⟨⟩
    swap
    · rfl
    refine congrArg
      (Hocolim.mk (CubePlus.extend R.diagram) (SpatialRefinement.cellPath ⟨x, C⟩) _) ?_
    rcases x with - | v
    · rfl
    induction a using Quot.ind with
    | mk a => rcases a with ⟨x, p⟩ | ⟨⟩ <;> rfl

/-- **Projections.** The projection onto the realisation of the quotient by a subfunctor in the
proofs is the official one. -/
theorem realizationProjection_realizationHomeomorph (z : R.toCubeRefinement.Realization) :
    realizationProjection R hP (realizationHomeomorph R z) =
      quotHomeomorph R hP ((CellularMap.proj (isStable hP) R.toCubeRefinement).map z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨⟨x, C⟩, t, a⟩ | ⟨⟩
    swap
    · rfl
    refine congrArg (Hocolim.mk (CubePlus.extend (refinementRestriction R
      hP.isIntervalClosed_compl).diagram) (SpatialRefinement.cellPath ⟨x, C⟩) _) ?_
    rcases x with - | v
    · rfl
    induction a using Quot.ind with
    | mk a =>
      rcases a with ⟨x, p⟩ | ⟨⟩
      swap
      · rfl
      classical
      show wedgeCollapse (P ⟨v⟩)ᶜ (BoxMap.Wedge.mk x p) = BoxMap.Wedge.ofSphereWedge
        (SphereWedge.congr (Equiv.refl {x // x ∉ P ⟨v⟩})
          ((if h : x ∈ P ⟨v⟩ then none else some ⟨x, h⟩).elim SphereWedge.base
            fun y => SphereWedge.mk y p))
      by_cases hx : x ∈ P ⟨v⟩
      · rw [dif_pos hx]
        exact wedgeCollapse_mk_of_notMem (Q := (P ⟨v⟩)ᶜ) (fun h => h hx) p
      · rw [dif_neg hx]
        exact wedgeCollapse_mk_of_mem (Q := (P ⟨v⟩)ᶜ) hx p

end Published3.Links.SubfunctorRealizations
