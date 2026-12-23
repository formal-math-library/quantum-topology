import Canon.DerivedGeometry.MappingPrestack.Proofs.AnimatedDescent
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.Affine
import Canon.Lemmas.LanglandsSpectral.SL.KoszulCells
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraColimits
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ColimitRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.NilpotentParts
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TowerColimit

/-!
# Restriction to the part where one element becomes nilpotent is affine

Over a semifree algebra `R` the part where a cycle `f` of degree zero becomes nilpotent is the
colimit of the slices under the Koszul algebras of the powers of `f`, and restriction to each of
these slices into a corepresented left fibration is affine.  So restriction to the part is affine.
Dg algebras are animated algebras, so the same holds on the slices of animated algebras.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isAffineMorphism_precomp_koszulSliceMap`: to one stage.
* `LanglandsSpectral.isAffineMorphism_partInclusion_of_isStronglyInitial`: over dg algebras.
* `LanglandsSpectral.isAffineMorphism_partInclusion_nilArrows_animated`: over animated algebras.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SimplicialCategory CoherentNerve
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization DerivedGeometry
open CommDGAlgCat (zeroCycles toZeroHomology)
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

namespace LanglandsSpectral

/-- An affine left fibration over a base with a strongly initial vertex has one. -/
theorem exists_isStronglyInitial_of_isAffineMorphism {K : SSet.{u}} [Quasicategory K] {W : Over K}
    (hW : IsAffineMorphism W.hom) {x : K _⦋0⦌} (hx : IsStronglyInitial x) :
    ∃ w : W.left _⦋0⦌, IsStronglyInitial w := by
  have hid : leftFibrations (𝟙 K) := MorphismProperty.of_isIso leftHornInclusions.{u}.rlp (𝟙 K)
  obtain ⟨v, hv⟩ := hW.exists_isStronglyInitial_pullback hid hx
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (pullback.snd (𝟙 K) W.hom) v).2 hv⟩

section Transport

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- An element transported along an equality of vertices becomes nilpotent along the same
edges. -/
theorem isNilpotent_edgeMap_transport {s s' t t' : B _⦋0⦌} (h : s = s') (e : SSet.Edge s t)
    (e' : SSet.Edge s' t') (he : e.edge = e'.edge) (a : pointRing π (𝟙 B) s) :
    IsNilpotent ((edgeMap π e).hom a) ↔ IsNilpotent
      ((edgeMap π e').hom ((eqToHom (congrArg (pointRing π (𝟙 B)) h)).hom a)) := by
  subst h
  exact isNilpotent_edgeMap_congr π e e' he a

/-- Whether an element becomes nilpotent along two edges in turn depends only on them as
simplices. -/
theorem isNilpotent_edgeMap_comp_congr {s t t' v v' : B _⦋0⦌} (a : SSet.Edge s t)
    (b : SSet.Edge t v) (a' : SSet.Edge s t') (b' : SSet.Edge t' v') (ha : a.edge = a'.edge)
    (hb : b.edge = b'.edge) (r : pointRing π (𝟙 B) s) :
    IsNilpotent ((edgeMap π a ≫ edgeMap π b).hom r) ↔
      IsNilpotent ((edgeMap π a' ≫ edgeMap π b').hom r) := by
  obtain rfl : t = t' := a.tgt_eq.symm.trans ((congrArg (B.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : v = v' := b.tgt_eq.symm.trans ((congrArg (B.δ 0) hb).trans b'.tgt_eq)
  rw [SSet.Edge.ext ha, SSet.Edge.ext hb]

/-- A comparison natural along the chains of maps is natural along the maps of an edge. -/
theorem edgeMap_map_of_natural {A : SSet.{u + 1}} {p : A ⟶ nerve (CommAlgCat.{u} k)} {T : A ⟶ B}
    (θ : ∀ x, nerveEquiv (p.app _ x) ≅ nerveEquiv (π.app _ (T.app _ x))) {x y : A _⦋0⦌}
    (e : SSet.Edge x y)
    (h : nerve.homEquiv (e.map p) ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ π))) :
    edgeMap π (e.map T) = (θ x).inv ≫ edgeMap p e ≫ (θ y).hom :=
  ((Iso.inv_comp_eq _).2 h).symm

end Transport

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Every element of the algebra of a semifree algebra is the class of a cycle. -/
theorem surjective_cycleClassAt (R : (semifreeAlgebras k).Obj) :
    Function.Surjective (cycleClassAt R) := by
  have := isIso_constantsClass R
  intro a
  obtain ⟨b, hb⟩ := ((ConcreteCategory.isIso_iff_bijective
    (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm)).1 inferInstance).2 a
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨f, (congrArg
    (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm).hom hf).trans hb⟩

/-- The comparison with `π₀` of the animated algebra commutes with the maps along edges. -/
theorem edgeMap_map_toAnimated {s t : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge s t) :
    edgeMap (animatedAlgebras.piZero k) (e.map (toAnimated k)) =
      (toAnimatedPiZeroIso s).inv ≫ edgeMap (dgAlgebraPiZero k) e ≫
        (toAnimatedPiZeroIso t).hom :=
  edgeMap_map_of_natural (animatedAlgebras.piZero k) (p := dgAlgebraPiZero k)
    (T := toAnimated k) toAnimatedPiZeroIso e
    (naturalOnEdges_toAnimatedPiZeroIso e)

/-- Restriction to the slice under a stage of the Koszul tower is affine. -/
theorem isAffineMorphism_precomp_koszulSliceMap (R : (semifreeAlgebras k).Obj)
    (f : zeroCycles R.1) (n : ℕ) {W : Over (underSlice R)} (hW : leftFibrations W.hom)
    (hw : ∃ w : W.left _⦋0⦌, IsStronglyInitial w) :
    IsAffineMorphism (precomp (Over.homMk (U := Over.mk (koszulSliceMap R f n))
      (V := Over.mk (𝟙 (underSlice R))) (koszulSliceMap R f n) (Category.comp_id _)) W).left :=
  let ⟨_, _, he⟩ := isOddCell_koszulBase R f (op n)
  let ⟨_, hw⟩ := hw
  isAffineMorphism_precomp_oddCell he hW hw

/-- **Restriction to the nilpotence part of one cycle on the slice under an algebra.** -/
theorem isAffineMorphism_partInclusion_underSlice (R : (semifreeAlgebras k).Obj)
    (f : zeroCycles R.1) {P : Set ((underSlice R) _⦋0⦌)}
    (hP : ∀ {y} (e : SSet.Edge (sliceVertex (𝟙 R)) y)
      (e' : SSet.Edge (dgVertex R) ((altSlice.forget _ : underSlice R ⟶ DGAlgebra k).app _ y)),
      e'.edge = (altSlice.forget _ : underSlice R ⟶ DGAlgebra k).app _ e.edge →
        (y ∈ P ↔ IsNilpotent ((edgeMap (dgAlgebraPiZero k) e').hom (cycleClassAt R f))))
    {W : Over (underSlice R)} (hW : leftFibrations W.hom)
    (hw : ∃ w : W.left _⦋0⦌, IsStronglyInitial w) :
    IsAffineMorphism (precomp (partInclusion (fullSubcomplex _ P)) W).left := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have := quasicategory_dgAlgebra (k := k)
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra (k := k)
  have hv : leftFibrations (altSlice.forget _ : underSlice R ⟶ DGAlgebra k) :=
    altSlice.leftFibrations_forget _
  have : Quasicategory (underSlice R) := quasicategory_of_leftFibrations hv
  let c := colimit.cocone (koszulSlices R f)
  have hc : IsColimit c := colimit.isColimit _
  refine isAffineMorphism_partInclusion_of_isColimit hv
    (fun G _ _ p => exists_isStronglyInitial_slice_dgAlgebra k G p) hc _
    (rlp_monomorphisms_koszulSlices R f hP hc) hW fun n => ?_
  have e : c.ι.app n ≫ hc.desc (koszulSlicesCocone R f hP) ≫ (fullSubcomplex (underSlice R) P).ι =
      koszulSliceMap R f n :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ (fullSubcomplex (underSlice R) P).ι)
        (hc.fac (koszulSlicesCocone R f hP) n)).trans rfl)
  have key : ∀ {g : (koszulSlices R f).obj n ⟶ underSlice R}, g = koszulSliceMap R f n →
      IsAffineMorphism (precomp (Over.homMk (U := Over.mk g) (V := Over.mk (𝟙 (underSlice R))) g
        (Category.comp_id _)) W).left := fun h => by
    subst h
    exact isAffineMorphism_precomp_koszulSliceMap R f n hW hw
  exact key e

/-- **Restriction to a part cut out by one element is affine** over an affine, into affines. -/
theorem isAffineMorphism_partInclusion_of_isStronglyInitial {K : SSet.{u + 1}}
    {v : K ⟶ (DGAlgebra k : SSet.{u + 1})} (hv : leftFibrations v) {x : K _⦋0⦌}
    (hx : IsStronglyInitial x) (a : pointRing (dgAlgebraPiZero k) v x) {P : Set (K _⦋0⦌)}
    (hP : ∀ y z, SSet.Edge y z → y ∈ P → z ∈ P)
    (hPa : ∀ (y : K _⦋0⦌) (e : SSet.Edge x y),
      y ∈ P ↔ IsNilpotent ((pointMap (dgAlgebraPiZero k) v e).hom a))
    {W : Over K} (hW : leftFibrations W.hom) (hw : ∃ w : W.left _⦋0⦌, IsStronglyInitial w) :
    IsAffineMorphism (precomp (partInclusion (fullSubcomplex K P)) W).left := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have := quasicategory_dgAlgebra (k := k)
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra (k := k)
  have := quasicategory_of_leftFibrations hv
  obtain ⟨R, hR⟩ : ∃ R, v.app _ x = dgVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let v₀ : underSlice R ⟶ DGAlgebra k := altSlice.forget _
  have hv₀ : leftFibrations v₀ := altSlice.leftFibrations_forget _
  have : Quasicategory (underSlice R) := quasicategory_of_leftFibrations hv₀
  have hx₀ := isStronglyInitial_sliceVertex_id R
  obtain ⟨φ, hφ, hφx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hv v₀ hx₀ x
    (hR.trans (forget_sliceVertex (𝟙 R)).symm)
  have he : InfinityCat.IsEquivalence φ :=
    SSet.leftFibrations.isEquivalence_of_isStronglyInitial hv₀ hv φ hφ hx₀ (hφx.symm ▸ hx)
  obtain ⟨f, hf⟩ := surjective_cycleClassAt R
    ((eqToHom (congrArg (pointRing (dgAlgebraPiZero k) (𝟙 _)) hR)).hom a)
  refine isAffineMorphism_partInclusion_of_isEquivalence φ he hP hW ?_
  obtain ⟨w, hw⟩ := hw
  refine isAffineMorphism_partInclusion_underSlice R f (fun {y} e e' he' => ?_)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left φ W) hW)
    (exists_isStronglyInitial_pullback_of_isEquivalence he hW hw)
  let e₁ : SSet.Edge x (φ.app _ y) := SSet.Edge.mk (φ.app _ e.edge)
    ((e.map φ).src_eq.trans hφx) (e.map φ).tgt_eq
  refine (hPa _ e₁).trans ?_
  rw [hf]
  refine isNilpotent_edgeMap_transport (dgAlgebraPiZero k) hR (e₁.map v) e' ?_ a
  rw [he']
  exact congrArg (fun ψ : underSlice R ⟶ DGAlgebra k => ψ.app _ e.edge) hφ

/-- **Restriction to the arrows along which an element becomes nilpotent**, on the slices of
animated algebras, is affine into affine left fibrations. -/
theorem isAffineMorphism_partInclusion_nilArrows_animated (b : (animatedAlgebras k) _⦋0⦌)
    (a : pointRing (animatedAlgebras.piZero k) (𝟙 _) b) (W : Over (slice b))
    (hW : leftFibrations W.hom) (hWa : IsAffineMorphism W.hom) :
    IsAffineMorphism (precomp (partInclusion
      (fullSubcomplex _ (nilArrows (animatedAlgebras.piZero k) a))) W).left := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra (k := k)
  have := quasicategory_slice b
  have hT := isEquivalence_toAnimated k
  let π := animatedAlgebras.piZero k
  let p := pullback.snd (sliceEnd b) (toAnimated k)
  let F := pullback.fst (sliceEnd b) (toAnimated k)
  have hp : leftFibrations p :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd b)
  have := quasicategory_of_leftFibrations hp
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have hF : InfinityCat.IsEquivalence F := ((isCoCartesianFibration_of_leftFibrations
    (leftFibrations_sliceEnd b)).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback (sliceEnd b) (toAnimated k)) hT hG.symm).1
  obtain ⟨c, -, -, hc⟩ := exists_isStronglyInitial_slice π b
  obtain ⟨x, hx⟩ := exists_isStronglyInitial_pullback_of_isEquivalence hT
    (leftFibrations_sliceEnd b) hc
  obtain ⟨w, hw⟩ := exists_isStronglyInitial_of_isAffineMorphism hWa hc
  have cond : ∀ {m : SimplexCategoryᵒᵖ} (z : (pullback (sliceEnd b) (toAnimated k)).obj m),
      (sliceEnd b).app m (F.app m z) = (toAnimated k).app m (p.app m z) := fun z =>
    congrArg (fun g : pullback (sliceEnd b) (toAnimated k) ⟶ animatedAlgebras k => g.app _ z)
      pullback.condition
  let r : SSet.Edge b ((toAnimated k).app _ (p.app _ x)) :=
    SSet.Edge.mk (LeftLocalization.sliceEdge (F.app _ x)).edge
      (LeftLocalization.sliceEdge _).src_eq ((LeftLocalization.sliceEdge _).tgt_eq.trans (cond x))
  refine isAffineMorphism_partInclusion_of_isEquivalence F hF
    (fun _ _ e => mem_nilArrows_of_edge π e) hW ?_
  refine isAffineMorphism_partInclusion_of_isStronglyInitial hp hx
    ((toAnimatedPiZeroIso (p.app _ x)).inv.hom ((edgeMap π r).hom a))
    (fun y z e hy => mem_nilArrows_of_edge π (e.map F) hy) (fun y e => ?_)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left F W) hW)
    (exists_isStronglyInitial_pullback_of_isEquivalence hF hW hw)
  change IsNilpotent _ ↔ _
  rw [← edgeMap_sliceEdge_comp π (e.map F)]
  refine (isNilpotent_edgeMap_comp_congr π (LeftLocalization.sliceEdge (F.app _ x))
    ((e.map F).map (sliceEnd b)) r
    ((e.map p).map (toAnimated k)) rfl (cond e.edge) a).trans ?_
  rw [edgeMap_map_toAnimated (e.map p)]
  exact isNilpotent_hom_iff (toAnimatedPiZeroIso _).hom
    ((pointMap (dgAlgebraPiZero k) p e).hom _)

end LanglandsSpectral

end
