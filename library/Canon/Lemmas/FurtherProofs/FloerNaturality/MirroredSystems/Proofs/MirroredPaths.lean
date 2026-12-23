/-
The identifications of the complexes of all paths and diffeomorphisms that reverse the orientation.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateRegularity
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedHoms

/-!
# Mirrored diagrams

A diffeomorphism of surfaces that reverses the orientation carries a pointed diagram to one with the
two families of circles exchanged.  A path over a marked surface for the image has a conjugate over
the surface with the opposite complex structure, for the diagram, with the same discs.  So the
generators give isomorphisms of complexes, which commute with continuation maps and with the
identifications over different marked surfaces.

## Main definitions

* `FurtherProofs.FloerNaturality.mirrorDiagram`: the image of a diagram.
* `FurtherProofs.FloerNaturality.mirrorData`: data of the image, carried back.

## Main results

* `FurtherProofs.FloerNaturality.isPath_mirrorData_iff`: the paths of the two data.
* `FurtherProofs.FloerNaturality.pathIso_comp_mirror`,
  `FurtherProofs.FloerNaturality.transport_comp_mirror`: the isomorphisms are natural.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Diagram

variable (D : PointedDiagram) {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] (ρ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
  (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0)

/-- The conjugate surface, marked by a diffeomorphism that reverses the orientation. -/
def conjMarking {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (ρ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0) :
    MarkedSurface (ConjSurface S) where
  Carrier := S'
  map := (conjDiffeo S).symm.trans ρ
  isOrientationPreservingOn p _ := by
    have h1 := det_mfderiv_comp (g := ρ) (f := (conjDiffeo S).symm) (x := p)
      ((ρ.contMDiff _).mdifferentiableAt (by simp))
      (((conjDiffeo S).symm.contMDiff _).mdifferentiableAt (by simp))
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjDiffeo S).symm p : ℂ →L[ℝ] ℂ).det < 0 := by
      exact (congrArg ContinuousLinearMap.det ((hasMFDerivAt_ofConj p).mfderiv.trans
        (hasMFDerivAt_toConj (S := S) p).mfderiv.symm)).trans_lt (det_mfderiv_toConj _)
    exact (mul_pos_of_neg_of_neg (hρ _) h2).trans_eq h1.symm

/-- The image of a diagram under a diffeomorphism that reverses the orientation, with the two
families exchanged. -/
abbrev mirrorDiagram : PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := S'
  isOfType := D.isOfType.of_homeomorph ρ.toHomeomorph
  lower i := ρ ∘ D.upper i
  upper i := ρ ∘ D.lower i
  w := ρ ∘ D.w
  lower_isSmoothEmbedding i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph ρ (D.upper_isSmoothEmbedding i)
  upper_isSmoothEmbedding i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph ρ (D.lower_isSmoothEmbedding i)
  lower_disjoint i j hij := by
    simpa only [range_comp] using
      (disjoint_image_iff (f := ⇑ρ) ρ.injective).2 (D.upper_disjoint hij)
  upper_disjoint i j hij := by
    simpa only [range_comp] using
      (disjoint_image_iff (f := ⇑ρ) ρ.injective).2 (D.lower_disjoint hij)
  transverse := (markedDiagram (conjDiagram D) (conjMarking (S := D.Surface) ρ hρ)).transverse
  w_injective := ρ.injective.comp D.w_injective
  w_notMem := (markedDiagram (conjDiagram D) (conjMarking (S := D.Surface) ρ hρ)).w_notMem
  lower_component := D.existsUnique_pushforward ρ D.upper_component
  upper_component := D.existsUnique_pushforward ρ D.lower_component

variable {D} (A' : AnalyticData (mirrorDiagram D ρ hρ))

/-- Data of the image, on the conjugate surface and carried back. -/
def mirrorData : AnalyticData D :=
  pulledData (D := D) (mirrorMarked ρ hρ (.refl S')) (conjData A')

/-- The conjugate of a metric on conjugate vectors. -/
theorem conjMetric_inner {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) (x : S) (v w : ℂ) :
    (conjMetric g).inner (toConj S x) (Complex.I * (starRingEnd ℂ) v : ℂ) ((starRingEnd ℂ) w : ℂ) =
      -g.inner x (Complex.I * v : ℂ) w := by
  have hv : ∀ (v : ℂ) (u : ℂ), (starRingEnd ℂ) v = u →
      (show ℂ from surfaceDeriv (toConj S) x v) = u := fun v u h =>
    (ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_toConj x).mfderiv v).trans h
  have h := conjMetric_spec g x (-(Complex.I * v) : ℂ) w
  refine .trans (.trans ?_ h) (ContinuousLinearMap.ext_iff.1 (map_neg (g.inner x) _) w)
  exact congrArg₂ (fun a b : ℂ => (conjMetric g).inner (toConj S x) a b)
    (hv _ _ (by simp)).symm (hv _ _ rfl).symm

variable (Y : MarkedSurface S')

/-- The open set of the data of the image is the image of that of the data carried back. -/
theorem image_nearDiagonal_mirrorData :
    symmetricHomeomorph ρ '' (mirrorData ρ hρ A').nearDiagonal = A'.nearDiagonal := by
  have h := (nearDiagonal_markedData _ _).symm.trans
    (nearDiagonal_pulledData (D := D) (mirrorMarked ρ hρ (.refl S')) (conjData A'))
  refine (symHomeomorph (toConj S') D.d).injective.image_injective (.trans ?_ h)
  rw [image_image]
  refine image_congr fun x _ => ((map_mirror (.refl S') x).trans (congrArg _ ?_)).symm
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (symmetricHomeomorph ρ x)
  rw [← hp]
  exact SymFamily.symmetricMap_mk _ p

omit [RiemannSurface S'] [Nonempty S'] in
/-- The differential of the marking of a mirrored surface. -/
theorem mfderiv_mirrorMarked {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] (ρ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0) (x : S) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorMarked ρ hρ Y).map x v) =
      (starRingEnd ℂ) (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map (ρ x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x v)) := by
  have h0 := HasMFDerivAt.comp (g := Y.map) (f := ρ) x
    ((Y.map.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    ((ρ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := HasMFDerivAt.comp (g := toConj Y.Carrier) (f := Y.map ∘ ρ) x
    (hasMFDerivAt_toConj (Y.map (ρ x))) h0
  exact ContinuousLinearMap.ext_iff.1 h1.mfderiv v

/-- **The conjugate of a path** for the image is a path for the data carried back. -/
theorem isPath_mirrorData_iff {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace Y.Carrier D.d)} :
    (markedData (mirrorMarked ρ hρ Y) (mirrorData ρ hρ A')).IsPath (conjStructures J :) ↔
      (markedData (D := mirrorDiagram D ρ hρ) Y A').IsPath J := by
  have h1 : (markedData (mirrorMarked ρ hρ Y) (mirrorData ρ hρ A')).nearDiagonal =
      (conjData (markedData (D := mirrorDiagram D ρ hρ) Y A')).nearDiagonal := by
    rw [nearDiagonal_markedData]
    refine Eq.trans ?_ (congrArg (symHomeomorph (toConj Y.Carrier) D.d '' ·)
      (nearDiagonal_markedData (D := mirrorDiagram D ρ hρ) Y A')).symm
    rw [← image_nearDiagonal_mirrorData, image_image, image_image]
    exact image_congr fun x _ => map_mirror Y x
  have h2 : (conjData (markedData (D := mirrorDiagram D ρ hρ) Y A')).metric =
      (markedData (mirrorMarked ρ hρ Y) (mirrorData ρ hρ A')).metric := by
    refine eq_metric_markedData (Y := mirrorMarked ρ hρ Y) (g := (conjMetric (markedData
      (D := mirrorDiagram D ρ hρ) Y A').metric :)) fun x v w => ?_
    have key : ∀ (Z : MarkedSurface S') (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : Z.Carrier => TangentSpace 𝓘(ℝ, ℂ) p), (conjMetric g).inner
          ((mirrorMarked ρ hρ Z).map x) (Complex.I * (show ℂ from
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorMarked ρ hρ Z).map x v) : ℂ) (show ℂ from
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mirrorMarked ρ hρ Z).map x w) =
          -g.inner (Z.map (ρ x)) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map (ρ x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x v)) : ℂ) (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map (ρ x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x w)) := fun Z g =>
      (congrArg₂ (fun a b : ℂ => (conjMetric g).inner (toConj Z.Carrier (Z.map (ρ x)))
        (Complex.I * a : ℂ) b) (mfderiv_mirrorMarked Z ρ hρ x v)
          (mfderiv_mirrorMarked Z ρ hρ x w)).trans (conjMetric_inner g _ _ _)
    have h3 := (key (.refl S') A'.metric).symm.trans
      (inner_metric_pulledData (D := D) (mirrorMarked ρ hρ (.refl S')) (conjData A') x v w)
    refine (key Y (markedData (D := mirrorDiagram D ρ hρ) Y A').metric).trans (.trans ?_ h3)
    refine congrArg Neg.neg ((metric_markedData (D := mirrorDiagram D ρ hρ) Y A' (ρ x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x w)).trans ?_)
    have hid : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (MarkedSurface.refl S').map (ρ x) u) =
        u := fun u => ContinuousLinearMap.ext_iff.1 (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := ρ x)) u
    exact congrArg₂ (fun a b : ℂ => A'.metric.inner (ρ x) (Complex.I * a : ℂ) b) (hid _).symm
      (hid _).symm
  refine Iff.trans ?_ (isPath_conjStructures_iff (markedData (D := mirrorDiagram D ρ hρ) Y A'))
  exact iff_of_eq (congrArg₂ (fun V g => IsNearlySymmetricPathFor
    (SymmetricProductSpace.mk (S := ConjSurface Y.Carrier) (d := D.d)) V g (conjStructures J))
      h1 h2.symm)

end Diagram

section Paths

variable {D : PointedDiagram} {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] {ρ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}
  {hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0} {Y Z : MarkedSurface S'}

/-- The generators on the conjugates of marked surfaces. -/
theorem conjPoint_markedGenerator {x : D.Generator} {x' : (mirrorDiagram D ρ hρ).Generator}
    (h : x'.1 = symmetricHomeomorph ρ x.1) :
    conjPoint (markedDiagram (mirrorDiagram D ρ hρ) Y).lower
        (markedDiagram (mirrorDiagram D ρ hρ) Y).upper
        (markedGenerator (mirrorDiagram D ρ hρ) Y x') =
      markedGenerator D (mirrorMarked ρ hρ Y) x :=
  Subtype.ext ((map_mirror Y x.1).trans (congrArg (fun y => symHomeomorph (toConj Y.Carrier) D.d
    (symmetricHomeomorph Y.map y)) h.symm)).symm

variable {S : Set D.Generator} {T : Set (mirrorDiagram D ρ hρ).Generator} {e : S ≃ T}
  (he : ∀ x, (e x).1.1 = symmetricHomeomorph ρ x.1.1) {m : Fin D.k} {f : Flavour}
include he

/-- The sets of generators on the conjugates of marked surfaces. -/
theorem image_conjPoint_markedGenerator :
    conjPoint (markedDiagram (mirrorDiagram D ρ hρ) Y).lower
        (markedDiagram (mirrorDiagram D ρ hρ) Y).upper ''
          (markedGenerator (mirrorDiagram D ρ hρ) Y '' T) =
      markedGenerator D (mirrorMarked ρ hρ Y) '' S := by
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x', hx', rfl⟩
    obtain ⟨x, hx⟩ := e.surjective ⟨x', hx'⟩
    exact ⟨x.1, x.2, (conjPoint_markedGenerator
      ((congrArg (fun z => z.1.1) hx).symm.trans (he x))).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (e ⟨x, hx⟩).2, conjPoint_markedGenerator (he ⟨x, hx⟩)⟩

/-- The numbers of discs are the same. -/
theorem markedCount_mirror {A : AnalyticData (mirrorDiagram D ρ hρ)}
    {J : (markedDiagram (mirrorDiagram D ρ hρ) Y).target.Path D.d}
    (hJ : (markedData Y A).IsPath J) (x y : S) (n : ℤ) :
    markedCount (D := mirrorDiagram D ρ hρ) m T Y J (e x) (e y) n =
      markedCount m S (mirrorMarked ρ hρ Y) (conjStructures J :) x y n := by
  have h := count_conjStructures hJ m (markedGenerator (mirrorDiagram D ρ hρ) Y (e x).1)
    (markedGenerator (mirrorDiagram D ρ hρ) Y (e y).1) n
  rw [conjPoint_markedGenerator (he x), conjPoint_markedGenerator (he y)] at h
  exact h.symm

/-- The numbers of strips are the same. -/
theorem markedStrips_mirror (K : ℝ → (markedDiagram (mirrorDiagram D ρ hρ) Y).target.Path D.d)
    (x y : S) (n : ℤ) : markedStrips (D := mirrorDiagram D ρ hρ) m T Y K (e x) (e y) n =
      markedStrips m S (mirrorMarked ρ hρ Y) (fun t => (conjStructures (K t) :)) x y n := by
  have h := continuationCount_conjStructures K m (markedGenerator (mirrorDiagram D ρ hρ) Y (e x).1)
    (markedGenerator (mirrorDiagram D ρ hρ) Y (e y).1) n
  rw [conjPoint_markedGenerator (he x), conjPoint_markedGenerator (he y)] at h
  exact h.symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (r : PathDatum (D := mirrorDiagram D ρ hρ) T Y)

/-- The conjugate of a path for the image of a diagram, as a path of the diagram. -/
def mirrorDatum : PathDatum S (mirrorMarked ρ hρ Y) :=
  ⟨mirrorData ρ hρ r.1, (conjStructures r.2.1 :), (isPath_mirrorData_iff ρ hρ r.1 Y).2 r.2.2.1,
    image_conjPoint_markedGenerator he ▸ isLowRegular_conjStructures r.2.2.1 r.2.2.2⟩

variable (m f) in
/-- The complexes are the same, with the generators carried along. -/
def mirrorMap : lowComplex m f S (mirrorMarked ρ hρ Y) (mirrorDatum he r).2.1 ⟶
    lowComplex (D := mirrorDiagram D ρ hρ) m f T Y r.2.1 :=
  VariableComplex.homMk (relabel (ZMod 2) f.levels e)
    (isEquivariantChainMap_relabel _ (markedCount_mirror he r.2.2.1))

/-- The conjugates of a family that joins two paths. -/
theorem isLowRegularJoining_mirror {A : AnalyticData (mirrorDiagram D ρ hρ)}
    {K : ℝ → (markedDiagram (mirrorDiagram D ρ hρ) Y).target.Path D.d}
    {P P' : (markedDiagram (mirrorDiagram D ρ hρ) Y).target.Path D.d} {t : ℝ}
    (h : IsLowRegularJoining (markedData (D := mirrorDiagram D ρ hρ) Y A) 3
      (markedGenerator (mirrorDiagram D ρ hρ) Y '' T) K P P' t) :
    IsLowRegularJoining (markedData (mirrorMarked ρ hρ Y) (mirrorData ρ hρ A)) 3
      (markedGenerator D (mirrorMarked ρ hρ Y) '' S) (fun t => (conjStructures (K t) :))
      (conjStructures P :) (conjStructures P' :) t := by
  have h' := IsLowRegularJoining.conj h
  rw [image_conjPoint_markedGenerator he] at h'
  exact ⟨h'.joins, fun t => (isPath_mirrorData_iff ρ hρ A Y).2 (h.isPath t), h'.bot, h'.top,
    h'.members⟩

/-- Continuation maps are the same, with the generators carried along. -/
theorem pathIso_comp_mirrorMap (hk : D.k = 1) (hS : IsDiscSetting D f S)
    (hT : IsDiscSetting (mirrorDiagram D ρ hρ) f T)
    (q : PathDatum (D := mirrorDiagram D ρ hρ) T Y) :
    (pathIso m f hk hS (mirrorDatum he r) (mirrorDatum he q)).hom ≫ mirrorMap he m f q =
      mirrorMap he m f r ≫ (pathIso (D := mirrorDiagram D ρ hρ) m f hk hT r q).hom := by
  have key : ∀ {A : AnalyticData (mirrorDiagram D ρ hρ)}
      {r q : PathDatum (D := mirrorDiagram D ρ hρ) T Y},
      (markedData (D := mirrorDiagram D ρ hρ) Y A).IsPath r.2.1 →
      (markedData (D := mirrorDiagram D ρ hρ) Y A).IsPath q.2.1 →
      (pathIso m f hk hS (mirrorDatum he r) (mirrorDatum he q)).hom ≫ mirrorMap he m f q =
        mirrorMap he m f r ≫ (pathIso (D := mirrorDiagram D ρ hρ) m f hk hT r q).hom := by
    intro A r q hr hq
    obtain ⟨K, hK⟩ := LowPath.exists_joining (D := mirrorDiagram D ρ hρ) (A := A)
      ⟨r.2.1, hr, r.2.2.2⟩ ⟨q.2.1, hq, q.2.2.2⟩
    have e' := levelMap_comp_lmapDomain e e (markedStrips_mirror (m := m) he K) f.levels
    rw [pathIso_hom_eq (r := mirrorDatum he r) (r' := mirrorDatum he q)
      (isLowRegularJoining_mirror he hK), pathIso_hom_eq (D := mirrorDiagram D ρ hρ) hK]
    refine Eq.trans (VariableComplex.homMk_comp _ _) (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact e'.symm
  obtain ⟨P, hP, h, h', -⟩ := exists_common (D := mirrorDiagram D ρ hρ) T Y r.1 q.1 q.1
  let p : PathDatum (D := mirrorDiagram D ρ hρ) T Y := ⟨r.1, P, h, hP⟩
  rw [← pathIso_trans m f hk hS (mirrorDatum he r) (mirrorDatum he p) (mirrorDatum he q),
    ← pathIso_trans (D := mirrorDiagram D ρ hρ) m f hk hT r p q,
    Iso.trans_hom, Iso.trans_hom, Category.assoc, key (A := q.1) h' q.2.2.1, ← Category.assoc,
    key (A := r.1) r.2.2.1 h, Category.assoc]

/-- Paths that are continuous along a curve of surfaces have conjugates that are so. -/
theorem IsContinuousDatum.mirror {c : ℝ → MarkedSurface S'}
    {r : ∀ t, PathDatum (D := mirrorDiagram D ρ hρ) T (c t)}
    (h : IsContinuousDatum (D := mirrorDiagram D ρ hρ) c r) :
    IsContinuousDatum (fun t => mirrorMarked ρ hρ (c t)) fun t => mirrorDatum he (r t) := by
  obtain ⟨A, q, rfl, hq⟩ := h
  exact ⟨mirrorData ρ hρ A, fun t => (mirrorDatum he ⟨A, q t⟩).2, rfl, IsContinuousCurve.mirror hq
    (fun t => (q t).2.1.1) (image_nearDiagonal_mirrorData ρ hρ A)⟩

/-- **The identifications of all paths** are natural. -/
theorem transport_comp_mirrorMap (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
    (hT : IsClassClosed (mirrorDiagram D ρ hρ) T) (hord' : HasDomainOrder (mirrorDiagram D ρ hρ) T)
    (q : PathDatum (D := mirrorDiagram D ρ hρ) T Z) :
    (transport m f hk hS hord (mirrorDatum he r) (mirrorDatum he q)).hom ≫ mirrorMap he m f q =
      mirrorMap he m f r ≫ (transport (D := mirrorDiagram D ρ hρ) m f hk hT hord' r q).hom := by
  refine pathDatum_induction (D := mirrorDiagram D ρ hρ) hk hT hord'
    (R := fun r q => (transport m f hk hS hord (mirrorDatum he r) (mirrorDatum he q)).hom ≫
      mirrorMap he m f q = mirrorMap he m f r ≫
        (transport (D := mirrorDiagram D ρ hρ) m f hk hT hord' r q).hom) (fun {Y Y' r q} h => ?_)
    (fun {Y Y' Y'' r q p} h h' => ?_) (fun {Y} r q => ?_) (fun {c r} hr => ?_) r q
  · rw [← transport_symm m f hk hS hord, ← transport_symm (D := mirrorDiagram D ρ hρ) m f hk hT
      hord']
    exact inv_comp_eq_comp_inv h
  · rw [← transport_trans m f hk hS hord _ (mirrorDatum he q),
      ← transport_trans (D := mirrorDiagram D ρ hρ) m f hk hT hord' _ q, Iso.trans_hom,
      Iso.trans_hom, Category.assoc, h', ← Category.assoc, h, Category.assoc]
  · rw [transport_eq_pathIso, transport_eq_pathIso (D := mirrorDiagram D ρ hρ)]
    exact pathIso_comp_mirrorMap he r hk (hord.isDiscSetting hS) (hord'.isDiscSetting hT) q
  · obtain ⟨h, e₁⟩ := transport_eq_homMk_id m f hk hS hord (c := fun t => mirrorMarked ρ hρ (c t))
      (r := fun t => mirrorDatum he (r t)) (fun t₀ => IsContinuousDatum.mirror he (hr t₀)) 0 1
    obtain ⟨h', e₂⟩ := transport_eq_homMk_id (D := mirrorDiagram D ρ hρ) m f hk hT hord' hr 0 1
    exact (congrArg (· ≫ mirrorMap he m f (r 1)) e₁).trans
      (congrArg (mirrorMap he m f (r 0) ≫ ·) e₂).symm

variable {r} {r₀ : PathDatum S (mirrorMarked ρ hρ Y)} (hr : r₀.2.1 = (conjStructures r.2.1 :))
include hr

/-- The map of the generators is a chain map. -/
theorem isEquivariantChainMap_mirror :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S (mirrorMarked ρ hρ Y) r₀.2.1) f.levels)
      (lowerLevel (ZMod 2) T f.levels)
      (levelDifferential (markedCount (D := mirrorDiagram D ρ hρ) m T Y r.2.1) f.levels)
      (relabel (ZMod 2) f.levels e) :=
  hr ▸ isEquivariantChainMap_relabel _ (markedCount_mirror he r.2.2.1)

/-- Continuation maps are natural. -/
theorem pathIso_comp_mirror {q : PathDatum (D := mirrorDiagram D ρ hρ) T Y}
    {q₀ : PathDatum S (mirrorMarked ρ hρ Y)} (hq : q₀.2.1 = (conjStructures q.2.1 :))
    {hk : D.k = 1} {hS : IsDiscSetting D f S} {hT : IsDiscSetting (mirrorDiagram D ρ hρ) f T}
    {h h'} :
    (pathIso m f hk hS r₀ q₀).hom ≫ VariableComplex.homMk
        (C := lowComplex m f S (mirrorMarked ρ hρ Y) q₀.2.1)
        (C' := lowComplex (D := mirrorDiagram D ρ hρ) m f T Y q.2.1)
        (relabel (ZMod 2) f.levels e) h' =
      VariableComplex.homMk (C := lowComplex m f S (mirrorMarked ρ hρ Y) r₀.2.1)
        (C' := lowComplex (D := mirrorDiagram D ρ hρ) m f T Y r.2.1) (relabel (ZMod 2) f.levels e)
          h ≫ (pathIso (D := mirrorDiagram D ρ hρ) m f hk hT r q).hom := by
  obtain ⟨A, J, hJ⟩ := r₀
  obtain ⟨B, K, hK⟩ := q₀
  obtain rfl : J = _ := hr
  obtain rfl : K = _ := hq
  have h := pathIso_comp_mirrorMap he r hk hS hT q (m := m)
  rw [← pathIso_of_data m f hk (mirrorDatum he r) hJ.1 hS (mirrorDatum he q) hK.1] at h
  exact h

/-- The identifications over different marked surfaces are natural. -/
theorem transport_comp_mirror {q : PathDatum (D := mirrorDiagram D ρ hρ) T Z}
    {q₀ : PathDatum S (mirrorMarked ρ hρ Z)} (hq : q₀.2.1 = (conjStructures q.2.1 :))
    {hk : D.k = 1} {hS : IsClassClosed D S} {hord : HasDomainOrder D S}
    {hT : IsClassClosed (mirrorDiagram D ρ hρ) T} {hord' : HasDomainOrder (mirrorDiagram D ρ hρ) T}
    {h h'} :
    (transport m f hk hS hord r₀ q₀).hom ≫ VariableComplex.homMk
        (C := lowComplex m f S (mirrorMarked ρ hρ Z) q₀.2.1)
        (C' := lowComplex (D := mirrorDiagram D ρ hρ) m f T Z q.2.1)
        (relabel (ZMod 2) f.levels e) h' =
      VariableComplex.homMk (C := lowComplex m f S (mirrorMarked ρ hρ Y) r₀.2.1)
        (C' := lowComplex (D := mirrorDiagram D ρ hρ) m f T Y r.2.1) (relabel (ZMod 2) f.levels e)
          h ≫ (transport (D := mirrorDiagram D ρ hρ) m f hk hT hord' r q).hom := by
  obtain ⟨A, J, hJ⟩ := r₀
  obtain ⟨B, K, hK⟩ := q₀
  obtain rfl : J = _ := hr
  obtain rfl : K = _ := hq
  have h := transport_comp_mirrorMap he r hk hS hord hT hord' q (m := m) (f := f)
  rw [← transport_of_data m f hk (mirrorDatum he r) hJ.1 hS hord (mirrorDatum he q) hK.1] at h
  exact h

end Paths

end FurtherProofs.FloerNaturality
