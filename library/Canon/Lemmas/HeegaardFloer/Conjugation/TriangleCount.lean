/-
The coefficients of triangle maps of conjugate moves.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.TopGenerator
import Canon.Lemmas.HeegaardFloer.Conjugation.Triangle
import Canon.Lemmas.HeegaardFloer.Conjugation.TriangleStep
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation

/-!
# The coefficients of conjugate triangle maps

The conjugate of a move counts the conjugate triangles: with the relabelled chain in the corner
and the conjugate family over the triangle its coefficients at conjugate generators are those of
the move.  Generic paths of the pair of families in that corner also correspond.

## Main results

* `FloerAnalysis.UpperTriangleStep.coefficient_conjugate`,
  `FloerAnalysis.LowerTriangleStep.coefficient_conjugate`: the coefficients agree.
* `HeegaardFloer.Conjugation.IsConjugateTriple.holdsForGenericPath`: generic paths correspond.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}

/-- **Generic paths of conjugate data correspond**: a property of the conjugates of the paths
with a generic property is generic. -/
theorem IsConjugateTriple.holdsForGenericPath {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {B' : Set S'} {V' : Set (SymmetricProductSpace S' d)}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (H : IsConjugateTriple h a b B V g a' b' B' V' g') {e₀ : ∃ J, IsNearlySymmetric a b B V g J}
    {e₁ : ∃ J, IsNearlySymmetric a' b' B' V' g' J}
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    {P' : (ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : ∀ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J → P J →
      P' (conjPath H.anti J))
    (hgen : HoldsForGenericPath e₀ P) : HoldsForGenericPath e₁ P' := by
  obtain ⟨G₀, hGδ, hGd, hG⟩ := hgen
  have hfwd : ∀ J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}, conjPath H.anti J ∈ nearlySymmetricPaths
        SymmetricProductSpace.mk V' g' {F | IsNearlySymmetric a' b' B' V' g' F} := fun J hJ =>
    ⟨H.isNearlySymmetricPathFor_conjPath hJ.1, fun s hs => H.isNearlySymmetric_conjField
      (hJ.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)⟩
  have hback : ∀ J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V' g'
      {F | IsNearlySymmetric a' b' B' V' g' F}, conjPath H.anti.symm J ∈ nearlySymmetricPaths
        SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} := fun J hJ =>
    ⟨H.symm.isNearlySymmetricPathFor_conjPath hJ.1, fun s hs => H.symm.isNearlySymmetric_conjField
      (hJ.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)⟩
  let e : nearlySymmetricPaths SymmetricProductSpace.mk V' g'
      {F | IsNearlySymmetric a' b' B' V' g' F} ≃ₜ
      nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} :=
    { toFun := fun J => ⟨conjPath H.anti.symm J.1, hback _ J.2⟩
      invFun := fun J => ⟨conjPath H.anti J.1, hfwd _ J.2⟩
      left_inv := fun J => Subtype.ext (conjPath_symm_conjPath H.anti.symm J.1)
      right_inv := fun J => Subtype.ext (conjPath_symm_conjPath H.anti J.1)
      continuous_toFun := ((continuous_conjPath H.anti.symm).comp
        (continuous_subtype_val.subtype_mk fun J => J.2.1.1)).subtype_mk _
      continuous_invFun := ((continuous_conjPath H.anti).comp
        (continuous_subtype_val.subtype_mk fun J => J.2.1.1)).subtype_mk _ }
  refine ⟨e ⁻¹' G₀, hGδ.preimage e.continuous, hGd.preimage e.isOpenMap, fun J hJ => ?_⟩
  have h1 := hP _ (e J).2.1 (hG _ hJ)
  have e1 : conjPath H.anti (e J).1 = J.1 := conjPath_symm_conjPath H.anti.symm J.1
  exact e1 ▸ h1

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- A sum over a relabelled chain is the sum over the chain at the relabelled generators. -/
theorem IsConjugateCurves.sum_chainMap (H : IsConjugateCurves h a b a' b') (L : Set ℤ)
    (θ : ↥(torus a ∩ torus b) × L →₀ ZMod 2)
    (F : ↥(torus a' ∩ torus b') × L → ZMod 2 → ZMod 2) :
    (H.chainMap L θ).sum F = θ.sum fun q c => F (H.generatorEquiv q.1, q.2) c :=
  Finsupp.sum_equivMapDomain (H.generatorEquiv.prodCongr (Equiv.refl L)) θ F

omit [Nonempty S] [Nonempty S'] in
/-- Relabelling back and forth gives the chain back. -/
theorem IsConjugateCurves.chainMap_symm_chainMap (H : IsConjugateCurves h a b a' b')
    (L : Set ℤ)
    (θ : ↥(torus a' ∩ torus b') × L →₀ ZMod 2) : H.chainMap L (H.symm.chainMap L θ) = θ := by
  refine Finsupp.ext fun q => ?_
  show (H.symm.chainMap L θ) ((H.generatorEquiv.prodCongr (Equiv.refl L)).symm q) = θ q
  show θ ((H.symm.generatorEquiv.prodCongr (Equiv.refl L)).symm
    ((H.generatorEquiv.prodCongr (Equiv.refl L)).symm q)) = θ q
  refine congrArg θ (Prod.ext (Subtype.ext ?_) rfl)
  show (symHomeomorph h.symm d).symm ((symHomeomorph h d).symm q.1.1) = q.1.1
  rw [← symHomeomorph_symm, Homeomorph.symm_symm, Homeomorph.apply_symm_apply]

end Conjugation
end HeegaardFloer

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The third family of the data consists of closed, disjoint circles, as do the two families of
the diagram. -/
theorem TripleData.isClosed_and_disjoint (T : TripleData D) :
    (∀ i, IsClosed ((range ∘ T.third) i)) ∧
      Pairwise fun i j => Disjoint ((range ∘ T.third) i) ((range ∘ T.third) j) := by
  refine ⟨fun i => ?_, T.third_disjoint⟩
  have := D.isDiagram.complexStructure.isEmbedding.t2Space
  exact (isCompact_range (T.third_isSmoothEmbedding i).contMDiff.continuous).isClosed

/-- The image of a circle on the conjugate surface. -/
private theorem range_conj (c : Circle → D.Surface) :
    range (conjugateHomeomorph D ∘ c) = conjugateHomeomorph D '' range c :=
  range_comp _ _

/-- The third family and the lower circles change places under conjugation. -/
theorem TripleData.isConjugateCurves_lower (T : TripleData D) :
    IsConjugateCurves (conjugateHomeomorph D) (range ∘ D.lower) (range ∘ T.third)
      (range ∘ T.conjugate.third) (range ∘ (conjugateDiagram D).upper) := by
  obtain ⟨hl, -, hld, -⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨Equiv.refl _, fun k => range_conj (T.third k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (D.lower k)⟩, hl, T.isClosed_and_disjoint.1, hld,
    T.isClosed_and_disjoint.2⟩

/-- The upper circles and the third family change places under conjugation. -/
theorem TripleData.isConjugateCurves_upper (T : TripleData D) :
    IsConjugateCurves (conjugateHomeomorph D) (range ∘ D.upper) (range ∘ T.third)
      (range ∘ T.conjugate.third) (range ∘ (conjugateDiagram D).lower) := by
  obtain ⟨-, hu, -, hud⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨Equiv.refl _, fun k => range_conj (T.third k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (D.upper k)⟩, hu, T.isClosed_and_disjoint.1, hud,
    T.isClosed_and_disjoint.2⟩

/-- The third family and the lower circles, in this order, change places under conjugation. -/
theorem TripleData.isConjugateCurves_third_lower (T : TripleData D) :
    IsConjugateCurves (conjugateHomeomorph D) (range ∘ T.third) (range ∘ D.lower)
      (range ∘ (conjugateDiagram D).upper) (range ∘ T.conjugate.third) := by
  obtain ⟨hl, -, hld, -⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨Equiv.refl _, fun k => range_conj (D.lower k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (T.third k)⟩, T.isClosed_and_disjoint.1, hl,
    T.isClosed_and_disjoint.2, hld⟩

/-- The third family and the upper circles, in this order, change places under conjugation. -/
theorem TripleData.isConjugateCurves_third_upper (T : TripleData D) :
    IsConjugateCurves (conjugateHomeomorph D) (range ∘ T.third) (range ∘ D.upper)
      (range ∘ (conjugateDiagram D).lower) (range ∘ T.conjugate.third) := by
  obtain ⟨-, hu, -, hud⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨Equiv.refl _, fun k => range_conj (D.upper k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (T.third k)⟩, T.isClosed_and_disjoint.1, hu,
    T.isClosed_and_disjoint.2, hud⟩

/-- The three families of a move of the upper circles are conjugate to those of its conjugate. -/
theorem TripleData.isConjugateTriangleCurves_upper (T : TripleData D) :
    IsConjugateTriangleCurves (conjugateHomeomorph D) (range ∘ D.lower) (range ∘ D.upper)
      (range ∘ T.third) (range ∘ T.conjugate.third) (range ∘ (conjugateDiagram D).lower)
      (range ∘ (conjugateDiagram D).upper) := by
  obtain ⟨hl, hu, hld, hud⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨Equiv.refl _, fun k => range_conj (T.third k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (D.upper k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (D.lower k)⟩,
    hl, hu, T.isClosed_and_disjoint.1, hld, hud, T.isClosed_and_disjoint.2⟩

/-- The three families of a move of the lower circles are conjugate to those of its conjugate. -/
theorem TripleData.isConjugateTriangleCurves_lower (T : TripleData D) :
    IsConjugateTriangleCurves (conjugateHomeomorph D) (range ∘ T.third) (range ∘ D.lower)
      (range ∘ D.upper) (range ∘ (conjugateDiagram D).lower) (range ∘ (conjugateDiagram D).upper)
      (range ∘ T.conjugate.third) := by
  obtain ⟨hl, hu, hld, hud⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨Equiv.refl _, fun k => range_conj (D.upper k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (D.lower k)⟩,
    ⟨Equiv.refl _, fun k => range_conj (T.third k)⟩,
    T.isClosed_and_disjoint.1, hl, hu, T.isClosed_and_disjoint.2, hld, hud⟩

/-- **The coefficients of the conjugate of a move of the upper circles**, with the conjugate
family and the relabelled chain, are those of the move at conjugate generators. -/
theorem UpperTriangleStep.coefficient_conjugate (σ : UpperTriangleStep f s D J D' J')
    (hs : SmoothEulerStructure.conj s = s)
    {K : EndomorphismFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hK : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e)
    (θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2)
    {x : D.spinGenerators s} {y : D'.spinGenerators s}
    {x' : (conjugateDiagram D).spinGenerators s} {y' : (conjugateDiagram D').spinGenerators s}
    (hx : Carries (conjugateHomeomorph D) x.1.1 x'.1.1)
    (hy : Carries (conjugateHomeomorph D') y.1.1 y'.1.1) (i : ℤ) :
    (σ.conjugate hs).coefficient
        (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph D) K)
        (σ.toTripleData.isConjugateCurves_upper.chainMap _ θ) x' y' i =
      σ.coefficient K θ x y i := by
  classical
  refine (finsum_eq_of_bijective σ.toTripleData.isConjugateCurves_lower.generatorEquiv
    (Equiv.bijective _)
    fun v => ?_).symm
  refine if_congr (carries_conjugateSurfaceMap_iff
    ((carries_iff_eq (conjugateHomeomorph D) v.1 _).2 rfl) hy).symm ?_ rfl
  obtain e := (carries_iff_eq (conjugateHomeomorph D) x.1.1 x'.1.1).1 hx
  refine ((σ.toTripleData.isConjugateCurves_upper.sum_chainMap _ θ _).trans ?_).symm
  refine Finsupp.sum_congr fun q _ => congrArg (θ q * ·) ?_
  rw [← e]
  exact triangleLevelCount_eq σ.toTripleData.isConjugateTriangleCurves_upper D.basepoint hK
    x.1.1 q.1.1 v.1 _

/-- **The coefficients of the conjugate of a move of the lower circles**, with the conjugate
family and the relabelled chain, are those of the move at conjugate generators. -/
theorem LowerTriangleStep.coefficient_conjugate (σ : LowerTriangleStep f s D J D' J')
    (hs : SmoothEulerStructure.conj s = s)
    {K : EndomorphismFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hK : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e)
    (θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2)
    {x : D.spinGenerators s} {y : D'.spinGenerators s}
    {x' : (conjugateDiagram D).spinGenerators s} {y' : (conjugateDiagram D').spinGenerators s}
    (hx : Carries (conjugateHomeomorph D) x.1.1 x'.1.1)
    (hy : Carries (conjugateHomeomorph D') y.1.1 y'.1.1) (i : ℤ) :
    (σ.conjugate hs).coefficient
        (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph D) K)
        (σ.toTripleData.isConjugateCurves_third_lower.chainMap _ θ) x' y' i =
      σ.coefficient K θ x y i := by
  classical
  refine (finsum_eq_of_bijective σ.toTripleData.isConjugateCurves_third_upper.generatorEquiv
    (Equiv.bijective _)
    fun v => ?_).symm
  refine if_congr (carries_conjugateSurfaceMap_iff
    ((carries_iff_eq (conjugateHomeomorph D) v.1 _).2 rfl) hy).symm ?_ rfl
  obtain e := (carries_iff_eq (conjugateHomeomorph D) x.1.1 x'.1.1).1 hx
  refine ((σ.toTripleData.isConjugateCurves_third_lower.sum_chainMap _ θ _).trans ?_).symm
  refine Finsupp.sum_congr fun q _ => congrArg (θ q * ·) ?_
  rw [← e]
  exact triangleLevelCount_eq σ.toTripleData.isConjugateTriangleCurves_lower D.basepoint hK
    q.1.1 x.1.1 v.1 _

end FloerAnalysis
