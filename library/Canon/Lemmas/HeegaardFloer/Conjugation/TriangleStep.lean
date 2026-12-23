/-
The conjugates of moves of one family of circles with data for triangles.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ConjugateVectors
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.MapTransfer
import Canon.Lemmas.HeegaardFloer.Conjugation.Tautological
import Canon.Lemmas.FloerAnalysis.Naturality.StepPairings

/-!
# Conjugate triangle steps

Passing to conjugate diagrams exchanges the lower and the upper circles.  So a move of the upper
circles with data for its triangle map becomes a move of the lower circles with such data between
the conjugate diagrams with the conjugate paths, and a move of the lower circles one of the upper
circles: the third family, the marked points, the open set and the metric are carried over by the
identity of the surface, and the triple stays admissible for the conjugate structure.

## Main definitions

* `FloerAnalysis.TripleData.conjugate`: data for triangles on the conjugate surface.
* `FloerAnalysis.UpperTriangleStep.conjugate`, `FloerAnalysis.LowerTriangleStep.conjugate`: the
  conjugate moves.

## Main results

* `FloerAnalysis.HasRestriction.conjugate`: the restrictions of the conjugate structure.
* `HeegaardFloer.Conjugation.areEquivalentFamilies_map`: equivalent families are carried by
  diffeomorphisms.
-/

open Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis

/-- A diffeomorphism of surfaces carries elementary moves of one family to such moves. -/
theorem isCircleMove_map {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ} {z : S}
    {γ γ' : Fin d → Circle → S} (hmove : IsCircleMove z γ γ')
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') :
    IsCircleMove (φ z) (fun i => φ ∘ γ i) fun i => φ ∘ γ' i := by
  rcases hmove with h | ⟨δ, hs, hi⟩
  · have h' := MOV.isSmoothCircleIsotopy_map h φ
    rw [image_singleton] at h'
    exact .inl h'
  · have hs' := MOV.isSmoothHandleslide_map hs φ
    have hi' := MOV.isSmoothCircleIsotopy_map hi φ
    rw [image_singleton] at hs' hi'
    exact .inr ⟨_, hs', hi'⟩

/-- A diffeomorphism of surfaces carries equivalent families to equivalent families. -/
theorem areEquivalentFamilies_map {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}
    {z : S} {γ γ' : Fin d → Circle → S} (h : AreEquivalentFamilies z γ γ')
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') :
    AreEquivalentFamilies (φ z) (fun i => φ ∘ γ i) fun i => φ ∘ γ' i := by
  induction h with
  | refl => exact .refl
  | tail _ hd ih => exact ih.tail (isCircleMove_map hd φ)

end Conjugation
end HeegaardFloer

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}

namespace TripleData

variable (T : TripleData D)

/-- The metric of the conjugate data: the image of the metric of the data. -/
def conjugateMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : (conjugateDiagram D).Surface => TangentSpace 𝓘(ℝ, ℂ) p :=
  Classical.choose (Transport.exists_metric_map
    (surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph D)) T.metric)

/-- The values of the metric of the conjugate data. -/
theorem conjugateMetric_spec (x : D.Surface) (v w : ℂ) :
    T.conjugateMetric.inner (conjugateHomeomorph D x) (surfaceDeriv (conjugateHomeomorph D) x v)
      (surfaceDeriv (conjugateHomeomorph D) x w) = T.metric.inner x v w :=
  Classical.choose_spec (Transport.exists_metric_map
    (surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph D)) T.metric) x v w

/-- The data carried to the conjugate surface form a conjugate triple with the images of any two
of the families, exchanged. -/
theorem isConjugateTriple_image (c₁ c₂ : Fin (D.genus + 1 - 1) → Circle → D.Surface) :
    IsConjugateTriple (conjugateHomeomorph D) (range ∘ c₁) (range ∘ c₂) T.marked T.nearDiagonal
      T.metric (range ∘ fun i => conjugateHomeomorph D ∘ c₂ i)
      (range ∘ fun i => conjugateHomeomorph D ∘ c₁ i) (conjugateHomeomorph D '' T.marked)
      (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) '' T.nearDiagonal)
      T.conjugateMetric where
  anti := isAntiBiholomorphic_conjugateHomeomorph D
  union_eq := by
    simp only [Function.comp_apply, range_comp, ← image_union, ← image_iUnion]
    exact congrArg _ (iUnion_congr fun k => union_comm _ _)
  torus_eq := by
    rw [image_union, union_comm (symHomeomorph _ _ '' _),
      image_torus _ (σ := Equiv.refl _) fun k => range_comp _ _,
      image_torus _ (σ := Equiv.refl _) fun k => range_comp _ _]
    rfl
  marked_eq := rfl
  nearDiagonal_eq := rfl
  metric_eq := T.conjugateMetric_spec

/-- **Data for triangles on the conjugate surface**: the third family, marked points, open set and
metric carried over by the identity. -/
def conjugate : TripleData (conjugateDiagram D) where
  third i := conjugateHomeomorph D ∘ T.third i
  isTripleDiagram := isTripleDiagram_of_third
    (fun i => (T.third_isSmoothEmbedding i).diffeomorph_comp
      (surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph D)))
    (fun i j hij => by
      show Disjoint (range (conjugateHomeomorph D ∘ T.third i))
        (range (conjugateHomeomorph D ∘ T.third j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective (conjugateHomeomorph D).injective (T.third_disjoint hij))
    fun x hx => by
      obtain ⟨p, rfl⟩ := (conjugateHomeomorph D).surjective x
      have hU : (⋃ i, range (conjugateHomeomorph D ∘ T.third i)) =
          conjugateHomeomorph D '' ⋃ i, range (T.third i) := by
        rw [image_iUnion]
        exact iUnion_congr fun i => range_comp _ _
      have hp : p ∉ ⋃ i, range (T.third i) := fun h => hx (hU.symm.subset ⟨p, h, rfl⟩)
      show conjugateHomeomorph D D.basepoint ∈ connectedComponentIn
        (⋃ i, range (conjugateHomeomorph D ∘ T.third i))ᶜ (conjugateHomeomorph D p)
      rw [hU, ← Set.image_compl_eq (conjugateHomeomorph D).bijective,
        ← (conjugateHomeomorph D).image_connectedComponentIn hp]
      exact mem_image_of_mem _ (T.third_component p hp)
  transverse_lower i j s t hst := by
    have hne := T.transverse_upper i j s t ((conjugateHomeomorph D).injective hst)
    show ((starRingEnd ℂ) (velocity (toConj D.Surface ∘ D.upper i) s) *
      velocity (toConj D.Surface ∘ T.third j) t).im ≠ 0
    rw [velocity_toConj, velocity_toConj, ← map_mul, Complex.conj_im]
    exact neg_ne_zero.2 hne
  transverse_upper i j s t hst := by
    have hne := T.transverse_lower i j s t ((conjugateHomeomorph D).injective hst)
    show ((starRingEnd ℂ) (velocity (toConj D.Surface ∘ D.lower i) s) *
      velocity (toConj D.Surface ∘ T.third j) t).im ≠ 0
    rw [velocity_toConj, velocity_toConj, ← map_mul, Complex.conj_im]
    exact neg_ne_zero.2 hne
  no_triple_point i j l := by
    show range (conjugateHomeomorph D ∘ D.upper i) ∩ range (conjugateHomeomorph D ∘ D.lower j) ∩
      range (conjugateHomeomorph D ∘ T.third l) = ∅
    rw [range_comp, range_comp, range_comp, ← image_inter (conjugateHomeomorph D).injective,
      ← image_inter (conjugateHomeomorph D).injective, inter_comm (range (D.upper i))]
    exact (congrArg _ (T.no_triple_point j i l)).trans (image_empty _)
  marked := conjugateHomeomorph D '' T.marked
  basepoint_mem := mem_image_of_mem _ T.basepoint_mem
  nearDiagonal := symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) '' T.nearDiagonal
  metric := T.conjugateMetric
  exists_isNearlySymmetric := by
    obtain ⟨J, h₁, h₂, h₃⟩ := T.exists_isNearlySymmetric
    exact ⟨_, (T.isConjugateTriple_image D.lower D.upper).isNearlySymmetric_conjField h₁,
      (T.isConjugateTriple_image T.third D.lower).isNearlySymmetric_conjField h₃,
      (T.isConjugateTriple_image D.upper T.third).isNearlySymmetric_conjField h₂⟩
  meetsEveryRegion x hx := by
    obtain ⟨p, rfl⟩ := (conjugateHomeomorph D).surjective x
    have hU : (⋃ k, range ((conjugateDiagram D).lower k) ∪ range ((conjugateDiagram D).upper k) ∪
        range (conjugateHomeomorph D ∘ T.third k)) = conjugateHomeomorph D ''
          ⋃ k, range (D.lower k) ∪ range (D.upper k) ∪ range (T.third k) := by
      rw [image_iUnion]
      refine iUnion_congr fun k => ?_
      show range (conjugateHomeomorph D ∘ D.upper k) ∪ range (conjugateHomeomorph D ∘ D.lower k) ∪
        range (conjugateHomeomorph D ∘ T.third k) = _
      rw [range_comp, range_comp, range_comp, image_union, image_union,
        union_comm (conjugateHomeomorph D '' range (D.upper k))]
    rw [hU] at hx ⊢
    have hp : p ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k) ∪ range (T.third k) :=
      fun h => hx ⟨p, h, rfl⟩
    obtain ⟨z, hz, hzc⟩ := T.meetsEveryRegion p hp
    refine ⟨conjugateHomeomorph D z, mem_image_of_mem _ hz, ?_⟩
    rw [← Set.image_compl_eq (conjugateHomeomorph D).bijective,
      ← (conjugateHomeomorph D).image_connectedComponentIn hp]
    exact mem_image_of_mem _ hzc
  disjoint_closure := by
    have h₁ := (T.isConjugateTriple_image D.lower D.upper).torus_eq
    have h₂ := image_torus (conjugateHomeomorph D) (σ := Equiv.refl _) (b := range ∘ T.third)
      (a' := range ∘ fun i => conjugateHomeomorph D ∘ T.third i) fun k => range_comp _ _
    show Disjoint (closure (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) ''
      T.nearDiagonal)) (torus (range ∘ fun i => conjugateHomeomorph D ∘ D.upper i) ∪
        torus (range ∘ fun i => conjugateHomeomorph D ∘ D.lower i) ∪
        torus (range ∘ fun i => conjugateHomeomorph D ∘ T.third i))
    rw [h₁, ← h₂, ← image_union,
      ← (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).image_closure]
    exact disjoint_image_of_injective
      (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).injective T.disjoint_closure

end TripleData

section Surfaces

variable {e : D.Surface ≃ₜ D'.Surface}

/-- The conjugate of a holomorphic identification of surfaces is holomorphic both ways. -/
theorem holomorphic_conjugateSurfaceMap
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (conjugateSurfaceMap e (conjugateHomeomorph D) (conjugateHomeomorph D')) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (conjugateSurfaceMap e (conjugateHomeomorph D) (conjugateHomeomorph D')).symm := by
  have ha := isConjugateDiagram_conjugateDiagram D
  have hb := isConjugateDiagram_conjugateDiagram D'
  exact ⟨(hb.2.2.2.2.1.comp_mdifferentiable he.1).mdifferentiable_comp ha.isAntiholomorphic_symm,
    (ha.2.2.2.2.1.comp_mdifferentiable he.2).mdifferentiable_comp hb.isAntiholomorphic_symm⟩

/-- The conjugate identification respects surface and basepoint in the manifold. -/
theorem inclusion_conjugateSurfaceMap
    (he : D'.inclusion ∘ e = D.inclusion ∧ e D.basepoint = D'.basepoint) :
    (conjugateDiagram D').inclusion ∘
        conjugateSurfaceMap e (conjugateHomeomorph D) (conjugateHomeomorph D') =
        (conjugateDiagram D).inclusion ∧
      conjugateSurfaceMap e (conjugateHomeomorph D) (conjugateHomeomorph D')
        (conjugateDiagram D).basepoint = (conjugateDiagram D').basepoint :=
  ⟨funext fun q => congrFun he.1 ((conjugateHomeomorph D).symm q),
    congrArg (conjugateHomeomorph D') he.2⟩

/-- Families of circles that correspond on the surfaces correspond on the conjugate surfaces. -/
theorem range_conjugateSurfaceMap {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    {c' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface}
    (hc : (range fun i => range (e ∘ c i)) = range (range ∘ c')) :
    (range fun i => range (conjugateSurfaceMap e (conjugateHomeomorph D) (conjugateHomeomorph D') ∘
        (conjugateHomeomorph D ∘ c i))) =
      range (range ∘ fun i => conjugateHomeomorph D' ∘ c' i) := by
  have h₁ : (fun i => range (conjugateSurfaceMap e (conjugateHomeomorph D)
      (conjugateHomeomorph D') ∘ (conjugateHomeomorph D ∘ c i))) =
      image (conjugateHomeomorph D') ∘ fun i => range (e ∘ c i) := funext fun i => by
    show _ = conjugateHomeomorph D' '' range (e ∘ c i)
    rw [← range_comp]
    rfl
  have h₂ : (range ∘ fun i => conjugateHomeomorph D' ∘ c' i) =
      image (conjugateHomeomorph D') ∘ (range ∘ c') := funext fun i => range_comp _ _
  rw [h₁, h₂, range_comp, range_comp, hc]

/-- The conjugate identification intertwines conjugate paths. -/
theorem intertwinesPaths_conjugateSurfaceMap {J : D.StructurePath} {J' : D'.StructurePath}
    (hJ : IntertwinesPaths e J J') :
    IntertwinesPaths (conjugateSurfaceMap e (conjugateHomeomorph D) (conjugateHomeomorph D'))
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') := by
  obtain ⟨F, hF, hFJ⟩ := hJ
  set Φ := symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)
  set Φ' := symHomeomorph (conjugateHomeomorph D') (D'.genus + 1 - 1)
  have hcomm : ∀ x, (fun y => Φ' (F (Φ.symm y))) (Φ x) = Φ' (F x) := fun x =>
    congrArg (fun z => Φ' (F z)) (Φ.symm_apply_apply x)
  refine ⟨fun y => Φ' (F (Φ.symm y)), fun y => ?_, fun r hr y w =>
    intertwines_conjField (isAntiBiholomorphic_conjugateHomeomorph D)
      (isAntiBiholomorphic_conjugateHomeomorph D') hcomm
      (hFJ (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩) y w⟩
  exact (carries_conjugateSurfaceMap_iff
    ((carries_iff_eq (conjugateHomeomorph D) (Φ.symm y) y).2 (Φ.apply_symm_apply y))
    ((carries_iff_eq (conjugateHomeomorph D') (F (Φ.symm y)) _).2 rfl)).2 (hF _)

end Surfaces

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {J : D.StructurePath}
  {J' : D'.StructurePath}

/-- The restrictions of a structure on the conjugate four-manifold are the conjugate ones. -/
theorem HasRestriction.conjugate {a b c a' b' : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    {K : CharacteristicVector a b c D.basepoint} (h : HasRestriction K a' b' s)
    {s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hs : SmoothEulerStructure.conj s = s') :
    HasRestriction (D := conjugateDiagram D) K.conj (Reflection.conjFamily b')
      (Reflection.conjFamily a') s' :=
  fun P k hP hk => h P k (by rw [inter_comm]; exact isPeriodicDomain_swap hP) <| by
    have h' := hasChernPairing_exchange hk
    rwa [← hs, conj_conj_class] at h'

/-- A structure on the conjugate four-manifold has a torsion restriction where the structure has
one. -/
theorem IsTorsionOn.conjugate {a b c a' b' : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    {K : CharacteristicVector a b c D.basepoint} (h : IsTorsionOn K a' b') :
    IsTorsionOn (D := conjugateDiagram D) K.conj (Reflection.conjFamily a')
      (Reflection.conjFamily b') :=
  fun _ hP => h _ (CharacteristicVector.isDoublyPeriodicDomain_of_conjFamily hP)

/-- **The conjugate of a move of the upper circles** is a move of the lower circles of the
conjugate diagrams, for the conjugate paths. -/
def UpperTriangleStep.conjugate (σ : UpperTriangleStep f s D J D' J')
    (hs : SmoothEulerStructure.conj s = s) :
    LowerTriangleStep f s (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') where
  toTripleData := σ.toTripleData.conjugate
  surfaceEquiv :=
    conjugateSurfaceMap σ.surfaceEquiv (conjugateHomeomorph D) (conjugateHomeomorph D')
  holomorphic := holomorphic_conjugateSurfaceMap σ.holomorphic
  bodies_eq := ⟨σ.bodies_eq.2, σ.bodies_eq.1⟩
  inclusion_eq := inclusion_conjugateSurfaceMap σ.inclusion_eq
  lower_eq := range_conjugateSurfaceMap σ.upper_eq
  upper_eq := range_conjugateSurfaceMap σ.lower_eq
  isEquivalent := areEquivalentFamilies_map σ.isEquivalent
    (surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph D))
  isAdmissible := σ.isAdmissible.elim fun K h => ⟨K.conj, h.1.conjugate hs, h.2.1.conjugate hs,
    h.2.2.1.conjugate, CharacteristicVector.isTriangleAdmissibleFor_conj h.2.2.2⟩
  output := conjPath (isAntiBiholomorphic_conjugateHomeomorph D) σ.output
  intertwines := intertwinesPaths_conjugateSurfaceMap σ.intertwines
  isNearlySymmetric :=
    ⟨(σ.toTripleData.isConjugateTriple_image D.lower D.upper).isNearlySymmetricPathFor_conjPath
        σ.isNearlySymmetric.1,
      (σ.toTripleData.isConjugateTriple_image D.lower D.upper).isNearlySymmetricPathFor_conjPath
        σ.isNearlySymmetric.2⟩

/-- **The conjugate of a move of the lower circles** is a move of the upper circles of the
conjugate diagrams, for the conjugate paths. -/
def LowerTriangleStep.conjugate (σ : LowerTriangleStep f s D J D' J')
    (hs : SmoothEulerStructure.conj s = s) :
    UpperTriangleStep f s (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') where
  toTripleData := σ.toTripleData.conjugate
  surfaceEquiv :=
    conjugateSurfaceMap σ.surfaceEquiv (conjugateHomeomorph D) (conjugateHomeomorph D')
  holomorphic := holomorphic_conjugateSurfaceMap σ.holomorphic
  bodies_eq := ⟨σ.bodies_eq.2, σ.bodies_eq.1⟩
  inclusion_eq := inclusion_conjugateSurfaceMap σ.inclusion_eq
  lower_eq := range_conjugateSurfaceMap σ.upper_eq
  upper_eq := range_conjugateSurfaceMap σ.lower_eq
  isEquivalent := areEquivalentFamilies_map σ.isEquivalent
    (surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph D))
  isAdmissible := σ.isAdmissible.elim fun K h => ⟨K.conj, h.1.conjugate hs, h.2.1.conjugate hs,
    h.2.2.1.conjugate, CharacteristicVector.isTriangleAdmissibleFor_conj h.2.2.2⟩
  output := conjPath (isAntiBiholomorphic_conjugateHomeomorph D) σ.output
  intertwines := intertwinesPaths_conjugateSurfaceMap σ.intertwines
  isNearlySymmetric :=
    ⟨(σ.toTripleData.isConjugateTriple_image D.lower D.upper).isNearlySymmetricPathFor_conjPath
        σ.isNearlySymmetric.1,
      (σ.toTripleData.isConjugateTriple_image D.lower D.upper).isNearlySymmetricPathFor_conjPath
        σ.isNearlySymmetric.2⟩

end FloerAnalysis
