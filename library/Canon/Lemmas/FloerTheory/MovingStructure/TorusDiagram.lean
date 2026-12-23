/-
A generic deformation of a diagram on the torus of two angles that moves its complex structure.
-/
import Canon.Lemmas.FloerTheory.MovingStructure.Deformation
import Canon.Lemmas.FloerTheory.MovingStructure.Torus

/-!
# Moving the complex structure of a diagram of genus one

A diagram on the torus of two angles whose circles are those through the angle `π`, with its
basepoint and its open set where the first angle has positive cosine, has records of the same
embedded diagram with other complex structures, and the family that stays at the complex structure
deforms it to them.  The standard diagram of genus one of the three-sphere is one.

## Main results

* `FloerTheory.MovingStructure.isTwist_torusRecord`: the twists of such a diagram.
* `FloerTheory.MovingStructure.exists_joined_moving_structure`: such a record, identified by a map
  that is not holomorphic, is joined to the diagram by a generic deformation.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis FloerTheory.TorusTwist

noncomputable section

namespace FloerTheory.MovingStructure

variable {X : BasedThreeManifold}

variable {H₁ H₂ : Set X.carrier} {ι : AngleTorus → X.carrier}
  {lower upper : Fin (1 + 1 - 1) → Circle → AngleTorus} {z : AngleTorus}
  (hd : IsComplexHeegaardDiagram X.orientation 1 1 H₁ H₂ (fun i => ι ∘ lower i)
    (fun i => ι ∘ upper i) (fun _ => ι z) ι)
  (hs : ∀ u v : ℂ → SymmetricProductSpace AngleTorus (1 + 1 - 1),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (1 + 1 - 1) → ℂ) u →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (1 + 1 - 1) → ℂ) v → (∀ w : ℂ, w ≠ 0 → u w = v w⁻¹) →
    u 0 ∈ torus (range ∘ lower) ∩ torus (range ∘ upper) → ∀ w, u w = u 0)
  {B : Set AngleTorus} {V : Set (SymmetricProductSpace AngleTorus (1 + 1 - 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
  (he : ∃ J, IsNearlySymmetric (range ∘ lower) (range ∘ upper) B V g J)
  (hm : MeetsEveryRegion (range ∘ lower) (range ∘ upper) B) (hz : z ∈ B)
  (hcl : Disjoint (closure V) (torus (range ∘ lower) ∪ torus (range ∘ upper)))

/-- The diagram of genus one with the given data on the torus of two angles. -/
abbrev torusRecord : AnalyticDiagram X.orientation where
  genus := 1
  lowerBody := H₁
  upperBody := H₂
  Surface := AngleTorus
  nonemptySurface := ⟨z⟩
  inclusion := ι
  lower := lower
  upper := upper
  basepoint := z
  isDiagram := hd
  sphere_eq_const := hs
  marked := B
  nearDiagonal := V
  metric := g
  exists_isNearlySymmetric := he
  meetsEveryRegion := hm
  basepoint_mem_marked := hz
  disjoint_closure := hcl

/-- On such a diagram every twist fixes the circles and the basepoint and gives a complex
structure on the Heegaard surface. -/
theorem isTwist_torusRecord (hl : ∀ i u, (lower i u).2 = Circle.exp π)
    (hu : ∀ i u, (upper i u).1 = Circle.exp π) (hzre : 0 ≤ (z.1 : ℂ).re) (a : ℝ) :
    IsTwist (torusRecord hd hs he hm hz hcl) (twistDiffeo a) :=
  ⟨isSurfaceComplexStructure_twist hd.complexStructure a,
    fun i => funext fun u => twist_eq_self_of_snd a (hl i u),
    fun i => funext fun u => twist_eq_self_of_fst a (hu i u),
    twist_eq_self_of_nonneg a hzre⟩

/-- **The complex structure moves along a generic deformation.**  On such a diagram, if all its
nearly symmetric structures form a neighbourhood as generic deformations ask and the family that
stays at the complex structure is regular, then some record of the same embedded diagram, whose
identification with it is not holomorphic, is joined to it by a generic deformation. -/
theorem exists_joined_moving_structure
    (hl : ∀ i u, (lower i u).2 = Circle.exp π) (hu : ∀ i u, (upper i u).1 = Circle.exp π)
    (hzre : 0 ≤ (z.1 : ℂ).re)
    (hV : ∀ x ∈ V, 0 < ((pointDiffeo x).1 : ℂ).re)
    (hU : GenericPaths.IsNeighbourhoodFor (torusRecord hd hs he hm hz hcl)
      {F | IsNearlySymmetric (range ∘ lower) (range ∘ upper) B V g F})
    (hreg : IsRegularStripFamily (range ∘ lower) (range ∘ upper)
      fun r _ => complexStructurePath (SymmetricProductSpace AngleTorus (1 + 1 - 1)) r) :
    ∃ (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath)
      (e : (torusRecord hd hs he hm hz hcl).Surface ≃ₜ D'.Surface),
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) (torusRecord hd hs he hm hz hcl) D' e ∧
      ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧
      IsJoinedByDeformation (torusRecord hd hs he hm hz hcl)
        (complexStructurePath (torusRecord hd hs he hm hz hcl).SymProduct) D' J' := by
  set D := torusRecord hd hs he hm hz hcl
  have hψ : ∀ a, IsTwist D (twistDiffeo a) := isTwist_torusRecord hd hs he hm hz hcl hl hu hzre
  obtain ⟨J₀, hdata, -⟩ := id he
  have hN : ∀ a, IsNearlySymmetric (range ∘ lower) (range ∘ upper) B V g
      (movedStructure (D := D) symTwist a) := fun a =>
    ⟨hdata, isNearlySymmetricPathFor_moved a hV hdata.2.2.2.2.2.2⟩
  refine ⟨twistedDiagram D (twistDiffeo 1) (hψ 1), fun _ => movedStructure (D := D) symTwist 1,
    (twistDiffeo 1).symm.toHomeomorph,
    isImageDiagram_twisted (hψ 1) _ fun p => (twistDiffeo 1).apply_symm_apply p,
    not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero),
    isJoinedByDeformation_twisted (D := D) (ψ := twistDiffeo) (Φ := symTwist) hψ twist_zero
      symTwist_zero continuous_twistTangent
      (continuous_twistTangent.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd))
      carries_symTwist hU (fun a => ⟨hN a, hN a⟩) hreg⟩

end FloerTheory.MovingStructure
