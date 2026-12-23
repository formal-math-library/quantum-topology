/-
The conjugate of a pointed Heegaard diagram with analytic data exists.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.PushedMetric
import Canon.Lemmas.HeegaardFloer.Conjugation.ConjugateSurface
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer
import Canon.Lemmas.HeegaardFloer.Exchange

/-!
# The conjugate diagram

From a diagram `(Σ, α, β, z)` with analytic data the diagram `(-Σ, β, α, z)` is constructed: the
two handlebodies and the two families of circles change places, the Riemann surface is replaced
by its conjugate, and marked points, open set and metric are carried over by the identity.

## Main definitions

* `HeegaardFloer.Conjugation.conjugateDiagram D`: the conjugate diagram.
* `HeegaardFloer.Conjugation.conjugateHomeomorph D`: the identity onto its surface.

## Main results

* `HeegaardFloer.Conjugation.isConjugateDiagram_conjugateDiagram`: it is a conjugate of `D`.
* `HeegaardFloer.Conjugation.isConjugateTriple_conjugateDiagram`: its analytic data are the
  images of those of `D`.
* `HeegaardFloer.Conjugation.holdsForGenericPath_conjugateDiagram`: generic properties of paths
  pass to it.
-/

open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

section Structure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of a curve on the conjugate surface is the conjugate of its velocity. -/
theorem velocity_toConj (c : Circle → S) (s : Circle) :
    velocity (toConj S ∘ c) s = conj (velocity c s) :=
  deriv.star

/-- An identification with the conjugate surface, read backwards, is smooth. -/
theorem contMDiff_toConj_symm [RiemannSurface S] :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (toConj S).symm :=
  (isAntiBiholomorphic_toConj (S := S)).contMDiff_symm

variable [RiemannSurface S] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M} {ι : S → M}

/-- A complex structure on a Heegaard surface gives the opposite one for the exchanged
handlebodies. -/
theorem isSurfaceComplexStructure_toConj (h : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    IsSurfaceComplexStructure o g H₂ H₁ (ι ∘ (toConj S).symm) where
  isHeegaardSplitting := h.isHeegaardSplitting.symm
  isEmbedding := h.isEmbedding.comp (toConj S).symm.isEmbedding
  contMDiff := h.contMDiff.comp contMDiff_toConj_symm
  injective_mfderiv x := by
    rw [mfderiv_comp x (h.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_toConj_symm.mdifferentiableAt (by simp))]
    exact (h.injective_mfderiv _).comp
      ((isAntiBiholomorphic_toConj (S := S)).symm.injective_mfderiv x)
  range_eq := by
    rw [(toConj S).symm.surjective.range_comp, h.range_eq, inter_comm]
  frame c c' s t ε hc hc' hx := by
    have e : velocity c s = conj (velocity ((toConj S).symm ∘ c) s) :=
      velocity_toConj ((toConj S).symm ∘ c) s
    have e' : velocity c' t = conj (velocity ((toConj S).symm ∘ c') t) :=
      velocity_toConj ((toConj S).symm ∘ c') t
    have hpos := h.frame ((toConj S).symm ∘ c') ((toConj S).symm ∘ c) t s ε
      (fun h0 => hc' (by rw [e', h0, map_zero])) (fun h0 => hc (by rw [e, h0, map_zero]))
      hx.symm
    rw [e, e', Complex.conj_conj, mul_comm (velocity _ s)]
    exact hpos

end Structure

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The diagram with exchanged handlebodies and circles on the conjugate surface is a complex
Heegaard diagram. -/
theorem isComplexHeegaardDiagram_conjugate :
    IsComplexHeegaardDiagram o D.genus 1 D.upperBody D.lowerBody
      (fun i => (D.inclusion ∘ (toConj D.Surface).symm) ∘ (toConj D.Surface ∘ D.upper i))
      (fun i => (D.inclusion ∘ (toConj D.Surface).symm) ∘ (toConj D.Surface ∘ D.lower i))
      (fun _ => (D.inclusion ∘ (toConj D.Surface).symm) (toConj D.Surface D.basepoint))
      (D.inclusion ∘ (toConj D.Surface).symm) where
  isPointed := isPointedHeegaardDiagram_exchange D.isDiagram.isPointed
  complexStructure := isSurfaceComplexStructure_toConj D.isDiagram.complexStructure
  lower_isSmoothEmbedding := D.isDiagram.upper_isSmoothEmbedding
  upper_isSmoothEmbedding := D.isDiagram.lower_isSmoothEmbedding
  exists_crossing i j s t heq :=
    (D.isDiagram.exists_crossing j i t s heq.symm).imp fun _ hε => hε.symm

/-- The metric of the conjugate diagram: the image of the metric of the diagram. -/
noncomputable def conjugateMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ConjSurface D.Surface => TangentSpace 𝓘(ℝ, ℂ) p :=
  Classical.choose (FloerAnalysis.Transport.exists_metric_map
    (surfaceDiffeomorph (isAntiBiholomorphic_toConj (S := D.Surface))) D.metric)

/-- The values of the metric of the conjugate diagram. -/
theorem conjugateMetric_spec (x : D.Surface) (v w : ℂ) :
    (conjugateMetric D).inner (toConj D.Surface x) (surfaceDeriv (toConj D.Surface) x v)
      (surfaceDeriv (toConj D.Surface) x w) = D.metric.inner x v w :=
  Classical.choose_spec (FloerAnalysis.Transport.exists_metric_map
    (surfaceDiffeomorph (isAntiBiholomorphic_toConj (S := D.Surface))) D.metric) x v w

/-- The data carried to the conjugate surface, with the families exchanged, are the images of
the data of the diagram. -/
theorem isConjugateTriple_exchange :
    IsConjugateTriple (toConj D.Surface) (range ∘ D.lower) (range ∘ D.upper) D.marked
      D.nearDiagonal D.metric
      (range ∘ fun i => toConj D.Surface ∘ D.upper i)
      (range ∘ fun i => toConj D.Surface ∘ D.lower i) (toConj D.Surface '' D.marked)
      (symHomeomorph (toConj D.Surface) (D.genus + 1 - 1) '' D.nearDiagonal)
      (conjugateMetric D) where
  anti := isAntiBiholomorphic_toConj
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
  metric_eq := conjugateMetric_spec D

/-- No holomorphic sphere through a generator of the exchanged diagram on the conjugate surface
is non-constant, as its conjugate is one of the diagram. -/
theorem sphere_eq_const_conjugate
    (u v : ℂ → SymmetricProductSpace (ConjSurface D.Surface) (D.genus + 1 - 1))
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) v)
    (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 ∈ torus (range ∘ fun i => toConj D.Surface ∘ D.upper i) ∩
      torus (range ∘ fun i => toConj D.Surface ∘ D.lower i)) (z : ℂ) : u z = u 0 := by
  have hh := (isAntiBiholomorphic_toConj (S := D.Surface)).symm
  set F := symHomeomorph (toConj D.Surface) (D.genus + 1 - 1) with hF
  have hol : ∀ f : ℂ → SymmetricProductSpace (ConjSurface D.Surface) (D.genus + 1 - 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) f →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ)
        fun z : ℂ => F.symm (f (conj z)) := by
    intro f hf z
    obtain ⟨c, hc, c', hc', hs, ht, heq⟩ := exists_chart_symHomeomorph hh (f (conj z))
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) (c ∘ f) (conj z) :=
      (mdifferentiableAt_atlas (I := 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ)) hc hs).comp _ (hf _)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => conjPi _ (c (f (conj w)))) z :=
      differentiableAt_pi.2 fun i => differentiableAt_conj_conj_iff.2
        (differentiableAt_pi.1 (mdifferentiableAt_iff_differentiableAt.1 h1) i)
    refine ((mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ)) hc' ht).comp
      (f := fun w : ℂ => conjPi _ (c (f (conj w)))) z
      (mdifferentiableAt_iff_differentiableAt.2 h2)).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun w : ℂ => f (conj w)) z :=
      ((hf (conj z)).continuousAt).comp Complex.continuous_conj.continuousAt
    exact heq.comp_tendsto hcont
  have key := D.sphere_eq_const (fun z => F.symm (u (conj z))) (fun z => F.symm (v (conj z)))
    (hol u hu) (hol v hv)
    (fun z hz => congrArg F.symm ((huv _ fun h => hz ((map_eq_zero _).1 h)).trans
      (congrArg v (map_inv₀ (starRingEnd ℂ) z).symm)))
    ?_ (conj z)
  · simpa using key
  · rw [map_zero]
    obtain ⟨hu0, hl0⟩ := h0
    rw [← image_torus (toConj D.Surface) (σ := Equiv.refl _) (b := range ∘ D.upper)
      (a' := range ∘ fun i => toConj D.Surface ∘ D.upper i) fun k => range_comp _ _] at hu0
    rw [← image_torus (toConj D.Surface) (σ := Equiv.refl _) (b := range ∘ D.lower)
      (a' := range ∘ fun i => toConj D.Surface ∘ D.lower i) fun k => range_comp _ _] at hl0
    obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyu⟩⟩ := hu0, hl0
    obtain rfl : x = y := F.injective (hxu.trans hyu.symm)
    show F.symm (u 0) ∈ _
    rw [← hxu, F.symm_apply_apply]
    exact ⟨hy, hx⟩

/-- **The conjugate diagram** `(-Σ, β, α, z)` with the analytic data of the diagram. -/
noncomputable def conjugateDiagram : AnalyticDiagram o where
  genus := D.genus
  lowerBody := D.upperBody
  upperBody := D.lowerBody
  Surface := ConjSurface D.Surface
  inclusion := D.inclusion ∘ (toConj D.Surface).symm
  lower i := toConj D.Surface ∘ D.upper i
  upper i := toConj D.Surface ∘ D.lower i
  basepoint := toConj D.Surface D.basepoint
  isDiagram := isComplexHeegaardDiagram_conjugate D
  sphere_eq_const := sphere_eq_const_conjugate D
  marked := toConj D.Surface '' D.marked
  nearDiagonal := symHomeomorph (toConj D.Surface) (D.genus + 1 - 1) '' D.nearDiagonal
  metric := conjugateMetric D
  exists_isNearlySymmetric := D.exists_isNearlySymmetric.elim fun _ hJ =>
    ⟨_, (isConjugateTriple_exchange D).isNearlySymmetric_conjField hJ⟩
  meetsEveryRegion x hx := by
    have hU := (isConjugateTriple_exchange D).union_eq
    obtain ⟨p, rfl⟩ := (toConj D.Surface).surjective x
    rw [hU] at hx ⊢
    have hp : p ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := fun h => hx ⟨p, h, rfl⟩
    obtain ⟨z, hz, hzc⟩ := D.meetsEveryRegion p hp
    refine ⟨toConj D.Surface z, mem_image_of_mem _ hz, ?_⟩
    rw [← Set.image_compl_eq (toConj D.Surface).bijective,
      ← (toConj D.Surface).image_connectedComponentIn hp]
    exact mem_image_of_mem _ hzc
  basepoint_mem_marked := mem_image_of_mem _ D.basepoint_mem_marked
  disjoint_closure := by
    rw [(isConjugateTriple_exchange D).torus_eq,
      ← (symHomeomorph (toConj D.Surface) (D.genus + 1 - 1)).image_closure]
    exact disjoint_image_of_injective
      (symHomeomorph (toConj D.Surface) (D.genus + 1 - 1)).injective D.disjoint_closure

/-- The identity of the surface, onto the surface of the conjugate diagram. -/
noncomputable def conjugateHomeomorph : D.Surface ≃ₜ (conjugateDiagram D).Surface :=
  toConj D.Surface

/-- The identity onto the surface of the conjugate diagram is antiholomorphic. -/
theorem isAntiBiholomorphic_conjugateHomeomorph :
    IsAntiBiholomorphic (conjugateHomeomorph D) :=
  isAntiBiholomorphic_toConj

/-- **The conjugate diagram is a conjugate of the diagram.** -/
theorem isConjugateDiagram_conjugateDiagram :
    IsConjugateDiagram D (conjugateDiagram D) (conjugateHomeomorph D) :=
  ⟨rfl, rfl, rfl, rfl, (isAntiBiholomorphic_conjugateHomeomorph D).apply, rfl, rfl, rfl⟩

/-- The analytic data of the conjugate diagram are the images of those of the diagram. -/
theorem isConjugateTriple_conjugateDiagram :
    IsConjugateTriple (conjugateHomeomorph D) (range ∘ D.lower) (range ∘ D.upper) D.marked
      D.nearDiagonal D.metric (range ∘ (conjugateDiagram D).lower)
      (range ∘ (conjugateDiagram D).upper) (conjugateDiagram D).marked
      (conjugateDiagram D).nearDiagonal (conjugateDiagram D).metric :=
  isConjugateTriple_exchange D

/-- **Generic properties of paths pass to the conjugate diagram**: a property of the conjugates
of the paths with a generic property is generic. -/
theorem holdsForGenericPath_conjugateDiagram {P : D.StructurePath → Prop}
    {P' : (conjugateDiagram D).StructurePath → Prop}
    (hP : ∀ J, P J → P' (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J))
    (hgen : D.HoldsForGenericPath P) : (conjugateDiagram D).HoldsForGenericPath P' := by
  obtain ⟨U, hU, hi, hm⟩ := hgen
  exact (isConjugateTriple_conjugateDiagram D).exists_model_conjPath hU hi hP hm

/-- Generic properties of paths of the conjugate diagram pass back to the diagram. -/
theorem holdsForGenericPath_of_conjugateDiagram {P : D.StructurePath → Prop}
    {P' : (conjugateDiagram D).StructurePath → Prop}
    (hP : ∀ J, P' J → P (conjPath (isAntiBiholomorphic_conjugateHomeomorph D).symm J))
    (hgen : (conjugateDiagram D).HoldsForGenericPath P') : D.HoldsForGenericPath P := by
  obtain ⟨U, hU, hi, hm⟩ := hgen
  exact (isConjugateTriple_conjugateDiagram D).symm.exists_model_conjPath hU hi hP hm

end Conjugation
end HeegaardFloer
