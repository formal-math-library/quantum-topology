/-
The conjugates of sphere-free neighbourhoods of the complex structure.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.HeegaardFloer.Conjugation.Multiplicity
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer
import Mathlib.Tactic

/-!
# Conjugates of sphere-free neighbourhoods

The conjugate of a holomorphic sphere `(u, v)` is `(F ∘ u ∘ c, F ∘ v ∘ c)` with `c z = -z̄`: it is
holomorphic for the conjugate field and of the class of the positive generator.  So a contractible
open neighbourhood of the complex structure without such spheres at the generators is carried to
one of the conjugate data.

## Main results

* `HeegaardFloer.Conjugation.IsConjugateTriple.exists_isNeighbourhood`: the transfer.
* `FloerAnalysis.GenericPaths.IsNeighbourhoodFor.conjugate`: for conjugate diagrams.
-/

open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

open SymmetricProductSpace ModuliTransport

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ} {h : S ≃ₜ S'}

/-- The map `z ↦ F (w (-z̄))` of the plane. -/
noncomputable def conjPlane (f : C(SymmetricProductSpace S d, SymmetricProductSpace S' d))
    (w : C(ℂ, SymmetricProductSpace S d)) : C(ℂ, SymmetricProductSpace S' d) :=
  f.comp (w.comp ⟨fun z => -conj z, by fun_prop⟩)

/-- The conjugate of a map of the plane that is holomorphic for the conjugate of `G` is
holomorphic for `G`, read backwards. -/
theorem holomorphic_conjPlane (hh : IsAntiBiholomorphic h)
    {G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {w : C(ℂ, SymmetricProductSpace S d)}
    (hw : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ w)
    (hhol : ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w z Complex.I =
      G (w z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w z (1 : ℂ))) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (conjPlane (symMap h d) w) ∧
      ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (conjPlane (symMap h d) w) z Complex.I =
        conjField hh G (conjPlane (symMap h d) w z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (conjPlane (symMap h d) w) z (1 : ℂ)) := by
  set c : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ) with hc
  have hcs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c := c.contDiff.contMDiff
  refine ⟨(contMDiff_symHomeomorph hh).comp (hw.comp hcs), fun z => ?_⟩
  set D : ℂ →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w (c z) with hD
  have hwd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w (c z) D :=
    (hw.mdifferentiableAt (by simp)).hasMFDerivAt
  have hall := (((contMDiff_symHomeomorph hh).mdifferentiableAt (by simp)).hasMFDerivAt
    (x := w (c z))).comp z (hwd.comp z c.hasMFDerivAt)
  have hval : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (conjPlane (symMap h d) w) z v :
      Fin d → ℂ) = symDeriv h (w (c z)) (D (c v)) := fun v =>
    DFunLike.congr_fun hall.mfderiv v
  have h1 : c 1 = -1 := by simp [hc]
  have hI : c Complex.I = Complex.I := by simp [hc]
  have key : conjField hh G (symHomeomorph h d (w (c z))) (symDeriv h (w (c z)) (D (-1))) =
      -symDeriv h (w (c z)) (G (w (c z)) (D (-1))) :=
    conjPath_symDeriv hh (fun _ => G) 0 (w (c z)) (D (-1))
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (conjPlane (symMap h d) w) z Complex.I : Fin d → ℂ) =
    conjField hh G (symHomeomorph h d (w (c z))) _
  rw [hval, hI]
  refine Eq.trans ?_ ((congrArg (conjField hh G (symHomeomorph h d (w (c z))))
    ((hval 1).trans (by rw [h1]))).trans key).symm
  have h2 : D Complex.I = G (w (c z)) (D 1) := hhol (c z)
  have h3 : G (w (c z)) (D (-1)) = -(D Complex.I) := by
    rw [h2, map_neg D]
    exact (G (w (c z))).map_neg _
  exact ((congrArg (fun x => -symDeriv h (w (c z)) x) h3).trans
    ((congrArg Neg.neg (map_neg _ _)).trans (neg_neg _))).symm

namespace IsConjugateTriple

variable {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {a' b' : Fin d → Set S'} {B' : Set S'} {V' : Set (SymmetricProductSpace S' d)}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (H : IsConjugateTriple h a b B V g a' b' B' V' g')

include H

/-- The conjugation of fields is continuous on the almost complex structures. -/
theorem continuousOn_conjField :
    ContinuousOn (conjField H.anti.symm)
      {G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) |
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ => G} := by
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
  set A := {G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) |
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ => G}
  have h0 : @Continuous A (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))
      inferInstance (smoothPathTopology _) fun G _ => G.1 :=
    (@continuous_induced_dom
      (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))
      (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) (fun G _ => G)
      (smoothPathTopology _)).comp continuous_subtype_val
  exact (continuous_conjPath H.anti.symm).comp
    (Continuous.subtype_mk h0 (p := fun J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S' d) => IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) fun G => G.2)

/-- **Sphere-free neighbourhoods correspond.** -/
theorem exists_isNeighbourhood {z : S}
    (htor : torus a' ∩ torus b' ⊆ symHomeomorph h d '' (torus a ∩ torus b))
    {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hU : FloerAnalysis.GenericPaths.IsNeighbourhood SymmetricProductSpace.mk a b z
      {F | IsNearlySymmetric a b B V g F} U) :
    ∃ U', FloerAnalysis.GenericPaths.IsNeighbourhood SymmetricProductSpace.mk a' b' (h z)
        {F | IsNearlySymmetric a' b' B' V' g' F} U' ∧
      ∀ G ∈ U, conjField H.anti G ∈ U' := by
  obtain ⟨⟨W, hW, hUW⟩, hi, hcontr, hfree⟩ := hU
  obtain ⟨O, hO, hOA⟩ := continuousOn_iff'.1 H.continuousOn_conjField W hW
  have hback : ∀ G, IsNearlySymmetric a' b' B' V' g' G → (G ∈ O ↔ conjField H.anti.symm G ∈ W) :=
    fun G hG => ⟨fun hGO => ((Set.ext_iff.1 hOA G).2 ⟨hGO, hG.2.1⟩).1,
      fun hGW => ((Set.ext_iff.1 hOA G).1 ⟨hGW, hG.2.1⟩).1⟩
  have hinv : ∀ G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      conjField H.anti.symm (conjField H.anti G) = G := fun G =>
    congrFun (conjPath_symm_conjPath H.anti fun _ => G) 0
  have hinv' : ∀ G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d),
      conjField H.anti (conjField H.anti.symm G) = G := fun G =>
    congrFun (conjPath_symm_conjPath H.anti.symm fun _ => G) 0
  let U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :=
    {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) |
      IsNearlySymmetric a' b' B' V' g' F} ∩ O
  have hfwd : ∀ G ∈ U, conjField H.anti G ∈ U' :=
    fun G hG => by
      rw [hUW] at hG
      refine ⟨H.isNearlySymmetric_conjField hG.1, (hback _ (H.isNearlySymmetric_conjField hG.1)).2 ?_⟩
      rw [hinv]
      exact hG.2
  have hbwd : ∀ G ∈ U', conjField H.anti.symm G ∈ U :=
    fun G hG => by
      rw [hUW]
      exact ⟨H.symm.isNearlySymmetric_conjField hG.1, (hback G hG.1).1 hG.2⟩
  refine ⟨U', ⟨⟨O, hO, rfl⟩, ?_, ?_, fun F hF u v huv hmem => ?_⟩, hfwd⟩
  · have := hfwd _ hi
    rwa [conjField_complexStructure] at this
  · let e : U ≃ₜ U' :=
      { toFun := fun G => ⟨conjField H.anti G, hfwd G G.2⟩
        invFun := fun G => ⟨conjField H.anti.symm G, hbwd G G.2⟩
        left_inv := fun G => Subtype.ext (hinv G)
        right_inv := fun G => Subtype.ext (hinv' G)
        continuous_toFun := (((H.symm.continuousOn_conjField).mono fun G (hG : G ∈ U) =>
          ((hUW ▸ hG : G ∈ {F | IsNearlySymmetric a b B V g F} ∩ W)).1.2.1).domRestrict).subtype_mk _
        continuous_invFun := ((H.continuousOn_conjField.mono fun G (hG : G ∈ U') =>
          hG.1.2.1).domRestrict).subtype_mk _ }
    exact e.symm.contractibleSpace
  · obtain ⟨hglue, hw, P, Q, hPQ, hP, hQ, hoff, hmult⟩ := huv
    let c : C(unitInterval × ℂ, unitInterval × ℂ) := ⟨fun a => (a.1, -conj a.2), by fun_prop⟩
    have hw' : ∀ w ∈ ({u, v} : Set C(ℂ, SymmetricProductSpace S' d)),
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (conjPlane (symMap h.symm d) w) ∧
          ∀ ζ : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (conjPlane (symMap h.symm d) w) ζ Complex.I =
            conjField H.anti.symm F (conjPlane (symMap h.symm d) w ζ)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (conjPlane (symMap h.symm d) w) ζ (1 : ℂ)) :=
      fun w hm => holomorphic_conjPlane H.anti.symm (hw w hm).1 (hw w hm).2
    refine hfree (conjField H.anti.symm F) (hbwd F hF) (conjPlane (symMap h.symm d) u)
      (conjPlane (symMap h.symm d) v) ⟨fun ζ hζ => ?_, ?_, (symMap h.symm d).comp (P.comp c),
        (symMap h.symm d).comp (Q.comp c), fun t ζ hζ => ?_, ?_, ?_, fun ζ hζ p hp k hk => ?_, ?_⟩ ?_
    · show symHomeomorph h.symm d (u (-conj ζ)) = symHomeomorph h.symm d (v (-conj ζ⁻¹))
      rw [hglue (-conj ζ) (by simpa using hζ)]
      simp [inv_neg]
    · rintro w (rfl | rfl)
      exacts [hw' u (Set.mem_insert _ _), hw' v (Set.mem_insert_of_mem _ rfl)]
    · show symHomeomorph h.symm d (P (t, -conj ζ)) = symHomeomorph h.symm d (Q (t, -conj ζ⁻¹))
      rw [hPQ t (-conj ζ) (by simpa using hζ)]
      simp [inv_neg]
    · rw [← hP]
      rfl
    · rw [← hQ]
      rfl
    · refine hoff (-conj ζ) (by simpa using hζ) (h ∘ p) ?_ k (congrArg h hk)
      rw [← symHomeomorph_mk, hp]
      exact (symHomeomorph h d).apply_symm_apply _
    · have h1 := hasMultiplicity_conjDisk H.anti.symm hmult
      rw [h.symm_apply_apply] at h1
      exact h1
    · show symHomeomorph h.symm d (u (-conj 0)) ∈ torus a ∩ torus b
      rw [map_zero, neg_zero]
      obtain ⟨x, hx, hxu⟩ := htor hmem
      rw [← hxu]
      exact ((symHomeomorph h d).symm_apply_apply x).symm ▸ hx

end IsConjugateTriple

end Conjugation
end HeegaardFloer

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.Conjugation

variable {X : BasedThreeManifold}

/-- **The conjugate diagram has the conjugate neighbourhoods.** -/
theorem GenericPaths.IsNeighbourhoodFor.conjugate {D : AnalyticDiagram X.orientation}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hU : GenericPaths.IsNeighbourhoodFor D U) :
    ∃ U', GenericPaths.IsNeighbourhoodFor (conjugateDiagram D) U' ∧
      ∀ G ∈ U, conjField (isAntiBiholomorphic_conjugateHomeomorph D) G ∈ U' := by
  refine (isConjugateTriple_conjugateDiagram D).exists_isNeighbourhood ?_ hU
  rw [image_inter (symHomeomorph (conjugateHomeomorph D) _).injective,
    image_torus (conjugateHomeomorph D) (σ := Equiv.refl _) (b := range ∘ D.upper)
      (a' := range ∘ (conjugateDiagram D).lower) (fun k => range_comp (conjugateHomeomorph D) (D.upper k)),
    image_torus (conjugateHomeomorph D) (σ := Equiv.refl _) (b := range ∘ D.lower)
      (a' := range ∘ (conjugateDiagram D).upper) (fun k => range_comp (conjugateHomeomorph D) (D.lower k)), inter_comm]

end FloerAnalysis
