import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.Links2.HolomorphicPolygon.Deformations
import Canon.Lemmas.Links2.HolomorphicPolygon.FieldCoordinates
import Canon.Lemmas.Links2.HolomorphicPolygon.SmoothlyRegular

/-!
# Triangles with a sign are regular

A holomorphic triangle has a sign only if the linearised equation is invertible in a frame along it.
So it is smoothly regular.

## Main results

* `Published2.Links.HolomorphicPolygon.isSmoothlyRegular_of_surjOn`: a triangle is smoothly
  regular if the linearised equation is onto in a frame.
* `Published2.Links.HolomorphicPolygon.isSmoothlyRegular_of_hasTriangleSign`: it is so if it has a
  sign.
* `Published2.Links.HolomorphicPolygon.isSmoothlyTransverse_of_hasTriangleSign`: transversality.
-/

open scoped Manifold ContDiff

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (triangleStrip triangleSections triangleTargets triangleOperator
  frameStructure IsOverTriangle IsTriangleLinearization TriangleOrientation)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- A smooth family is smooth in a frame along a triangle. -/
theorem contDiffOn_frameStructure {r : StripRep d X} (hr : IsFramedOn r triangleStrip)
    (hK : IsSmoothTriangleFamily K) : ContDiffOn ℝ ∞ (frameStructure r K) triangleStrip := by
  refine contDiffOn_clm_apply.2 fun w => contDiffOn_coframe hr ?_
  have hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q => (⟨r.map q, r.frame q w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) triangleStrip :=
    hr.2.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun q hq => ⟨hq, mem_univ _⟩
  exact hK.comp (contDiffOn_stripPoint.contMDiffOn.prodMk hw)
    fun q hq => ⟨continuousOn_stripPoint_triangle.2 hq, mem_univ _⟩

variable {Tα Tβ Tγ : Set X} {u : C(closedBall (0 : ℂ) 1, X)} (hK : IsSmoothTriangleFamily K)
  (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)

include hK hsq

/-- **Regular triangles.**  A holomorphic triangle is regular if the linearised equation is onto the
decaying right-hand sides in a frame along it. -/
theorem isSmoothlyRegular_of_surjOn {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    {r : StripRep d X}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) (hr : IsOverTriangle r K ψ)
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    (hlin : IsTriangleLinearization r K)
    (h : SurjOn (triangleOperator r K) (triangleSections d) (triangleTargets d)) :
    IsSmoothlyRegular K triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u := by
  obtain ⟨hW, -, -, he⟩ := id hu
  have hfr := isFramedOn_triangle hr
  have hsm := contMDiffOn_frameField hfr hmap (ζ := 0) contDiffOn_const
  rw [WhitneyPolygon.range_triangleVertices] at hsm
  refine ⟨(WhitneyPolygon.isSmoothTriangle_iff Tα Tβ Tγ K x y v u
      fun z hz => hsq z ⟨ball_subset_closedBall hz, by
        rintro (rfl | rfl | rfl) <;> simp at hz⟩).1
    ⟨hW, (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ))).comp_contMDiffOn hsm, he⟩,
    fun η hη ⟨s, hs, hs0⟩ => ?_⟩
  obtain ⟨ζ, hζ, hζη⟩ := h (stripSource_mem hfr hmap (contDiffOn_frameStructure hfr hK) hη hs hs0).1
  refine ⟨frameField (diskExtension u) r ζ, frameField_mem_deformations hr hW hmap hζ,
    fun z hz => ?_⟩
  obtain ⟨hq, hqz⟩ := exists_stripPoint_eq hz
  have key := (triangleOperator_eq_stripSource_iff hr hlin (η := η) hu hmap hsq
    (hζ.1.2.1.mono FarFloer.Signs.openStrip_subset_triangleStrip)
    (fun q hq => frameField_stripPoint _ _ (FarFloer.Signs.openStrip_subset_triangleStrip hq)) hq).1
    (congrFun hζη _)
  rwa [hqz] at key

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)

/-- **A triangle that is counted with a sign is regular.** -/
theorem isSmoothlyRegular_of_hasTriangleSign {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {ε : ℤ} (h : o.HasTriangleSign K ψ u ε) :
    IsSmoothlyRegular K triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u := by
  obtain ⟨-, hu, r, b, hr, hm, hl, h₀, -, hb, -⟩ := h
  refine isSmoothlyRegular_of_surjOn hK hsq hu hr hm hl fun f hf => ?_
  obtain ⟨⟨ξ, q⟩, ⟨hξ, e⟩, -⟩ := hb.2.2.2.2 f hf 0
  have : IsEmpty (Fin b.m) := h₀ ▸ Fin.isEmpty
  refine ⟨ξ, hξ, ?_⟩
  have h₁ : triangleOperator r K ξ + ∑ j : Fin b.m, q j • b.ψ j = f := congrArg Prod.fst e
  rwa [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h₁

/-- **If all holomorphic triangles have signs**, the moduli spaces are cut out transversally. -/
theorem isSmoothlyTransverse_of_hasTriangleSign
    (h : ∀ (x : ↥(Tα ∩ Tβ)) (y : ↥(Tβ ∩ Tγ)) (v : ↥(Tα ∩ Tγ))
      (ψ : TriangleClass Tα Tβ Tγ (x : X) y v), ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ,
        ∃ ε, o.HasTriangleSign K ψ u ε) :
    IsSmoothlyTransverse K triangleVertices ![Tα, Tβ, Tγ] := by
  intro x v u hu
  obtain ⟨x, y, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
  have hsm := (WhitneyPolygon.isSmoothTriangle_iff Tα Tβ Tγ K x y v u hu.2.1).2 hu
  obtain ⟨hx, hy, hv⟩ := hsm.1.vertices_mem_inter
  obtain ⟨ε, hε⟩ := h ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ _ u (WhitneyPolygon.mem_triangleModuli hsm)
  exact isSmoothlyRegular_of_hasTriangleSign hK hsq o hε

end Published2.Links.HolomorphicPolygon
