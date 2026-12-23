/-
The bundle of a model connection over a cobordism is marked by the sheet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Marked
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Turns
import Canon.Lemmas.FurtherProofs.SingularCobordism.Bundle
import Canon.Lemmas.FurtherProofs.SingularCobordism.DiscCircles

/-!
# The marking of a cobordism

The bundle of a model connection for a surface and a sheet in `ℝ × S³` is twisted along the surface,
and the lift to the unit quaternions by constants does not extend over the sheet.

## Main results

* `FurtherProofs.Orbifold.IsStructureOf.isMarking`: the sheet.
* `FurtherProofs.Orbifold.IsCobordism.isMarked`: the bundle.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Set SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsDiscChart)
open FurtherProofs.Orbifold.Official (IsFlatAt)

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

attribute [local instance] fact_finrank_four

variable {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The zeros of an equation are flat. -/
private theorem isFlatAt_preimage {Z V : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (hζ : IsSurfaceFunctionOn Z V ζ) {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hV : cylinderPoint q ∈ V) (hZ : cylinderPoint q ∈ Z) : IsFlatAt (cylinderPoint ⁻¹' Z) q := by
  have hT : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2 := by simp
  have hζs := eventually_cylinderPoint_mem hζ.1 hV
  obtain ⟨t, ht, ht0⟩ := exists_coordinates hT (surjective_mfderiv_onCylinder hζ hV hZ)
  obtain ⟨Φ, hΦq, hΦ⟩ := isLocalDiffeomorphAt_prodMk hT
    (hζs.mono fun z hz => contMDiffAt_onCylinder hζ hz) ht ht0
  obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 hζs
  refine ⟨2, Φ.toOpenPartialHomeomorph.restrOpen O hOo, ⟨hΦq, hqO⟩, fun z hz => ?_⟩
  refine (hζ.2.2.1 _ _ (norm_toQuaternion_coe _) (hO z hz.2)).symm.trans ?_
  exact Eq.congr_left (congrArg Prod.fst (hΦ hz.1))

variable (hD : IsStructureOf D S G) (hP : IsSheet S P)
include hD

theorem IsStructureOf.singularSet_eq : singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
    (ConeManifold D) = {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ S} :=
  ConeManifold.singularSet_eq.trans (Set.ext hD.mem_zeros_iff)

include hP

/-- The sheet of a cobordism is a marking of the orbifold. -/
theorem IsStructureOf.isMarking :
    IsMarking 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ P} where
  isFlatAt_singularSet {x} hx := by
    rw [hD.singularSet_eq] at hx ⊢
    obtain ⟨k, hk⟩ := D.exists_mem_source x
    obtain ⟨U, ζ, Q, hU, hζ, -⟩ := hD.exists_isCoverMetric hk
    exact isFlatAt_preimage hζ hU hx
  isFlatAt {x} hx hxS := by
    rw [hD.singularSet_eq] at hxS
    obtain ⟨V, ζ, hV, hζ⟩ := hP.exists_isSurfaceFunctionOn ⟨hx, hxS⟩
    exact isFlatAt_preimage hζ hV hx
  isNonseparating := by
    obtain ⟨T, -⟩ := ConeManifold.exists_isPositiveOver D sphereFrame.cylinder
    rw [hD.singularSet_eq]
    exact ⟨(hD.isThin hP T).dense_compl, (hD.isThin hP T).isPreconnected_diff⟩

variable (hA : IsSingularModelAlong S P A)
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  (hF : IsCobordism (sliceComplement S P) G A R F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
include hF

omit hP in
/-- The sections of the bundle turn around the surface and the sheet with the holonomy. -/
private theorem IsCobordism.hasTurns {x : ConeManifold D}
    {e : OpenPartialHomeomorph (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D))
      (EuclideanSpace ℝ (Fin 2) × ℂ)} {f : EuclideanSpace ℝ (Fin 2) → ℂ → ℝ × ℍ[ℝ]} {m : ℕ}
    {l : Filter ℍ[ℝ]} (he : IsDiscChart A (cylinderPoint ∘ toManifold (D := D))
      (coverComplement D S P) m l e f (lift x))
    (hes : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      e.symm e.target) :
    F.HasTurns x (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪
      {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ P})ᶜ l := by
  intro s hs U hU K hK ε hε
  obtain ⟨γ, u, h1, h2, h3, h4, h5, h6⟩ := he.exists_circle hes hF.isReading
    (InstantonKnot.isConnectionOn_cylinderForm hF.isSmoothOver hF.isReading.isOpen (fun q hq =>
      ⟨fun h => by simpa [h] using hq.1, hq⟩) fun μ t x hx => hF.re_eq_zero μ hx)
    (fun z hz => mem_sliceComplement hz) (s := fun i => s i ∘ proj)
    (fun i => MetricBundle.isSmoothAt_proj.1 (by rw [proj_lift]; exact hs i))
    (continuous_proj.continuousAt.preimage_mem_nhds (by rwa [proj_lift])) hK hε
  refine ⟨proj ∘ γ, u, continuous_proj.comp h1, h2, h3,
    isClosedEmbedding_cylinderPoint.injective h4, h5, fun τ => ⟨⟨(h6 τ).1.1, ?_⟩, (h6 τ).2⟩⟩
  rw [hD.singularSet_eq]
  exact (h6 τ).1.2

include hA

/-- **The bundle of a model connection over a cobordism is marked by the sheet.** -/
theorem IsCobordism.isMarked : F.IsMarked {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ P}
      (fun _ : Unit => (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪
        {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ P})ᶜ) fun _ _ => 1 := by
  have hp : Continuous (toManifold (D := D)) := contMDiff_toManifold.continuous
  have hl {x : ConeManifold D} (Z : Set (ℝ × ℍ[ℝ])) : cylinderPoint (toManifold (lift x :
      Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D))) ∈ Z ↔
        (x.1, toQuaternion x.2) ∈ Z := .of_eq (congrArg (cylinderPoint · ∈ Z) (proj_lift x))
  refine ⟨⟨fun _ => ?_, iUnion_const _, fun _ => ⟨fun _ => norm_one, fun x hx q => ?_⟩,
    fun _ _ => continuousOn_const⟩, fun {x} hx => ?_, fun {x} hx hxS => ?_⟩
  · rw [hD.singularSet_eq]
    exact (hD.isClosed_preimage.union (hP.1.preimage
      contMDiff_cylinderPoint.continuous)).isOpen_compl
  · rw [hD.singularSet_eq] at hx
    obtain ⟨k, hk, h2⟩ := hF.isReading.exists_gauge (y := lift x)
      (mem_sliceComplement ((hl _).not.2 hx))
    have h3 : F.IsSmoothAt (fun _ => q) x := by
      rw [← proj_lift (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) x, MetricBundle.isSmoothAt_proj]
      refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
        ((contMDiffAt_const (c := q)).congr_of_eventuallyEq ?_)
      filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using (h2 z hz).2.2.1 _
    simpa using h3
  · rw [hD.singularSet_eq] at hx
    obtain ⟨w, U, ζ, Q, hU, hζ, -, hw⟩ := hD.exists_isRootAt (lift x)
    obtain ⟨e, f, he, hes, -⟩ := exists_isDiscChart_of_mem_surface hA hP hp (by simp) hζ hU
      ((hl S).2 hx) hw (.of_forall fun _ => trivial)
    exact (hF.hasTurns hD he hes.2).isTwistedAt (tendsto_comap.eventually
      (continuous_abs.continuousAt.eventually (ge_mem_nhds (by simp))))
  · rw [hD.singularSet_eq] at hxS
    obtain ⟨V, ζ, hV, hζ⟩ := hP.exists_isSurfaceFunctionOn ⟨hx, hxS⟩
    have hyS := (hl S).not.2 hxS
    obtain ⟨e, f, he, hes, -⟩ := exists_isDiscChart_of_mem_sheet hA hD.isClosed_preimage hP hp hζ
      ((hl V).2 hV) ((hl P).2 hx) hyS (isLocalDiffeomorphAt_toManifold
        (hD.mem_regular_iff.2 hyS)) (.of_forall fun _ => trivial)
    exact (hF.hasTurns hD he hes.2).isOddAt
      (Quaternion.continuous_re.continuousAt.eventually (gt_mem_nhds (by simp)))

end FurtherProofs.Orbifold
