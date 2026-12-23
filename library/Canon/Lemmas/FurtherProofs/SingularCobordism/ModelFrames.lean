/-
Smooth frames of model connections near the surface and the sheet.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.DiscFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.SmoothFrames

/-!
# Smooth frames of model connections

A model connection over `ℝ × S³` for a surface and a sheet is a connection on the manifold over the
orbifold of a metric with cone angle `π` along the surface, off a set of codimension two.  Near
every point it has a frame in which it extends smoothly.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.exists_isSmoothFrame`: existence.
-/

open Set Filter Topology Manifold SingularInstanton
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Where a connection on a vector space is smooth, the trivial frame of its pull-back is smooth. -/
theorem isSmoothFrame_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a : V → V →L[ℝ] ℍ[ℝ]} {p : N → V} {D : Set N} {y : N}
    (hp : ContMDiff I 𝓘(ℝ, V) ∞ p) (ha : ∀ᶠ v in 𝓝 (p y), ContDiffAt ℝ ∞ a v) :
    IsSmoothFrame (I := I) (fun z => (a (p z)).comp (mfderiv I 𝓘(ℝ, V) p z)) D 1 y := by
  let e := extChartAt I y
  refine ⟨e, fun v => (a (p (e.symm v))).comp (fderiv ℝ (p ∘ e.symm) v), ?_⟩
  filter_upwards [(chartAt H y).open_source.mem_nhds (mem_chart_source H y),
    hp.continuous.continuousAt.eventually ha] with z hz haz
  have hz' : z ∈ e.source := (extChartAt_source I y).symm ▸ hz
  have h1 : e.symm (e z) = z := e.left_inv hz'
  have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ e z := contMDiffAt_extChartAt' hz
  have h3 : ContDiffAt ℝ ∞ (p ∘ e.symm) (e z) :=
    ((hp _).comp (e z) ((contMDiffOn_extChartAt_symm y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds (e.map_source hz')))).contDiffAt
  refine ⟨h2, (ContDiffAt.comp (g := a) (f := p ∘ e.symm) (e z) (by simpa [h1] using haz)
    h3).clm_comp (h3.fderiv_right (m := ∞) (by simp)), fun _ => ⟨fun q => contMDiffAt_const,
      fun q X => ?_⟩⟩
  have h4 : (p ∘ e.symm) ∘ e =ᶠ[𝓝 z] p := by
    filter_upwards [(chartAt H y).open_source.mem_nhds hz] with w hw
    exact congrArg p (e.left_inv ((extChartAt_source I y).symm ▸ hw))
  have h5 := (mfderiv_comp z (h3.contMDiffAt.mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp))).symm.trans h4.mfderiv_eq
  rw [mfderiv_eq_fderiv] at h5
  have h6 : a (p (e.symm (e z))) (fderiv ℝ (p ∘ e.symm) (e z) (mfderiv I 𝓘(ℝ, E) e z X)) =
      a (p z) (mfderiv I 𝓘(ℝ, V) p z X) := by
    rw [h1]
    exact congrArg (fun L : TangentSpace I z →L[ℝ] V => a (p z) (L X)) h5
  exact (congrArg (fun L : TangentSpace I z →L[ℝ] ℍ[ℝ] => L X) mfderiv_const).trans
    (sub_eq_zero.2 (congrArg (fun v => ⁅v, q⁆) h6)).symm

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothFrame contDiffAt_cylinderForm isSmoothFrame_one)

attribute [local instance] fact_finrank_four

/-- **Smooth frames exist** near all points, also over the surface and the sheet. -/
theorem IsStructureOf.exists_isSmoothFrame {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4} {A : PairPath}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsStructureOf D S G) (hP : IsSheet S P) (hA : IsSingularModelAlong S P A)
    (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) :
    ∃ r, IsSmoothFrame (liftedForm D A) (coverComplement D S P) r y := by
  have hS := hD.isClosed_preimage
  have hW := isOpen_sliceComplement hS (hP.1.preimage contMDiff_cylinderPoint.continuous)
  have hp : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞
    (cylinderPoint ∘ toManifold (D := D)) := contMDiff_cylinderPoint.comp contMDiff_toManifold
  have hE : Nonempty ((ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℂ) :=
    ⟨.ofFinrankEq (by simp)⟩
  -- the points off the surface and the sheet
  have h0 {z} (hz : cylinderPoint (toManifold z) ∉ S ∪ P) :
      ∃ r, IsSmoothFrame (liftedForm D A) (coverComplement D S P) r z := by
    refine ⟨1, isSmoothFrame_one hp (mem_of_superset (hW.mem_nhds ?_) fun q hq =>
      contDiffAt_cylinderForm (isSmoothOver_component hA.1) hW (fun q hq => ⟨?_, hq⟩) hq)⟩
    · have h1 : ‖(cylinderPoint (toManifold z)).2‖ = 1 := norm_toQuaternion_coe _
      change ‖(cylinderPoint (toManifold z)).2‖⁻¹ • (cylinderPoint (toManifold z)).2 ∈
        sliceComplement S P (toManifold z).1
      rw [h1, inv_one, one_smul]
      exact mem_sliceComplement hz
    · rintro h
      simpa [h] using hq.1
  -- the points off the surface
  have h1 {z} (hzS : cylinderPoint (toManifold z) ∉ S) :
      ∃ r, IsSmoothFrame (liftedForm D A) (coverComplement D S P) r z := by
    by_cases hzP : cylinderPoint (toManifold z) ∈ P
    · obtain ⟨V, ζ, hV, hζ⟩ := hP.exists_isSurfaceFunctionOn ⟨hzP, hzS⟩
      obtain ⟨e, f, he, hes, he'⟩ := exists_isDiscChart_of_mem_sheet
        (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) (Q := fun _ => True) hA hS hP
          contMDiff_toManifold.continuous hζ hV hzP hzS
          (isLocalDiffeomorphAt_toManifold (hD.mem_regular_iff.2 hzS)) (.of_forall fun _ => trivial)
      exact he.exists_isSmoothFrame hes hE hA hW hp (fun z => norm_toQuaternion_coe _) (.inr hzP)
        (fun _ => rfl) (fun _ => .rfl) (hD.isOpen_coverComplement hP) (hD.dense_coverComplement hP)
        ((tendsto_id'.2 inf_le_left).congr fun v => (pow_one v).symm)
        (fun u hu huD h1 => huD ((he' u hu).1.1 h1)) (fun u hu h1 => h0 (mt (he' u hu).1.2 h1))
        fun u r s hr hs => hD.hasSmoothChange hP hA hr hs
    · exact h0 (not_or_intro hzS hzP)
  by_cases hyS : cylinderPoint (toManifold y) ∈ S
  · obtain ⟨w, U, ζ, Q, hU, hζ, -, hw⟩ := hD.exists_isRootAt y
    obtain ⟨e, f, he, hes, he'⟩ := exists_isDiscChart_of_mem_surface (Q := fun _ => True) hA hP
      contMDiff_toManifold.continuous (by simp) hζ hU hyS hw (.of_forall fun _ => trivial)
    exact he.exists_isSmoothFrame hes hE hA hW hp (fun z => norm_toQuaternion_coe _) (.inl hyS)
      (fun _ => rfl) (fun _ => .rfl) (hD.isOpen_coverComplement hP) (hD.dense_coverComplement hP)
      tendsto_sq_comap_re
      (fun u hu huD h1 => huD (.inl ((he' u hu).1.1 h1))) (fun u hu h2 => h1 (mt (he' u hu).1.2 h2))
      fun u r s hr hs => hD.hasSmoothChange hP hA hr hs
  · exact h1 hyS

end FurtherProofs.Orbifold
