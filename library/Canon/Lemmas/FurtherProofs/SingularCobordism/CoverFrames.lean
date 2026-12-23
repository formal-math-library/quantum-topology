/-
The adjoint bundle of a model connection on the manifold over the orbifold of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.LiftedFrame
import Canon.Lemmas.FurtherProofs.SingularCobordism.SurfaceFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.Thin

/-!
# Parallel frames over an orbifold

A model connection over `ℝ × S³` for a surface and a sheet is a connection on the manifold over the
orbifold of a metric with cone angle `π` along the surface, off a set of codimension two.  If it is
flat near the surface and the sheet, then its adjoint bundle has parallel frames near all points
over them.

## Main definition

* `FurtherProofs.Orbifold.liftedForm`: the connection form on the manifold over the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.hasAdjointFrames`: the frames.
-/

open scoped Quaternion Topology
open Set Manifold SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsAdjointFrame HasAdjointFrames cylinderForm
  component IsSmoothOver)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

attribute [local instance] fact_finrank_four

/-- The components of a model connection are smooth. -/
theorem isSmoothOver_component {W : ℝ → Set ℍ[ℝ]} {A : PairPath}
    (hA : IsSmoothSection W fun t => restrict (W t) (A t)) (μ : Fin 4) :
    IsSmoothOver W (component A μ) := by
  have h1 (f : ℝ → ℍ[ℝ] → ℍ[ℝ]) {q : ℝ × ℍ[ℝ]} (hq : ‖q.2‖⁻¹ • q.2 ∈ W q.1) :
      f q.1 (‖q.2‖⁻¹ • q.2) = (W q.1).indicator (f q.1) (‖q.2‖⁻¹ • q.2) :=
    (indicator_of_mem hq _).symm
  exact Fin.cases (hA.1.congr fun q hq => h1 (fun t => (A t).1) hq)
    (fun a => (hA.2.1 a).congr fun q hq => h1 (fun t => (A t).2 a) hq) μ

theorem re_component {W : ℝ → Set ℍ[ℝ]} {A : PairPath}
    (hA : IsSmoothSection W fun t => restrict (W t) (A t)) (μ : Fin 4) {t : ℝ} {x : ℍ[ℝ]}
    (hx : x ∈ W t) : (component A μ t x).re = 0 := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · exact (congrArg QuaternionAlgebra.re (indicator_of_mem hx _)).symm.trans (hA.2.2 t x).1
  · exact (congrArg QuaternionAlgebra.re (indicator_of_mem hx _)).symm.trans
      ((hA.2.2 t x).2.2 a).1

variable {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)}

theorem IsStructureOf.isClosed_preimage (hD : IsStructureOf D S G) :
    IsClosed (cylinderPoint ⁻¹' S) := by
  have h1 : cylinderPoint ⁻¹' S = D.zeros := Set.ext fun q => (hD.mem_zeros_iff q).symm
  exact h1 ▸ isClosed_zeros D

theorem IsStructureOf.isOpen_coverComplement (hD : IsStructureOf D S G) (hP : IsSheet S P) :
    IsOpen (coverComplement D S P) :=
  (hD.isClosed_preimage.union (hP.1.preimage
    contMDiff_cylinderPoint.continuous)).isOpen_compl.preimage contMDiff_toManifold.continuous

theorem IsStructureOf.dense_coverComplement (hD : IsStructureOf D S G) (hP : IsSheet S P) :
    Dense (coverComplement D S P) := by
  obtain ⟨T, -⟩ := ConeManifold.exists_isPositiveOver D sphereFrame.cylinder
  exact (hD.isThin hP T).dense_compl

variable (hD : IsStructureOf D S G) (hP : IsSheet S P) (hA : IsSingularModelAlong S P A)
  (hflat : ∀ p ∈ S ∪ P, ∀ᶠ q in 𝓝 p, q.2 ∈ sliceComplement S P q.1 → ∀ k,
    curvatureElectric A q.1 k q.2 = 0 ∧ curvatureForm (A q.1).2 k q.2 = 0)
  (hE : ∀ p ∈ P \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn P V ζ)
include hD hP hA hflat

theorem IsStructureOf.eventually_hasAdjointFrames (hy : cylinderPoint (toManifold y) ∈ S ∪ P) :
    ∀ᶠ u : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) in 𝓝 y,
      cylinderPoint (toManifold u) ∉ S ∪ P → HasAdjointFrames (cylinderForm A)
        (cylinderPoint ∘ toManifold) (coverComplement D S P) u := by
  have hp : Continuous (cylinderPoint ∘ toManifold (D := D)) :=
    contMDiff_cylinderPoint.continuous.comp contMDiff_toManifold.continuous
  have hPc : IsClosed (cylinderPoint ⁻¹' P) := hP.1.preimage contMDiff_cylinderPoint.continuous
  have h1 : {u | toQuaternion (toManifold u).2 ∈ sliceComplement S P (toManifold u).1} =
      coverComplement D S P := Set.ext fun u =>
    ⟨fun h => not_or_intro h.2.1 h.2.2, mem_sliceComplement⟩
  filter_upwards [hp.continuousAt.eventually (hflat _ hy).eventually_nhds] with u hu hu'
  exact h1 ▸ InstantonKnot.hasAdjointFrames_of_flat (isSmoothOver_component hA.1)
    (fun μ t x hx => re_component hA.1 μ hx) (isOpen_sliceComplement hD.isClosed_preimage hPc) hp
    (norm_toQuaternion_coe _) (mem_sliceComplement hu') hu

include hE in
/-- **Frames exist** near all points over the surface and the sheet. -/
theorem IsStructureOf.hasAdjointFrames (hy : cylinderPoint (toManifold y) ∈ S ∪ P) :
    HasAdjointFrames (cylinderForm A) (cylinderPoint ∘ toManifold) (coverComplement D S P) y := by
  have hS := hD.isClosed_preimage
  have hd := hD.dense_coverComplement hP
  have hp : Continuous (toManifold (D := D)) := contMDiff_toManifold.continuous
  have h1 {y} (hyP : cylinderPoint (toManifold y) ∈ P) (hyS : cylinderPoint (toManifold y) ∉ S) :
      HasAdjointFrames (cylinderForm A) (cylinderPoint ∘ toManifold) (coverComplement D S P) y := by
    obtain ⟨V, ζ, hV, hζ⟩ := hE _ ⟨hyP, hyS⟩
    exact hasAdjointFrames_of_mem_sheet (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) hA hS hP hp hd hζ
      hV hyP hyS (isLocalDiffeomorphAt_toManifold (hD.mem_regular_iff.2 hyS))
      (hD.eventually_hasAdjointFrames hP hA hflat (.inr hyP))
  by_cases hyS : cylinderPoint (toManifold y) ∈ S
  · obtain ⟨w, U, ζ, Q, hU, hζ, -, hw⟩ := hD.exists_isRootAt y
    refine hasAdjointFrames_of_mem_surface hA hS hP hp hd (by simp) hζ hU hyS hw ?_
    filter_upwards [hD.eventually_hasAdjointFrames hP hA hflat (.inl hyS)] with u hu huS
    by_cases huP : cylinderPoint (toManifold u) ∈ P
    exacts [h1 huP huS, hu (not_or_intro huS huP)]
  · exact h1 (hy.resolve_left hyS) hyS

omit hD hP hA hflat

/-- The connection form on the manifold over the orbifold. -/
def liftedForm (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
    (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : PairPath)
    (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) :
    TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) y →L[ℝ] ℍ[ℝ] :=
  (cylinderForm A (cylinderPoint (toManifold y))).comp
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) (cylinderPoint ∘ toManifold) y)

/-- The map to the manifold does not change under moves. -/
theorem eventually_toManifold_move {m : Move 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)}
    (hm : y ∈ (move m).source) : toManifold ∘ move m =ᶠ[𝓝 y] toManifold :=
  ((move m).open_source.eventually_mem hm).mono fun _ hz => proj_move m hz

theorem liftedForm_move {m : Move 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)}
    (hm : y ∈ (move m).source) (v : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) y) :
    liftedForm D A (move m y) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (move m) y v) = liftedForm D A y v := by
  have h1 : (cylinderPoint ∘ toManifold) ∘ move m =ᶠ[𝓝 y] cylinderPoint ∘ toManifold :=
    (eventually_toManifold_move hm).fun_comp cylinderPoint
  have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
    (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) (I'' := 𝓘(ℝ, ℝ × ℍ[ℝ])) y
    ((contMDiff_cylinderPoint.comp contMDiff_toManifold).mdifferentiable (by simp) (move m y))
    (((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)).mdifferentiableAt
      (by simp)) v
  rw [h1.mfderiv_eq] at h2
  have h3 : toManifold (move m y) = toManifold y := proj_move m hm
  exact (congrArg (cylinderForm A (cylinderPoint (toManifold (move m y)))) h2.symm).trans
    (congrArg (fun q => cylinderForm A (cylinderPoint q) _) h3)

theorem liftedFrame_move {m : Move 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)}
    (hm : y ∈ (move m).source) (hy : y ∈ regular) (μ : Fin 4) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (move m) y
      (liftedFrame D R μ y) = liftedFrame D R μ (move m y) := by
  have hy' := (move_mem_regular_iff m hm).2 hy
  have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
    (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) (I'' := 𝓘(ℝ, ℝ).prod (𝓡 3)) y
    (contMDiff_toManifold.mdifferentiable (by simp) (move m y))
    (((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)).mdifferentiableAt
      (by simp)) (liftedFrame D R μ y)
  rw [(eventually_toManifold_move hm).mfderiv_eq] at h2
  have h3 : toManifold (move m y) = toManifold y := proj_move m hm
  refine injective_mfderiv_toManifold hy' (h2.symm.trans ((mfderiv_liftedFrame hy μ).trans
    (Eq.trans ?_ (mfderiv_liftedFrame hy' μ).symm)))
  rw [h3]

end FurtherProofs.Orbifold
