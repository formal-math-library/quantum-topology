/-
The manifold `ℝ × S³` with the frame of cobordisms of links, and local equations of surfaces in it.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.FurtherProofs.SingularForms.Conical
import Canon.Lemmas.FurtherProofs.SingularForms.PullForm

/-!
# Functions on `ℝ × S³`

Functions over cobordisms of links are functions of a number and a quaternion.  They are functions
on the manifold `ℝ × S³`, and their derivatives in the frame `(∂/∂t, e₁, e₂, e₃)` are those on the
manifold.

## Main definitions

* `FurtherProofs.Orbifold.cylinderPoint`: the points as pairs of a number and a quaternion.
* `FurtherProofs.Orbifold.cylinderComponents`: the components of tangent vectors.
* `FurtherProofs.Orbifold.onCylinder`: functions on the manifold.

## Main results

* `FurtherProofs.Orbifold.mfderiv_onCylinder`: the derivatives of local equations of surfaces.
* `FurtherProofs.Orbifold.surjective_mfderiv_onCylinder`: they are surjective on the surfaces.
-/

open scoped ContDiff Quaternion Topology
open Set Function Manifold SingularInstanton GaugeAnalysis.HopfFlat
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] fact_finrank_four

/-- A function on `ℝ × S³`. -/
def onCylinder {V : Type*} (f : ℝ → ℍ[ℝ] → V)
    (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : V := f q.1 (toQuaternion q.2)

/-- The points of `ℝ × S³` as pairs of a number and a quaternion. -/
def cylinderPoint (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ × ℍ[ℝ] :=
  (q.1, toQuaternion q.2)

theorem norm_toQuaternion_coe (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖toQuaternion x‖ = 1 :=
  (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)

theorem contMDiff_cylinderPoint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ cylinderPoint := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) := contMDiff_coe_sphere
  exact contMDiff_fst.prodMk_space
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp_contMDiff
      (h1.comp contMDiff_snd))

theorem isClosedEmbedding_cylinderPoint : Topology.IsClosedEmbedding cylinderPoint :=
  Topology.IsClosedEmbedding.id.prodMap
    (Quaternion.linearIsometryEquivTuple.symm.toHomeomorph.isClosedEmbedding.comp
      Metric.isClosed_sphere.isClosedEmbedding_subtypeVal)

theorem exists_cylinderPoint_eq {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) : ∃ q, cylinderPoint q = p := by
  refine ⟨(p.1, ⟨Quaternion.linearIsometryEquivTuple p.2, ?_⟩), Prod.ext rfl ?_⟩
  · rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hp]
  · exact Quaternion.linearIsometryEquivTuple.symm_apply_apply p.2

/-- The complement of a surface and a sheet is open. -/
theorem isOpen_sliceComplement {S P : Set (ℝ × ℍ[ℝ])} (hS : IsClosed (cylinderPoint ⁻¹' S))
    (hP : IsClosed (cylinderPoint ⁻¹' P)) :
    IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1} := by
  have h1 := isClosedEmbedding_cylinderPoint.isClosedMap _ (hS.union hP)
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  have h2 : q.2 ≠ 0 := fun h => by simpa [h] using hq.1
  have h3 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) q := continuousAt_fst.prodMk
    ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 h2)).smul continuousAt_snd)
  have h4 : (q.1, ‖q.2‖⁻¹ • q.2) ∉
      cylinderPoint '' (cylinderPoint ⁻¹' S ∪ cylinderPoint ⁻¹' P) := by
    rintro ⟨u, hu | hu, h4⟩
    · exact hq.2.1 (h4 ▸ hu)
    · exact hq.2.2 (h4 ▸ hu)
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds h2,
    h3.preimage_mem_nhds (h1.isOpen_compl.mem_nhds h4)] with z hz hz'
  have h5 : ‖‖z.2‖⁻¹ • z.2‖ = 1 := norm_smul_inv_norm hz
  obtain ⟨u, hu⟩ := exists_cylinderPoint_eq (p := (z.1, ‖z.2‖⁻¹ • z.2)) h5
  exact ⟨h5, fun h => hz' ⟨u, .inl (by rwa [mem_preimage, hu]), hu⟩,
    fun h => hz' ⟨u, .inr (by rwa [mem_preimage, hu]), hu⟩⟩

variable {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

variable (q) in
/-- The components of a tangent vector in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def cylinderComponents (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) : Fin 4 → ℝ :=
  Fin.cons (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q u).1 fun a =>
    coframe a (toQuaternion q.2)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q u).2

theorem mfderiv_cylinderPoint_apply (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q u =
      (u.1, toQuaternion (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val q.2 u.2)) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val q.2 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion q.2) q _ :=
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.hasFDerivAt
      (x := (q.2 : EuclideanSpace ℝ (Fin 4)))).hasMFDerivAt.comp q
        (h1.hasMFDerivAt.comp q (hasMFDerivAt_snd q))
  have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) Prod.fst q _ := hasMFDerivAt_fst q
  have h4 := (contMDiff_cylinderPoint.mdifferentiable (by simp) q).hasMFDerivAt
  refine Prod.ext ?_ ?_
  · exact congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L u) (hasMFDerivAt_unique
      ((ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).hasFDerivAt.hasMFDerivAt.comp q h4) h3)
  · exact congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] => L u) (hasMFDerivAt_unique
      ((ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).hasFDerivAt.hasMFDerivAt.comp q h4) h2)

theorem mfderiv_cylinderPoint (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q u =
      (cylinderComponents q u 0,
        ∑ a : Fin 3, cylinderComponents q u a.succ • (toQuaternion q.2 * imUnit a)) := by
  refine Prod.ext rfl (InstantonKnot.sum_coframe_smul (norm_toQuaternion_coe q.2) ?_).symm
  rw [mfderiv_cylinderPoint_apply]
  exact inner_toQuaternion_mfderiv q.2 u.2

theorem eq_zero_of_mfderiv_cylinderPoint {u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q}
    (h : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q u = 0) : u = 0 := by
  rw [mfderiv_cylinderPoint_apply] at h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
  refine Prod.ext h2 (Manifold.injective_mfderiv_coe_sphere q.2 ?_)
  exact (Quaternion.linearIsometryEquivTuple.symm.injective (h3.trans (map_zero _).symm)).trans
    (map_zero _).symm

theorem eq_zero_of_cylinderComponents {u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q}
    (h : cylinderComponents q u = 0) : u = 0 :=
  eq_zero_of_mfderiv_cylinderPoint ((mfderiv_cylinderPoint u).trans (by simp [h]; rfl))

/-- The derivative of the extension of a function which is constant on rays. -/
theorem fderiv_radial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → ℍ[ℝ] → V} {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1)
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) p) (c : Fin 4 → ℝ) :
    fderiv ℝ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) p
      (c 0, ∑ a : Fin 3, c a.succ • (p.2 * imUnit a)) = surfaceDeriv f p c := by
  set g := fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)
  have h1 : HasDerivAt (fun s => f s p.2) (fderiv ℝ g p (1, 0)) p.1 := by
    have h2 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1, 0) : ℝ × ℍ[ℝ]) p.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    refine (HasFDerivAt.comp_hasDerivAt p.1 (l := g) hf.hasFDerivAt h2).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    simp [g, hp]
  have h2 (a : Fin 3) : SingularInstanton.frameDeriv a (f p.1) p.2 =
      fderiv ℝ g p (0, p.2 * imUnit a) := by
    have h3 : HasFDerivAt (fun x => g (p.1, x))
        ((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ])) p.2 :=
      HasFDerivAt.comp p.2 (g := g) hf.hasFDerivAt (hasFDerivAt_prodMk_right _ _)
    rw [← frameDeriv_radial a (f p.1) hp, frameDeriv_eq_of_hasFDerivAt a h3]
    rfl
  have h3 : ((c 0, ∑ a : Fin 3, c a.succ • (p.2 * imUnit a)) : ℝ × ℍ[ℝ]) =
      c 0 • ((1, 0) : ℝ × ℍ[ℝ]) + ∑ a : Fin 3, c a.succ • ((0, p.2 * imUnit a) : ℝ × ℍ[ℝ]) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [surfaceDeriv, h1.deriv, h3]
  simp only [h2, map_add, map_smul, map_sum]

section

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}

theorem eventually_cylinderPoint_mem (hU : IsOpen U) (hq : cylinderPoint q ∈ U) :
    ∀ᶠ z in 𝓝 q, cylinderPoint z ∈ U :=
  contMDiff_cylinderPoint.continuous.continuousAt.eventually (hU.mem_nhds hq)

/-- Local equations of surfaces, extended along the rays, are smooth. -/
theorem contDiffAt_surfaceFunction (hζ : IsSurfaceFunctionOn S U ζ) {p : ℝ × ℍ[ℝ]}
    (h1 : ‖p.2‖ = 1) (hp : p ∈ U) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2)) p := by
  have h2 : p.2 ≠ 0 := fun h => by simp [h] at h1
  have h3 : ContinuousAt (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 h2)).smul
      continuousAt_snd)
  refine hζ.2.1.contDiffAt (Filter.inter_mem ?_ (h3.preimage_mem_nhds (hζ.1.mem_nhds ?_)))
  · exact (isOpen_ne.preimage continuous_snd).mem_nhds h2
  · simpa [h1] using hp

theorem onCylinder_eq (ζ : ℝ → ℍ[ℝ] → ℂ) :
    onCylinder ζ = (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2)) ∘ cylinderPoint :=
  funext fun q => by simp [cylinderPoint, onCylinder, norm_toQuaternion_coe]

/-- Local equations of surfaces are smooth. -/
theorem contMDiffAt_onCylinder (hζ : IsSurfaceFunctionOn S U ζ)
    (hq : (q.1, toQuaternion q.2) ∈ U) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (onCylinder ζ) q := by
  rw [onCylinder_eq]
  exact ContDiffAt.comp_contMDiffAt (f := cylinderPoint)
    (contDiffAt_surfaceFunction hζ (norm_toQuaternion_coe q.2) hq)
      contMDiff_cylinderPoint.contMDiffAt

theorem mfderiv_onCylinder (hζ : IsSurfaceFunctionOn S U ζ) (hq : cylinderPoint q ∈ U)
    {u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q} {c : Fin 4 → ℝ}
    (hu : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q u =
      (c 0, ∑ a : Fin 3, c a.succ • (toQuaternion q.2 * imUnit a))) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (onCylinder ζ) q u =
      surfaceDeriv ζ (cylinderPoint q) c := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2)) (cylinderPoint q) :=
    (contDiffAt_surfaceFunction hζ (norm_toQuaternion_coe q.2) hq).differentiableAt (by simp)
  rw [← fderiv_radial (norm_toQuaternion_coe q.2) h1 c, onCylinder_eq, mfderiv_comp q
    h1.mdifferentiableAt (contMDiff_cylinderPoint.mdifferentiable (by simp) q), mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2)) (cylinderPoint q)) hu

/-- The derivatives of local equations are surjective on the surface. -/
theorem surjective_mfderiv_onCylinder (hζ : IsSurfaceFunctionOn S U ζ)
    (hq : (q.1, toQuaternion q.2) ∈ U) (hS : (q.1, toQuaternion q.2) ∈ S) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (onCylinder ζ) q) := by
  intro z
  obtain ⟨c, hc⟩ := hζ.2.2.2 _ ⟨hS, hq⟩ z
  obtain ⟨v, hv⟩ := exists_toQuaternion_mfderiv_eq q.2
    (w := ∑ a : Fin 3, c a.succ • (toQuaternion q.2 * imUnit a))
    (inner_self_sum_smul_mul_imUnit _ _)
  exact ⟨(c 0, v), (mfderiv_onCylinder hζ hq (c := c)
    ((mfderiv_cylinderPoint_apply (c 0, v)).trans (Prod.ext rfl hv))).trans hc⟩

end

end FurtherProofs.Orbifold
