/-
Points of the double covers of `ℝ × S³` as points of the manifold over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Patch
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootLift
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ExactStructure

/-!
# Points of double covers

A surface in `ℝ × S³` with a local equation `ζ` has the double cover `w² = ζ(t, x)`, a subset of
`ℝ × ℍ × ℂ`.  Near a fibre of it there is a smooth map of `ℝ × ℍ × ℂ` to the manifold over the
orbifold which takes the points of the double cover to points over the same points of `ℝ × S³`.

## Main definition

* `FurtherProofs.Orbifold.IsCoverLiftAt`: such maps.

## Main results

* `FurtherProofs.Orbifold.exists_forall_mem_doubleCover`: properties near a fibre.
* `FurtherProofs.Orbifold.IsStructureOf.exists_isCoverLiftAt`: the maps exist.
-/

open scoped ContDiff Quaternion Topology
open Filter Manifold Module SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold


attribute [local instance] fact_finrank_four

/-- **Properties near a fibre** of a double cover hold at the points over a neighbourhood of its
point. -/
theorem exists_forall_mem_doubleCover {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (hζ : IsSurfaceFunctionOn S U ζ) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hU : (t, x) ∈ U)
    {P : ℝ × ℍ[ℝ] × ℂ → Prop} (h : ∀ w, w ^ 2 = ζ t x → ∀ᶠ v in 𝓝 (t, x, w), P v) :
    ∃ O, IsOpen O ∧ (t, x) ∈ O ∧ ∀ v ∈ doubleCover O ζ, P v := by
  set f : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hf : ContinuousAt f (t, x) := (SingularCube.eventually_contDiffAt
    (f := fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2) hζ.1 hζ.2.1 hx hU).self_of_nhds.continuousAt
  have hfx {q : ℝ × ℍ[ℝ]} (hq : ‖q.2‖ = 1) : f q = ζ q.1 q.2 := by simp [f, hq]
  have h1 : ∀ᶠ q in 𝓝 (t, x), ∀ w ∈ Metric.closedBall (0 : ℂ) (‖f (t, x)‖ + 1), w ^ 2 = f q →
      P (q.1, q.2, w) := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w _ => ?_
    by_cases hw : w ^ 2 = f (t, x)
    · have h2 : ContinuousAt (fun u : (ℝ × ℍ[ℝ]) × ℂ => (u.1.1, u.1.2, u.2)) ((t, x), w) := by
        fun_prop
      exact (h2.eventually (h w (hw.trans (hfx hx)))).mono fun u hu _ => hu
    · have h2 : ContinuousAt (fun u : (ℝ × ℍ[ℝ]) × ℂ => u.2 ^ 2 - f u.1) ((t, x), w) :=
        (continuousAt_snd.pow 2).sub
          (ContinuousAt.comp (g := f) (f := Prod.fst) (x := ((t, x), w)) hf continuousAt_fst)
      filter_upwards [h2.eventually_ne (sub_ne_zero.2 hw)] with u hu hu'
      exact absurd (sub_eq_zero.2 hu') hu
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1
    (h1.and (hf.norm.eventually_lt_const (lt_add_one ‖f (t, x)‖)))
  refine ⟨O, hOo, hxO, fun v hv => ?_⟩
  obtain ⟨h2, h3⟩ := hO _ hv.2.1
  have h4 : v.2.2 ^ 2 = f (v.1, v.2.1) := hv.2.2.trans (hfx (q := (v.1, v.2.1)) hv.1).symm
  refine h2 v.2.2 (mem_closedBall_zero_iff.2 ?_) h4
  rw [← h4, norm_pow] at h3
  nlinarith [norm_nonneg v.2.2, norm_nonneg (f (t, x))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The map `Y` to a manifold over `ℝ × S³` is smooth at `v`.  If `v` is a point `(t, x, w)` of the
double cover `w² = ζ(t, x)` then `Y v` lies over `(t, x)`, and the image of a vector which is
tangent to the double cover lies over its part along `ℝ × S³`. -/
structure IsCoverLiftAt (I : ModelWithCorners ℝ E H)
    (p : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ)
    (Y : ℝ × ℍ[ℝ] × ℂ → N) (v : ℝ × ℍ[ℝ] × ℂ) : Prop where
  contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) I ∞ Y v
  proj_eq : v ∈ doubleCover U ζ → cylinderPoint (p (Y v)) = (v.1, v.2.1)
  fderiv_eq {c : Fin 4 → ℝ} {z : ℂ} : v ∈ doubleCover U ζ →
    2 * v.2.2 * z = surfaceDeriv ζ (v.1, v.2.1) c →
      fderiv ℝ (fun v => cylinderPoint (p (Y v))) v (liftVector v.2.1 c z) =
        (c 0, ∑ a : Fin 3, c a.succ • (v.2.1 * imUnit a))

/-- The derivative of a function on `ℝ × S³`, extended to be constant along rays, on a vector which
is tangent to a double cover. -/
private theorem fderiv_liftVector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → ℍ[ℝ] → V} {g : ℝ × ℍ[ℝ] × ℂ → V} {v : ℝ × ℍ[ℝ] × ℂ} (hv : ‖v.2.1‖ = 1)
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) (v.1, v.2.1))
    (hg : ∀ᶠ u in 𝓝 v, g u = f u.1 (‖u.2.1‖⁻¹ • u.2.1)) (c : Fin 4 → ℝ) (z : ℂ) :
    fderiv ℝ g v (liftVector v.2.1 c z) = surfaceDeriv f (v.1, v.2.1) c := by
  let π : ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ × ℍ[ℝ] := (ContinuousLinearMap.fst ℝ ℝ (ℍ[ℝ] × ℂ)).prod
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℍ[ℝ] × ℂ))
  have h1 : g =ᶠ[𝓝 v] (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) ∘ π := hg
  have h2 := hf.differentiableAt (by simp)
  rw [h1.fderiv_eq, fderiv_comp v (g := fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) h2
    π.differentiableAt, π.fderiv]
  exact fderiv_radial hv h2 c

private theorem surfaceDeriv_prodMk (p : ℝ × ℍ[ℝ]) (c : Fin 4 → ℝ) :
    surfaceDeriv (fun t x => (t, x)) p c = (c 0, ∑ a : Fin 3, c a.succ • (p.2 * imUnit a)) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1, 0) : ℝ × ℍ[ℝ]) p.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  simp only [surfaceDeriv, h1.deriv,
    fun a : Fin 3 => frameDeriv_eq_of_hasFDerivAt a (hasFDerivAt_prodMk_right p.1 p.2)]
  refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- **Points of a double cover** as points of a manifold over `ℝ × S³` which is the branched double
cover near `y`. -/
theorem IsStructureOf.exists_isCoverLiftAt [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [IsManifold I ∞ N] {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsStructureOf D S G) (hE : finrank ℝ E = 4)
    {p : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {y : N} (hp : D.IsCoverAt I p y) {t : ℝ}
    {x : ℍ[ℝ]} (hy : cylinderPoint (p y) = (t, x)) : ∃ U ζ Q, ∃ Y : ℝ × ℍ[ℝ] × ℂ → N,
      (t, x) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ IsCoverMetric G U ζ Q ∧ ∀ w, w ^ 2 = ζ t x →
        Y (t, x, w) = y ∧ ∀ᶠ v in 𝓝 (t, x, w), IsCoverLiftAt I p U ζ Y v := by
  obtain ⟨ρ, hρ, hρs⟩ := InstantonKnot.Model.exists_radialProjection
  have hρ1 {x : ℍ[ℝ]} (h : ‖x‖ = 1) : toQuaternion (ρ x) = x := by
    rw [hρ x (norm_ne_zero_iff.1 (by simp [h])), h, inv_one, one_smul]
  have hx : ‖x‖ = 1 := (congrArg (fun q => ‖q.2‖) hy).symm.trans (norm_toQuaternion_coe (p y).2)
  have hyρ : p y = (t, ρ x) := isClosedEmbedding_cylinderPoint.injective
    (hy.trans (congrArg (Prod.mk t) (hρ1 hx).symm))
  obtain ⟨k, w, hk, hw⟩ := hp
  obtain ⟨U, ζ, Q, hU, hζ, hQ, he⟩ := hD.exists_isCoverMetric hk
  have hw' : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ) w y :=
    { hw with
      eventually_sq := (hw.eventually_sq.and (hw.eventually_contMDiffAt_proj.self_of_nhds
        |>.continuousAt.eventually he)).mono fun v hv => hv.1.trans hv.2 }
  have hζy : onCylinder ζ (p y) = ζ t x := congrArg (fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2) hy
  have hxU : (t, x) ∈ U := hy ▸ hU
  have hr := contMDiff_cylinderPoint
  obtain ⟨Y, hY⟩ := hw'.exists_lift (V := ℝ × ℍ[ℝ] × ℂ) (hE.trans (by simp))
    (eventually_of_mem ((hζ.1.preimage hr.continuous).mem_nhds hU)
      fun q hq => contMDiffAt_onCylinder hζ hq)
    (fun h0 => surjective_mfderiv_onCylinder hζ hU
      (hy ▸ (hζ.2.2.1 t x hx hxU).1 (hζy.symm.trans h0) : cylinderPoint (p y) ∈ S))
    (fun v => (v.1, ρ v.2.1)) (fun v => v.2.2)
  refine ⟨U, ζ, Q, Y, hxU, hζ, hQ, fun c hc => ?_⟩
  have h1 : ∀ᶠ v : ℝ × ℍ[ℝ] × ℂ in 𝓝 (t, x, c), v.2.1 ≠ 0 :=
    (isOpen_ne.preimage (continuous_fst.comp continuous_snd)).mem_nhds
      (norm_ne_zero_iff.1 (by simp [hx]))
  have h2 {v : ℝ × ℍ[ℝ] × ℂ} (hv : v.2.1 ≠ 0) : ContMDiffAt 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun v : ℝ × ℍ[ℝ] × ℂ => (v.1, ρ v.2.1)) v :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((hρs.contMDiffAt (isOpen_compl_singleton.mem_nhds hv)).comp v
        (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt)
  obtain ⟨h3, h4⟩ := hY (t, x, c) hyρ.symm (hc.trans hζy.symm) (h1.mono fun v => h2)
    (.of_forall fun v => (contDiff_snd.comp contDiff_snd).contDiffAt)
  have h5 := h4.self_of_nhds.1.continuousAt.tendsto
  rw [h3] at h5
  refine ⟨h3, ?_⟩
  filter_upwards [h4, h1.eventually_nhds, h5.eventually hw'.eventually_contMDiffAt_proj]
    with v hv hv0 hvs
  have h6 (h : v ∈ doubleCover U ζ) := hv.2 (h.2.2.trans (congrArg (ζ v.1) (hρ1 h.1).symm))
  refine ⟨hv.1, fun h => (congrArg cylinderPoint (h6 h).1).trans (congrArg (Prod.mk v.1) (hρ1 h.1)),
    fun {c z} h hz => ?_⟩
  set ξ := liftVector v.2.1 c z
  have h7 : fderiv ℝ (fun v : ℝ × ℍ[ℝ] × ℂ => v.2.2) v ξ = z :=
    congrArg (fun L : ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℂ => L ξ)
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℍ[ℝ] × ℂ)).fderiv
  have h8 := (h6 h).2 ξ ((congrArg (2 * v.2.2 * ·) h7).trans (hz.trans (fderiv_liftVector h.1
    (SingularCube.eventually_contDiffAt (f := fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2) hζ.1 hζ.2.1 h.1
      h.2.1).self_of_nhds (hv0.mono fun u hu => congrArg (ζ u.1) (hρ _ hu)) c z).symm))
  let L (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℍ[ℝ] :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q
  have h9 {f : ℝ × ℍ[ℝ] × ℂ → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f v) :
      fderiv ℝ (cylinderPoint ∘ f) v ξ =
        L (f v) (mfderiv 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f v ξ) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp v (hr.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))]
    rfl
  refine (h9 (hvs.comp v hv.1)).trans ((congrArg₂ (fun q η => L q η) (h6 h).1 h8).trans
    ((h9 (h2 hv0.self_of_nhds)).symm.trans ?_))
  refine (fderiv_liftVector (f := fun t x => (t, x)) h.1 ?_ (hv0.mono fun u hu =>
    congrArg (Prod.mk u.1) (hρ _ hu)) c z).trans (surfaceDeriv_prodMk _ c)
  exact contDiffAt_fst.prodMk (ContDiffAt.comp (v.1, v.2.1)
    (contDiffAt_inv_norm_smul hv0.self_of_nhds) contDiffAt_snd)

end FurtherProofs.Orbifold
