/-
Grounds for a link with an arc, with a solid torus round the end of the arc.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelGround
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GivenFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ModelTorus
import Canon.Lemmas.FurtherProofs.SingularModel.RingTube

/-!
# Grounds with a solid torus

An arc ends on a component of a link.  The bundle of the ground of this link is that of the two
coordinates along a whole solid torus round the component.  The metric of the ground can be given.
Over the complement of the link and its arc its frames are then those of this metric.

## Main results

* `FurtherProofs.Orbifold.exists_ground_ring`: the ground.
* `FurtherProofs.Orbifold.exists_ground_ring_of_coneMetric`: the ground with a given metric.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter SingularInstanton Metric Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SingularModel

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Ψ : ℍ[ℝ] → ℂ × ℂ}
  {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {ζ : SimpleFunction}

/-- **Grounds with the frames of a given metric** for a link with an arc, with a solid torus round
the component on which the arc ends. -/
theorem exists_ground_ring_of_coneMetric (hτ : IsRingTube Γ Ψ τ)
    (hζ : IsDefiningFunction Γ ζ.toFun) (g : ConeMetric ζ) (hg : IsOrbifoldMetric Γ g.gram)
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : C.zeros = Γ.link.carrier) (hCζ : ∀ k, ∀ x ∈ C.source k,
      IsConformalAt (𝓡 3) (C.equation k) (fun y => ζ.toFun (toQuaternion y)) x)
    (hζτ : ∀ x, IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun y => ζ.toFun (toQuaternion (τ y))) Prod.snd x)
    {O₁ O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO₁ : IsOpen O₁)
    (hΓ₁ : Γ.arc '' Icc 0 1 ⊆ O₁) (hO : IsOpen O)
    (hΓ : Γ.arc '' Icc 0 1 ∪ τ '' {x | ‖x.2‖ ≤ 1} ⊆ O) :
    ∃ (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (j : OpenPartialHomeomorph (Circle × ℂ) G.Space), (G.base = sphereFrame ∧ G.link = C ∧
      Γ.arc '' Icc 0 1 ⊆ interior G.core ∧ G.core ⊆ O₁ ∧ τ '' {x | ‖x.2‖ ≤ 1} ⊆ G.region ∧
      closure G.region ⊆ O ∧
      G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
        (OpenPartialHomeomorph.ofSet (G.point ⁻¹' (G.region \ G.core))
          ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous)) ∧
      (∀ {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hGU : G.core ⊆ U)
        {C' : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {T : MetricFrame (𝓡 3) (ConeManifold C') 3} {F : QuaternionBundle T},
        (G.restrict hU hGU).IsLink F →
        ∀ {m : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A' : Form},
        IsSingularModel Γ' A' → C'.zeros = Γ'.link.carrier →
        Γ'.arc '' Icc 0 1 = Γ.arc '' Icc 0 1 → F.IsModelledBy Γ' A') ∧
      (∃ f, G.IsMarkedBy (Γ.arc '' Icc 0 1) f) ∧ j.source = univ ∧ (∀ x, G.point (j x) = τ x) ∧
      ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
        o.Preserves (sphereOrientation 3) τ →
          G.bundle.IsHopfAlong o (fun x => (x.2, x.1)) j) ∧
      G.frame.IsGivenOver sphereFrame (fun y => g.frameMatrix (toQuaternion y)) G.point
        {x | toQuaternion (G.point x) ∈ Γ.complement} := by
  obtain ⟨A, hA, hAΨ⟩ := hτ.isModelMap.exists_isSingularModel_eqOn
    (K := (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion y) '' closure (range τ))
    (isClosed_closure.isCompact.image
      (continuous_toQuaternion.comp continuous_subtype_val)).isClosed (by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := eventually_nhdsSet_iff_forall.1 hτ.eventually_mem y hy
      rw [(Quaternion.linearIsometryEquivTuple.symm.toHomeomorph.isEmbedding.comp
        .subtypeVal).nhds_eq_comap, eventually_comap] at h1
      filter_upwards [h1] with q hq hqΓ
      obtain ⟨z, rfl⟩ := exists_toQuaternion_eq hqΓ.1
      exact hq z rfl hqΓ)
  obtain ⟨T, F, hF⟩ := DoubleCover.exists_isSphere (hζ := hζ) g hg hA
  obtain ⟨σ, b, c, hb, hc, hΨ⟩ := hτ.exists_eq
  obtain ⟨u, hu, huσ⟩ : ∃ u : ℂ → ℂ, ContinuousOn u {z | z ≠ 0} ∧ ∀ z ≠ 0, u z ^ 2 * z = σ z := by
    obtain h | h := Complex.real_algHom_eq_id_or_conj σ
    · exact ⟨1, continuousOn_const, fun z _ => by simp [h]⟩
    · refine ⟨fun z => starRingEnd ℂ z / ‖z‖, Complex.continuous_conj.continuousOn.div
        (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun z hz => by simpa using hz,
          fun z hz => ?_⟩
      have h1 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
      rw [h, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h1), sq, mul_assoc,
        Complex.conj_mul']
      rfl
  have hsqrt {r : ℝ} (hr : 0 < r) : (√r : ℂ) ^ 2 = r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  obtain ⟨j, hjs, hjτ, hj⟩ := hF.exists_isHopfAlong (V := univ) (k := 0)
    (s := fun x => (√(c x), √(b x) * u x.2)) hτ.isLocalDiffeomorph hτ.injective isOpen_univ
    (fun x _ => hζτ x) hτ.isModelMap.contDiff
    (fun a x _ => hAΨ a (mem_image_of_mem _ (subset_closure (mem_range_self x))))
    (fun x _ hx => ⟨fun h0 => by
      obtain ⟨l, q, hq⟩ := mem_iUnion.1 ((hτ.mem_carrier_iff x).2 h0)
      exact hx.2 (.inl ⟨l, q, congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        toQuaternion y) hq.symm⟩),
      hτ.eventually_mem.self_of_nhdsSet _ (subset_closure (mem_range_self x)) hx⟩) (.inr rfl)
    (((Complex.continuous_ofReal.comp hc.continuous.sqrt).continuousOn).prodMk
      ((Complex.continuous_ofReal.comp hb.continuous.sqrt).continuousOn.mul
        (hu.comp continuousOn_snd fun x hx => hx))) fun x _ hx => by
          rw [(hΨ x).2.2, hsqrt (hΨ x).2.1, mul_pow, hsqrt (hΨ x).1]
          simp [mul_assoc, huσ _ hx]
  have hτc : IsCompact {x : Circle × ℂ | ‖x.2‖ ≤ 1} := by
    convert (isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) 1) using 1
    ext x
    simp
  obtain ⟨G, i, U, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hi, hix, hT, hUm, hU, hm⟩ :=
    exists_ground_of_isSphere hζ hA hF hC hCζ hO₁ hΓ₁
      (hτc.image hτ.isLocalDiffeomorph.contMDiff.continuous).isClosed hO hΓ
  refine ⟨G, j.trans i, ⟨h1, h2, h3, h4, h5, h6, h7, h8, hm, by simp [hjs, hi],
    fun x => (hix (j x)).trans (hjτ x), fun o ho =>
      (hj o ho).trans hT.isIsometry.isPositive.symm hUm hU⟩, fun y hy hyΓ => ?_⟩
  have h9 (z : G.Space) : i (toConeSphere ζ (G.point z)) = z :=
    G.point.injective ((hix _).trans ((toConeSphere ζ).symm_apply_apply _))
  have h10 (z : G.Space) : z ∈ i.target := h9 z ▸ i.map_source (hi ▸ mem_univ _)
  have h11 (z : G.Space) : (toConeSphere ζ).symm (i.symm z) = G.point z := by
    rw [← hix, i.right_inv (h10 z)]
  have h12 : T.IsGivenOver sphereFrame (fun y => g.frameMatrix (toQuaternion y))
      (toConeSphere ζ).symm {x | x.1 ∈ Γ.complement} := fun z _ hz => (hF.derivMatrix_eq hz).trans
    (congrArg g.frameMatrix (toQuaternion_coneSphereDiffeomorph _).symm)
  refine h12.of_isIdentification (fun y _ => ((coneSphereDiffeomorph ζ).contMDiff.comp
    DoubleCover.contMDiff_proj).mdifferentiable (by simp) y) hT (fun z _ => h11 z) y hy ⟨h10 _, ?_⟩
  rw [mem_ofPred_eq, ← h11] at hyΓ
  exact (congrArg (· ∈ Γ.complement) (toQuaternion_coneSphereDiffeomorph (i.symm _))).mp hyΓ

/-- **Grounds for a link with an arc, with a solid torus** round the component on which the arc
ends. -/
theorem exists_ground_ring (hτ : IsRingTube Γ Ψ τ)
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : C.zeros = Γ.link.carrier)
    (hCτ : ∀ k a, τ (a, 0) ∈ C.source k →
      IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (C.equation k ∘ τ) Prod.snd (a, 0))
    {O₁ O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO₁ : IsOpen O₁)
    (hΓ₁ : Γ.arc '' Icc 0 1 ⊆ O₁) (hO : IsOpen O)
    (hΓ : Γ.arc '' Icc 0 1 ∪ τ '' {x | ‖x.2‖ ≤ 1} ⊆ O) :
    ∃ (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (j : OpenPartialHomeomorph (Circle × ℂ) G.Space), G.base = sphereFrame ∧ G.link = C ∧
      Γ.arc '' Icc 0 1 ⊆ interior G.core ∧ G.core ⊆ O₁ ∧ τ '' {x | ‖x.2‖ ≤ 1} ⊆ G.region ∧
      closure G.region ⊆ O ∧
      G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
        (OpenPartialHomeomorph.ofSet (G.point ⁻¹' (G.region \ G.core))
          ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous)) ∧
      (∀ {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hGU : G.core ⊆ U)
        {C' : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {T : MetricFrame (𝓡 3) (ConeManifold C') 3} {F : QuaternionBundle T},
        (G.restrict hU hGU).IsLink F →
        ∀ {m : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A' : Form},
        IsSingularModel Γ' A' → C'.zeros = Γ'.link.carrier →
        Γ'.arc '' Icc 0 1 = Γ.arc '' Icc 0 1 → F.IsModelledBy Γ' A') ∧
      (∃ f, G.IsMarkedBy (Γ.arc '' Icc 0 1) f) ∧ j.source = univ ∧ (∀ x, G.point (j x) = τ x) ∧
      ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
        o.Preserves (sphereOrientation 3) τ →
          G.bundle.IsHopfAlong o (fun x => (x.2, x.1)) j := by
  obtain ⟨ζ, hζ, hCζ⟩ := C.exists_isDefiningFunction hC
  have he := isEquation_definingFunction hζ
  have hζτ (x : Circle × ℂ) : IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun y => ζ.toFun (toQuaternion (τ y))) Prod.snd x := by
    obtain ⟨a, z⟩ := x
    obtain rfl | hz := eq_or_ne z 0
    · obtain ⟨k, hk⟩ := C.exists_mem_source (τ (a, 0))
      exact ((hCζ k _ hk).comp hτ.isLocalDiffeomorph.contMDiff).symm.trans (hCτ k a hk)
    · refine .of_ne_zero (.of_forall (he.contMDiff.comp hτ.isLocalDiffeomorph.contMDiff))
        (.of_forall contMDiff_snd) ?_ hz
      rw [Ne, he.eq_zero_iff, hτ.mem_carrier_iff]
      exact hz
  obtain ⟨G, j, h, -⟩ := exists_ground_ring_of_coneMetric hτ hζ (standardMetric ζ)
    (GaugeAnalysis.isOrbifoldMetric_coneMetric hζ) hC hCζ hζτ hO₁ hΓ₁ hO hΓ
  exact ⟨G, j, h⟩

end FurtherProofs.Orbifold
