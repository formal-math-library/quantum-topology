import Canon.Goldman.Differential
import Canon.Goldman.TangentIdentification

/-!
# The differential of a function on a smooth quotient of representations

Let the smooth manifold `M` be the quotient by conjugation of an open set `U` of representations,
with `Θ` the identification of `H¹(π; 𝔤_φ)` with the tangent space of `M` at the class of `φ`. A
function `f` on `M` is a conjugation invariant function of the representations in `U`, and its
differential in the sense of `Goldman.IsDifferentialAt` is the differential of `f` on the manifold
`M`, read through `Θ`.

## Main results

* `Goldman.IsTangentIdentification.isDifferentialAt_iff_mfderiv`.
-/

open groupCohomology Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type u} [Group π]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

omit [LieGroup I ∞ G] in
/-- A smooth curve of representations is continuous at `0`. -/
theorem IsSmoothCurve.continuousAt_homTopology {c : 𝕜 → (π →* G)} (hc : IsSmoothCurve I c) :
    @ContinuousAt _ _ _ (homTopology π G) c 0 := by
  let _ := homTopology π G
  have hi : Topology.IsInducing fun φ : π →* G => (φ : π → G) := ⟨rfl⟩
  exact hi.continuousAt_iff.2 (continuousAt_pi.2 fun γ => (hc.contMDiffAt γ).continuousAt)

variable [IsManifold J ∞ M] [T2Space M] {U : Set (π →* G)} {p : U → M}
  {Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) ≃ₗ[𝕜]
    TangentSpace J (p φ)}

/-- Along a smooth curve `c` of representations through a point of `U`, with velocity the cocycle
`u`, the function that `f` gives on `U` has the derivative of `f` along the tangent vector
`Θ [u]`. -/
theorem IsTangentIdentification.hasDerivAt_of_isSmoothCurve
    (h : IsTangentIdentification I J U p Θ) (φ : U) {f : M → 𝕜}
    (hf : MDifferentiableAt J 𝓘(𝕜, 𝕜) f (p φ)) {F : (π →* G) → 𝕜}
    (hF : ∀ φ' : U, F φ' = f (p φ')) {c : 𝕜 → (π →* G)} (hc : IsSmoothCurve I c)
    (hc0 : c 0 = φ) (u : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)))
    (hu : ∀ γ, u γ = velocity I c γ) :
    HasDerivAt (fun t => F (c t)) (mfderiv J 𝓘(𝕜, 𝕜) f (p φ) (Θ φ (H1π _ u))) 0 := by
  classical
  let _ := homTopology π G
  have hU : ∀ᶠ t in 𝓝 (0 : 𝕜), c t ∈ U :=
    hc.continuousAt_homTopology.eventually_mem (h.isSmoothQuotient.isOpen.mem_nhds (hc0 ▸ φ.2))
  let c' : 𝕜 → U := fun t => if ht : c t ∈ U then ⟨c t, ht⟩ else φ
  have hc' : ∀ᶠ t in 𝓝 (0 : 𝕜), (c' t).1 = c t := hU.mono fun t ht => by simp [c', ht]
  have h0 : c' 0 = φ := Subtype.ext (hc'.self_of_nhds.trans hc0)
  obtain ⟨z, hz, hd⟩ := h.exists_cocycle c' fun γ => (hc.contMDiffAt γ).congr_of_eventuallyEq
    (hc'.mono fun t ht => congrArg (fun ψ : π →* G => ψ γ) ht)
  have hv : ∀ γ, velocity I (fun t => (c' t).1) γ = velocity I c γ := fun γ => by
    have he : (fun t => (c' t).1 γ * ((c' 0).1 γ)⁻¹) =ᶠ[𝓝 (0 : 𝕜)]
        fun t => c t γ * (c 0 γ)⁻¹ := by
      filter_upwards [hc'] with t ht
      rw [ht, hc'.self_of_nhds]
    exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(𝕜, 𝕜)) (I' := I)) (1 : 𝕜)
  clear_value c'
  subst h0
  obtain rfl : z = u := Subtype.ext <| funext fun γ => (hz γ).trans ((hv γ).trans (hu γ).symm)
  have he : (fun t => F (c t)) =ᶠ[𝓝 (0 : 𝕜)] f ∘ (p ∘ c') := hc'.mono fun t ht => by
    simp [← hF, ht]
  let D : 𝕜 →L[𝕜] 𝕜 := (mfderiv J 𝓘(𝕜, 𝕜) f (p (c' 0))).comp
    (ContinuousLinearMap.toSpanSingleton 𝕜 (Θ (c' 0) (H1π _ z)))
  have hD : HasFDerivAt (f ∘ (p ∘ c')) D 0 := (hf.hasMFDerivAt.comp (0 : 𝕜) hd).hasFDerivAt
  have h1 : D 1 = mfderiv J 𝓘(𝕜, 𝕜) f (p (c' 0)) (Θ (c' 0) (H1π _ z)) :=
    congrArg (mfderiv J 𝓘(𝕜, 𝕜) f (p (c' 0))) (one_smul 𝕜 _)
  exact (h1 ▸ hD.hasDerivAt).congr_of_eventuallyEq he

/-- **The differential is that of the function on the quotient manifold.** Let `F` be the
function of representations that a function `f` on the smooth quotient `M` gives on `U`. A linear
functional on `H¹(π; 𝔤_φ)` is the differential of `F` at `φ` exactly when it is the differential
of `f` at the class of `φ`, read through the identification `Θ` of the tangent space with
`H¹(π; 𝔤_φ)`. -/
theorem IsTangentIdentification.isDifferentialAt_iff_mfderiv (h : IsTangentIdentification I J U p Θ)
    (φ : U) {f : M → 𝕜} (hf : MDifferentiableAt J 𝓘(𝕜, 𝕜) f (p φ)) {F : (π →* G) → 𝕜}
    (hF : ∀ φ' : U, F φ' = f (p φ'))
    (L : H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) →ₗ[𝕜] 𝕜) :
    IsDifferentialAt I φ.1 F L ↔ ∀ z, L z = mfderiv J 𝓘(𝕜, 𝕜) f (p φ) (Θ φ z) := by
  refine ⟨fun hL z => ?_, fun hL c hc hc0 u hu => ?_⟩
  · obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective
      (H1π (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)))).1 inferInstance z
    obtain ⟨c, hc, hc0, hv⟩ := (h.isSmoothQuotient.isSmoothPoint φ.1 φ.2).exists_isSmoothCurve
      h.isSmoothQuotient.isOpen φ.2 (u := fun γ => u γ) fun g k =>
        ((mem_cocycles₁_iff (A := Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) u).1
          u.2 g k).trans (add_comm _ _)
    exact (hL _ hc hc0 u hv).unique (h.hasDerivAt_of_isSmoothCurve φ hf hF hc hc0 u hv)
  · rw [hL]
    exact h.hasDerivAt_of_isSmoothCurve φ hf hF hc hc0 u hu

end Goldman

end
