/-
The roots of a polar map whose branch points lie in a disc.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinBranch
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinExists
import Canon.Lemmas.GromovWitten.VirtualClass.Unramified

/-!
# Roots of a polar map with branch points in a disc

Let the branch points of a stable polar map, apart from its poles, lie in the disc `|z| < ρ`.  Then
the map has roots over `ρ < |z|`, and their derivatives at the poles can be any root vectors.

## Main results

* `GromovWitten.PolarMap.IsRoots.exists_curveDeriv_eq`: roots with given derivatives.
* `GromovWitten.PolarMap.IsStable.exists_isRoots`: a stable polar map has roots.
* `GromovWitten.IsPolarJoin.exists_isRoots`: the roots of a function with polar parts.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

namespace PolarMap

variable {P P' : PolarMap μ} {R ρ : ℝ} {D : Fin n → ℂ → P.curve.carrier} {t : Fin n → ℂ}

/-- Isomorphisms of polar maps carry roots to roots. -/
theorem IsRoots.map (hD : P.IsRoots R D)
    {e : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier} (he : P.IsIso P' e) :
    P'.IsRoots R fun k => e.toEquiv ∘ D k where
  isLocalDiffeomorphAt k u hu := (hD.isLocalDiffeomorphAt k u hu).comp 𝓘(ℂ) _
    (isLocalDiffeomorphAt_of_injOn isOpen_univ e.mdifferentiable_toFun.mdifferentiableOn
      e.toEquiv.injective.injOn (mem_univ _))
  injOn k := e.toEquiv.injective.comp_injOn (hD.injOn k)
  disjoint k l hkl := by
    simp only [onFun, image_comp]
    exact (disjoint_image_iff e.toEquiv.injective).2 (hD.disjoint hkl)
  apply_zero k := by rw [comp_apply, hD.apply_zero, he.2.1]
  toFun_apply k u hu := by rw [comp_apply, he.2.2, hD.toFun_apply k u hu]
  exists_apply_eq x hx := by
    obtain ⟨k, u, hu, h⟩ := hD.exists_apply_eq (e.toEquiv.symm x)
      (by rwa [← he.2.2, e.toEquiv.apply_symm_apply])
    exact ⟨k, u, hu, by rw [comp_apply, h, e.toEquiv.apply_symm_apply]⟩
  toFun_branch p := by
    obtain ⟨z, hz, hp⟩ := P'.curve.mem_branchSet_iff_exists_pair.1 (mem_range_self p)
    obtain ⟨w, hw, rfl⟩ := he.1.ge hz
    obtain ⟨y, hy, hyp⟩ := Sym2.mem_map.1 hp
    obtain ⟨q, rfl⟩ := P.curve.mem_branchSet_iff_exists_pair.2 ⟨w, hw, hy⟩
    rw [← hyp, he.2.2]
    exact hD.toFun_branch q

/-- The roots are holomorphic at the poles. -/
theorem IsRoots.mdifferentiableAt_zero (hD : P.IsRoots R D) (hR : 0 < R) (k : Fin n) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D k) 0 :=
  (hD.isLocalDiffeomorphAt k 0
    (by rwa [mem_rootDisc, norm_zero, zero_pow (P.order_pos k).ne'])).mdifferentiableAt (by simp)

/-- **There are roots with given root vectors** as derivatives at the poles. -/
theorem IsRoots.exists_curveDeriv_eq (hD : P.IsRoots R D) (hR : 0 < R)
    (ht : ∀ k, P.IsRootVector k (t k)) :
    ∃ D', P.IsRoots R D' ∧ ∀ k, curveDeriv (D' k) 0 1 = t k := by
  have h0 (k) := (hD.isRootVector hR k).ne_zero
  have h (k) : (t k / curveDeriv (D k) 0 1) ^ μ k = 1 := by
    have := (tendsto_chartAt_symm_punctured (P.curve.mark k)).neBot
    rw [div_pow, tendsto_nhds_unique (ht k) (hD.isRootVector hR k), div_self (pow_ne_zero _ (h0 k))]
  refine ⟨_, hD.mul h, fun k => ?_⟩
  set c := t k / curveDeriv (D k) 0 1
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ => c * u) 0 :=
    (differentiableAt_id.const_mul c).mdifferentiableAt
  have h2 : curveDeriv (fun u : ℂ => c * u) 0 1 = c := by
    rw [curveDeriv_eq_deriv h1]
    simp [chartAt_self_eq]
  refine (curveDeriv_comp_at (f' := D k) (by rw [mul_zero]; exact hD.mdifferentiableAt_zero hR k)
    h1 1).trans ?_
  rw [h2, mul_zero, ← mul_one c, ← smul_eq_mul, _root_.map_smul, smul_eq_mul,
    div_mul_cancel₀ _ (h0 k)]

/-- **A stable polar map with branch points in a disc** has roots over the outside of the disc. -/
theorem IsStable.exists_isRoots (hP : P.IsStable g) (hρ : 0 < ρ)
    (hb : ∀ q ∈ FixedMaps.branchPoints P.curve P.toFun, q ≠ (∞ : OnePoint ℂ) → q ∈ sphereDisc ρ) :
    ∃ D, P.IsRoots ρ⁻¹ D := by
  have key (x) (hx : P.toFun x ≠ (∞ : OnePoint ℂ)) (hxρ : P.toFun x ∉ sphereDisc ρ) :
      x ∉ P.curve.branchSet ∧ ∃ U ∈ 𝓝 x, InjOn P.toFun U :=
    FixedMaps.exists_injOn_of_notMem_branchPoints P.mdifferentiable hP.two_lt fun h =>
      hxρ (hb _ h hx)
  refine P.exists_isRoots_inv hρ (fun p => by_contra fun hp => ?_) fun x hx hxρ => ?_
  · refine (key _ (fun h => ?_) hp).1 (mem_range_self p)
    obtain ⟨k, hk⟩ := (P.toFun_eq_infty_iff _).1 h
    exact P.curve.mark_ne_branch k p hk
  · obtain ⟨U, hU, hUi⟩ := (key x hx hxρ).2
    exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (isLocalDiffeomorphAt_of_injOn isOpen_interior
      P.mdifferentiable.mdifferentiableOn (hUi.mono interior_subset)
        (mem_interior_iff_mem_nhds.2 hU)) (isLocalDiffeomorphAt_coord
          (IsManifold.subset_maximalAtlas chartInfty_mem_atlas)
            (mem_chartInfty_source_of_notMem hρ hxρ))

end PolarMap

/-- **The roots of a function with polar parts** and branch points in a disc, with the given root
vectors as derivatives. -/
theorem IsPolarJoin.exists_isRoots {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    {f : C.carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
    {j : Fin n → OnePoint ℂ → P.curve.carrier} (h : IsPolarJoin C x f P t i j) (hμ : ∀ i, 0 < μ i)
    {N : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates N z)
    (hf : IsPolarFunction C (polarParts x (z C)) f) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ b ∈ polarBranch C x f, ‖b‖ < ρ) :
    ∃ D, P.IsRoots ρ⁻¹ D ∧ ∀ k, curveDeriv (D k) 0 1 = t k := by
  classical
  obtain ⟨P', t', i', j', hP', ht', h'⟩ := exists_isPolarJoin hz hμ hf
  obtain ⟨e, he, het, -⟩ := h'.exists_isIso h
  have hp := hf.hasMarkPoles_polarParts hμ (hz.order_mark C)
  obtain ⟨D, hD⟩ := hP'.exists_isRoots hρ fun q hq hq' => by
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.1
      (h'.branchPoints_eq hp ▸ Multiset.mem_filter.2 ⟨hq, hq'⟩)
    exact coe_mem_sphereDisc.2 (hb b hb')
  obtain ⟨D', hD', hDt⟩ := hD.exists_curveDeriv_eq (inv_pos.2 hρ) ht'
  refine ⟨_, hD'.map he, fun k => (curveDeriv_comp_at (e.mdifferentiable_toFun _)
    (hD'.mdifferentiableAt_zero (inv_pos.2 hρ) k) 1).trans ?_⟩
  rw [hDt, hD'.apply_zero]
  exact het k

end GromovWitten
