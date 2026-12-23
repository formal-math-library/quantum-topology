/-
Polar maps on spheres are stable, with given root vectors.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodeCurve
import Canon.Lemmas.GromovWitten.VirtualClass.PolarParts
import Canon.Lemmas.GromovWitten.VirtualClass.RootCriterion
import Canon.Lemmas.RiemannSurface.SphereGenus

/-!
# Polar maps on spheres are stable

Polynomials on the sphere and sums of polynomials on a curve `z w = b` are stable polar maps of
genus zero, and the tangent vectors that belong to the coordinates are root vectors.

## Main results

* `GromovWitten.IsPointMap.isStable`, `GromovWitten.IsNodeMap.isStable`
* `GromovWitten.IsPointMap.isRootVector`, `GromovWitten.IsNodeMap.isRootVector`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {P : PolarMap μ} {k : Fin n}

/-- **A root vector from a polynomial.** -/
theorem PolarMap.isRootVector_of_eval {s : OnePoint ℂ → P.curve.carrier}
    (hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s) (hinj : Injective s) (hsi : s ∞ = P.curve.mark k) {Q : ℂ[X]}
    (hQ : Q.Monic) (hd : Q.natDegree = μ k) {H : ℂ → ℂ} (hH : ContinuousAt H 0)
    (h : ∀ w : ℂ, w ≠ 0 → P.toFun (s (w⁻¹ : ℂ)) = (Q.eval w⁻¹ + H w : ℂ)) :
    P.IsRootVector k (curveDeriv (fun w : ℂ => s (sphereInv (w : OnePoint ℂ))) 0 1) := by
  have hd0 : μ k ≠ 0 := (P.order_pos k).ne'
  refine PolarMap.isRootVector_of_tendsto (v := fun w => Q.eval w⁻¹ + H w)
    (isLocalDiffeomorphAt_of_injOn isOpen_univ
      (hs.comp mdifferentiable_sphereInv_coe).mdifferentiableOn
      (hinj.comp (sphereInvHomeomorph.injective.comp OnePoint.coe_injective)).injOn
      (mem_univ (0 : ℂ))) ((congrArg s sphereInv_zero).trans hsi) one_ne_zero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    rw [comp_apply, sphereInv_coe_of_ne hw, h w hw]
  · have h1 := tendsto_pow_mul_polarPart hQ 1 (z := id) (c := id) (l := 𝓝[≠] (0 : ℂ)) tendsto_id
      (tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0) using (div_self hw).symm)
    have h2 : Tendsto (fun w : ℂ => w ^ μ k * H w) (𝓝[≠] 0) (𝓝 (0 ^ μ k * H 0)) :=
      ((continuousAt_id.pow (μ k)).mul hH).tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_pow hd0, zero_mul] at h2
    rw [hd] at h1
    refine (add_zero ((1 : ℂ) ^ μ k) ▸ h1.add h2).congr fun w => ?_
    simp [polarPart, chartAt_self_eq, mul_add]

/-- **A polar map on one sphere is stable.** -/
theorem PolarMap.isStable_of_sphere {j : OnePoint ℂ → P.curve.carrier}
    (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (hb : Bijective j) (hN : P.curve.nodes = 0) {y : OnePoint ℂ}
    (hy : P.toFun (j y) ≠ ∞) (k : Fin n) : P.IsStable 0 := by
  have : ConnectedSpace P.curve.carrier := hb.2.connectedSpace hj.continuous
  have hG : Surface.genus P.curve.carrier = 0 := genus_eq_zero_of_homeomorph
    (hj.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hb)).symm
  refine ⟨Quot.mk_surjective.connectedSpace continuous_quot_mk, ?_, fun x hx => absurd ?_ hy⟩
  · rw [sum_genus_of_connected.1, sum_genus_of_connected.2, hG, hN]
  · rw [PreconnectedSpace.connectedComponent_eq_univ] at hx
    rw [hx _ (mem_univ _), ← hx (P.curve.mark k) (mem_univ _), P.toFun_eq_infty_iff]
    exact mem_range_self k

section Point

variable {μ : Fin 1 → ℕ} {P : PolarMap μ} {t : Fin 1 → ℂ} {Q : ℂ[X]}
  {j : OnePoint ℂ → P.curve.carrier}

/-- **Polynomials are stable polar maps.** -/
theorem IsPointMap.isStable (h : IsPointMap Q P t j) : P.IsStable 0 :=
  PolarMap.isStable_of_sphere h.mdifferentiable h.bijective h.nodes (y := (0 : ℂ))
    (by rw [h.toFun_apply]; exact OnePoint.coe_ne_infty _) 0

/-- The tangent vector of the coordinate is a root vector. -/
theorem IsPointMap.isRootVector (h : IsPointMap Q P t j) (hQ : Q.Monic) (hd : Q.natDegree = μ 0)
    (k : Fin 1) : P.IsRootVector k (t k) := by
  obtain rfl := Subsingleton.elim k 0
  rw [h.vector]
  exact PolarMap.isRootVector_of_eval h.mdifferentiable h.bijective.1 h.mark.symm hQ hd
    (H := fun _ => 0) continuousAt_const fun w _ => by rw [h.toFun_apply, add_zero]

end Point

section Node

variable {μ : Fin 2 → ℕ} {P : PolarMap μ} {t : Fin 2 → ℂ} {p q : ℂ[X]} {b c : ℂ}
  {j : Fin 2 → OnePoint ℂ → P.curve.carrier}

/-- The tangent vectors of the two coordinates are root vectors. -/
theorem IsNodeMap.isRootVector (h : IsNodeMap p q b c P t j) (hp : p.Monic)
    (hpd : p.natDegree = μ 0) (hq : q.Monic) (hqd : q.natDegree = μ 1) (k : Fin 2) :
    P.IsRootVector k (t k) := by
  rw [h.vector]
  obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
  · refine PolarMap.isRootVector_of_eval (h.mdifferentiable 0) (h.injective 0) (h.mark 0).symm hp
      hpd (H := fun w => q.eval (b * w) + c) (by fun_prop) fun w hw => ?_
    rw [h.toFun_left _ fun _ => inv_ne_zero hw, div_inv_eq_mul, add_assoc]
  · refine PolarMap.isRootVector_of_eval (h.mdifferentiable 1) (h.injective 1) (h.mark 1).symm hq
      hqd (H := fun w => p.eval (b * w) + c) (by fun_prop) fun w hw => ?_
    rw [h.toFun_right _ fun _ => inv_ne_zero hw, div_inv_eq_mul, add_comm (p.eval _), add_assoc]

/-- **Sums of polynomials on a curve `z w = b` are stable polar maps.** -/
theorem IsNodeMap.isStable (h : IsNodeMap p q b c P t j) : P.IsStable 0 := by
  have hfin : ∀ k, P.toFun (j k (1 : ℂ)) ≠ ∞ := Fin.forall_fin_two.2
    ⟨by rw [h.toFun_left _ fun _ => one_ne_zero]; exact OnePoint.coe_ne_infty _,
      by rw [h.toFun_right _ fun _ => one_ne_zero]; exact OnePoint.coe_ne_infty _⟩
  rcases eq_or_ne b 0 with rfl | hb
  swap
  · exact PolarMap.isStable_of_sphere (h.mdifferentiable 0) (h.bijective hb) (h.nodes hb) (hfin 0) 0
  -- two spheres
  obtain ⟨hsum, hcard⟩ := sum_genus_and_card_of_partition (X := fun _ : Fin 2 => OnePoint ℂ)
    h.isOpenEmbedding ⟨fun ⟨k, x⟩ ⟨l, y⟩ hxy => by
      rcases eq_or_ne k l with rfl | hkl
      · exact congrArg _ (h.injective k hxy)
      · exact absurd rfl ((h.apply_eq_iff_of_ne hkl).1 hxy).1, fun y => by
      obtain ⟨k, x, hx⟩ := h.exists_apply_eq y
      exact ⟨⟨k, x⟩, hx⟩⟩
  have hN : P.curve.nodes = 1 := by
    rw [← P.curve.ncard_nodePairs_eq, ncard_eq_one]
    exact ⟨_, Set.ext fun e => (h.mem_nodePairs e).trans (and_iff_right rfl)⟩
  refine ⟨(connectedSpace_glued_iff _).2 ⟨⟨j 0 ∞⟩, fun F hF hFn => ?_⟩, ?_, fun x hx => ?_⟩
  · have h1 : ∀ k x, F (j k x) = F (j 0 (0 : ℂ)) := fun k x => by
      have h2 : F (j k x) = F (j k (0 : ℂ)) := PreconnectedSpace.constant inferInstance
        (hF.comp (h.mdifferentiable k).continuous)
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨k, rfl⟩
      · exact h2
      · exact h2.trans (hFn _ ((h.mem_nodePairs _).2 ⟨rfl, rfl⟩) _ (Sym2.mem_mk_right _ _) _
          (Sym2.mem_mk_left _ _))
    intro x y
    obtain ⟨k, x, rfl⟩ := h.exists_apply_eq x
    obtain ⟨l, y, rfl⟩ := h.exists_apply_eq y
    rw [h1, h1 l]
  · rw [hsum, hcard, hN]
    simp [sum_genus_of_connected.1, genus_eq_zero_of_homeomorph (Homeomorph.refl (OnePoint ℂ))]
  · obtain ⟨k, x, rfl⟩ := h.exists_apply_eq x
    have h1 : ∀ y, P.toFun (j k y) = P.toFun (j k x) := fun y => hx _ <|
      (isPreconnected_range (h.mdifferentiable k).continuous).subset_connectedComponent
        (mem_range_self x) (mem_range_self y)
    exact absurd ((h1 _).trans ((h1 ∞).symm.trans (h.toFun_infty k))) (hfin k)

end Node

end GromovWitten
