/-
The degree of a glued map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedStable
import Canon.Lemmas.RiemannSurface.FibreCount
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface

/-!
# The degree of a glued map

The degree of a polar map, and so of a map that is glued from two of them, is the sum of the orders
of the poles: this is the number of points over a point of the circle `|z| = 1`.

## Main results

* `GromovWitten.PolarMap.IsRoots.finite_ncard_ne`: the degree of a polar map.
* `GromovWitten.IsGlued.finite_ncard_ne`: the degree of a glued map.
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- The points over `1 / w`. -/
theorem PolarMap.IsRoots.preimage_eq (hD : P.IsRoots R D) {w : ℂ} (hw : ‖w‖ < R) :
    P.toFun ⁻¹' {sphereInv (w : OnePoint ℂ)} = ⋃ i, D i '' {u | u ^ μ i = w} := by
  have hmem : ∀ {i} {u : ℂ}, u ^ μ i = w → u ∈ rootDisc (μ i) R := fun {i u} hu => by
    rwa [mem_rootDisc, ← norm_pow, hu]
  ext x
  rw [mem_preimage, mem_singleton_iff, mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x (by
      rwa [hx, sphereInv_sphereInv, coe_mem_sphereDisc])
    rw [hD.toFun_apply i u hu] at hx
    exact ⟨i, u, OnePoint.coe_injective (sphereInvHomeomorph.injective hx), rfl⟩
  · rintro ⟨i, u, hu, rfl⟩
    rw [hD.toFun_apply i u (hmem hu), hu]

/-- The number of points over `1 / w`. -/
theorem PolarMap.IsRoots.ncard_preimage (hR : 1 < R) (hD : P.IsRoots R D) {w : ℂ} (hw : ‖w‖ < R)
    (h0 : w ≠ 0) : (P.toFun ⁻¹' {sphereInv (w : OnePoint ℂ)}).ncard = ∑ i, μ i := by
  have hmem : ∀ i, {u | u ^ μ i = w} ⊆ rootDisc (μ i) R := fun i u (hu : u ^ μ i = w) => by
    rwa [mem_rootDisc, ← norm_pow, hu]
  have hdisj : Pairwise (Disjoint on fun i => D i '' {u | u ^ μ i = w}) := fun i i' hi =>
    (hD.disjoint hi).mono (image_mono (hmem i)) (image_mono (hmem i'))
  have h1 : ∀ i, (D i '' {u | u ^ μ i = w}).encard = μ i := fun i =>
    ((hD.injOn i).mono (hmem i)).encard_image.trans (encard_pow_eq (hD.pos hR i) h0)
  rw [hD.preimage_eq hw, ncard, encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype]
  simp only [h1]
  rw [← Nat.cast_sum, ENat.toNat_natCast]

/-- Over the outside of a circle a polar map is unramified off its poles. -/
theorem PolarMap.IsRoots.exists_injOn (hR : 1 < R) (hD : P.IsRoots R D) {i : Fin n} {u : ℂ}
    (hu : u ∈ rootDisc (μ i) R) (h0 : u ≠ 0) : ∃ U ∈ 𝓝 (D i u), InjOn P.toFun U := by
  obtain ⟨Φ, huΦ, hΦ⟩ := isLocalDiffeomorphAt_of_deriv_ne_zero (h := fun v : ℂ => v ^ μ i) (u := u)
    (Eventually.of_forall fun v => contDiffAt_id.pow _)
    (by simp [(hD.pos hR i).ne', h0])
  have h1 : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω (D i) (rootDisc (μ i) R) :=
    fun v => hD.isLocalDiffeomorphAt i v v.2
  refine ⟨D i '' (Φ.source ∩ rootDisc (μ i) R), ?_, ?_⟩
  · rw [← h1.isLocalHomeomorphOn.map_nhds_eq hu]
    exact image_mem_map (inter_mem (Φ.open_source.mem_nhds huΦ) ((isOpen_rootDisc _ _).mem_nhds hu))
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    rw [hD.toFun_apply i v hv.2, hD.toFun_apply i v' hv'.2] at h
    have h2 : v ^ μ i = v' ^ μ i := OnePoint.coe_injective (sphereInvHomeomorph.injective h)
    exact congrArg (D i) (Φ.injOn hv.1 hv'.1 ((hΦ hv.1).symm.trans (h2.trans (hΦ hv'.1))))

/-- Points of the unit circle are simple values of a polar map. -/
theorem PolarMap.IsRoots.exists_injOn_of_eq (hR : 1 < R) (hD : P.IsRoots R D)
    {x : P.curve.carrier} (hx : P.toFun x = sphereInv ((1 : ℂ) : OnePoint ℂ)) :
    ∃ U ∈ 𝓝 x, InjOn P.toFun U := by
  have h1 : ‖(1 : ℂ)‖ < R := by rwa [norm_one]
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 ((hD.preimage_eq h1).subset hx)
  refine hD.exists_injOn hR (by rwa [mem_rootDisc, ← norm_pow, hu]) fun h0 => ?_
  rw [mem_ofPred, h0, zero_pow (hD.pos hR i).ne'] at hu
  exact zero_ne_one hu

/-- The **degree of a polar map** is the sum of the orders of its poles. -/
theorem PolarMap.IsRoots.finite_ncard_ne (hR : 1 < R) (hD : P.IsRoots R D) :
    {q | (P.toFun ⁻¹' {q}).ncard ≠ ∑ i, μ i}.Finite := by
  rw [← hD.ncard_preimage hR (by rwa [norm_one]) one_ne_zero]
  exact RiemannSurfaceFibre.finite_ncard_preimage_ne P.mdifferentiable fun x =>
    hD.exists_injOn_of_eq hR

/-- The points of a glued curve over a point of the left disc. -/
theorem IsGlued.preimage_eq (h : IsGlued f P Q R D E j k) {q : OnePoint ℂ} (hq : q ∈ sphereDisc R) :
    f ⁻¹' {q} = j '' (P.toFun ⁻¹' {q}) := by
  ext y
  constructor
  · rintro rfl
    obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hq
    exact ⟨x, (h.apply_left x hx).symm, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    exact h.apply_left x hq

/-- The **degree of a glued map** is the sum of the orders of the poles of either part. -/
theorem IsGlued.finite_ncard_ne (hR : 1 < R) (hD : P.IsRoots R D) (h : IsGlued f P Q R D E j k) :
    {q | (f ⁻¹' {q}).ncard ≠ ∑ i, μ i}.Finite := by
  have hq : sphereInv ((1 : ℂ) : OnePoint ℂ) ∈ sphereDisc R := by
    rwa [sphereInv_coe_of_ne one_ne_zero, coe_mem_sphereDisc, norm_inv, norm_one, inv_one]
  have hinj : InjOn j (P.toFun ⁻¹' {sphereInv ((1 : ℂ) : OnePoint ℂ)}) :=
    h.bijOn_left.injOn.mono fun x (hx : P.toFun x = _) => by rwa [mem_ofPred, hx]
  rw [← hD.ncard_preimage hR (by rwa [norm_one]) one_ne_zero, ← hinj.ncard_image,
    ← h.preimage_eq hq]
  refine RiemannSurfaceFibre.finite_ncard_preimage_ne (h.mdifferentiable hR) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (h.preimage_eq hq).subset hy
  obtain ⟨U, hU, hUi⟩ := hD.exists_injOn_of_eq hR hx
  have hx' : P.toFun x ∈ sphereDisc R := (show P.toFun x = _ from hx) ▸ hq
  refine ⟨j '' (U ∩ {x | P.toFun x ∈ sphereDisc R}), ?_, ?_⟩
  · rw [← h.map_nhds hx']
    exact image_mem_map (inter_mem hU ((P.isOpen_preimage R).mem_nhds hx'))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [h.apply_left a ha.2, h.apply_left b hb.2] at hab
    rw [hUi ha.1 hb.1 hab]

/-- The degree of a glued map determines the sum of the orders of the poles. -/
theorem IsGlued.sum_eq (hR : 1 < R) (hD : P.IsRoots R D) (h : IsGlued f P Q R D E j k) {d : ℕ}
    (hd : {q | (f ⁻¹' {q}).ncard ≠ d}.Finite) : ∑ i, μ i = d := by
  by_contra hne
  refine infinite_univ ((hd.union (h.finite_ncard_ne hR hD)).subset fun q _ => ?_)
  by_contra hq
  simp only [mem_union, mem_ofPred, not_or, not_not] at hq
  exact hne (hq.2.symm.trans hq.1)

end GromovWitten

end
