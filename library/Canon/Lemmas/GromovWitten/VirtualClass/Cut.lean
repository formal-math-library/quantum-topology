/-
A curve with a map to the sphere is cut along the circles over the unit circle.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CapSide
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble

/-!
# Cutting a map to the sphere

A map of a nodal curve to the sphere that is unramified over the circle `|z| = 1` is glued from two
polar maps.

## Main results

* `GromovWitten.exists_isGlued`
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ}

/-- Inverting the map turns the annuli over `R⁻¹ < |z| < R`. -/
theorem IsRingCover.inv {n : ℕ} {μ : Fin n → ℕ} {R : ℝ} {B : Fin n → ℂ → C.carrier}
    (hB : IsRingCover f μ R B) : IsRingCover (fun x => sphereInv (f x)) μ R fun i u => B i u⁻¹ := by
  have hinv : ∀ {m : ℕ} {u : ℂ}, u ∈ rootRing m R → u⁻¹ ∈ rootRing m R := fun {m u} hu =>
    ⟨hu.2.1, by rw [inv_inv]; exact hu.1, inv_ne_zero hu.2.2⟩
  have himg : ∀ i, (fun u => B i u⁻¹) '' rootRing (μ i) R = B i '' rootRing (μ i) R := fun i => by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hinv hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hinv hu, congrArg (B i) (inv_inv u)⟩
  refine ⟨fun i u hu => ?_, fun i u hu v hv h => ?_, fun i k hik => ?_, fun i u hu => ?_,
    fun x hx hx' => ?_, fun p hp hp' => ?_⟩
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) C.carrier (isLocalDiffeomorphAt_of_deriv_ne_zero ?_ ?_)
      (hB.isLocalDiffeomorphAt i _ (hinv hu))
    · filter_upwards [isOpen_ne.mem_nhds hu.2.2] with v hv using contDiffAt_inv ℂ hv
    · rw [deriv_inv]
      exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hu.2.2))
  · exact inv_injective (hB.injOn i (hinv hu) (hinv hv) h)
  · simp only [onFun]
    rw [himg, himg]
    exact hB.disjoint hik
  · rw [hB.apply i _ (hinv hu), inv_pow, sphereInv_sphereInv,
      sphereInv_coe_of_ne (pow_ne_zero _ hu.2.2)]
  · simp only [himg]
    rw [sphereInv_sphereInv] at hx'
    exact hB.exists_apply_eq x hx' hx
  · rw [sphereInv_sphereInv] at hp'
    exact hB.toFun_branch p hp' hp

/-- The annulus `R⁻¹ < |z| < R` in the sphere. -/
theorem mem_sphereDisc_and_iff {p : OnePoint ℂ} {R : ℝ} (hR : 0 < R) :
    p ∈ sphereDisc R ∧ sphereInv p ∈ sphereDisc R ↔ ∃ z : ℂ, z = p ∧ R⁻¹ < ‖z‖ ∧ ‖z‖ < R := by
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    have h0 : z ≠ 0 := fun h0 => by
      rw [h0, sphereInv_zero] at h
      exact infty_notMem_sphereDisc h
    rw [sphereInv_coe_of_ne h0, coe_mem_sphereDisc, norm_inv,
      inv_lt_comm₀ (norm_pos_iff.2 h0) hR] at h
    exact ⟨z, rfl, h, mem_ball_zero_iff.1 hz⟩
  · rintro ⟨z, rfl, h1, h2⟩
    have h0 : 0 < ‖z‖ := (inv_pos.2 hR).trans h1
    refine ⟨coe_mem_sphereDisc.2 h2, ?_⟩
    rwa [sphereInv_coe_of_ne (norm_pos_iff.1 h0), coe_mem_sphereDisc, norm_inv, inv_lt_comm₀ h0 hR]

/-- A map that is unramified over the unit circle is so over an annulus around it. -/
theorem exists_isRingCover (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hun : ∀ x, f x ∈ (↑) '' sphere (0 : ℂ) 1 → x ∉ C.branchSet ∧ ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ (R : ℝ) (n : ℕ) (μ : Fin n → ℕ) (B : Fin n → ℂ → C.carrier), 1 < R ∧ (∀ i, 0 < μ i) ∧
      IsRingCover f μ R B := by
  -- where the map is ramified
  set N : Set C.carrier := {x | x ∉ C.branchSet ∧ ∃ U ∈ 𝓝 x, InjOn f U}ᶜ with hN
  have hNc : IsClosed N := by
    rw [isClosed_compl_iff]
    refine (finite_range C.branch).isClosed.isOpen_compl.inter (isOpen_iff_mem_nhds.2 ?_)
    rintro x ⟨U, hU, hUf⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, hUf⟩
  have hZ : IsClosed ((↑) ⁻¹' (f '' N) : Set ℂ) :=
    (hNc.isCompact.image hf.continuous).isClosed.preimage continuous_coe
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hZ.isOpen_compl
    (fun z hz h => by
      obtain ⟨x, hx, hxz⟩ := h
      exact hx (hun x ⟨z, hz, hxz.symm⟩))
  set R : ℝ := 1 + δ / 2 with hRdef
  have hR : 1 < R := by linarith
  have hR0 : 0 < R := one_pos.trans hR
  -- there is no ramification over the annulus
  have hann : ∀ x, f x ∈ sphereDisc R → sphereInv (f x) ∈ sphereDisc R → x ∉ N := by
    intro x h1 h2 hxN
    obtain ⟨z, hz, h3, h4⟩ := (mem_sphereDisc_and_iff hR0).1 ⟨h1, h2⟩
    have hz0 : 0 < ‖z‖ := (inv_pos.2 hR0).trans h3
    refine hδN ?_ ⟨x, hxN, hz.symm⟩
    refine mem_thickening_iff.2 ⟨(‖z‖⁻¹ : ℝ) • z, by simp [hz0.ne'], ?_⟩
    have h5 : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹ : ℝ) • z := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, h5, norm_smul, Real.norm_eq_abs, ← abs_of_pos hz0, ← abs_mul, abs_of_pos hz0,
      sub_mul, one_mul, inv_mul_cancel₀ hz0.ne', abs_lt]
    have h6 : 1 - δ / 2 < R⁻¹ := by
      rw [← one_div, lt_div_iff₀ hR0]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  -- the inverse of the map, scaled
  set F : C.carrier → ℂ := fun x => (R : ℂ)⁻¹ * chartInfty (f x) with hF
  set S : Set C.carrier := {x | f x ≠ ((0 : ℂ) : OnePoint ℂ)} with hS
  have hSo : IsOpen S := isOpen_ne.preimage hf.continuous
  have hsrc : ∀ x ∈ S, f x ∈ chartInfty.source := fun x hx => by
    rw [chartInfty_source, mem_preimage]
    have h : sphereInv (f x) ≠ (∞ : OnePoint ℂ) := fun h => hx (by
      rw [← sphereInv_sphereInv (f x), h, sphereInv_infty])
    exact OnePoint.ne_infty_iff_exists.1 h
  have hSf : ∀ x ∈ S, f x = sphereInv ((R * F x : ℂ) : OnePoint ℂ) := fun x hx => by
    rw [hF, mul_inv_cancel_left₀ (by exact_mod_cast hR0.ne')]
    exact (chartInfty.left_inv (hsrc x hx)).symm
  have hFr : ∀ x, x ∈ S ∧ F x ∈ ring (R ^ 2)⁻¹ 1 ↔
      f x ∈ sphereDisc R ∧ sphereInv (f x) ∈ sphereDisc R := fun x => by
    rw [mem_sphereDisc_and_iff hR0]
    constructor
    · rintro ⟨hx, h1, h2⟩
      have h0 : 0 < ‖F x‖ := (by positivity : 0 < (R ^ 2)⁻¹).trans h1
      refine ⟨(R * F x)⁻¹, ?_, ?_, ?_⟩
      · rw [hSf x hx, sphereInv_coe_of_ne]
        exact mul_ne_zero (by exact_mod_cast hR0.ne') (norm_pos_iff.1 h0)
      · rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          inv_lt_inv₀ hR0 (by positivity)]
        exact mul_lt_of_lt_one_right hR0 h2
      · rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          inv_lt_comm₀ (by positivity) hR0]
        rwa [sq, mul_inv, inv_mul_lt_iff₀ hR0] at h1
    · rintro ⟨z, hz, h1, h2⟩
      have h0 : 0 < ‖z‖ := (inv_pos.2 hR0).trans h1
      have hz0 := norm_pos_iff.1 h0
      refine ⟨fun h => hz0 (OnePoint.coe_injective (hz.trans h)), ?_⟩
      have h3 : ‖F x‖ = (R * ‖z‖)⁻¹ := by
        simp only [hF]
        rw [← hz, chartInfty_apply, sphereInv_coe_of_ne hz0, chartZero_coe, norm_mul, norm_inv,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le, mul_inv]
      rw [ring, mem_ofPred, h3, inv_lt_inv₀ (by positivity) (by positivity), sq,
        inv_lt_one₀ (by positivity)]
      exact ⟨mul_lt_mul_of_pos_left h2 hR0, by rwa [← inv_lt_iff_one_lt_mul₀' hR0]⟩
  have hFm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S := fun x hx => by
    refine (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (g := fun w : ℂ => (R : ℂ)⁻¹ * w)
      (f := fun x => chartInfty (f x)) x (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
        (MDifferentiableAt.comp (I' := 𝓘(ℂ)) x ((contMDiffAt_of_mem_maximalAtlas (n := ω)
          (IsManifold.subset_maximalAtlas chartInfty_mem_atlas) (hsrc x hx)).mdifferentiableAt
            (by simp)) (hf x))).mdifferentiableWithinAt
  have hFd : ∀ x ∈ S, F x ∈ ring (R ^ 2)⁻¹ 1 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω F x := by
    intro x hx hxr
    have h := (hFr x).1 ⟨hx, hxr⟩
    obtain ⟨-, U, hU, hUf⟩ := not_not.1 (hann x h.1 h.2)
    obtain ⟨e, he, hes, -, hee⟩ := Necks.exists_chart_of_injOn (u := F) (S := interior U ∩ S)
      (isOpen_interior.inter hSo) (hFm.mono inter_subset_right) (fun y hy z hz hyz =>
        hUf (interior_subset hy.1) (interior_subset hz.1) (by rw [hSf y hy.2, hSf z hz.2, hyz]))
          ⟨x, mem_interior_iff_mem_nhds.2 hU, hx⟩
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_of_mem_maximalAtlas he
      (hes.symm ▸ ⟨mem_interior_iff_mem_nhds.2 hU, hx⟩)) (Eventually.of_forall hee)
  have hFK : ∀ K ⊆ ring (R ^ 2)⁻¹ 1, IsCompact K → IsCompact (S ∩ F ⁻¹' K) := by
    intro K hK hKc
    have h : S ∩ F ⁻¹' K = f ⁻¹' ((fun k : ℂ => sphereInv ((R * k : ℂ) : OnePoint ℂ)) '' K) := by
      ext x
      constructor
      · rintro ⟨hx, hxK⟩
        exact ⟨_, hxK, (hSf x hx).symm⟩
      · rintro ⟨k, hk, hkx⟩
        have hk0 : k ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < (R ^ 2)⁻¹).trans (hK hk).1)
        have hx : x ∈ S := fun h0 => by
          have h1 := hkx.trans (h0.trans sphereInv_infty.symm)
          exact OnePoint.coe_ne_infty _ (sphereInvHomeomorph.injective h1)
        have h1 := OnePoint.coe_injective (sphereInvHomeomorph.injective (hkx.trans (hSf x hx)))
        refine ⟨hx, ?_⟩
        rwa [mem_preimage, ← mul_left_cancel₀ (by exact_mod_cast hR0.ne') h1]
    rw [h]
    exact ((hKc.image (continuous_sphereInv.comp (continuous_coe.comp
      (continuous_const.mul continuous_id)))).isClosed.preimage hf.continuous).isCompact
  obtain ⟨n, μ, A, hμ, hFA, hAd, hAi, hAdisj, hAU⟩ := exists_annuli hSo (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hR two_ne_zero)) hFd hFK
  set a : Fin n → ℝ := fun i => R ^ ((μ i : ℝ)⁻¹) with ha
  have ha0 : ∀ i, (a i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (Real.rpow_pos_of_pos hR0 _).ne'
  have hring : ∀ i (u : ℂ), u ∈ rootRing (μ i) R ↔
      (a i : ℂ)⁻¹ * u ∈ ring ((R ^ 2)⁻¹ ^ ((μ i : ℝ)⁻¹)) 1 := fun i u => by
    rw [← mul_mem_rootRing_iff (hμ i) hR0, mul_inv_cancel_left₀ (ha0 i)]
  have himg : ∀ i, (fun u => A i ((a i : ℂ)⁻¹ * u)) '' rootRing (μ i) R =
      A i '' ring ((R ^ 2)⁻¹ ^ ((μ i : ℝ)⁻¹)) 1 := fun i => by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, (hring i u).1 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨a i * u, (hring i _).2 ?_, ?_⟩ <;> simp only [inv_mul_cancel_left₀ (ha0 i), hu]
  refine ⟨R, n, μ, fun i u => A i ((a i : ℂ)⁻¹ * u), hR, hμ, fun i u hu => ?_,
    fun i u hu v hv h => ?_, fun i k hik => ?_, fun i u hu => ?_, fun x hx hx' => ?_,
    fun p hp hp' => ?_⟩
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) C.carrier (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := fun v => (a i : ℂ)⁻¹ * v) (Eventually.of_forall fun v =>
        contDiffAt_const.mul contDiffAt_id) (by simpa using ha0 i)) (hAd i _ ((hring i u).1 hu))
  · exact mul_left_cancel₀ (inv_ne_zero (ha0 i))
      (hAi i ((hring i u).1 hu) ((hring i v).1 hv) h)
  · simp only [onFun, himg]
    exact hAdisj hik
  · have h := (hring i u).1 hu
    have hS : A i ((a i : ℂ)⁻¹ * u) ∈ S := (hAU.subset (mem_iUnion.2 ⟨i, _, h, rfl⟩)).1
    rw [hSf _ hS, hFA i _ h, mul_pow, inv_pow, ← Complex.ofReal_pow,
      Real.rpow_inv_natCast_pow hR0.le (hμ i).ne', mul_inv_cancel_left₀ (by exact_mod_cast hR0.ne')]
  · simp only [himg]
    exact mem_iUnion.1 (hAU.symm.subset ((hFr x).2 ⟨hx, hx'⟩))
  · exact hann _ hp hp' fun h => h.1 (mem_range_self p)

/-- **Cutting.** A map of a nodal curve to the sphere that is unramified over the circle `|z| = 1`
is glued from two polar maps. -/
theorem exists_isGlued [Nonempty C.carrier] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hn : ∀ k, f (C.node k).1 = f (C.node k).2)
    (hun : ∀ x, f x ∈ (↑) '' sphere (0 : ℂ) 1 → x ∉ C.branchSet ∧ ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ (R : ℝ) (n : ℕ) (μ : Fin n → ℕ) (P Q : PolarMap μ) (D : Fin n → ℂ → P.curve.carrier)
      (E : Fin n → ℂ → Q.curve.carrier) (j : P.curve.carrier → C.carrier)
      (k : Q.curve.carrier → C.carrier),
      1 < R ∧ P.IsRoots R D ∧ Q.IsRoots R E ∧ IsGlued f P Q R D E j k := by
  obtain ⟨R, n, μ, B, hR, hμ, hB⟩ := exists_isRingCover hf hun
  obtain ⟨P, D, j, hD, hj, hjb, hjf, hjD, hjn⟩ := exists_polarMap hf hn hR hμ hB
  obtain ⟨Q, E, k, hE, hk, hkb, hkf, hkE, hkn⟩ := exists_polarMap
    (f := fun x => sphereInv (f x)) (mdifferentiable_sphereInv.comp hf)
      (fun l => congrArg sphereInv (hn l)) hR hμ hB.inv
  refine ⟨R, n, μ, P, Q, D, E, j, k, hR, hD, hE, hj, hk, hjb, hkb, hjf, fun x hx => ?_,
    fun i u hu hu' h0 => ?_, ?_⟩
  · rw [← hkf x hx, sphereInv_sphereInv]
  · rw [hjD i u ⟨hu, hu', h0⟩, hkE i u⁻¹ ⟨hu', by rwa [inv_inv], inv_ne_zero h0⟩, inv_inv]
  · rw [hjn, hkn]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      exact (mem_sphereDisc_or hR (f (C.node l).1)).imp (fun h => ⟨l, h, rfl⟩) fun h => ⟨l, h, rfl⟩
    · rintro _ ⟨l, -, rfl⟩
      exact ⟨l, rfl⟩
    · rintro _ ⟨l, -, rfl⟩
      exact ⟨l, rfl⟩

end GromovWitten

end
