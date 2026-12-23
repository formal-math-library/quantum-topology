/-
Affine charts of the moduli space for `(2, 2, 0)`.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.RatioPairing
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Cone

/-!
# Affine charts of the moduli space

The irreducible locus of the moduli space for `(2, 2, 0)` is an open set of a projective space.  The
ratios of the homogeneous coordinates to one of them are a holomorphic chart where this one has no
zeros.

## Main definition

* `FurtherNotions.HitchinOperator.IsAffineChart`

## Main results

* `FurtherNotions.HitchinOperator.exists_isHolomorphicChart_of_injOn`: charts from injective maps.
* `FurtherNotions.HitchinOperator.exists_isAffineChart`
-/

open Filter FlatConnection FurtherTheory.Faithful Function QuantumRep.SUn Set Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : M → E → E} {r : ℕ} {f : M → Fin r → ℂ} {S : Set M}

/-- **An injective map that is a holomorphic chart near every point** of an open set is one. -/
theorem exists_isHolomorphicChart_of_injOn [Nonempty M] (hf : InjOn f S)
    (h : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph M (Fin r → ℂ), x ∈ e.source ∧ e.source ⊆ S ∧
      EqOn e f e.source ∧ IsHolomorphicChart I J e) :
    ∃ c : OpenPartialHomeomorph M (Fin r → ℂ), c.source = S ∧ ⇑c = f ∧
      IsHolomorphicChart I J c := by
  let p := hf.toPartialEquiv f S
  have hp : ∀ x ∈ S, p.symm (f x) = x := fun x hx => p.left_inv hx
  have h1 : ∀ {e : OpenPartialHomeomorph M (Fin r → ℂ)}, e.source ⊆ S → EqOn e f e.source →
      ∀ y ∈ e.target, f (e.symm y) = y ∧ p.symm y = e.symm y := fun {e} hs he y hy => by
    have h2 : f (e.symm y) = y := by rw [← he (e.map_target hy), e.right_inv hy]
    refine ⟨h2, ?_⟩
    conv_lhs => rw [← h2]
    exact hp _ (hs (e.map_target hy))
  let c : OpenPartialHomeomorph M (Fin r → ℂ) :=
    { toPartialEquiv := p
      open_source := isOpen_iff_mem_nhds.2 fun x hx => by
        obtain ⟨e, hxe, hs, -⟩ := h x hx
        exact mem_of_superset (e.open_source.mem_nhds hxe) hs
      open_target := isOpen_iff_mem_nhds.2 fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨e, hxe, hs, he, -⟩ := h x hx
        rw [← he hxe]
        exact mem_of_superset (e.open_target.mem_nhds (e.map_source hxe)) fun y hy =>
          ⟨e.symm y, hs (e.map_target hy), (h1 hs he y hy).1⟩
      continuousOn_toFun := fun x hx => by
        obtain ⟨e, hxe, hs, he, -⟩ := h x hx
        exact ((e.continuousAt hxe).congr (eventually_of_mem (e.open_source.mem_nhds hxe)
          fun y hy => he hy)).continuousWithinAt
      continuousOn_invFun := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨e, hxe, hs, he, -⟩ := h x hx
        rw [← he hxe]
        exact ((e.continuousAt_symm (e.map_source hxe)).congr (eventually_of_mem
          (e.open_target.mem_nhds (e.map_source hxe))
            fun y hy => (h1 hs he y hy).2.symm)).continuousWithinAt }
  refine ⟨c, rfl, rfl, fun x hx a => ?_, fun y hy => ?_⟩
  · obtain ⟨e, hxe, hs, he, hc⟩ := h x hx
    exact (hc.holomorphic x hxe a).congr_of_eventuallyEq (eventually_of_mem
      (e.open_source.mem_nhds hxe) fun y hy => (congrFun (he hy) a).symm)
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨e, hxe, hs, he, hc⟩ := h x hx
    rw [← he hxe]
    exact ((hc.contMDiffAt_symm hxe).congr_of_eventuallyEq (eventually_of_mem
      (e.open_target.mem_nhds (e.map_source hxe)) fun y hy => (h1 hs he y hy).2)).contMDiffWithinAt

end Glue

/-- The chart `c` of the irreducible locus is given by the ratios of the homogeneous coordinates `Z`
to the `j`-th one. -/
structure IsAffineChart (Q : QuantumModuli 2 2 0) (h : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (Z : Q.Total → Fin 4 → ℂ) (j : Fin 4)
    (c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin 3 → ℂ)) : Prop where
  isHolomorphicChart : letI := Q.charted
    IsHolomorphicChart (𝓡 (moduliDim 2 2)) (Q.complexStructure h hh) c
  mem_source_iff : ∀ p : IrrTotal Q, Q.projIrr p ∈ c.source ↔ Z p.1 j ≠ 0
  apply_projIrr : ∀ (p : IrrTotal Q) i, c (Q.projIrr p) i = Z p.1 (j.succAbove i) / Z p.1 j

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4) (j : Fin 4)

/-- Points of the circle bundle over one class have proportional coordinates. -/
theorem exists_toFun_eq_smul {p q : Q.Total} (hpq : Q.proj p = Q.proj q) :
    ∃ a : ℂ, a ≠ 0 ∧ F.toFun p = a • F.toFun q := by
  have := nonempty_irrTotal Q
  obtain ⟨c, rfl⟩ := (Q.proj_eq_iff _ _).1 hpq
  exact ⟨c, c.coe_ne_zero, F.toFun_smul rfl c p⟩

/-- The differentials of the ratios of the homogeneous coordinates to one of them separate the
tangent vectors. -/
theorem eq_zero_of_dComplex_ratio {p : IrrTotal Q} (hj : F.toFun p.1 j ≠ 0)
    {φ : Fin 3 → irreducibleModuli 2 2 0 → ℂ} (hφ : letI := Q.charted
      ∀ i, ContMDiffAt (𝓡 (moduliDim 2 2)) 𝓘(ℝ, ℂ) ∞ (φ i) (Q.projIrr p))
    (hFφ : ∀ᶠ q in 𝓝 p, ∀ i, F.toFun q.1 (j.succAbove i) = φ i (Q.projIrr q) * F.toFun q.1 j)
    {v : EuclideanSpace ℝ (Fin (moduliDim 2 2))} (hv : letI := Q.charted
      ∀ i, dComplex (𝓡 (moduliDim 2 2)) (φ i) (Q.projIrr p) v = 0) : v = 0 := by
  let := Q.charted
  let := Q.isManifold
  have := nonempty_irrTotal Q
  choose A hA using fun χ => F.exists_twistMatrix rfl
    (nonempty_bundleLift_isTwist_genusTwo (Q := Q) χ).some
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  obtain ⟨u, rfl⟩ := hD v
  have hπ : MDifferentiableAt (𝓡 (moduliDim 2 2 + 1)) (𝓡 (moduliDim 2 2)) Q.projIrr p :=
    Q.contMDiff_proj.mdifferentiable (by simp) p
  have h2 : ∀ i, F.differential p u i = F.toFun p.1 i * (F.differential p u j / F.toFun p.1 j) :=
    fun i => by
      obtain rfl | ⟨i, rfl⟩ := j.eq_self_or_eq_succAbove i
      · rw [mul_div_cancel₀ _ hj]
      have h3 := ((((hφ i).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        hπ.hasMFDerivAt).mul ((F.mem_verlindeFibre j).1.1.mdifferentiable (by simp)
          p).hasMFDerivAt).congr_of_eventuallyEq (hFφ.mono fun q hq => hq i)
      have h4 : F.differential p u (j.succAbove i) = φ i (Q.projIrr p) *
          (id (mfderiv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => F.toFun q.1 j) p u) :
            ℂ) + F.toFun p.1 j * dComplex (𝓡 (moduliDim 2 2)) (φ i) (Q.projIrr p) (Q.dproj p u) :=
        (F.mfderiv_restrict_apply p u _).trans (congrArg
          (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1)) →L[ℝ] ℂ => L u) h3.mfderiv)
      rw [hDp, hv, mul_zero, add_zero, ← F.mfderiv_restrict_apply] at h4
      rw [h4, hFφ.self_of_nhds i, mul_assoc, mul_div_cancel₀ _ hj]
      rfl
  rw [← hDp]
  exact F.dproj_eq_zero_of_smul hA (p := p) (v := u)
    (a := F.differential p u j / F.toFun p.1 j) (funext fun i => (h2 i).trans (mul_comm _ _))

/-- **The affine charts.** -/
theorem exists_isAffineChart : ∃ c, IsAffineChart Q h hh F.toFun j c := by
  let := Q.charted
  let := Q.isManifold
  have := nonempty_irrTotal Q
  have : Nonempty (irreducibleModuli 2 2 0) := ⟨Q.projIrr (Classical.arbitrary _)⟩
  let σ : irreducibleModuli 2 2 0 → IrrTotal Q := surjInv (surjective_projIrr Q)
  have hσ : ∀ m, Q.projIrr (σ m) = m := surjInv_eq (surjective_projIrr Q)
  have hσ' : ∀ p : IrrTotal Q, ∃ a : ℂ, a ≠ 0 ∧ F.toFun (σ (Q.projIrr p)).1 = a • F.toFun p.1 :=
    fun p => exists_toFun_eq_smul F (congrArg Subtype.val (hσ (Q.projIrr p)))
  let f : irreducibleModuli 2 2 0 → Fin 3 → ℂ := fun m i =>
    F.toFun (σ m).1 (j.succAbove i) / F.toFun (σ m).1 j
  let S : Set (irreducibleModuli 2 2 0) := {m | F.toFun (σ m).1 j ≠ 0}
  have hf : ∀ (p : IrrTotal Q) i,
      f (Q.projIrr p) i = F.toFun p.1 (j.succAbove i) / F.toFun p.1 j := fun p i => by
    obtain ⟨a, ha, h1⟩ := hσ' p
    simp only [f, h1, Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ ha
  have hS : ∀ p : IrrTotal Q, Q.projIrr p ∈ S ↔ F.toFun p.1 j ≠ 0 := fun p => by
    obtain ⟨a, ha, h1⟩ := hσ' p
    change F.toFun (σ (Q.projIrr p)).1 j ≠ 0 ↔ _
    rw [h1, Pi.smul_apply, smul_eq_mul]
    simp [ha]
  have hinj : InjOn f S := fun m hm m' hm' hmm => by
    have h1 : F.toFun (σ m').1 = (F.toFun (σ m').1 j / F.toFun (σ m).1 j) • F.toFun (σ m).1 := by
      funext i
      obtain rfl | ⟨i, rfl⟩ := j.eq_self_or_eq_succAbove i
      · exact (div_mul_cancel₀ _ hm).symm
      · have h2 := congrFun hmm i
        simp only [f] at h2
        rw [div_eq_div_iff hm hm'] at h2
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
        linear_combination -h2
    have h2 := HitchinFormula.proj_eq_of_toFun_eq F h1
    rw [← hσ m, ← hσ m']
    exact (Subtype.ext h2).symm
  obtain ⟨c, hcS, hcf, hc⟩ := exists_isHolomorphicChart_of_injOn (I := 𝓡 (moduliDim 2 2))
    (J := Q.complexStructure h hh) hinj fun m hm => by
    set p := σ m
    have hpm : Q.projIrr p = m := hσ m
    have hj : F.toFun p.1 j ≠ 0 := hm
    choose φ hφ hFφ using fun i : Fin 3 => exists_isHolomorphicFunctionAt_ratio
      (F.mem_verlindeFibre (j.succAbove i)) (F.mem_verlindeFibre j) (p₀ := p) hj
    have hev : ∀ᶠ x in 𝓝 m, ∀ i, IsHolomorphicFunctionAt (𝓡 (moduliDim 2 2))
        (Q.complexStructure h hh) (φ i) x ∧ ∀ q, Q.projIrr q = x → F.toFun q.1 j ≠ 0 ∧
          F.toFun q.1 (j.succAbove i) = φ i (Q.projIrr q) * F.toFun q.1 j := by
      rw [← hpm]
      exact eventually_all.2 fun i => (hφ i).and (eventually_comap.1 (hFφ i))
    obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 hev
    have hUf : ∀ x ∈ U, x ∈ S ∧ ∀ i, f x i = φ i x := fun x hx => by
      obtain ⟨q, rfl⟩ := surjective_projIrr Q x
      refine ⟨(hS q).2 ((hU _ hx 0).2 q rfl).1, fun i => ?_⟩
      rw [hf, ((hU _ hx i).2 q rfl).2, mul_div_cancel_right₀ _ ((hU _ hx i).2 q rfl).1]
    have hsm : ContMDiffOn (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun x i => φ i x) U :=
      fun x hx => (contMDiffAt_pi_space.2 fun i => (hU x hx i).1.1).contMDiffWithinAt
    have hmd := (hsm.contMDiffAt (hUo.mem_nhds hmU)).mdifferentiableAt (by simp)
    obtain ⟨e, hme, hes, hev, -, hei⟩ :=
      Manifold.exists_openPartialHomeomorph_of_bijective_fderiv hUo hmU hsm (by
        have hinj : Injective (fderiv ℝ ((fun x i => φ i x) ∘
            (extChartAt (𝓡 (moduliDim 2 2)) m).symm) (extChartAt (𝓡 (moduliDim 2 2)) m m)) := by
          refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
          have h1 : (id (mfderiv (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 3 → ℂ) (fun x i => φ i x) m v) :
              Fin 3 → ℂ) = 0 := by
            rw [hmd.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
            exact hv
          refine eq_zero_of_dComplex_ratio F j hj (φ := φ)
            (fun i => by rw [hpm]; exact (hU m hmU i).1.1) ?_ fun i => ?_
          · filter_upwards [Q.contMDiff_proj.continuous.continuousAt.eventually
              (hpm ▸ hUo.mem_nhds hmU : U ∈ 𝓝 (Q.projIrr p))] with q hq i
            exact ((hU _ hq i).2 q rfl).2
          · rw [hpm]
            exact ((congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ => L v)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).hasMFDerivAt.comp m
                hmd.hasMFDerivAt).mfderiv)).trans (congrFun h1 i)
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype]
          simp
          rfl)).1 hinj⟩)
    exact ⟨e, hme, fun x hx => (hUf x (hes hx).1).1, fun x hx => (hev x hx).trans
      (funext fun i => ((hUf x (hes hx).1).2 i).symm), fun x hx i =>
        (hU x (hes hx).1 i).1.congr_of_eventuallyEq (eventually_of_mem (e.open_source.mem_nhds hx)
          fun y hy => congrFun (hev y hy) i), hei⟩
  exact ⟨c, hc, fun p => by rw [hcS, hS], fun p i => by rw [hcf, hf]⟩

end FurtherNotions.HitchinOperator

end
