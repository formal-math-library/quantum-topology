/-
Functions on the irreducible locus in homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.RatioPairing
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Basic
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Cone
import Canon.Lemmas.FurtherNotions.HitchinOperator.DensityUnique

/-!
# Functions without Levi form in homogeneous coordinates

On the irreducible locus of the moduli space for `(2, 2, 0)` the coordinates of a holomorphic chart
are holomorphic functions of the homogeneous coordinates.  So a smooth function whose Levi form
vanishes in holomorphic charts is a pluriharmonic function of the homogeneous coordinates.

## Main results

* `FurtherNotions.HitchinFormula.exists_contDiffAt_leftInverse`: left inverses of holomorphic maps.
* `FurtherNotions.HitchinFormula.exists_contDiffAt_chart`: charts and homogeneous coordinates.
* `FurtherNotions.HitchinFormula.isPluriharmonicAt_classMap`: functions without Levi form.
-/

open Filter FlatConnection FurtherTheory.Faithful QuantumRep.SUn Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- A holomorphic map with injective derivative has a holomorphic left inverse near the point. -/
theorem exists_contDiffAt_leftInverse {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {R : V → W} {x : V} (hR : ContDiffAt ℂ 2 R x) (hinj : Function.Injective (fderiv ℂ R x)) :
    ∃ G : W → V, ContDiffAt ℂ 2 G (R x) ∧ ∀ᶠ y in 𝓝 x, G (R y) = y := by
  have := FiniteDimensional.complete ℂ V
  obtain ⟨L, hL⟩ := (fderiv ℂ R x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let A : W →L[ℂ] V := L.toContinuousLinearMap
  have h1 : ContDiffAt ℂ 2 (fun y => A (R y)) x := A.contDiff.contDiffAt.comp x hR
  have h2 : HasFDerivAt (fun y => A (R y)) (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) x := by
    have h3 := A.hasFDerivAt.comp x (hR.differentiableAt two_ne_zero).hasFDerivAt
    rwa [show A.comp (fderiv ℂ R x) = (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) from
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v] at h3
  exact ⟨fun w => h1.localInverse h2 two_ne_zero (A w),
    (h1.to_localInverse h2 two_ne_zero).comp (R x) A.contDiff.contDiffAt,
    (h1.hasStrictFDerivAt' h2 two_ne_zero).eventually_left_inverse⟩

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4)
  {κ : (Fin 4 → ℂ) → SpecialUnitaryModuli 2 2 0}
  (hκ : ∀ (a : ℂ) p, a ≠ 0 → κ (a • F.toFun p) = Q.proj p)

include hκ

/-- **The coordinates of a holomorphic chart** are holomorphic functions of the homogeneous
coordinates. -/
theorem exists_contDiffAt_chart {z : Fin 4 → ℂ} (hz : z ≠ 0) {m : irreducibleModuli 2 2 0}
    (hzm : κ z = m) {r : ℕ} {c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin r → ℂ)}
    (hm : m ∈ c.source)
    (hc : letI := Q.charted
      IsHolomorphicChart (𝓡 (moduliDim 2 2)) (Q.complexStructure h hh) c) :
    ∃ K : (Fin 4 → ℂ) → Fin r → ℂ, ContDiffAt ℂ 2 K z ∧
      ∀ᶠ w in 𝓝 z, ∃ x ∈ c.source, κ w = x ∧ K w = c x := by
  let := Q.charted
  let := Q.isManifold
  have := nonempty_irrTotal Q
  choose A hA using fun χ => F.exists_twistMatrix rfl
    (nonempty_bundleLift_isTwist_genusTwo (Q := Q) χ).some
  have hcoord : ∀ z : Fin 4 → ℂ, z ≠ 0 → ∃ (a : ℂ) (p : Q.Total), a ≠ 0 ∧ z = a • F.toFun p :=
    fun z hz => by
      obtain ⟨a, p, hap⟩ := F.exists_eq_smul rfl z
      exact ⟨a, p, fun h0 => hz (by rw [hap, h0, zero_smul]), hap⟩
  -- the ratios of the homogeneous coordinates are functions of those of the chart
  obtain ⟨a, p', ha, rfl⟩ := hcoord z hz
  have hp' : Q.proj p' = m := by rw [← hκ a p' ha, hzm]
  have hp : Q.proj p' ∈ irreducibleModuli 2 2 0 := hp' ▸ m.2
  obtain rfl : Q.projIrr ⟨p', hp⟩ = m := Subtype.ext hp'
  set p : IrrTotal Q := ⟨p', hp⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (F.ne_zero p')
  choose φ hφ hFφ using fun i => exists_isHolomorphicFunctionAt_ratio (F.mem_verlindeFibre i)
    (F.mem_verlindeFibre j) (p₀ := p) hj
  have hval : ∀ i, F.toFun p' i = φ i (Q.projIrr p) * F.toFun p' j := fun i =>
    ((eventually_comap.1 (hFφ i)).self_of_nhds p rfl).2
  have hR : ∀ i, AnalyticAt ℂ (fun y => φ i (c.symm y)) (c (Q.projIrr p)) := fun i =>
    hc.analyticAt hm (hφ i)
  -- they determine the coordinates of the chart
  have hinj : Function.Injective (fderiv ℂ (fun y i => φ i (c.symm y)) (c (Q.projIrr p))) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, hv⟩ := hc.exists_dComplex_eq hm w
    obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
    obtain ⟨u, rfl⟩ := hD v
    have hπ : MDifferentiableAt (𝓡 (moduliDim 2 2 + 1)) (𝓡 (moduliDim 2 2)) Q.projIrr p :=
      Q.contMDiff_proj.mdifferentiable (by simp) p
    have h1 : ∀ i, dComplex (𝓡 (moduliDim 2 2)) (φ i) (Q.projIrr p) (D u) = 0 := fun i => by
      rw [hc.dComplex_eq hm (hφ i).self_of_nhds.1, funext hv,
        (hR i).differentiableAt.fderiv_restrictScalars ℝ]
      rw [fderiv_pi fun i => (hR i).differentiableAt] at hw
      exact congrFun hw i
    have h2 : ∀ i, F.differential p u i = F.toFun p' i * (F.differential p u j / F.toFun p' j) :=
      fun i => by
      have h3 := ((((hφ i).self_of_nhds.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        hπ.hasMFDerivAt).mul ((F.mem_verlindeFibre j).1.1.mdifferentiable (by simp)
          p).hasMFDerivAt).congr_of_eventuallyEq ((hπ.continuousAt.eventually
            (eventually_comap.1 (hFφ i))).mono fun q hq => (hq q rfl).2)
      have h4 : F.differential p u i = φ i (Q.projIrr p) *
          (id (mfderiv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => F.toFun q.1 j) p u) :
            ℂ) + F.toFun p' j * dComplex (𝓡 (moduliDim 2 2)) (φ i) (Q.projIrr p) (Q.dproj p u) :=
        (F.mfderiv_restrict_apply p u i).trans (congrArg
          (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1)) →L[ℝ] ℂ => L u) h3.mfderiv)
      rw [hDp, h1, mul_zero, add_zero, ← F.mfderiv_restrict_apply] at h4
      rw [h4, hval i, mul_assoc, mul_div_cancel₀ _ hj]
      rfl
    have h3 := F.dproj_eq_zero_of_smul hA (p := p) (v := u)
      (a := F.differential p u j / F.toFun p' j) (funext fun i => (h2 i).trans (mul_comm _ _))
    refine funext fun a => ?_
    rw [← hv, ← hDp, h3, map_zero]
    rfl
  obtain ⟨G, hG, hGR⟩ := exists_contDiffAt_leftInverse
    (contDiffAt_pi.2 fun i => (hR i).contDiffAt) hinj
  have hratio : ∀ (b : ℂ) (q : IrrTotal Q), b ≠ 0 → Q.projIrr q ∈ c.source →
      (∀ i, F.toFun q.1 j ≠ 0 ∧ F.toFun q.1 i = φ i (Q.projIrr q) * F.toFun q.1 j) →
      (fun i => (b • F.toFun q.1) i / (b • F.toFun q.1) j) =
        fun i => φ i (c.symm (c (Q.projIrr q))) := fun b q hb hq h => funext fun i => by
    rw [c.left_inv hq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hb, (h i).2, mul_div_cancel_right₀ _ (h i).1]
  refine ⟨fun w => G fun i => w i / w j, ?_, ?_⟩
  · refine ContDiffAt.comp _ (g := G) (f := fun w : Fin 4 → ℂ => fun i => w i / w j) ?_
      (contDiffAt_pi.2 fun i => (contDiff_apply ℂ ℂ i).contDiffAt.div
        (contDiff_apply ℂ ℂ j).contDiffAt (mul_ne_zero ha hj))
    rw [hratio a p ha hm fun i => ⟨hj, hval i⟩]
    exact hG
  · obtain ⟨κ', hκ'c, hκ'⟩ := exists_classMap F
    have h1 : Subtype.val '' {x | x ∈ c.source ∧ G (fun i => φ i (c.symm (c x))) = c x ∧
        ∀ i q, Q.projIrr q = x → F.toFun q.1 j ≠ 0 ∧
          F.toFun q.1 i = φ i (Q.projIrr q) * F.toFun q.1 j} ∈ 𝓝 (κ' (a • F.toFun p')) := by
      rw [hκ' a p' ha]
      refine (isOpen_irreducibleModuli.isOpenEmbedding_subtypeVal.image_mem_nhds
        (x := Q.projIrr p)).2 ?_
      filter_upwards [c.open_source.mem_nhds hm, (c.continuousAt hm).eventually hGR,
        eventually_all.2 fun i => eventually_comap.1 (hFφ i)] with x hx hx' hx''
      exact ⟨hx, hx', hx''⟩
    filter_upwards [(hκ'c.continuousAt (isOpen_compl_singleton.mem_nhds hz)).eventually h1,
      isOpen_compl_singleton.mem_nhds hz] with w ⟨x, ⟨hx, hx', hx''⟩, hxw⟩ hw
    obtain ⟨b, q, hb, rfl⟩ := hcoord w hw
    rw [hκ' b q hb] at hxw
    have hq : Q.proj q ∈ irreducibleModuli 2 2 0 := hxw ▸ x.2
    obtain rfl : Q.projIrr ⟨q, hq⟩ = x := Subtype.ext hxw.symm
    exact ⟨_, hx, hκ b q hb, (congrArg G (hratio b _ hb hx fun i => hx'' i _ rfl)).trans hx'⟩

/-- **Functions without Levi form** are pluriharmonic functions of the homogeneous coordinates. -/
theorem isPluriharmonicAt_classMap :
    letI := Q.charted
    letI := Q.isManifold
    ∀ {H : irreducibleModuli 2 2 0 → ℝ}, ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ) ∞ H →
      (∀ m : irreducibleModuli 2 2 0, ∃ (r : ℕ)
        (c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin r → ℂ)), m ∈ c.source ∧
          IsHolomorphicChart (𝓡 (moduliDim 2 2)) (Q.complexStructure h hh) c ∧
            levi (fun y => H (c.symm y)) (c m) = 0) →
      ∀ {z : Fin 4 → ℂ}, z ≠ 0 → κ z ∈ irreducibleModuli 2 2 0 →
        IsPluriharmonicAt (fun z => Function.extend Subtype.val H 0 (κ z)) z := by
  let := Q.charted
  let := Q.isManifold
  intro H hH hlevi z hz hκz
  obtain ⟨r, c, hm, hc, h0⟩ := hlevi ⟨κ z, hκz⟩
  obtain ⟨K, hK, hKκ⟩ := exists_contDiffAt_chart F hκ hz rfl hm hc
  have h1 : K z = c ⟨κ z, hκz⟩ := by
    obtain ⟨x, -, hx, hKx⟩ := hKκ.self_of_nhds
    rw [hKx, ← show (⟨κ z, hκz⟩ : irreducibleModuli 2 2 0) = x from Subtype.ext hx]
  have h2 : ContDiffAt ℝ ∞ (fun y => H (c.symm y)) (K z) := by
    rw [h1]
    exact ((hH _).comp _ (hc.contMDiffAt_symm hm)).contDiffAt
  refine (IsPluriharmonicAt.comp (f := fun y => H (c.symm y)) ⟨h2.of_le (by norm_cast),
    HitchinOperator.add_eq_zero_of_levi_eq_zero h2 (h1 ▸ h0)⟩ hK).congr ?_
  filter_upwards [hKκ] with w ⟨x, hx, hκx, hKx⟩
  rw [hκx, Subtype.val_injective.extend_apply, hKx, c.left_inv hx]

end FurtherNotions.HitchinFormula
