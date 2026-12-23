/-
The signed count of the preimages of a point along a sphere of the positive class.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.CLS.WindingStable
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# The counts of preimages along a sphere

Two maps `u`, `v` of the plane, glued by `ζ ↦ 1/ζ`, form a sphere in the symmetric product.  The
diffeomorphism of the open disc with the plane makes `v` a disc with constant boundary value
`u 0`, a Whitney disc for the tori of the points of `u 0`.  Its multiplicity is constant off these
points, and it does not change along a homotopy of spheres.  So for a sphere of the positive class
every point off `u 0` with finitely many transverse preimages has signed count one.

## Main results

* `FloerTheory.GenericPaths.exists_disc_of_glue`: the disc of a sphere.
* `FloerTheory.GenericPaths.hasMultiplicity_of_ballChart`: its multiplicities.
* `FloerTheory.GenericPaths.winding_eq_of_homotopy`: the winding along a homotopy of spheres.
* `FloerTheory.GenericPaths.sum_sign_eq_one_of_sphere`: the signed count is one.
* `FloerTheory.GenericPaths.exists_mem_points_of_sphere`: the sphere meets every divisor.
-/

open Set Function Filter Metric
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.GenericPaths

open FloerAnalysis HeegaardFloer
open SymmetricProductSpace (points mk_surjective mem_points_mk mk_eq_mk_iff)

/-- The determinant of a multiple of the identity of the plane plus a map of rank one. -/
theorem det_smul_id_add_smulRight (c : ℝ) (D : ℂ →L[ℝ] ℝ) (z : ℂ) :
    (c • ContinuousLinearMap.id ℝ ℂ + D.smulRight z).det = c ^ 2 + c * D z := by
  have h := LinearMap.det_toMatrix Complex.basisOneI
    ((c • ContinuousLinearMap.id ℝ ℂ + D.smulRight z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have hz : D z = z.re * D 1 + z.im * D Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [hz]
  ring

/-- The diffeomorphism of the open disc with the plane preserves the orientation. -/
theorem exists_hasFDerivAt_ballChart {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ A : ℂ →L[ℝ] ℂ, 0 < A.det ∧ HasFDerivAt (univUnitBall.symm : ℂ → ℂ) A z := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hs : 0 < √(1 - ‖z‖ ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasFDerivAt (fun y : ℂ => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have h2 := ((hasDerivAt_inv hs.ne').comp_hasFDerivAt z (h1.sqrt hpos.ne'))
  refine ⟨_, ?_, h2.smul (hasFDerivAt_id z)⟩
  rw [det_smul_id_add_smulRight]
  set s := √(1 - ‖z‖ ^ 2) with hs'
  simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply, innerSL_apply_apply,
    smul_eq_mul, Function.comp_apply, nsmul_eq_mul, Nat.cast_ofNat, real_inner_self_eq_norm_sq]
  calc (0 : ℝ) < s⁻¹ ^ 2 + ‖z‖ ^ 2 * s⁻¹ ^ 4 := by positivity
    _ = _ := by field_simp; ring

/-- Outside the unit circle of the disc the diffeomorphism with the plane is the inverse of a map
that tends to `0` at the circle. -/
theorem inv_ballChart (z : ℂ) :
    ((univUnitBall.symm : ℂ → ℂ) z)⁻¹ = (√(1 - ‖z‖ ^ 2) : ℂ) * z⁻¹ := by
  show ((√(1 - ‖z‖ ^ 2))⁻¹ • z)⁻¹ = _
  rw [Complex.real_smul, mul_inv, Complex.ofReal_inv, inv_inv]

/-- The disc of a sphere: the first map on the open disc and the centre of the second on the
circle. -/
theorem exists_disc_of_glue {X : Type*} [TopologicalSpace X] {u v : C(ℂ, X)}
    (h : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) :
    ∃ U : C(closedBall (0 : ℂ) 1, X), (∀ z : ℂ, ‖z‖ = 1 → diskExtension U z = u 0) ∧
      ∀ z : ℂ, ‖z‖ < 1 → diskExtension U z = v (univUnitBall.symm z) := by
  set f : ℂ → X := fun z => if ‖z‖ < 1 then v (univUnitBall.symm z) else u 0 with hf
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → f z = u ((√(1 - ‖z‖ ^ 2) : ℂ) * z⁻¹) := by
    intro z hz hz0
    rw [hf]
    dsimp only
    split_ifs with h1
    · have hne : (√(1 - ‖z‖ ^ 2) : ℂ) * z⁻¹ ≠ 0 := mul_ne_zero
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])).ne')
        (inv_ne_zero hz0)
      rw [← inv_ballChart] at hne ⊢
      rw [h _ hne, inv_inv]
    · rw [le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 h1)]
      simp
  have hc : ContinuousOn f (closedBall 0 1) := by
    intro z hz
    by_cases h1 : ‖z‖ < 1
    · have hev : f =ᶠ[𝓝 z] fun y => v (univUnitBall.symm y) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with y hy
        simp [hf, hy]
      refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
      obtain ⟨A, -, hA⟩ := exists_hasFDerivAt_ballChart h1
      exact v.continuous.continuousAt.comp hA.continuousAt
    · have hz0 : z ≠ 0 := by
        rintro rfl
        simp at h1
      have hev : f =ᶠ[𝓝[closedBall 0 1] z] fun y => u ((√(1 - ‖y‖ ^ 2) : ℂ) * y⁻¹) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with y hy hy0
        exact hin y hy hy0
      refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq hev (hin z hz hz0)
      exact u.continuous.continuousAt.comp ((by fun_prop :
        ContinuousAt (fun y : ℂ => (√(1 - ‖y‖ ^ 2) : ℂ)) z).mul (continuousAt_inv₀ hz0))
  refine ⟨⟨fun z => f z, continuousOn_iff_continuous_domRestrict.1 hc⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
    simp [hf, hz]
  · rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
    simp [hf, hz]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A disc that is a map of the plane read in the diffeomorphism of the open disc with the plane
has the signed count of the crossings of that map as multiplicity. -/
theorem hasMultiplicity_of_ballChart {v : ℂ → SymmetricProductSpace S d}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {w : S}
    (hb : ∀ z : ℂ, ‖z‖ = 1 → w ∉ points (diskExtension U z))
    (hU : ∀ z : ℂ, ‖z‖ < 1 → diskExtension U z = v (univUnitBall.symm z))
    {T : Finset ℂ} {ε : ℂ → ℤ} (hT : ∀ η, w ∈ points (v η) ↔ η ∈ T)
    (hε : ∀ η ∈ T, (∀ p, SymmetricProductSpace.mk p = v η → ∃! k, p k = w) ∧
      ∃ (r : ℂ → S) (L : ℂ →L[ℝ] ℂ), r η = w ∧ ContinuousAt r η ∧
      (∀ᶠ y in 𝓝 η, ∃ p, SymmetricProductSpace.mk p = v y ∧ ∃ k, p k = r y) ∧
      HasFDerivAt (fun y => chartAt ℂ w (r y)) L η ∧ (ε η = 1 ∨ ε η = -1) ∧ 0 < ε η * L.det) :
    HasMultiplicity SymmetricProductSpace.mk w U (∑ η ∈ T, ε η) := by
  classical
  set ψ : ℂ → ℂ := ⇑(univUnitBall (E := ℂ)).symm
  set φ : ℂ → ℂ := ⇑(univUnitBall (E := ℂ))
  have hφb : ∀ η, ‖φ η‖ < 1 := fun η => mem_ball_zero_iff.1
    ((univUnitBall (E := ℂ)).map_source (mem_univ η))
  have hψφ : ∀ η, ψ (φ η) = η := fun η => (univUnitBall (E := ℂ)).left_inv (mem_univ η)
  have hφψ : ∀ z, ‖z‖ < 1 → φ (ψ z) = z := fun z hz =>
    (univUnitBall (E := ℂ)).right_inv (mem_ball_zero_iff.2 hz)
  refine ⟨T.image φ, fun z => ε (ψ z), fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, k, hk⟩
      have hwz : w ∈ points (diskExtension U z) := hp ▸ mem_points_mk.2 ⟨k, hk⟩
      have hz1 : ‖z‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h => hb z h hwz
      exact ⟨ψ z, (hT _).1 (hU z hz1 ▸ hwz), hφψ z hz1⟩
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨p, hp⟩ := mk_surjective (v η)
      obtain ⟨k, hk⟩ := mem_points_mk.1
        (hp.symm ▸ (hT η).2 hη : w ∈ points (SymmetricProductSpace.mk p))
      exact ⟨p, by rw [hU _ (hφb η), hψφ, hp], k, hk⟩
  · obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨huniq, r, L, hr, hrc, hev, hd, hε', hdet⟩ := hε η hη
    obtain ⟨A, hA, hψd⟩ := exists_hasFDerivAt_ballChart (hφb η)
    rw [← hψφ η] at hrc hd hev
    refine ⟨hφb η, fun p hp => huniq p ?_, r ∘ ψ, L.comp A, ?_,
      hrc.comp hψd.continuousAt, ?_, hd.comp (φ η) hψd, ?_, ?_⟩
    · rwa [hU _ (hφb η), hψφ] at hp
    · simp [hψφ, hr]
    · filter_upwards [hψd.continuousAt.eventually hev,
        (isOpen_lt continuous_norm continuous_const).mem_nhds (hφb η)] with z ⟨p, hp, k, hk⟩ hz1
      exact ⟨p, by rw [hU z hz1, hp], k, hk⟩
    · simpa [hψφ] using hε'
    · rw [clm_det_comp, ← mul_assoc]
      simpa [hψφ] using mul_pos hdet hA
  · rw [Finset.sum_image fun η _ η' _ h => by simpa [hψφ] using congrArg ψ h]
    simp [hψφ]

variable [RiemannSurface S]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A disc with constant boundary value is a Whitney disc for the tori of the points of that value. -/
theorem isWhitneyDisk_of_const {p : Fin d → S}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hU : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → U ζ = SymmetricProductSpace.mk p) :
    IsWhitneyDisk (torus fun k => {p k}) (torus fun k => {p k}) (SymmetricProductSpace.mk p)
      (SymmetricProductSpace.mk p) U :=
  have hmem : SymmetricProductSpace.mk p ∈ torus fun k => {p k} :=
    ⟨p, fun _ => mem_singleton _, rfl⟩
  ⟨fun ζ h => hU ζ (by simp [h]), fun ζ h => hU ζ (by simp [h]),
    fun ζ h _ => (hU ζ h).symm ▸ hmem, fun ζ h _ => (hU ζ h).symm ▸ hmem⟩

variable [Nonempty S] [ConnectedSpace S]

/-- A disc with constant boundary value winds equally often about the divisors of all points off
that value. -/
theorem hasWindingAt_of_const {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {x : SymmetricProductSpace S d} (hU : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → U ζ = x)
    {w w' : S} (hw : w ∉ points x) (hw' : w' ∉ points x) {n : ℤ} (h : HasWindingAt w U n) :
    HasWindingAt w' U n := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  have hoff : ∀ s : S, s ∉ points (SymmetricProductSpace.mk p) → ∀ k, s ∉ ({p k} : Set S) :=
    fun s hs k hk => hs (mem_points_mk.2 ⟨k, (mem_singleton_iff.1 hk).symm⟩)
  have hmem : ∀ s : S, s ∉ points (SymmetricProductSpace.mk p) →
      s ∈ (⋃ k, ({p k} : Set S) ∪ {p k})ᶜ := fun s hs hs' => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hs'
    exact hoff s hs k (by simpa using hk)
  have hpre : IsPreconnected (⋃ k, ({p k} : Set S) ∪ {p k})ᶜ := by
    have := SurfaceHomogeneous.isPreconnected_diff_finite (isOpen_univ (X := S)) isPreconnected_univ
      (finite_range p)
    convert this using 1
    ext s
    simp [eq_comm]
  refine (CLS.hasClassMultiplicity_iff_hasWindingAt (hoff w' hw') (hoff w' hw')
    (isWhitneyDisk_of_const hU)).1 (CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun _ => isClosed_singleton) (fun _ => isClosed_singleton) (hmem w hw)
      (hpre.subset_connectedComponentIn (hmem w hw) subset_rfl (hmem w' hw'))
      ((CLS.hasClassMultiplicity_iff_hasWindingAt (hoff w hw) (hoff w hw)
        (isWhitneyDisk_of_const hU)).2 h))

omit [RiemannSurface S] [ConnectedSpace S] in
/-- A tuple does not contain all points of a surface. -/
theorem exists_notMem_points (x : SymmetricProductSpace S d) : ∃ w : S, w ∉ points x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  by_contra! h
  have hfin : (univ : Set S).Finite :=
    (finite_range p).subset fun w _ => mem_points_mk.1 (h w)
  obtain ⟨s⟩ := ‹Nonempty S›
  have hT : (chartAt ℂ s).target.Finite := by
    rw [← (chartAt ℂ s).image_source_eq_target]
    exact (hfin.subset (subset_univ _)).image _
  exact infinite_of_mem_nhds _ ((chartAt ℂ s).open_target.mem_nhds
    ((chartAt ℂ s).map_source (mem_chart_source ℂ s))) hT

/-- **The winding of a sphere.**  Along a homotopy of discs with constant boundary values, the
winding about the divisor of a point off the value does not change, though the value may pass
through the divisor of every point. -/
theorem winding_eq_of_homotopy
    (D : C(unitInterval, C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    {x : unitInterval → SymmetricProductSpace S d}
    (hD : ∀ t, ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → D t ζ = x t) {w w' : S}
    (hw : w ∉ points (x 0)) (hw' : w' ∉ points (x 1)) {n n' : ℤ} (hn : HasWindingAt w (D 0) n)
    (hn' : HasWindingAt w' (D 1) n') : n = n' := by
  have hext : ∀ t, ∀ ζ : ℂ, ‖ζ‖ = 1 → diskExtension (D t) ζ = x t := fun t ζ hζ => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hζ.le)]
    exact hD t _ hζ
  have hex : ∀ t, ∃ m : ℤ, ∀ s : S, s ∉ points (x t) → HasWindingAt s (D t) m := fun t => by
    obtain ⟨s, hs⟩ := exists_notMem_points (x t)
    obtain ⟨m, hm⟩ := exists_hasWindingAt (w := s) (u := D t) fun ζ hζ p hp k hk =>
      hs (hext t ζ hζ ▸ hp ▸ mem_points_mk.2 ⟨k, hk⟩)
    exact ⟨m, fun s' hs' => hasWindingAt_of_const (hD t) hs hs' hm⟩
  choose m hm using hex
  have hx : Continuous x := by
    have : x = fun t => D t ⟨1, by simp⟩ := funext fun t => (hD t _ (by simp)).symm
    rw [this]
    fun_prop
  have hloc : IsLocallyConstant m := (IsLocallyConstant.iff_eventually_eq m).2 fun t => by
    obtain ⟨s, hs⟩ := exists_notMem_points (x t)
    filter_upwards [D.continuous.continuousAt.eventually ((hm t s hs).eventually_nhds
        fun ζ hζ => by rwa [hext t ζ hζ]),
      hx.continuousAt.eventually ((isClosed_setOf_mem_points s).isOpen_compl.mem_nhds hs)]
      with r hr hr'
    exact (hm r s hr').unique hr
  exact (hn.unique (hm 0 w hw)).trans ((hloc.apply_eq_of_preconnectedSpace 0 1).trans
    ((hm 1 w' hw').unique hn'))

omit [RiemannSurface S] [ConnectedSpace S] [Nonempty S] in
/-- A sphere that meets the divisor of `z` only in the unit disc of its second map has there the
multiplicity of its disc. -/
theorem hasMultiplicity_disc_of_restrict {u v : C(ℂ, SymmetricProductSpace S d)}
    (hglue : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hUb : ∀ ζ : ℂ, ‖ζ‖ = 1 → diskExtension U ζ = u 0)
    (hUi : ∀ ζ : ℂ, ‖ζ‖ < 1 → diskExtension U ζ = v (univUnitBall.symm ζ)) {z : S}
    (hz : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ p, SymmetricProductSpace.mk p = u ζ → ∀ k, p k ≠ z) {n : ℤ}
    (hm : HasMultiplicity SymmetricProductSpace.mk z (v.restrict (closedBall (0 : ℂ) 1)) n) :
    HasMultiplicity SymmetricProductSpace.mk z U n := by
  have hz' : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z ∉ points (u ζ) := fun ζ hζ hmem => by
    obtain ⟨p, hp⟩ := mk_surjective (u ζ)
    obtain ⟨k, hk⟩ := mem_points_mk.1 (hp.symm ▸ hmem)
    exact hz ζ hζ p hp k hk
  obtain ⟨Z, δ, hZ, hδ, rfl⟩ := hm
  have hext : ∀ η : ℂ, ‖η‖ ≤ 1 → diskExtension (v.restrict (closedBall (0 : ℂ) 1)) η = v η :=
    fun η hη => by rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hη)]; rfl
  have hzT : ∀ η, z ∈ points (v η) ↔ η ∈ Z := fun η => by
    obtain ⟨q, hq⟩ := mk_surjective (v η)
    rcases le_or_gt ‖η‖ 1 with h1 | h1
    · rw [← hZ η (mem_closedBall_zero_iff.2 h1), hext η h1]
      refine ⟨fun h => ⟨q, hq, mem_points_mk.1 (hq.symm ▸ h)⟩, ?_⟩
      rintro ⟨q', hq', k, hk⟩
      exact hq' ▸ mem_points_mk.2 ⟨k, hk⟩
    · refine iff_of_false ?_ fun h => absurd (hδ η h).1 (not_lt.2 h1.le)
      have hne : η ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans h1)
      have := hz' η⁻¹ (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ h1).le)
      rwa [hglue _ (inv_ne_zero hne), inv_inv] at this
  refine hasMultiplicity_of_ballChart (fun ζ hζ => by rw [hUb ζ hζ]; exact hz' 0 (by simp)) hUi hzT
    fun η hη => ?_
  obtain ⟨hη1, huniq, r, L, hr, hrc, hev, hd, hs⟩ := hδ η hη
  rw [hext η hη1.le] at huniq
  refine ⟨huniq, r, L, hr, hrc, ?_, hd, hs⟩
  filter_upwards [hev, (isOpen_lt continuous_norm continuous_const).mem_nhds hη1] with
    y ⟨q, hq, k, hk⟩ hy
  exact ⟨q, hq.trans (hext y hy.le), k, hk⟩

/-- **The multiplicity is one.**  The disc of a sphere of the positive class has multiplicity one at
every point off its boundary value. -/
theorem multiplicity_eq_one_of_sphere {u v : C(ℂ, SymmetricProductSpace S d)} {z : S}
    (h : GenericPaths.IsPositiveClass SymmetricProductSpace.mk z u v)
    {B : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hBb : ∀ ζ : ℂ, ‖ζ‖ = 1 → diskExtension B ζ = u 0)
    (hBi : ∀ ζ : ℂ, ‖ζ‖ < 1 → diskExtension B ζ = v (univUnitBall.symm ζ)) {w : S}
    (hw : w ∉ points (u 0)) {n : ℤ} (hn : HasMultiplicity SymmetricProductSpace.mk w B n) :
    n = 1 := by
  obtain ⟨U, V, hglue, rfl, rfl, hz, hm⟩ := h
  -- the discs of the spheres of the homotopy
  obtain ⟨E, hEb, hEi⟩ := exists_disc_of_glue
    (u := (U.comp ContinuousMap.prodSwap).curry) (v := (V.comp ContinuousMap.prodSwap).curry)
    fun ζ hζ => ContinuousMap.ext fun t => hglue t ζ hζ
  set D : C(unitInterval, C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :=
    (E.uncurry.comp ContinuousMap.prodSwap).curry
  have hD : ∀ t, ∀ ζ : ℂ, diskExtension (D t) ζ = diskExtension E ζ t := fun t ζ => by
    simp only [diskExtension]
    split_ifs <;> rfl
  have hDb : ∀ t, ∀ ζ : ℂ, ‖ζ‖ = 1 → diskExtension (D t) ζ = U (t, 0) := fun t ζ hζ => by
    rw [hD, hEb ζ hζ]
    rfl
  have hDi : ∀ t, ∀ ζ : ℂ, ‖ζ‖ < 1 → diskExtension (D t) ζ = V (t, univUnitBall.symm ζ) :=
    fun t ζ hζ => by
      rw [hD, hEi ζ hζ]
      rfl
  have hB : B = D 0 := ContinuousMap.ext fun ζ => by
    have h1 : diskExtension B ζ = diskExtension (D 0) ζ := by
      rcases (mem_closedBall_zero_iff.1 ζ.2).lt_or_eq with h | h
      · rw [hBi _ h, hDi _ _ h]
        rfl
      · rw [hBb _ h, hDb _ _ h]
        rfl
    rwa [diskExtension, diskExtension, dif_pos ζ.2, dif_pos ζ.2] at h1
  subst hB
  have hwind : ∀ {t : unitInterval} {s : S} {k : ℤ},
      HasMultiplicity SymmetricProductSpace.mk s (D t) k → HasWindingAt s (D t) k := fun h =>
    hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk mk_eq_mk_iff h
  refine winding_eq_of_homotopy D (x := fun t => U (t, 0)) (fun t ζ hζ => ?_) hw (w' := z)
    (fun hmem => ?_) (hwind hn) (hwind (hasMultiplicity_disc_of_restrict (u := U.curry 1)
      (v := V.curry 1) (fun ζ hζ => hglue 1 ζ hζ) (hDb 1) (hDi 1) hz hm))
  · have := hDb t ζ hζ
    rwa [diskExtension, dif_pos ζ.2] at this
  · obtain ⟨p, hp⟩ := mk_surjective (U (1, 0))
    obtain ⟨k, hk⟩ := mem_points_mk.1 (hp.symm ▸ hmem)
    exact hz 0 (by simp) p hp k hk

/-- A sphere of the positive class that meets the divisor of a point only in the unit disc of its
second map has multiplicity one there. -/
theorem eq_one_of_hasMultiplicity {u v : C(ℂ, SymmetricProductSpace S d)}
    (hglue : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) {z : S}
    (h : GenericPaths.IsPositiveClass SymmetricProductSpace.mk z u v) {w : S}
    (hw : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ p, SymmetricProductSpace.mk p = u ζ → ∀ k, p k ≠ w) {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk w (v.restrict (closedBall (0 : ℂ) 1)) n) :
    n = 1 := by
  obtain ⟨B, hBb, hBi⟩ := exists_disc_of_glue hglue
  refine multiplicity_eq_one_of_sphere h hBb hBi (fun hmem => ?_)
    (hasMultiplicity_disc_of_restrict hglue hBb hBi hw hn)
  obtain ⟨p, hp⟩ := mk_surjective (u 0)
  obtain ⟨k, hk⟩ := mem_points_mk.1 (hp.symm ▸ hmem)
  exact hw 0 (by simp) p hp k hk

/-- **The count is one.**  For a sphere of the positive class the preimages of any point off the
centre of the first map, when they are finitely many crossings, have signed count one. -/
theorem sum_sign_eq_one_of_sphere {u v : C(ℂ, SymmetricProductSpace S d)}
    (hglue : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) {z : S}
    (h : GenericPaths.IsPositiveClass SymmetricProductSpace.mk z u v) {w : S}
    (hw : w ∉ points (u 0)) {T : Finset ℂ} {ε : ℂ → ℤ} (hT : ∀ η, w ∈ points (v η) ↔ η ∈ T)
    (hε : ∀ η ∈ T, (ε η = 1 ∨ ε η = -1) ∧ ∃ W P k, η ∈ W ∧ IsLocalLift v W P ∧ P η k = w ∧
      0 < (ε η : ℝ) * (derivAt (fun y => P y k) η).det) :
    ∑ η ∈ T, ε η = 1 := by
  obtain ⟨B, hBb, hBi⟩ := exists_disc_of_glue hglue
  refine multiplicity_eq_one_of_sphere h hBb hBi hw
    (hasMultiplicity_of_ballChart (fun ζ hζ => by rwa [hBb ζ hζ]) hBi hT fun η hη => ?_)
  obtain ⟨hε', W, P, k, hηW, hP, hPk, hdet⟩ := hε η hη
  refine ⟨fun q hq => ?_, fun y => P y k, derivAt (fun y => P y k) η, hPk,
    ((hP.2 η hηW).2.2.1 k).continuousAt, ?_, ?_, hε', hdet⟩
  · obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff (P η) q).1 ((hP.2 η hηW).1.trans hq.symm)
    exact ⟨σ.symm k, by simp [hPk], fun k' hk' => σ.injective
      ((hP.2 η hηW).2.1 (by simpa [hPk] using hk'))⟩
  · filter_upwards [hP.1.mem_nhds hηW] with y hy
    exact ⟨P y, (hP.2 y hy).1, k, rfl⟩
  · have := StandardDisk.hasFDerivAt_chartAt_comp ((hP.2 η hηW).2.2.1 k)
      (L := derivAt (fun y => P y k) η) rfl
    simpa [hPk] using this

/-- A sphere of the positive class meets the divisor of every point. -/
theorem exists_mem_points_of_sphere {u v : C(ℂ, SymmetricProductSpace S d)}
    (hglue : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) {z : S}
    (h : GenericPaths.IsPositiveClass SymmetricProductSpace.mk z u v) {w : S}
    (hw : w ∉ points (u 0)) : ∃ η, w ∈ points (v η) := by
  by_contra! hne
  have := sum_sign_eq_one_of_sphere hglue h hw (T := ∅) (ε := 0) (by simpa using hne) (by simp)
  simp at this

end FloerTheory.GenericPaths
