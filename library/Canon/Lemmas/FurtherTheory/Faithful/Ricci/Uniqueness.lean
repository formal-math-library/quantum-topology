/-
Equivariant harmonic maps with a removable singularity have invariant values.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.OrbitSum
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes

/-!
# Uniqueness of equivariant maps with a pole

For a cocompact group and a unitary representation the values of an equivariant harmonic map are
invariant vectors, also when the map is only defined off one orbit, with a removable singularity
there.  So without invariant vectors a harmonic map with a pole at one orbit is determined by the
pole.

## Main results

* `FurtherTheory.Faithful.apply_eq_of_dz_dzbar_eq_zero`: equivariant harmonic maps.
* `FurtherTheory.Faithful.apply_eq_of_removable`: the same with removable singularities.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]

/-- A real differentiable map with `∂̄ = 0` is complex differentiable. -/
theorem differentiableAt_of_dzbar_eq_zero [NormedSpace ℂ V] {f : ℂ → V} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (h : dzbar f z = 0) : DifferentiableAt ℂ f z :=
  (hasFDerivAt_of_restrictScalars (f' := (ContinuousLinearMap.id ℂ ℂ).smulRight (dz f z)) ℝ
    hf.hasFDerivAt (ContinuousLinearMap.ext fun v => by
      simp [fderiv_apply_eq_dz, h])).differentiableAt

/-- The derivatives `∂` and `∂̄` of a smooth map are smooth. -/
theorem contDiffAt_dz [NormedSpace ℂ V] {f : ℂ → V} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dz f) z ∧ ContDiffAt ℝ ∞ (dzbar f) z := by
  have hv : ∀ v, ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) z := fun v =>
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ⟨((hv 1).sub ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ),
    ((hv 1).add ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ)⟩

variable [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}

/-- **The values of an equivariant harmonic map are invariant vectors.** -/
theorem apply_eq_of_dz_dzbar_eq_zero (h : IsProperCocompact ι) {u : ℂ → V}
    (hu : ∀ γ, ∀ z ∈ upperHalfPlaneSet, u (moebius (ι γ) z) = R γ (u z))
    (hd : ContDiffOn ℝ ∞ u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, dz (dzbar u) z = 0) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : R γ (u z) = u z := by
  have hU := isOpen_upperHalfPlaneSet
  have hat : ∀ {w}, w ∈ upperHalfPlaneSet → ContDiffAt ℝ ∞ u w := fun hw =>
    hd.contDiffAt (hU.mem_nhds hw)
  have hs : ∀ w ∈ upperHalfPlaneSet, DifferentiableAt ℝ (dz u) w ∧ DifferentiableAt ℝ (dzbar u) w :=
    fun w hw => ⟨(contDiffAt_dz (hat hw)).1.differentiableAt (by simp),
      (contDiffAt_dz (hat hw)).2.differentiableAt (by simp)⟩
  have key : ∀ w ∈ upperHalfPlaneSet, dz u w = 0 ∧ dzbar u w = 0 := fun w hw => by
    refine harmonic_coboundary_eq_zero (R := R) (X := 0) h (fun γ y hy => ?_) hd (fun y hy => ?_)
      (fun v y hy => ?_) hw
    · simp [hu γ y hy]
    · refine (differentiableAt_of_dzbar_eq_zero (hs y hy).1 ?_).differentiableWithinAt
      rw [← dz_dzbar_comm ((hat hy).of_le ENat.LEInfty.out), h0 y hy]
    · refine (differentiableAt_of_dzbar_eq_zero ((hs y hy).2.inner ℂ
        (differentiableAt_const v)) ?_).differentiableWithinAt
      rw [dzbar_eq_wirtingerBar, (wirtinger_inner (hs y hy).2 (differentiableAt_const v)).2,
        h0 y hy]
      simp [dzbar]
  rw [← hu γ z hz]
  refine hU.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_halfSpace_im_gt 0).isPreconnected
    (hd.differentiableOn (by simp)) (fun w hw => ?_) (moebius_mem _ hz) hz
  ext v
  simp [fderiv_apply_eq_dz, key w hw]

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup V] in
/-- The points of an orbit are isolated. -/
theorem eventually_moebius_ne (h : IsProperCocompact ι) {w z : ℂ} (hw : w ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) :
    ∀ᶠ y in 𝓝[≠] z, y ∈ upperHalfPlaneSet ∧ ∀ δ, moebius (ι δ) y ≠ w := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h (isCompact_singleton (x := w))
    (singleton_subset_iff.2 hw) hz
  have h1 : ∀ᶠ y in 𝓝[≠] z, ∀ δ ∈ S, y ≠ moebius (ι δ)⁻¹ w :=
    (Finset.eventually_all S).2 fun δ _ => by
      rcases eq_or_ne z (moebius (ι δ)⁻¹ w) with e | e
      · exact e ▸ self_mem_nhdsWithin
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e)
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds hS,
    mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with y hy hyS hyU
  exact ⟨hyU, fun δ e => hy δ (hyS δ e) (by rw [← e, moebius_inv_moebius _ hyU])⟩

/-- **Harmonic maps with a removable singularity**: the values of an equivariant harmonic map off
one orbit that extends smoothly to a point of the orbit are invariant vectors. -/
theorem apply_eq_of_removable (h : IsProperCocompact ι) {u s : ℂ → V} {w : ℂ}
    (hw : w ∈ upperHalfPlaneSet)
    (hu : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (∀ δ, moebius (ι δ) z ≠ w) →
      u (moebius (ι γ) z) = R γ (u z))
    (hd : ∀ z ∈ upperHalfPlaneSet, (∀ δ, moebius (ι δ) z ≠ w) → ContDiffAt ℝ ∞ u z)
    (h0 : ∀ z ∈ upperHalfPlaneSet, (∀ δ, moebius (ι δ) z ≠ w) → dz (dzbar u) z = 0)
    (hs : ContDiffAt ℝ ∞ s w) (hus : u =ᶠ[𝓝[≠] w] s) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hne : ∀ δ, moebius (ι δ) z ≠ w) : R γ (u z) = u z := by
  have hoff := fun {y} (hy : y ∈ upperHalfPlaneSet) => eventually_moebius_ne h hw hy
  -- local extensions
  have hB : ∀ y ∈ upperHalfPlaneSet, ∃ t : ℂ → V, ContDiffAt ℝ ∞ t y ∧ u =ᶠ[𝓝[≠] y] t := by
    intro y hy
    by_cases hO : ∀ δ, moebius (ι δ) y ≠ w
    · exact ⟨u, hd y hy hO, EventuallyEq.rfl⟩
    · push Not at hO
      obtain ⟨δ, rfl⟩ := hO
      have hm : ContDiffAt ℝ ∞ (moebius (ι δ)) y :=
        (contDiffOn_moebius _).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hy)
      refine ⟨fun x => R δ⁻¹ (s (moebius (ι δ) x)),
        ((R δ⁻¹ : V →L[ℂ] V).restrictScalars ℝ).contDiff.contDiffAt.comp y (hs.comp y hm), ?_⟩
      have ht : Tendsto (moebius (ι δ)) (𝓝[≠] y) (𝓝[≠] (moebius (ι δ) y)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          ((hoff hy).mono fun x hx => hx.2 δ)
      filter_upwards [ht.eventually hus, hoff hy] with x hx hx'
      rw [← hx, hu δ x hx'.1 hx'.2, ← LinearIsometryEquiv.trans_apply,
        ← LinearIsometryEquiv.mul_def, ← map_mul, inv_mul_cancel, map_one]
      rfl
  -- the extension
  set v : ℂ → V := fun y => limUnder (𝓝[≠] y) u with hv
  have hv1 : ∀ {y t}, ContDiffAt ℝ ∞ t y → u =ᶠ[𝓝[≠] y] t → v y = t y := fun ht he =>
    ((ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm).limUnder_eq
  have hvu : ∀ {y}, y ∈ upperHalfPlaneSet → (∀ δ, moebius (ι δ) y ≠ w) → v y = u y :=
    fun hy hO => hv1 (hd _ hy hO) EventuallyEq.rfl
  have hvs : ∀ y ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ v y := fun y hy => by
    obtain ⟨t, ht, he⟩ := hB y hy
    have he' : ∀ᶠ x in 𝓝[≠] y, v x = t x := by
      filter_upwards [he, hoff hy] with x hx hx'
      rw [hvu hx'.1 hx'.2, hx]
    refine ht.congr_of_eventuallyEq ((eventually_nhdsWithin_iff.1 he').mono fun x hx => ?_)
    rcases eq_or_ne x y with rfl | hxy
    · exact hv1 ht he
    · exact hx hxy
  have hO' : ∀ y ∈ upperHalfPlaneSet, (∀ δ, moebius (ι δ) y ≠ w) →
      ∀ᶠ x in 𝓝 y, x ∈ upperHalfPlaneSet ∧ ∀ δ, moebius (ι δ) x ≠ w := fun y hy hO => by
    refine (eventually_nhdsWithin_iff.1 (hoff hy)).mono fun x hx => ?_
    rcases eq_or_ne x y with rfl | hxy
    · exact ⟨hy, hO⟩
    · exact hx hxy
  rw [← hvu hz hne]
  refine apply_eq_of_dz_dzbar_eq_zero h (fun γ y hy => ?_)
    (fun y hy => (hvs y hy).contDiffWithinAt) (fun y hy => ?_) γ hz
  · have h1 : ContinuousAt (fun x => v (moebius (ι γ) x)) y :=
      (hvs _ (moebius_mem _ hy)).continuousAt.comp ((contDiffOn_moebius (ι γ)).contDiffAt
        (isOpen_upperHalfPlaneSet.mem_nhds hy)).continuousAt
    have h2 : ContinuousAt (fun x => R γ (v x)) y :=
      (R γ).continuous.continuousAt.comp (hvs y hy).continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))) ?_
    filter_upwards [hoff hy] with x hx
    rw [hvu hx.1 hx.2, ← hu γ x hx.1 hx.2]
    exact hvu (moebius_mem _ hx.1) fun δ => by
      rw [← moebius_mul _ _ hx.1, ← map_mul]
      exact hx.2 _
  · have h1 := (contDiffAt_dz (contDiffAt_dz (hvs y hy)).2).1.continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds (f := 𝓝[≠] y)) ?_
    filter_upwards [hoff hy] with x hx
    have e : v =ᶠ[𝓝 x] u := (hO' x hx.1 hx.2).mono fun x' hx' => hvu hx'.1 hx'.2
    rw [← h0 x hx.1 hx.2]
    exact (dz_congr (e.eventuallyEq_nhds.mono fun x' hx' => (dz_congr hx').2)).1

end FurtherTheory.Faithful
