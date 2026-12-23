/-
Facets and seams of a foam.
-/
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetCover
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Seams

/-!
# Facets and seams

The local models of a foam decide at which of its points it is a smooth surface.  The other points
form the seams, and three half-planes meet there.

## Main definition

* `FoamBifolds.seams`: the points at which a set is not a smooth surface.

## Main results

* `FoamBifolds.isSurfaceAt_of_facetModel`, `FoamBifolds.isSeamAt_of_seamModel`: points of facets and
  of seams.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {S T Z : Set SpaceTime} {p : SpaceTime} {κ : SpaceTime → SpaceTime} {d : Fin 3 → Space}

/-- The points of `S` at which it is not a smooth surface. -/
def seams (S : Set SpaceTime) : Set SpaceTime := {p | p ∈ S ∧ ¬ IsSurfaceAt S p}

/-! ### Changes of coordinates -/

/-- Local models are given by local diffeomorphisms. -/
theorem exists_isLocalDiffeomorphAt_of_hasLocalModel (h : HasLocalModel S p T) :
    ∃ κ : SpaceTime → SpaceTime, κ p = 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ p ∧
        ∀ᶠ q in 𝓝 p, q ∈ S ↔ κ q ∈ T := by
  obtain ⟨φ, hp, h0, hs, ht, hm⟩ := h
  exact ⟨φ, h0, ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, hs.contMDiffOn, ht.contMDiffOn⟩,
    hp, fun q _ => rfl⟩, eventually_of_mem (φ.open_source.mem_nhds hp) hm⟩

private theorem eventually_isLocalDiffeomorphAt
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ p) :
    ∀ᶠ q in 𝓝 p, IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ q := by
  obtain ⟨Φ, hp, e⟩ := hκ
  filter_upwards [Φ.open_source.mem_nhds hp] with q hq using ⟨Φ, hq, e⟩

private theorem IsSurfaceAt.comap
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ S ↔ κ q ∈ T) (h : IsSurfaceAt T (κ p)) : IsSurfaceAt S p := by
  obtain ⟨f, hf, hs⟩ := h
  have h1 := hκ.contMDiffAt.contDiffAt
  refine ⟨f ∘ κ, ?_, ?_⟩
  · filter_upwards [he, h1.continuousAt.eventually hf, eventually_isLocalDiffeomorphAt hκ]
      with q h2 h3 h4
    exact ⟨h3.1.comp q h4.contMDiffAt.contDiffAt, h3.2.trans h2.symm⟩
  · rw [fderiv_comp _ (hf.self_of_nhds.1.differentiableAt (by simp))
      (h1.differentiableAt (by simp)), ← mfderiv_eq_fderiv (f := κ)]
    exact hs.comp (hκ.mfderivToContinuousLinearEquiv (by simp)).surjective

/-- Local diffeomorphisms keep surfaces. -/
theorem isSurfaceAt_iff (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ S ↔ κ q ∈ T) : IsSurfaceAt S p ↔ IsSurfaceAt T (κ p) := by
  have h1 : hκ.localInverse (κ p) = p := hκ.localInverse_left_inv hκ.localInverse_mem_target
  have h2 : Tendsto hκ.localInverse (𝓝 (κ p)) (𝓝 p) := by
    simpa only [ContinuousAt, h1] using hκ.localInverse_contMDiffAt.continuousAt
  refine ⟨fun h => .comap hκ.localInverse_isLocalDiffeomorphAt (T := S) ?_ (h1.symm ▸ h),
    .comap hκ he⟩
  filter_upwards [h2.eventually he, hκ.localInverse_eventuallyEq_right] with r h3 h4
  rw [h3, show κ (hκ.localInverse r) = r from h4]

/-- Local diffeomorphisms keep the points at which a set is not a surface. -/
theorem eventually_mem_seams_iff
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ S ↔ κ q ∈ T) : ∀ᶠ q in 𝓝 p, q ∈ seams S ↔ κ q ∈ seams T := by
  filter_upwards [eventually_isLocalDiffeomorphAt hκ, he.eventually_nhds] with q h1 h2
  exact and_congr h2.self_of_nhds (not_congr (isSurfaceAt_iff h1 h2))

/-! ### Facets -/

private theorem isSurfaceAt_of_linear {L : SpaceTime →L[ℝ] ℂ} (hL : Function.Surjective L)
    (h : ∀ᶠ q in 𝓝 p, q ∈ S ↔ L q = 0) : IsSurfaceAt S p :=
  ⟨L, h.mono fun q hq => ⟨L.contDiff.contDiffAt, hq.symm⟩, by rwa [L.fderiv]⟩

/-- A surface is one near all points close to a given one. -/
theorem IsSurfaceAt.eventually (h : IsSurfaceAt S p) : ∀ᶠ q in 𝓝 p, IsSurfaceAt S q := by
  obtain ⟨f, hf, hs⟩ := h
  have h1 : ContinuousAt (fderiv ℝ f) p :=
    (hf.self_of_nhds.1.fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [hf.eventually_nhds, h1.eventually (ClosedCriticalValues.eventually_surjective hs)]
    with q h2 h3
  exact ⟨f, h2, h3⟩

theorem isClosed_seams (hS : IsClosed S) : IsClosed (seams S) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  by_cases h : p ∈ S
  · exact (not_not.1 fun h1 => hp ⟨h, h1⟩ : IsSurfaceAt S p).eventually.mono fun q h1 h2 => h2.2 h1
  · exact mem_of_superset (hS.isOpen_compl.mem_nhds h) fun q hq h1 => hq h1.1

/-- Points of facets. -/
theorem isSurfaceAt_of_facetModel (h : HasLocalModel S p facetModel) : IsSurfaceAt S p := by
  obtain ⟨κ, -, hκ, he⟩ := exists_isLocalDiffeomorphAt_of_hasLocalModel h
  refine (isSurfaceAt_iff hκ he).2 ?_
  let L : SpaceTime →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj 1 ∘L .snd ℝ ℝ Space).prod (EuclideanSpace.proj 2 ∘L .snd ℝ ℝ Space))
  refine isSurfaceAt_of_linear (L := L) (fun w => ⟨(0, WithLp.toLp 2 ![0, w.re, w.im]), ?_⟩)
    (.of_forall fun q => ?_)
  · apply Complex.ext <;> simp [L]
  · simp [L, facetModel]

/-! ### Seams -/

private theorem isSurfaceAt_seamModel (hd : ∀ i, d i ≠ 0)
    (hd' : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) (hp : p.2 ∈ rays d) (h0 : p.2 ≠ 0) :
    IsSurfaceAt (seamModel d) p := by
  obtain ⟨i, t, ht, hi⟩ := hp
  have ht : 0 < t := ht.lt_of_ne fun h => h0 (by rw [hi, ← h, zero_smul])
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  let e : (ℝ ∙ d i)ᗮ ≃L[ℝ] ℂ := .ofFinrankEq (by
    rw [Submodule.finrank_orthogonal_span_singleton (n := 2) (hd i), Complex.finrank_real_complex])
  let l : SpaceTime →L[ℝ] ℂ :=
    e.toContinuousLinearMap ∘L (ℝ ∙ d i)ᗮ.orthogonalProjectionOnto ∘L .snd ℝ ℝ Space
  refine isSurfaceAt_of_linear (L := l) (fun w => ⟨(0, e.symm w), by simp [l]⟩) ?_
  have h1 : ∀ᶠ q : SpaceTime in 𝓝 p, 0 < ⟪q.2, d i⟫ ∧ ∀ j, j ≠ i → ¬ SameRay ℝ q.2 (d j) := by
    refine .and ?_ (eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_)
    · have h2 : Continuous fun q : SpaceTime => ⟪q.2, d i⟫ := by fun_prop
      refine continuous_const.continuousAt.eventually_lt h2.continuousAt ?_
      rw [hi, real_inner_smul_left]
      exact mul_pos ht (real_inner_self_pos.2 (hd i))
    · have h2 : IsOpen {x : SpaceTime | ¬ SameRay ℝ x.2 (d j)} := by
        simp only [sameRay_iff_norm_add]
        exact isOpen_ne_fun (by fun_prop) (by fun_prop)
      refine h2.mem_nhds fun h => hd' i j (Ne.symm hj) ?_
      simpa [hi, inv_smul_smul₀ ht.ne'] using h.nonneg_smul_left (inv_nonneg.2 ht.le)
  filter_upwards [h1] with q ⟨h2, h3⟩
  have h4 : l q = 0 ↔ ∃ c : ℝ, c • d i = q.2 := by
    rw [← Submodule.mem_span_singleton, ← Submodule.orthogonal_orthogonal (ℝ ∙ d i),
      ← Submodule.orthogonalProjectionOnto_eq_zero_iff, ← e.map_eq_zero_iff]
    rfl
  rw [h4]
  constructor
  · rintro ⟨j, c, hc, hj⟩
    obtain rfl : j = i := by
      by_contra hji
      exact h3 j hji (hj ▸ SameRay.sameRay_nonneg_smul_left _ hc)
    exact ⟨c, hj.symm⟩
  · rintro ⟨c, hc⟩
    rw [← hc, real_inner_smul_left] at h2
    exact ⟨i, c, (pos_of_mul_pos_left h2 real_inner_self_nonneg).le, hc.symm⟩

private theorem not_isSurfaceAt_seamModel (hd : ∀ i, d i ≠ 0)
    (hd' : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) (hp : p.2 = 0) :
    ¬ IsSurfaceAt (seamModel d) p := by
  rintro ⟨f, hf, hs⟩
  have h1 (v : SpaceTime) (hv : ∀ t : ℝ, 0 ≤ t → p + t • v ∈ seamModel d) : fderiv ℝ f p v = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h3 : HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f p) 0 ?_ h2
      simpa using (hf.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h3.hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℂ)).congr_of_eventuallyEq ?_ ?_)
    · have h4 := h2.continuousAt.tendsto
      simp only [zero_smul, add_zero] at h4
      filter_upwards [nhdsWithin_le_nhds (h4.eventually hf), self_mem_nhdsWithin] with t h5 h6
      exact h5.2.2 (hv t h6)
    · simpa using hf.self_of_nhds.2.2 (by simpa using hv 0 le_rfl)
  have h2 : fderiv ℝ f p (1, 0) = 0 := h1 _ fun t _ => ⟨0, 0, le_rfl, by simp [hp]⟩
  have h3 i : fderiv ℝ f p (0, d i) = 0 := h1 _ fun t ht => ⟨i, t, ht, by simp [hp]⟩
  let g : Space →ₗ[ℝ] ℂ := (fderiv ℝ f p).toLinearMap ∘ₗ .inr ℝ ℝ Space
  have h4 : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 fun w => by
    obtain ⟨v, rfl⟩ := hs w
    refine ⟨v.2, ?_⟩
    rw [show v = v.1 • ((1, 0) : SpaceTime) + (0, v.2) by simp, map_add, map_smul, h2]
    simp [g]
  have h5 : Module.finrank ℝ (LinearMap.ker g) = 1 := by
    have h5 := g.finrank_range_add_finrank_ker
    rw [h4, finrank_top, Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h5
    omega
  let u i : LinearMap.ker g := ⟨d i, h3 i⟩
  have h6 i (hi : i ≠ 0) : ∃ c < (0 : ℝ), d i = c • d 0 := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h5 (x := u 0)
      (fun h => hd 0 (congrArg Subtype.val h)) (u i)
    have hc : c • d 0 = d i := congrArg Subtype.val hc
    refine ⟨c, lt_of_not_ge fun h => hd' _ _ hi ?_, hc.symm⟩
    exact hc ▸ SameRay.sameRay_nonneg_smul_left _ h
  obtain ⟨a, ha, h7⟩ := h6 1 (by decide)
  obtain ⟨b, hb, h8⟩ := h6 2 (by decide)
  refine hd' 1 2 (by decide) ?_
  rw [h7, h8, ← neg_smul_neg a, ← neg_smul_neg b]
  exact .nonneg_smul_left (.nonneg_smul_right (.refl _) (by linarith)) (by linarith)

private theorem seams_seamModel (hd : ∀ i, d i ≠ 0)
    (hd' : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) : seams (seamModel d) = {q | q.2 = 0} := by
  ext q
  refine ⟨fun h => by_contra fun h0 => h.2 (isSurfaceAt_seamModel hd hd' h.1 h0), fun h => ?_⟩
  exact ⟨⟨0, 0, le_rfl, by simpa using h⟩, not_isSurfaceAt_seamModel hd hd' h⟩

/-- A seam is one near all of its points close to a given one. -/
theorem IsSeamAt.eventually (h : IsSeamAt S Z p) : ∀ᶠ q in 𝓝 p, q ∈ Z → IsSeamAt S Z q := by
  obtain ⟨κ, d, -, hd, hd', hκ, he⟩ := h
  filter_upwards [he.eventually_nhds, eventually_isLocalDiffeomorphAt hκ] with q h1 h2 hq
  have h3 : (κ q).2 = 0 := h1.self_of_nhds.2.1 hq
  let τ : SpaceTime ≃ₘ^∞⟮𝓘(ℝ, SpaceTime), 𝓘(ℝ, SpaceTime)⟯ SpaceTime :=
    ⟨Equiv.subRight (κ q), (contDiff_id.sub contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  refine ⟨τ ∘ κ, d, sub_self _, hd, hd', h2.comp (g := τ) _ _ (τ.isLocalDiffeomorph _), ?_⟩
  filter_upwards [h1] with r h4
  have h5 : ((τ ∘ κ) r).2 = (κ r).2 := (congrArg ((κ r).2 - ·) h3).trans (sub_zero _)
  rwa [h5]

/-- Points of seams. -/
theorem isSeamAt_of_seamModel (hd : ∀ i, d i ≠ 0) (hd' : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j))
    (h : HasLocalModel S p (seamModel d)) : IsSeamAt S (seams S) p := by
  obtain ⟨κ, h0, hκ, he⟩ := exists_isLocalDiffeomorphAt_of_hasLocalModel h
  refine ⟨κ, d, h0, hd, hd', hκ, ?_⟩
  filter_upwards [he, eventually_mem_seams_iff hκ he] with q h1 h2
  rw [h2, seams_seamModel hd hd']
  exact ⟨h1, .rfl⟩

end FoamBifolds
