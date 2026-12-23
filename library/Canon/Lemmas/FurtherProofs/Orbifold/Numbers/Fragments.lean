/-
Gauge transformations over closed three-orbifolds as products of simple ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.LocalDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Gauge transformations as products

Over a closed three-dimensional orbifold a gauge transformation is the product of one which is
joined to the identity and of some which are the identity off small sets.  The path to the identity
meets the value `-1`; it is led round these points, except in the small sets.  Points with large
local groups are allowed if the value there is not `-1`.  So squares of gauge transformations are
such products if there are finitely many of these points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.mem_of_forall_ne`: gauge transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.mul_self_mem`: squares of gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- Sections over a cylinder remain smooth if the time is changed. -/
private theorem isSmoothAt_comp_time {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {f : ℝ × X → V}
    {θ : ℝ × X → ℝ} (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) θ) {p : ℝ × X}
    (hf : F.cylinder.IsSmoothAt f (θ p, p.2)) : F.cylinder.IsSmoothAt (fun q => f (θ q, q.2)) p :=
  ContMDiffAt.comp_of_eq (g := F.cylinder.cover.read (T.cylinder.cover.index (lift (θ p, p.2)))
    (f ∘ proj)) (f := fun q : ℝ × Cover I X => (θ (q.1, proj q.2), q.2))
      (x := (p.1, (lift p.2 : Cover I X))) hf
        (ContMDiffAt.prodMk (hθ.isSmoothFunctionAt p) contMDiffAt_snd)
          (Prod.ext (congrArg (fun x => θ (p.1, x)) (proj_lift p.2)) rfl)

variable [I.Boundaryless] [CompactSpace X] [T2Space X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {P : Set X} {S : Submonoid (X → ℍ[ℝ])}

namespace QuaternionBundle

/-- **Gauge transformations are products** of one which is joined to the identity and of some which
are the identity off small sets. -/
theorem mem_of_forall_ne (hP : IsClosed P)
    (h : ∀ y : Cover I X, proj y ∉ P → IsDoubleAt I y)
    (h1 : ∀ w ∈ F.cylinder.gaugeGroup, (∀ t x, t ≤ 0 → w (t, x) = 1) → ∀ u : X → ℍ[ℝ],
      (∀ t x, 1 ≤ t → w (t, x) = u x) → u ∈ S)
    (h2 : ∀ x ∉ P, ∃ O ∈ 𝓝 x, ∀ u ∈ F.gaugeGroup, (∃ K ⊆ O, IsCompact K ∧ ∀ y ∉ K, u y = 1) →
      u ∈ S)
    {u : X → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (hP' : ∀ x ∈ P, u x ≠ -1) : u ∈ S := by
  -- the points with the value `-1`, and finitely many points in all parts near them
  have hK : IsCompact {x | u x = -1} := by
    have h3 : Continuous fun x => ‖u x + 1‖ :=
      MetricBundle.IsSmooth.continuous_norm (hu.1.add isSmooth_one)
    have h4 : {x | u x = -1} = {x | ‖u x + 1‖ = 0} := by
      ext x
      simp [eq_neg_iff_add_eq_zero]
    exact h4 ▸ (isClosed_eq h3 continuous_const).isCompact
  obtain ⟨D, hD, hKD, hDP, Z, hZD, hZ, hZC⟩ : ∃ D : Set X, IsOpen D ∧ {x | u x = -1} ⊆ D ∧
      D ⊆ Pᶜ ∧ ∃ Z ⊆ D, Z.Finite ∧ ∀ x ∈ D, ∃ C ⊆ D, IsPreconnected C ∧ x ∈ C ∧
        (C ∩ Z).Nonempty ∧ ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X := by
    refine hK.induction_on ⟨∅, isOpen_empty, subset_rfl, empty_subset _, ∅, subset_rfl,
      finite_empty, fun x hx => hx.elim⟩ (fun s t hst ⟨D, hD, hDt, h3⟩ =>
        ⟨D, hD, hst.trans hDt, h3⟩) (fun s t hs ht => ?_) fun x hx => ?_
    · obtain ⟨D, hD, hsD, hDP, Z, hZD, hZ, hZC⟩ := hs
      obtain ⟨D', hD', htD, hDP', Z', hZD', hZ', hZC'⟩ := ht
      refine ⟨D ∪ D', hD.union hD', union_subset_union hsD htD, union_subset hDP hDP', Z ∪ Z',
        union_subset_union hZD hZD', hZ.union hZ', ?_⟩
      rintro x (hx | hx)
      · obtain ⟨C, hC, h3, h4, h5, h6⟩ := hZC x hx
        exact ⟨C, hC.trans subset_union_left, h3, h4, h5.mono (inter_subset_inter_right _
          subset_union_left), h6⟩
      · obtain ⟨C, hC, h3, h4, h5, h6⟩ := hZC' x hx
        exact ⟨C, hC.trans subset_union_right, h3, h4, h5.mono (inter_subset_inter_right _
          subset_union_right), h6⟩
    · have hxP : x ∉ P := fun h => hP' x h hx
      obtain ⟨N, hN, hxN, hNP, Z, hZN, hZ, hZC⟩ := T.exists_finite_parts_near
        (h (lift x) (by rwa [proj_lift])) (O := Pᶜ) (by
          rw [proj_lift]
          exact hP.isOpen_compl.mem_nhds hxP)
      rw [proj_lift] at hxN
      exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN), N, hN, subset_rfl, hNP, Z, hZN, hZ,
        hZC⟩
  have := hZ.to_subtype
  -- small sets over these points
  obtain ⟨U, hU, hUU⟩ := hZ.t2_separation
  choose O hO hOS using fun q : Z => h2 q (hDP (hZD q.2))
  choose V hV hVc hVU using fun q : Z =>
    exists_mem_nhds_isClosed_subset (inter_mem (hO q) ((hU q).2.mem_nhds (hU q).1))
  choose B hB hBc hBV using fun q : Z =>
    exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 (hV q))
  have hVV {q r : Z} (hqr : q ≠ r) {x : X} (hx : x ∈ V q) : x ∉ U r := fun h =>
    disjoint_left.1 (hUU q.2 r.2 fun h => hqr (Subtype.ext h)) (hVU q hx).2 h
  obtain ⟨χ, hχ, hχ1, hχ0, -⟩ := exists_isSmoothFunction_one_nhds I (s := ⋃ q, B q)
    (t := ⋃ q, V q) (isClosed_iUnion_of_finite hBc) (iUnion_subset fun q => (hBV q).trans
      (interior_mono (subset_iUnion V q)))
  -- a section over the cylinder which is one far out on one side, and `u` on the other side
  let c (p : ℝ × X) : ℝ := Real.smoothTransition p.1
  let f (p : ℝ × X) : ℍ[ℝ] := (1 - c p) • 1 + c p • u p.2
  have hc : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) c :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hc' : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p => 1 - c p :=
    (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  have hu' : F.cylinder.IsSmooth fun p : ℝ × X => u p.2 :=
    MetricBundle.isSmooth_iff.2 fun p => (hu.1.isSmoothAt p.2).comp_snd
  have hf : F.cylinder.IsSmooth f := (isSmooth_one.smul hc').add (hu'.smul hc)
  have hf0 {p : ℝ × X} (hp : p.1 ≤ 0) : f p = 1 := by
    simp [f, c, Real.smoothTransition.zero_of_nonpos hp]
  have hf1 {p : ℝ × X} (hp : 1 ≤ p.1) : f p = u p.2 := by
    simp [f, c, Real.smoothTransition.one_of_one_le hp]
  have hfK (p : ℝ × X) (hp : p ∉ Icc 0 1 ×ˢ {x | u x = -1}) : f p ≠ 0 := by
    rcases le_or_gt p.1 0 with h3 | h3
    · exact hf0 h3 ▸ one_ne_zero
    rcases le_or_gt 1 p.1 with h4 | h4
    · exact hf1 h4 ▸ ne_zero_of_mem_gaugeGroup hu _
    intro h0
    refine hp ⟨⟨h3.le, h4.le⟩, ?_⟩
    have h5 : c p • u p.2 = (1 - c p) • -1 := by
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_right h0
    have h6 := congrArg norm h5
    rw [norm_smul, norm_smul, norm_neg, norm_one, hu.2, mul_one, mul_one,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
      Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))] at h6
    rw [← h6] at h5
    exact smul_right_injective _ (show c p ≠ 0 by linarith) h5
  obtain ⟨f', hf', ⟨C, hC, hfC⟩, hfQ⟩ := F.cylinder.exists_forall_zero_mem_of_isOpen
    (D := univ ×ˢ D) (isOpen_univ.prod hD) (fun y hy => (h _ (hDP hy.2)).prod _)
    (Q := univ ×ˢ ⋃ q, interior (B q)) (isOpen_univ.prod (isOpen_iUnion fun _ => isOpen_interior))
    (fun p hp => by
      obtain ⟨C, hCD, hC, hpC, ⟨q, hqC, hqZ⟩, h3⟩ := hZC p.2 hp.2
      refine ⟨univ ×ˢ C, prod_mono_right hCD, isPreconnected_univ.prod hC, ⟨mem_univ _, hpC⟩,
        ⟨(0, q), ⟨mem_univ _, hqC⟩, mem_univ _, mem_iUnion.2 ⟨⟨q, hqZ⟩,
          mem_interior_iff_mem_nhds.2 (hB ⟨q, hqZ⟩)⟩⟩, fun y hy => ?_⟩
      rw [singularSet_prod]
      exact and_congr_right fun _ => h3 y.2 hy.2) hf (isCompact_Icc.prod hK)
    (prod_mono (subset_univ _) hKD) hfK
  -- the path leaves out the small sets
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn continuous_fst.continuousOn
  set r := max R 1 + 1
  have hr : R < r ∧ 1 < r :=
    ⟨(le_max_left R 1).trans_lt (lt_add_one _), (le_max_right R 1).trans_lt (lt_add_one _)⟩
  have hr0 (x : X) : f' (-r, x) = 1 := by
    refine (hfC fun h => ?_).trans (hf0 (p := (-r, x)) (by linarith))
    have h3 := hR _ h
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)] at h3
    linarith
  have hr1 (x : X) : f' (r, x) = u x := by
    refine (hfC fun h => ?_).trans (hf1 (p := (r, x)) hr.2.le)
    have h3 := hR _ h
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at h3
    linarith
  let θ (p : ℝ × X) : ℝ := -r + c p * (2 * r * (1 - χ p.2))
  have hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) θ := by
    have h3 : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × X => χ p.2 :=
      ContMDiff.comp (g := χ ∘ (proj : Cover I X → X)) hχ contMDiff_snd
    exact contMDiff_const.add (ContMDiff.mul hc (contMDiff_const.mul (contMDiff_const.sub h3)))
  have hθ0 (p : ℝ × X) : f' (θ p, p.2) ≠ 0 := by
    by_cases hp : p.2 ∈ ⋃ q, B q
    · have h3 : θ p = -r := by simp [θ, hχ1.self_of_nhdsSet _ hp]
      rw [h3, hr0]
      exact one_ne_zero
    · exact fun h3 => hp (iUnion_mono (fun q => interior_subset) (hfQ _ h3).2)
  let W (p : ℝ × X) : ℍ[ℝ] := ‖f' (θ p, p.2)‖⁻¹ • f' (θ p, p.2)
  have hW : W ∈ F.cylinder.gaugeGroup := ⟨MetricBundle.isSmooth_iff.2 fun p =>
    isSmoothAt_normalize (isSmoothAt_comp_time hθ (hf'.isSmoothAt _)) (hθ0 p),
      fun p => norm_smul_inv_norm (hθ0 p)⟩
  have hw : (fun x => W (1, x)) ∈ F.gaugeGroup := ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (hW.1.isSmoothAt (1, x)).slice, fun x => hW.2 (1, x)⟩
  have hwS : (fun x => W (1, x)) ∈ S := h1 W hW (fun t x ht => by
    simp [W, θ, c, Real.smoothTransition.zero_of_nonpos ht, hr0]) _ fun t x ht => by
    simp [W, θ, c, Real.smoothTransition.one_of_one_le ht]
  have hwu {x : X} (hx : x ∉ ⋃ q, V q) : W (1, x) = u x := by
    have h3 : θ (1, x) = r := by
      simp only [θ, c, Real.smoothTransition.one, hχ0 x hx]
      ring
    simp only [W, h3, hr1, hu.2, inv_one, one_smul]
  -- the rest is a product over the small sets
  classical
  have := Fintype.ofFinite Z
  let v (t : Set X) (x : X) : ℍ[ℝ] := if x ∈ t then u x * (W (1, x))⁻¹ else 1
  have hv := mul_mem hu (inv_mem_gaugeGroup hw)
  have hvU {q : Z} {x : X} (hx : x ∈ U q) : v (V q) x = u x * (W (1, x))⁻¹ := by
    by_cases h3 : x ∈ V q
    · exact if_pos h3
    · rw [hwu fun h4 => ?_, mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x)]
      · exact if_neg h3
      · obtain ⟨s, h4⟩ := mem_iUnion.1 h4
        obtain rfl | h5 := eq_or_ne s q
        exacts [h3 h4, hVV h5 h4 hx]
  have hvS (q : Z) : v (V q) ∈ S := by
    refine hOS q _ ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x => ?_⟩
      ⟨V q, fun x hx => (hVU q hx).1, (hVc q).isCompact, fun x hx => if_neg hx⟩
    · by_cases hx : x ∈ U q
      · refine (hv.1.isSmoothAt x).congr_of_eventuallyEq ?_
        filter_upwards [(hU q).2.mem_nhds hx] with y hy using hvU hy
      · refine (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq ?_
        filter_upwards [(hVc q).isOpen_compl.mem_nhds fun h => hx (hVU q h).2] with y hy
          using if_neg hy
    · by_cases hx : x ∈ V q
      · exact (congrArg norm (if_pos hx)).trans (hv.2 x)
      · exact (congrArg norm (if_neg hx)).trans norm_one
  have hvT (t : Finset Z) : v (⋃ q ∈ t, V q) ∈ S := by
    induction t using Finset.induction_on with
    | empty =>
      convert one_mem S using 1
      exact funext fun x => if_neg (by simp)
    | insert q t hq ih =>
      convert mul_mem (hvS q) ih using 1
      funext x
      rw [Pi.mul_apply, Finset.set_biUnion_insert]
      by_cases hx : x ∈ V q
      · have h3 : x ∉ ⋃ q ∈ t, V q := fun h => by
          obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
          exact hVV (q := s) (r := q) (fun h' => hq (h' ▸ hs)) hxs (hVU q hx).2
        simp only [v, if_pos hx, if_neg h3, mul_one]
        exact if_pos (Or.inl hx)
      · simp only [v, mem_union, hx, false_or, if_false, one_mul]
  convert mul_mem (hvT Finset.univ) hwS using 1
  funext x
  by_cases hx : x ∈ ⋃ q, V q
  · have h3 : x ∈ ⋃ q ∈ Finset.univ, V q := by simpa using hx
    exact (congrArg (· * W (1, x)) (if_pos h3)).trans
      (inv_mul_cancel_right₀ (ne_zero_of_mem_gaugeGroup hw x) _) |>.symm
  · have h3 : x ∉ ⋃ q ∈ Finset.univ, V q := by simpa using hx
    exact (congrArg (· * W (1, x)) (if_neg h3)).trans ((one_mul _).trans (hwu hx)) |>.symm

/-- **Squares of gauge transformations** are such products, if `P` is finite. -/
theorem mul_self_mem (hP : P.Finite)
    (h : ∀ y : Cover I X, proj y ∉ P → IsDoubleAt I y)
    (h1 : ∀ w ∈ F.cylinder.gaugeGroup, (∀ t x, t ≤ 0 → w (t, x) = 1) → ∀ u : X → ℍ[ℝ],
      (∀ t x, 1 ≤ t → w (t, x) = u x) → u ∈ S)
    (h2 : ∀ x ∉ P, ∃ O ∈ 𝓝 x, ∀ u ∈ F.gaugeGroup, (∃ K ⊆ O, IsCompact K ∧ ∀ y ∉ K, u y = 1) →
      u ∈ S)
    {u : X → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) : u * u ∈ S := by
  -- a family of gauge transformations which are joined to the identity
  let f (ε : ℝ) (x : X) : ℍ[ℝ] := 1 + ε • (u x - star (u x))
  have hre (ε : ℝ) (x : X) : (f ε x).re = 1 := by simp [f]
  have hf0 (ε : ℝ) (x : X) : f ε x ≠ 0 := fun h3 => by
    have h4 := hre ε x
    rw [h3] at h4
    exact zero_ne_one h4
  let c (ε : ℝ) (x : X) : ℍ[ℝ] := ‖f ε x‖⁻¹ • f ε x
  have hW (ε : ℝ) :
      (fun p : ℝ × X => c (Real.smoothTransition p.1 * ε) p.2) ∈ F.cylinder.gaugeGroup := by
    have hu' : F.cylinder.IsSmooth fun p : ℝ × X => u p.2 :=
      MetricBundle.isSmooth_iff.2 fun p => (hu.1.isSmoothAt p.2).comp_snd
    have h3 : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × X => Real.smoothTransition p.1 * ε :=
      (Real.smoothTransition.contDiff.mul contDiff_const).contMDiff.comp contMDiff_fst
    exact ⟨MetricBundle.isSmooth_iff.2 fun p => isSmoothAt_normalize
      ((isSmooth_one.add ((hu'.sub (isSmooth_star hu')).smul h3)).isSmoothAt p) (hf0 _ _),
        fun p => norm_smul_inv_norm (hf0 _ _)⟩
  have hc (ε : ℝ) : c ε ∈ F.gaugeGroup := by
    have h3 : c ε = fun x => c (Real.smoothTransition (1 : ℝ) * ε) x := by simp
    rw [h3]
    exact ⟨MetricBundle.isSmooth_iff.2 fun x => ((hW ε).1.isSmoothAt (1, x)).slice,
      fun x => (hW ε).2 (1, x)⟩
  have hcS (ε : ℝ) : c ε ∈ S := h1 _ (hW ε)
    (fun t x ht => by simp [c, f, Real.smoothTransition.zero_of_nonpos ht]) _
      fun t x ht => by simp [Real.smoothTransition.one_of_one_le ht]
  have hc1 (ε : ℝ) : c ε * c (-ε) = 1 := by
    funext x
    have h3 : f (-ε) x = star (f ε x) := by
      simp only [f, star_add, star_one, Quaternion.star_smul, star_sub, star_star, neg_smul,
        ← smul_neg, neg_sub]
    have h4 : c (-ε) x = star (c ε x) := by
      simp only [c, h3, norm_star, Quaternion.star_smul]
    rw [Pi.mul_apply, h4, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, (hc ε).2]
    simp
  -- the products with the square take the value `-1` in `P` for finitely many parameters only
  obtain ⟨ε, hε⟩ := (hP.biUnion (t := fun p => {ε | u p * u p * c ε p = -1}) fun p _ =>
    Subsingleton.finite fun ε hε δ hδ => by
      have hup := ne_zero_of_mem_gaugeGroup hu p
      have h3 : c ε p = c δ p := mul_left_cancel₀ (mul_ne_zero hup hup) (hε.trans hδ.symm)
      have h4 : ‖f ε p‖⁻¹ = ‖f δ p‖⁻¹ := by
        simpa [c, hre] using congrArg QuaternionAlgebra.re h3
      have h5 : ε • (u p - star (u p)) = δ • (u p - star (u p)) := by
        refine add_left_cancel (a := (1 : ℍ[ℝ])) (smul_right_injective _
          (inv_ne_zero (norm_ne_zero_iff.2 (hf0 δ p))) ?_)
        simpa only [c, h4] using h3
      refine smul_left_injective _ (fun h6 => ?_) h5
      have h7 : u p * u p = 1 := by
        nth_rw 2 [sub_eq_zero.1 h6]
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.2]
        simp
      have h8 : u p * u p * c ε p = -1 := hε
      rw [h7, one_mul] at h8
      simp only [c, f, h6, smul_zero, add_zero, norm_one, inv_one, one_smul] at h8
      exact absurd (congrArg QuaternionAlgebra.re h8) (by norm_num)).exists_notMem
  have h3 : u * u * c ε ∈ S := mem_of_forall_ne hP.isClosed h h1 h2
    (mul_mem (mul_mem hu hu) (hc ε)) fun p hp h3 => hε (mem_biUnion hp h3)
  convert mul_mem h3 (hcS (-ε)) using 1
  rw [mul_assoc, hc1, mul_one]

end QuaternionBundle

end FurtherProofs.Orbifold
