/-
Isotopies which follow the zeros of a family of complex functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.FieldDerivative
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.TimeFlow
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Following the zeros of complex functions

Let `G t` be a family of complex functions on an open part of a manifold for which zero is a regular
value.  If the zeros outside a compact set do not move, then there is an isotopy with compact
support which follows the zeros.  Its velocity is a combination of the fields of a frame, with
explicit coefficients near the zeros.

## Main results

* `FurtherProofs.PropertyP.exists_zeroMotion`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Bundle Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Area

variable {ι : Type*} [Fintype ι]

/-- The area of the parallelogram with the given sides. -/
def planeArea (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem contDiff_planeArea : ContDiff ℝ ∞ fun p : ℂ × ℂ => planeArea p.1 p.2 :=
  ((Complex.reCLM.contDiff.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd)).sub
    ((Complex.imCLM.contDiff.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_snd))

/-- A complex number as a combination of others. -/
theorem sum_planeArea_smul (g : ι → ℂ) (z : ℂ) :
    ∑ i, (2 * ∑ j, planeArea (g i) (g j) * planeArea z (g j)) • g i =
      (∑ i, ∑ j, planeArea (g i) (g j) ^ 2) • z := by
  have h1 : ∀ i j, (planeArea (g i) (g j) * planeArea z (g j)) • g i +
      (planeArea (g j) (g i) * planeArea z (g i)) • g j = planeArea (g i) (g j) ^ 2 • z :=
    fun i j => by
      apply Complex.ext <;>
        simp only [planeArea, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul] <;> ring
  have h2 : ∑ i, ∑ j, (planeArea (g j) (g i) * planeArea z (g i)) • g j =
      ∑ i, ∑ j, (planeArea (g i) (g j) * planeArea z (g j)) • g i := Finset.sum_comm
  simp only [Finset.sum_smul, ← h1, Finset.sum_add_distrib, h2]
  rw [← two_smul ℝ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, Finset.sum_smul]

/-- Complex numbers which span the plane do not lie on a line. -/
theorem sum_planeArea_sq_ne_zero {g : ι → ℂ} (hg : ∀ z, ∃ c : ι → ℝ, ∑ i, c i • g i = z) :
    ∑ i, ∑ j, planeArea (g i) (g j) ^ 2 ≠ 0 := fun h => by
  have h1 : ∀ i j, planeArea (g i) (g j) = 0 := fun i j => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg (planeArea (g i) (g j))).1 h i (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (planeArea (g i) (g j))).1 h2 j (Finset.mem_univ j))
  obtain ⟨c, hc⟩ := hg 1
  obtain ⟨d, hd⟩ := hg Complex.I
  have h2 : planeArea (∑ i, c i • g i) (∑ j, d j • g j) =
      ∑ i, ∑ j, c i * d j * planeArea (g i) (g j) := by
    simp only [planeArea, Complex.re_sum, Complex.im_sum, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hc, hd, h1, mul_zero, Finset.sum_const_zero] at h2
  simp [planeArea] at h2

end Area

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {U K L : Set M} {G : ℝ × M → ℂ}

/-- **The isotopy which follows the zeros**, near the times between `0` and `1`.  It only moves
points of the compact set `L` at which the functions depend on the time. -/
theorem exists_zeroMotion (he : IsLocalFrameOn I E ∞ e univ) (hU : IsOpen U)
    (hG : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ G (univ ×ˢ U))
    (hG0 : ∀ t, ∀ x ∈ K, G (t, x) = 0 →
      Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun x => G (t, x)) x))
    (hK : IsClosed K) (hKL : K ⊆ interior L) (hL : IsCompact L) (hLU : L ⊆ U)
    (hGK : ∀ s t, ∀ x ∈ U, x ∉ K → G (s, x) = 0 → G (t, x) = 0) :
    ∃ φ ψ : ℝ × M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ φ ∧ ContMDiff (𝓘(ℝ).prod I) I ∞ ψ ∧
      (∀ x, φ (0, x) = x) ∧ (∀ x, (x ∉ L ∨ ∀ t, G (t, x) = G (0, x)) →
        ∀ t ∈ Ioo (-1 : ℝ) 2, φ (t, x) = x) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x, ψ (t, φ (t, x)) = x ∧ φ (t, ψ (t, x)) = x ∧
        (x ∈ U → φ (t, x) ∈ U ∧ (G (t, φ (t, x)) = 0 ↔ G (0, x) = 0)) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let J := 𝓘(ℝ, ℝ).prod I
  have hUo : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hGm : ∀ q ∈ (univ : Set ℝ) ×ˢ U, MDifferentiableAt J 𝓘(ℝ, ℂ) G q := fun q hq =>
    (hG.contMDiffAt (hUo.mem_nhds hq)).mdifferentiableAt (by simp)
  -- the derivatives
  let T : (p : ℝ × M) → TangentSpace J p := fun _ => ((1 : ℝ), (0 : E))
  let X : ι → (p : ℝ × M) → TangentSpace J p := fun i p => ((0 : ℝ), (e i p.2 : E))
  have hX : ∀ i, ContMDiff J J.tangent ∞ fun p => (⟨p, X i p⟩ : TangentBundle J (ℝ × M)) := fun i =>
    contMDiffOn_univ.1 (univ_prod_univ ▸ contMDiffOn_verticalField (he.contMDiffOn i))
  let z : ℝ × M → ℂ := fun p => mfderiv J 𝓘(ℝ, ℂ) G p (T p)
  let g : ι → ℝ × M → ℂ := fun i p => mfderiv J 𝓘(ℝ, ℂ) G p (X i p)
  have hz : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ z (univ ×ˢ U) := fun p hp =>
    (contMDiffAt_mfderiv_field hUo hp hG (contMDiff_timeField (I := I) p)).contMDiffWithinAt
  have hg : ∀ i, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (g i) (univ ×ˢ U) := fun i p hp =>
    (contMDiffAt_mfderiv_field hUo hp hG (hX i p)).contMDiffWithinAt
  have harea : ∀ {a b : ℝ × M → ℂ}, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ a (univ ×ˢ U) →
      ContMDiffOn J 𝓘(ℝ, ℂ) ∞ b (univ ×ˢ U) →
      ContMDiffOn J 𝓘(ℝ) ∞ (fun p => planeArea (a p) (b p)) (univ ×ˢ U) := fun ha hb =>
    contDiff_planeArea.contMDiff.comp_contMDiffOn (ha.prodMk_space hb)
  let D : ℝ × M → ℝ := fun p => ∑ i, ∑ j, planeArea (g i p) (g j p) ^ 2
  have hD : ContMDiffOn J 𝓘(ℝ) ∞ D (univ ×ˢ U) := contMDiffOn_finsetSum fun i _ =>
    contMDiffOn_finsetSum fun j _ => (harea (hg i) (hg j)).pow 2
  let c : ι → ℝ × M → ℝ := fun i p => 2 * ∑ j, planeArea (g i p) (g j p) * planeArea (z p) (g j p)
  have hc : ∀ i, ContMDiffOn J 𝓘(ℝ) ∞ (c i) (univ ×ˢ U) := fun i => contMDiffOn_const.mul
    (contMDiffOn_finsetSum fun j _ => (harea (hg i) (hg j)).mul (harea hz (hg j)))
  have hslice : ∀ q ∈ (univ : Set ℝ) ×ˢ U, ∀ v : TangentSpace I q.2,
      mfderiv I 𝓘(ℝ, ℂ) (fun x => G (q.1, x)) q.2 v = mfderiv J 𝓘(ℝ, ℂ) G q (0, v) :=
    fun q hq v => by
      have h1 : MDifferentiableAt I J (fun x : M => (q.1, x)) q.2 :=
        mdifferentiableAt_const.prodMk mdifferentiableAt_id
      have h2 := mfderiv_comp_apply q.2 (hGm q hq : MDifferentiableAt J 𝓘(ℝ, ℂ) G (q.1, q.2)) h1 v
      rw [mfderiv_prod_right] at h2
      exact h2
  have hKU : K ⊆ U := (hKL.trans interior_subset).trans hLU
  have hD0 : ∀ q : ℝ × M, q.2 ∈ K → G q = 0 → D q ≠ 0 := fun q hq h0 => by
    refine sum_planeArea_sq_ne_zero fun w => ?_
    obtain ⟨v, hv⟩ := hG0 q.1 q.2 hq h0 w
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (he.generating (mem_univ q.2) (Submodule.mem_top (x := v)))
    refine ⟨d, ?_⟩
    rw [← hv, ← hd, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, hslice q ⟨mem_univ _, hKU hq⟩]
      rfl
  -- where the zeros move
  have hKc : IsCompact K := hL.of_isClosed_subset hK (hKL.trans interior_subset)
  set Z : Set (ℝ × M) := Icc (-1 : ℝ) 2 ×ˢ K ∩ G ⁻¹' {0} with hZdef
  have hZ : IsCompact Z := (isCompact_Icc.prod hKc).of_isClosed_subset
    ((hG.continuousOn.mono (prod_mono (subset_univ _) hKU)).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod hK) isClosed_singleton) inter_subset_left
  have hO : IsOpen ((univ : Set ℝ) ×ˢ interior L ∩ D ⁻¹' {0}ᶜ) :=
    (hD.continuousOn.mono (prod_mono subset_rfl (interior_subset.trans hLU))).isOpen_inter_preimage
      (isOpen_univ.prod isOpen_interior) isOpen_compl_singleton
  obtain ⟨B, hB, hZB, hBO⟩ := exists_compact_between hZ hO fun q hq =>
    ⟨⟨mem_univ _, hKL hq.1.2⟩, hD0 q hq.1.2 hq.2⟩
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J (n := (⊤ : ℕ∞))
    hZ.isClosed hZB
  -- the field
  let Y : (p : ℝ × M) → TangentSpace J p := fun p => ∑ i, (-(ρ p * (D p)⁻¹ * c i p)) • X i p
  have hYs : ContMDiff J J.tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle J (ℝ × M)) := fun p => by
    by_cases hp : p ∈ (univ : Set ℝ) ×ˢ interior L ∩ D ⁻¹' {0}ᶜ
    · have h1 : (univ : Set ℝ) ×ˢ interior L ∩ D ⁻¹' {0}ᶜ ⊆ univ ×ˢ U := fun q hq =>
        ⟨mem_univ _, hLU (interior_subset hq.1.2)⟩
      exact (ContMDiffOn.sum_section fun i _ => (((ρ.contMDiff.contMDiffOn.mul
        ((hD.mono h1).inv₀ fun q hq => hq.2)).mul ((hc i).mono h1)).neg).smul_section
          (hX i).contMDiffOn).contMDiffAt (hO.mem_nhds hp)
    · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace J (M := ℝ × M))) p
        ).congr_of_eventuallyEq ?_
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun h => hp (hBO h)] with q hq
      refine congrArg (fun v => (⟨q, v⟩ : TangentBundle J (ℝ × M))) ?_
      exact Finset.sum_eq_zero fun i _ => by simp only [hρ0 q hq, zero_mul, neg_zero, zero_smul]
  have hY1 : ∀ p, (Y p : ℝ × E).1 = 0 := fun p => by
    refine (map_sum (ContinuousLinearMap.fst ℝ ℝ E) _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
    exact mul_zero _
  have hYL : ∀ p : ℝ × M, p.2 ∉ L → Y p = 0 := fun p hp => Finset.sum_eq_zero fun i _ => by
    rw [hρ0 p fun h => hp (interior_subset (hBO h).1.2)]
    simp
  have hYz : ∀ p, z p = 0 → Y p = 0 := fun p hp => Finset.sum_eq_zero fun i _ => by
    have h1 : c i p = 0 := by simp [c, hp, planeArea]
    rw [h1, mul_zero, neg_zero, zero_smul]
  have hYG : ∀ p ∈ (univ : Set ℝ) ×ˢ U, ρ p = 1 → mfderiv J 𝓘(ℝ, ℂ) G p (T p + Y p) = 0 :=
    fun p hp h1 => by
      have h2 : D p ≠ 0 := (hBO (by_contra fun h => one_ne_zero (h1.symm.trans (hρ0 p h)))).2
      have h3 : mfderiv J 𝓘(ℝ, ℂ) G p (Y p) = -z p := by
        have h3 : ∀ i, (-((D p)⁻¹ * c i p)) • g i p = (-(D p)⁻¹) • c i p • g i p := fun i => by
          rw [smul_smul, neg_mul]
        simp only [Y, map_sum, map_smul, h1, one_mul]
        refine (Finset.sum_congr rfl fun i _ => h3 i).trans ?_
        rw [← Finset.smul_sum, sum_planeArea_smul (fun i => g i p) (z p), smul_smul, neg_mul,
          inv_mul_cancel₀ h2, neg_one_smul]
      rw [map_add, h3]
      exact add_neg_cancel (z p)
  have hYc : ∀ x, (x ∉ L ∨ ∀ t, G (t, x) = G (0, x)) → ∀ t, Y (t, x) = 0 := fun x hx t => by
    by_cases hxL : x ∈ L
    · have hq : (t, x) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hLU hxL⟩
      refine hYz _ ?_
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun s : ℝ => (s, x)) t :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have h2 := mfderiv_comp_apply t (hGm (t, x) hq) h1 1
      rw [mfderiv_prod_left, show G ∘ (fun s : ℝ => (s, x)) = fun _ => G (0, x) from
        funext (hx.resolve_left (not_not.2 hxL)), mfderiv_const] at h2
      exact h2.symm
    · exact hYL (t, x) hxL
  obtain ⟨φ, ψ, hφ, hψ, hφ0, hφY, hφψ⟩ := exists_timeFlow hYs hY1 hL hYL
  have hφU : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ U, φ (t, x) ∈ U := fun t ht x hx => by
    by_contra h
    have h1 := hφY _ (hYc (φ (t, x)) (.inl fun h' => h (hLU h'))) t ht
    have h2 := congrArg (fun y => ψ (t, y)) h1
    simp only [(hφψ t ht _).1] at h2
    exact h (h2.symm ▸ hx)
  refine ⟨φ, ψ, hφ, hψ, hφ0, fun x hx => hφY x (hYc x hx), fun t ht x =>
    ⟨(hφψ t ht x).1, (hφψ t ht x).2.1, fun hx => ⟨hφU t ht x hx, ?_⟩⟩⟩
  -- along an orbit the function is constant near its zeros
  let u : ℝ → ℂ := fun r => G (r, φ (r, x))
  have hu : ∀ r ∈ Ioo (-1 : ℝ) 2, HasDerivAt u (mfderiv J 𝓘(ℝ, ℂ) G (r, φ (r, x))
      (T (r, φ (r, x)) + Y (r, φ (r, x)))) r := fun r hr => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s => (s, φ (s, x))) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (T (r, φ (r, x)) + Y (r, φ (r, x)))) := by
      refine ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) r).prodMk (hφψ r hr x).2.2).congr_mfderiv
        (ContinuousLinearMap.ext_ring (Prod.ext ?_ ?_))
      · show (1 : ℝ) = 1 * (1 + (Y (r, φ (r, x)) : ℝ × E).1)
        rw [hY1]
        norm_num
      · show (1 : ℝ) • (Y (r, φ (r, x)) : ℝ × E).2 = (1 : ℝ) • (0 + (Y (r, φ (r, x)) : ℝ × E).2)
        rw [zero_add]
    have h2 := (hGm (r, φ (r, x)) ⟨mem_univ _, hφU r hr x hx⟩).hasMFDerivAt.comp r h1
    have h3 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ) (hasMFDerivAt_iff_hasFDerivAt.1 h2)
    refine h3.congr_deriv ?_
    exact congrArg (mfderiv J 𝓘(ℝ, ℂ) G (r, φ (r, x))) (one_smul ℝ _)
  have hloc : ∀ a ∈ Ioo (-1 : ℝ) 2, u a = 0 → ∀ᶠ r in 𝓝 a, u r = 0 := fun a ha ha0 => by
    by_cases hq : φ (a, x) ∈ K
    · have h1 : ∀ᶠ r in 𝓝 a, r ∈ Ioo (-1 : ℝ) 2 ∧ ρ (r, φ (r, x)) = 1 := by
        refine Filter.Eventually.and (isOpen_Ioo.mem_nhds ha) ?_
        have h2 : ContinuousAt (fun r => (r, φ (r, x))) a :=
          (continuous_id.prodMk (hφ.continuous.comp (Continuous.prodMk_left x))).continuousAt
        exact h2.eventually (mem_nhdsSet_iff_forall.1 hρ1 (a, φ (a, x))
          ⟨⟨⟨ha.1.le, ha.2.le⟩, hq⟩, ha0⟩)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
      filter_upwards [Metric.ball_mem_nhds a hε] with r hr
      have h2 : ∀ s ∈ Metric.ball a ε, HasDerivAt u 0 s := fun s hs =>
        (hu s (hball s hs).1).congr_deriv
          (hYG _ ⟨mem_univ _, hφU s (hball s hs).1 x hx⟩ (hball s hs).2)
      rw [← ha0]
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
        (fun s hs => (h2 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (h2 s hs).deriv) hr (Metric.mem_ball_self hε)
    · have hs : ∀ s, G (s, φ (a, x)) = 0 := fun s => hGK a s _ (hφU a ha x hx) hq ha0
      have h1 := hφY _ (hYc (φ (a, x)) (.inr fun t => (hs t).trans (hs 0).symm))
      have h2 : φ (a, x) = x := by
        have h3 := congrArg (fun y => ψ (a, y)) (h1 a ha)
        simpa only [(hφψ a ha _).1] using h3
      filter_upwards [isOpen_Ioo.mem_nhds ha] with r hr
      show G (r, φ (r, x)) = 0
      rw [← h2, h1 r hr, hs]
  have : PreconnectedSpace (Ioo (-1 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Ioo
  have huc : ContinuousOn u (Ioo (-1 : ℝ) 2) := fun r hr =>
    (hu r hr).continuousAt.continuousWithinAt
  let S : Set (Ioo (-1 : ℝ) 2) := {a | u a = 0}
  have hS : IsClopen S := ⟨isClosed_eq (continuousOn_iff_continuous_domRestrict.1 huc)
    continuous_const, isOpen_iff_mem_nhds.2 fun a ha =>
      continuous_subtype_val.continuousAt (hloc a a.2 ha)⟩
  have hall : ∀ a b : Ioo (-1 : ℝ) 2, u a = 0 → u b = 0 := fun a b ha =>
    (hS.eq_univ ⟨a, ha⟩).symm.subset (mem_univ b)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have e0 : u 0 = G (0, x) := by simp only [u, hφ0]
  rw [← e0]
  exact ⟨hall ⟨t, ht⟩ ⟨0, h0⟩, hall ⟨0, h0⟩ ⟨t, ht⟩⟩

end FurtherProofs.PropertyP
