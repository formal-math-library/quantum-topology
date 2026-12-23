/-
Smooth families of functions with onto derivative become affine.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.PlaneIsotopy.Linearize
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straightening a family of functions

Let `f (q, ·)` be a smooth family of functions on a vector space whose derivatives at the origin are
onto for the parameters `q` of a compact set.  A smooth family of diffeomorphisms of the vector
space, the identity for all parameters off a given neighbourhood of the compact set, makes them
affine near the origin.

## Main definitions and results

* `SeidelSmith.IsFibreFamily`: smooth families of diffeomorphisms that fix the origin, trivial off a
  compact set of parameters.
* `SeidelSmith.exists_rightInverse_family`: smooth families of right inverses.
* `SeidelSmith.exists_straightening`: the diffeomorphisms that make the functions affine.
-/

open Set Metric Filter
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace SeidelSmith

/-- A smooth family of diffeomorphisms of a vector space that fix the origin, trivial for all
parameters off a compact subset of `N`, and the family of the inverses. -/
structure IsFibreFamily {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (N : Set P) (θ θ' : P × E → E) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  contDiff_inverse : ContDiff ℝ ∞ θ'
  left_inv : ∀ q w, θ' (q, θ (q, w)) = w
  right_inv : ∀ q w, θ (q, θ' (q, w)) = w
  map_zero : ∀ q, θ (q, 0) = 0
  exists_compact : ∃ C ⊆ N, IsCompact C ∧ ∀ q ∉ C, ∀ w, θ (q, w) = w

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsFibreFamily

variable {N : Set P} {θ θ' : P × E → E}

/-- The identity. -/
theorem id : IsFibreFamily N (fun x : P × E => x.2) fun x => x.2 :=
  ⟨contDiff_snd, contDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    ∅, empty_subset N, isCompact_empty, fun _ _ _ => rfl⟩

/-- The compact set of parameters may lie in a larger set. -/
theorem mono (h : IsFibreFamily N θ θ') {N' : Set P} (hN : N ⊆ N') : IsFibreFamily N' θ θ' :=
  ⟨h.contDiff, h.contDiff_inverse, h.left_inv, h.right_inv, h.map_zero,
    h.exists_compact.imp fun _ hC => ⟨hC.1.trans hN, hC.2⟩⟩

/-- The inverses are a family of the same kind. -/
theorem symm (h : IsFibreFamily N θ θ') : IsFibreFamily N θ' θ := by
  obtain ⟨C, hCN, hC, hid⟩ := h.exists_compact
  exact ⟨h.contDiff_inverse, h.contDiff, h.right_inv, h.left_inv,
    fun q => by simpa only [h.map_zero] using h.left_inv q 0, C, hCN, hC,
    fun q hq w => by simpa only [hid q hq] using h.left_inv q w⟩

/-- The maps are small near the origin, uniformly. -/
theorem exists_norm_lt (h : IsFibreFamily N θ θ') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w, ‖w‖ < δ → ∀ q, ‖θ (q, w)‖ < ε := by
  obtain ⟨C, -, hC, hid⟩ := h.exists_compact
  have hev : ∀ᶠ w in 𝓝 (0 : E), ∀ q ∈ C, ‖θ (q, w)‖ < ε := by
    refine hC.eventually_forall_of_forall_eventually fun q _ => ?_
    exact (h.contDiff.continuous.comp continuous_swap).norm.continuousAt.eventually
      (eventually_lt_nhds (by simpa [h.map_zero] using hε))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ ε, lt_min hδ hε, fun w hw q => ?_⟩
  by_cases hq : q ∈ C
  · exact hδ' (by simpa using hw.trans_le (min_le_left _ _)) q hq
  · rw [hid q hq]
    exact hw.trans_le (min_le_right _ _)

end IsFibreFamily

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The right inverses of a smooth family of linear maps that are onto over a closed set can be
chosen to be a smooth family. -/
theorem exists_rightInverse_family {N K : Set P} (hN : IsOpen N) (hK : IsClosed K) (hKN : K ⊆ N)
    {A : P → E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A N) (hs : ∀ q ∈ K, Function.Surjective (A q)) :
    ∃ S : P → F →L[ℝ] E, ContDiff ℝ ∞ S ∧ ∀ q ∈ K, ∀ y, A q (S q y) = y := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have hloc : ∀ q, ∃ U ∈ 𝓝 q, ∃ g : P → F →L[ℝ] E, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, F →L[ℝ] E) ∞ g U ∧
      ∀ p ∈ U, p ∈ K → ∀ y, A p (g p y) = y := fun q => by
    by_cases hq : q ∈ K
    · obtain ⟨S₀, hS₀⟩ :=
        (A q).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hs q hq))
      have hB : ContDiffOn ℝ ∞ (fun p => (A p).comp S₀) N := hA.clm_comp contDiffOn_const
      refine ⟨N ∩ (fun p => (A p).comp S₀) ⁻¹' {B | IsUnit B},
        (hB.continuousOn.isOpen_inter_preimage hN Units.isOpen).mem_nhds ⟨hKN hq, ?_⟩,
        fun p => S₀.comp (Ring.inverse ((A p).comp S₀)), ?_, fun p hp _ y => ?_⟩
      · rw [mem_preimage, hS₀]
        exact isUnit_one
      · refine contMDiffOn_iff_contDiffOn.2 (contDiffOn_const.clm_comp fun p hp => ?_)
        obtain ⟨u, hu⟩ := hp.2
        refine ContDiffAt.comp_contDiffWithinAt (g := Ring.inverse) p ?_
          ((hB p hp.1).mono inter_subset_left)
        rw [← show (u : F →L[ℝ] F) = (A p).comp S₀ from hu]
        exact contDiffAt_ringInverse ℝ u
      · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hp.2) y
    · exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds hq, fun _ => 0, contMDiffOn_const, fun p hp hpK =>
        (hp hpK).elim⟩
  obtain ⟨S, hS⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, P)
    (t := fun q => {S : F →L[ℝ] E | q ∈ K → ∀ y, A q (S y) = y})
    (fun q S hS T hT a b _ _ hab hq y => by
      simp [hS hq, hT hq, ← add_smul, hab]) hloc
  exact ⟨S, S.contMDiff.contDiff, fun q hq => hS q hq⟩

/-- A smooth map with compact support that is a contraction in the last variable has, added to the
identity of this variable, a smooth inverse. -/
theorem exists_inverse_add {δ : P × E → E} (hδ : ContDiff ℝ ∞ δ) (hc : HasCompactSupport δ)
    (hlip : ∀ q, LipschitzWith (1 / 2) fun w => δ (q, w)) :
    ∃ θ : P × E → E, ContDiff ℝ ∞ θ ∧ (∀ q w, θ (q, w + δ (q, w)) = w) ∧
      ∀ q w, θ (q, w) + δ (q, θ (q, w)) = w := by
  have : CompleteSpace (P × E) := FiniteDimensional.complete ℝ _
  obtain ⟨M, hM⟩ := (hδ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set l : ℝ := 1 / (4 * (M + 1))
  have hl : 0 < l := by positivity
  have hlM : l * M ≤ 1 / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set A : P × E →L[ℝ] P × E :=
    (l • ContinuousLinearMap.fst ℝ P E).prod (ContinuousLinearMap.snd ℝ P E)
  have hd : ∀ x, HasFDerivAt (fun x => ((0 : P), δ (A x)))
      ((0 : P × E →L[ℝ] P).prod ((fderiv ℝ δ (A x)).comp A)) x := fun x =>
    (hasFDerivAt_const _ _).prodMk
      (((hδ.differentiable (by simp)) (A x)).hasFDerivAt.comp x A.hasFDerivAt)
  obtain ⟨K, hK, hl₁, hr₁⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
    (g := fun x => ((0 : P), δ (A x))) (contDiff_const.prodMk (hδ.comp A.contDiff)) (c := 3 / 4)
    (by rw [← NNReal.coe_lt_coe]; norm_num) fun x => by
      rw [(hd x).fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h1 : HasFDerivAt (fun w => δ ((A x).1, w))
          ((fderiv ℝ δ (A x)).comp (ContinuousLinearMap.inr ℝ P E)) (A x).2 :=
        ((hδ.differentiable (by simp)) (A x)).hasFDerivAt.comp (A x).2
          (hasFDerivAt_prodMk_right (A x).1 (A x).2)
      have h2 : ‖fderiv ℝ δ (A x) (0, v.2)‖ ≤ 1 / 2 * ‖v.2‖ :=
        ((fderiv ℝ δ (A x)).comp (ContinuousLinearMap.inr ℝ P E)).le_of_opNorm_le
          (h1.fderiv ▸ (norm_fderiv_le_of_lipschitz ℝ (hlip (A x).1)).trans_eq (by simp)) v.2
      have h3 : ‖fderiv ℝ δ (A x) (l • v.1, 0)‖ ≤ 1 / 4 * ‖v.1‖ := by
        refine ((fderiv ℝ δ (A x)).le_of_opNorm_le (hM _) _).trans ?_
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg hl.le, ← mul_assoc, mul_comm M]
        exact mul_le_mul_of_nonneg_right hlM (norm_nonneg _)
      have h4 : A v = (l • v.1, 0) + (0, v.2) := by simp [A]
      rw [ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _), ContinuousLinearMap.comp_apply, h4, map_add]
      refine (norm_add_le _ _).trans ((add_le_add h3 h2).trans ?_)
      have := norm_fst_le v
      have := norm_snd_le v
      push_cast
      linarith
  have hll : ∀ q : P, l • l⁻¹ • q = q := fun q => smul_inv_smul₀ hl.ne' q
  refine ⟨fun x => (K (l⁻¹ • x.1, x.2)).2, contDiff_snd.comp (hK.comp
    ((contDiff_fst.const_smul _).prodMk contDiff_snd)), fun q w => ?_, fun q w => ?_⟩
  · have := congrArg Prod.snd (hl₁ (l⁻¹ • q, w))
    simpa [A, hll] using this
  · have h1 := hr₁ (l⁻¹ • q, w)
    have h2 : (K (l⁻¹ • q, w)).1 = l⁻¹ • q := by simpa using congrArg Prod.fst h1
    simpa [A, h2, hll] using congrArg Prod.snd h1

/-- **Straightening a family of functions** over a compact set of parameters over which the
derivatives at the origin are onto. -/
theorem exists_straightening {U : Set (P × E)} (hU : IsOpen U) {f : P × E → F}
    (hf : ContDiffOn ℝ ∞ f U) {N K : Set P} (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N)
    (h0 : ∀ q ∈ N, (q, 0) ∈ U) {A : P → E →L[ℝ] F}
    (hA : ∀ q ∈ N, HasFDerivAt (fun w => f (q, w)) (A q) 0)
    (hs : ∀ q ∈ K, Function.Surjective (A q)) :
    ∃ θ θ' : P × E → E, IsFibreFamily N θ θ' ∧ ∃ r > 0, ∀ q ∈ K, ∀ w ∈ ball (0 : E) r,
      (q, θ (q, w)) ∈ U ∧ f (q, θ (q, w)) = f (q, 0) + A q w := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have h0s : ContDiff ℝ ∞ fun q : P => (q, (0 : E)) := contDiff_id.prodMk contDiff_const
  have hAs : ContDiffOn ℝ ∞ A N := by
    have h1 : ContDiffOn ℝ ∞ (fun q : P => (fderiv ℝ f (q, 0)).comp
        (ContinuousLinearMap.inr ℝ P E)) N :=
      (((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).comp h0s.contDiffOn h0).clm_comp
        contDiffOn_const)
    refine h1.congr fun q hq => (hA q hq).unique ?_
    exact ((hf.contDiffAt (hU.mem_nhds (h0 q hq))).differentiableAt (by simp)).hasFDerivAt.comp
      (0 : E) (hasFDerivAt_prodMk_right q (0 : E))
  obtain ⟨S, hS, hAS⟩ := exists_rightInverse_family hN hK.isClosed hKN hAs hs
  obtain ⟨C, hC, hKC, hCN⟩ := exists_compact_between hK hN hKN
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, P)
    (isOpen_interior (s := C)).isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKC)
  have hβC : ∀ q ∉ C, β q = 0 := fun q hq => hβ0 fun h => hq (interior_subset h)
  set φ : P × E → E := fun x => S x.1 (f x - f (x.1, 0) - A x.1 x.2)
  set O : Set (P × E) := U ∩ N ×ˢ univ
  have hO : IsOpen O := hU.inter (hN.prod isOpen_univ)
  have hφ : ContDiffOn ℝ ∞ φ O :=
    (hS.comp contDiff_fst).contDiffOn.clm_apply (((hf.mono inter_subset_left).sub
      (hf.comp (h0s.comp contDiff_fst).contDiffOn fun x hx => h0 _ hx.2.1)).sub
        ((hAs.comp contDiffOn_fst fun x hx => hx.2.1).clm_apply contDiffOn_snd))
  have hφ0 : ∀ q, φ (q, 0) = 0 := fun q => by simp [φ]
  have hφd : ∀ x ∈ O, HasFDerivAt (fun w => φ (x.1, w))
      ((fderiv ℝ φ x).comp (ContinuousLinearMap.inr ℝ P E)) x.2 := fun x hx =>
    HasFDerivAt.comp (g := φ) (f := fun w => (x.1, w)) x.2
      ((hφ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right x.1 x.2)
  have hφd0 : ∀ q ∈ N, (fderiv ℝ φ (q, 0)).comp (ContinuousLinearMap.inr ℝ P E) = 0 :=
    fun q hq => (hφd (q, 0) ⟨h0 q hq, hq, mem_univ _⟩).unique <|
      ((S q).hasFDerivAt.comp (0 : E) (((hA q hq).sub_const (f (q, 0))).sub
        (A q).hasFDerivAt)).congr_fderiv (by simp)
  -- a cut-off of the fibres
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) χ.hasCompactSupport
    (χ.contDiff (n := 1)) one_ne_zero
  set ε : ℝ := 1 / (2 * (2 * B + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ w ∈ ball (0 : E) δ, ∀ q ∈ C, (q, w) ∈ O ∧
      ‖(fderiv ℝ φ (q, w)).comp (ContinuousLinearMap.inr ℝ P E)‖ < ε := by
    refine Metric.eventually_nhds_iff_ball.1
      (hC.eventually_forall_of_forall_eventually fun q hq => ?_)
    have hqO : (q, (0 : E)) ∈ O := ⟨h0 q (hCN hq), hCN hq, mem_univ _⟩
    have hc : ContinuousAt (fun x => ‖(fderiv ℝ φ x).comp (ContinuousLinearMap.inr ℝ P E)‖)
        (q, 0) := (((hφ.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
          (hO.mem_nhds hqO)).clm_comp continuousAt_const).norm
    have h1 := (hO.eventually_mem hqO).and (hc.eventually_lt continuousAt_const
      (by rwa [hφd0 q (hCN hq), norm_zero]))
    exact (continuous_swap.tendsto ((0 : E), q)).eventually h1
  set ρ := δ / 4
  have hρ : 0 < ρ := by positivity
  have hball : ∀ w ∈ closedBall (0 : E) (2 * ρ), w ∈ ball (0 : E) δ := fun w hw =>
    closedBall_subset_ball (by simp only [ρ]; linarith) hw
  have hlip : ∀ q ∈ C, ∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
      ‖φ (q, x) - φ (q, y)‖ ≤ ε * ‖x - y‖ := fun q hq x hx y hy =>
    (convex_closedBall (0 : E) (2 * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => φ (q, w)) (𝕜 := ℝ)
      (fun z hz => (hφd (q, z) (hsmall z (hball z hz) q hq).1).hasFDerivWithinAt)
      (fun z hz => (hsmall z (hball z hz) q hq).2.le) hy hx
  have hnorm : ∀ q ∈ C, ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖φ (q, x)‖ ≤ 2 * ρ * ε :=
    fun q hq x hx => by
      have h1 := hlip q hq x hx 0 (mem_closedBall_self (by positivity))
      rw [hφ0, sub_zero, sub_zero] at h1
      nlinarith [mem_closedBall_zero_iff.1 hx]
  set κ : E → ℝ := fun w => χ (ρ⁻¹ • w)
  have hκ0 : ∀ w ∉ closedBall (0 : E) (2 * ρ), κ w = 0 := fun w hw => χ.zero_of_le_dist <| by
    rw [mem_closedBall_zero_iff, not_le] at hw
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, le_inv_mul_iff₀ hρ]
    exact (mul_comm _ _).trans_le hw.le
  have hκ1 : ∀ w ∈ closedBall (0 : E) ρ, κ w = 1 := fun w hw => χ.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ]
    exact hw.trans_eq (mul_one _).symm
  have hκlip : ∀ x y, |κ x - κ y| ≤ B / ρ * ‖x - y‖ := fun x y => by
    have h1 := hB.dist_le_mul (ρ⁻¹ • x) (ρ⁻¹ • y)
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      ← mul_assoc] at h1
    exact h1
  set g : P × E → E := fun x => β x.1 • κ x.2 • φ x
  have hgC : ∀ q ∉ C, ∀ w, g (q, w) = 0 := fun q hq w => by simp [g, hβC q hq]
  have hg0 : ∀ x ∉ C ×ˢ closedBall (0 : E) (2 * ρ), g x = 0 := fun x hx => by
    by_cases hq : x.1 ∈ C
    · simp [g, hκ0 x.2 fun h => hx ⟨hq, h⟩]
    · exact hgC x.1 hq x.2
  have hCB : IsCompact (C ×ˢ closedBall (0 : E) (2 * ρ)) := hC.prod (isCompact_closedBall _ _)
  have hBO : C ×ˢ closedBall (0 : E) (2 * ρ) ⊆ O := fun x hx =>
    (hsmall x.2 (hball x.2 hx.2) x.1 hx.1).1
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ C ×ˢ closedBall (0 : E) (2 * ρ)
    · exact (β.contMDiff.contDiff.comp contDiff_fst).contDiffAt.smul
        ((χ.contDiff.comp (contDiff_snd.const_smul _)).contDiffAt.smul
          (hφ.contDiffAt (hO.mem_nhds (hBO hx))))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hCB.isClosed.isOpen_compl.mem_nhds hx) hg0)
  have hglip : ∀ q, LipschitzWith (1 / 2) fun w => g (q, w) := fun q =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      by_cases hq : q ∈ C
      · have h1 := PlaneIsotopy.norm_cutoff_smul_sub_le (φ := fun w => φ (q, w))
          (L := B / ρ) (M := 2 * ρ * ε) (ε := ε) (by positivity) (by positivity) hε.le hκlip
          (fun x => abs_le.2 ⟨by linarith [χ.nonneg (x := ρ⁻¹ • x)], χ.le_one⟩) hκ0 (hnorm q hq)
          (hlip q hq) x y
        rw [show (B : ℝ) / ρ * (2 * ρ * ε) + ε = 1 / 2 by rw [hε_def]; field_simp] at h1
        show ‖β q • κ x • φ (q, x) - β q • κ y • φ (q, y)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hβ q).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hβ q).2).trans (h1.trans_eq (by simp))
      · rw [hgC q hq, hgC q hq, sub_zero, norm_zero]
        positivity
  obtain ⟨θ', hθ', hl, hr⟩ := exists_inverse_add hgs (HasCompactSupport.intro hCB hg0) hglip
  have hθ : IsFibreFamily N (fun x => x.2 + g x) θ' := ⟨contDiff_snd.add hgs, hθ', hl, hr,
    fun q => by simp [g, hφ0], C, hCN, hC, fun q hq w => by simp [hgC q hq]⟩
  refine ⟨θ', _, hθ.symm, ρ / 2, half_pos hρ, fun q hq w hw => ?_⟩
  have hq' : q ∈ C := interior_subset (hKC hq)
  set v := θ' (q, w)
  have hv : v + g (q, v) = w := hr q w
  have hvρ : v ∈ closedBall (0 : E) ρ := by
    have h1 := (hglip q).dist_le_mul v 0
    rw [dist_eq_norm, dist_zero_right, show g (q, (0 : E)) = 0 by simp [g, hφ0], sub_zero] at h1
    have h2 : ‖v‖ ≤ ‖w‖ + ‖g (q, v)‖ := by
      rw [← hv]
      simpa using norm_sub_le (v + g (q, v)) (g (q, v))
    rw [mem_closedBall_zero_iff]
    push_cast at h1
    linarith [mem_ball_zero_iff.1 hw]
  have hv2 := closedBall_subset_closedBall (by linarith : ρ ≤ 2 * ρ) hvρ
  have h1 : g (q, v) = S q (f (q, v) - f (q, 0) - A q v) := by
    simp [g, hκ1 v hvρ, show β q = 1 from hβ1 hq, φ]
  refine ⟨(hBO ⟨hq', hv2⟩ : (q, v) ∈ O).1, ?_⟩
  rw [← hv, map_add, h1, hAS q hq]
  abel

end SeidelSmith
