/-
Families of complex submanifolds of a Hermitian space with lifts of linear growth.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.OrthogonalLift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tame families

A smooth map `G (b, y)`, holomorphic in `y`, describes the family of the complex submanifolds
`G (b, ·) = 0` of a Hermitian space over the open set of parameters `b` where it is a submersion
along them.  The family is tame if a motion of the parameter lifts to motions of length at most a
multiple of `1 + ‖y‖`, and if the critical points of `‖y‖` are bounded, both over compact sets.

The orthogonal lifts of motions of the parameter and the projections of `y / 2`, the Liouville
field, extend to smooth fields of linear growth on the whole space.

## Main definitions and results

* `SeidelSmith.Transport.IsTameFamily`.
* `SeidelSmith.Transport.IsTameFamily.exists_isLift`: the fields.
-/

open Function Set Filter Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The member over `b` of the family described by `G`. -/
def level (G : B × E → W) (b : B) : Set E := {y | G (b, y) = 0}

/-- The derivative of `G` along the second factor. -/
def slope (G : B × E → W) (p : B × E) : E →L[ℂ] W := fderiv ℂ (fun y => G (p.1, y)) p.2

/-- The map `G` describes, over the open set `O` of parameters, a family of complex submanifolds
to which motions of the parameter lift with linear growth, and on which the critical points of the
norm are bounded. -/
structure IsTameFamily (G : B × E → W) (O : Set B) : Prop where
  isOpen : IsOpen O
  contDiff : ContDiff ℝ ∞ G
  differentiable : ∀ b, Differentiable ℂ fun y => G (b, y)
  surjective : ∀ b ∈ O, ∀ y ∈ level G b, Surjective (slope G (b, y))
  exists_lift : ∀ K ⊆ O, IsCompact K → ∃ C, ∀ b ∈ K, ∀ y ∈ level G b, ∀ w : B, ∃ v : E,
    fderiv ℝ G (b, y) (w, v) = 0 ∧ ‖v‖ ≤ C * (1 + ‖y‖) * ‖w‖
  exists_bound : ∀ K ⊆ O, IsCompact K → ∃ R, ∀ b ∈ K, ∀ y ∈ level G b,
    (∀ v, slope G (b, y) v = 0 → ⟪y, v⟫_ℂ = 0) → ‖y‖ ≤ R

variable {G : B × E → W} {O : Set B}

/-- The derivative along the second factor is complex linear. -/
theorem fderiv_inr (hG : ContDiff ℝ ∞ G) (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) (p : B × E)
    (v : E) : fderiv ℝ G p (0, v) = slope G p v := by
  have h1 := ((hG.differentiable (by simp) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2))
  have h2 := (hd p.1 p.2).hasFDerivAt.restrictScalars ℝ
  exact DFunLike.congr_fun (h1.unique h2) v

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

/-- The derivative along the second factor is smooth. -/
theorem contDiff_slope (hG : ContDiff ℝ ∞ G) (hd : ∀ b, Differentiable ℂ fun y => G (b, y)) :
    ContDiff ℝ ∞ (slope G) := by
  let i : (E →L[ℂ] W) →ₗ[ℝ] (E →L[ℝ] W) := ContinuousLinearMap.restrictScalarsₗ ℂ E W ℝ ℝ
  have hi : Injective i := fun A A' h => ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v
  obtain ⟨π, hπ⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have h : slope G = fun p => π.toContinuousLinearMap ((fderiv ℝ G p).comp (.inr ℝ B E)) := by
    funext p
    have h1 : (fderiv ℝ G p).comp (.inr ℝ B E) = i (slope G p) :=
      ContinuousLinearMap.ext fun v => fderiv_inr hG hd p v
    rw [h1]
    exact (LinearMap.congr_fun hπ (slope G p)).symm
  rw [h]
  exact π.toContinuousLinearMap.contDiff.comp
    ((hG.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- The derivative along the second factor changes by the second derivative. -/
theorem hasDerivAt_slope (hG : ContDiff ℝ ∞ G) (hd : ∀ b, Differentiable ℂ fun y => G (b, y))
    (p : B × E) (u v : E) :
    HasDerivAt (fun t : ℝ => slope G (p + t • (0, u)) v)
      (fderiv ℝ (fderiv ℝ G) p (0, u) (0, v)) 0 := by
  have h1 : HasFDerivAt (fun q => fderiv ℝ G q (0, v))
      ((ContinuousLinearMap.apply ℝ W ((0 : B), v)).comp (fderiv ℝ (fderiv ℝ G) p)) p :=
    (ContinuousLinearMap.apply ℝ W ((0 : B), v)).hasFDerivAt.comp p
      (((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt)
  have hq : HasDerivAt (fun t : ℝ => p + t • ((0 : B), u)) (0, u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, u) : B × E)).const_add p
  have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 hq (by simp)
  simpa [Function.comp_def, fderiv_inr hG hd] using h2

/-- **Fields orthogonal to the fibres are symmetric along them.** -/
theorem inner_fderiv_comm (hG : ContDiff ℝ ∞ G) (hd : ∀ b, Differentiable ℂ fun y => G (b, y))
    {N : Set (B × E)} (hN : IsOpen N) {p : B × E} (hp : p ∈ N) (hsurj : Surjective (slope G p))
    {X : B × E → E} (hX : DifferentiableAt ℝ X p)
    (ho : ∀ q ∈ N, ∀ v, slope G q v = 0 → ⟪X q, v⟫_ℂ = 0) {u v : E} (hu : slope G p u = 0)
    (hv : slope G p v = 0) :
    ⟪fderiv ℝ X p (0, u), v⟫_ℂ = ⟪fderiv ℝ X p (0, v), u⟫_ℂ := by
  have hA := contDiff_slope hG hd
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  -- both sides are given by the second derivative of `G`
  have key : ∀ u v : E, slope G p u = 0 → slope G p v = 0 → ⟪fderiv ℝ X p (0, u), v⟫_ℂ =
      ⟪X p, orthLift (slope G p) (fderiv ℝ (fderiv ℝ G) p (0, u) (0, v))⟫_ℂ := by
    intro u v hu hv
    let q : ℝ → B × E := fun t => p + t • (0, u)
    have hq0 : q 0 = p := by simp [q]
    have hq : HasDerivAt q (0, u) 0 := by
      simpa [q] using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, u) : B × E)).const_add p
    have hX' : HasDerivAt (fun t => X (q t)) (fderiv ℝ X p (0, u)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (f := q) 0 ?_ hq
      rw [hq0]
      exact hX.hasFDerivAt
    have hL : ∃ L', HasDerivAt (fun t => orthLift (slope G (q t))) L' 0 := by
      have h1 : DifferentiableAt ℝ (fun q => orthLift (slope G q)) (q 0) := by
        rw [hq0]
        exact ((contDiffAt_orthLift hsurj).comp p hA.contDiffAt).differentiableAt (by simp)
      exact ⟨_, h1.hasFDerivAt.comp_hasDerivAt (f := q) 0 hq⟩
    obtain ⟨L', hL'⟩ := hL
    have hv' : HasDerivAt (fun t => v - orthLift (slope G (q t)) (slope G (q t) v))
        (-orthLift (slope G p) (fderiv ℝ (fderiv ℝ G) p (0, u) (0, v))) 0 := by
      have h1 := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := W) (F := E)).hasFDerivAt
        (orthLift (slope G (q 0)), slope G (q 0) v)).restrictScalars ℝ
      have h2 := (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
        (HasDerivAt.prodMk hL' (hasDerivAt_slope hG hd p u v)) rfl).const_sub v
      refine h2.congr_deriv ?_
      rw [hq0]
      simp [hv]
    have h0 := HasDerivAt.inner ℂ hX' hv'
    have hev : (fun t => ⟪X (q t), v - orthLift (slope G (q t)) (slope G (q t) v)⟫_ℂ)
        =ᶠ[𝓝 0] fun _ => 0 := by
      have hqc : ContinuousAt q 0 := hq.continuousAt
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ N := hqc.eventually (by rw [hq0]; exact hN.mem_nhds hp)
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), Surjective (slope G (q t)) :=
        hqc.eventually (by
          rw [hq0]
          exact hA.continuous.continuousAt.eventually
            ((isOpen_setOf_surjective E W).mem_nhds hsurj))
      filter_upwards [h1, h2] with t ht ht'
      exact ho _ ht _ (by rw [map_sub, apply_orthLift ht', sub_self])
    have h4 := h0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev)
    rw [hq0, hv, map_zero, sub_zero, inner_neg_right, neg_add_eq_zero] at h4
    exact h4.symm
  have hs : IsSymmSndFDerivAt ℝ G p := hG.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [key u v hu hv, key v u hv hu, hs (0, u) (0, v)]

/-- The value of a complex linear map is smooth over the reals in both arguments. -/
theorem contDiff_apply_complex {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    ContDiff ℝ ∞ fun p : (X →L[ℂ] Y) × X => p.1 p.2 :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ

/-- A smooth function that is one near a closed set and zero near the complement of an open set
around it. -/
theorem exists_closed_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Z N : Set V} (hZ : IsClosed Z) (hN : IsOpen N) (hZN : Z ⊆ N) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∉ N, χ =ᶠ[𝓝 x] 0) ∧
      ∃ M, IsOpen M ∧ Z ⊆ M ∧ M ⊆ N ∧ ∀ x ∈ M, χ x = 1 := by
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V) (n := ⊤)
    hN.isClosed_compl hZ (disjoint_compl_left_iff_subset.2 hZN)
  obtain ⟨M, hM, hZM, hM1⟩ := mem_nhdsSet_iff_exists.1 h1
  exact ⟨f, f.contMDiff.contDiff, hf, fun x hx => h0.filter_mono (nhds_le_nhdsSet hx), M ∩ N,
    hM.inter hN, subset_inter hZM hZN, inter_subset_right, fun x hx => hM1 hx.1⟩

/-- A smooth function that vanishes near the complement of an open set cuts off functions that are
smooth there. -/
theorem contDiff_cutoff_smul {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) {N : Set V}
    (h0 : ∀ x ∉ N, χ =ᶠ[𝓝 x] 0) {f : V → F} (hf : ∀ x ∈ N, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ fun x => χ x • f x := contDiff_iff_contDiffAt.2 fun x => by
  by_cases hx : x ∈ N
  · exact hχ.contDiffAt.smul (hf x hx)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [h0 x hx] with y hy
    simp [hy]

/-- Near the family, on the open set `N`, the field `Λ` is the orthogonal lift of motions of the
parameter and `Z` is the projection of half the position to the fibres. -/
structure IsLift (G : B × E → W) (N : Set (B × E)) (Λ : B × E → B →L[ℝ] E) (Z : B × E → E) :
    Prop where
  isOpen : IsOpen N
  contDiff_lift : ContDiff ℝ ∞ Λ
  contDiff_radial : ContDiff ℝ ∞ Z
  surjective : ∀ p ∈ N, Surjective (slope G p)
  fderiv_lift : ∀ p ∈ N, ∀ w, fderiv ℝ G p (w, Λ p w) = 0
  slope_radial : ∀ p ∈ N, slope G p (Z p) = 0
  inner_lift : ∀ p ∈ N, ∀ v, slope G p v = 0 → ∀ w, ⟪Λ p w, v⟫_ℂ = 0
  inner_radial : ∀ p ∈ N, ∀ v, slope G p v = 0 → ⟪Z p - ((1 / 2 : ℝ) : ℂ) • p.2, v⟫_ℂ = 0

/-- **The fields of a tame family.**  Over a compact set of parameters there are smooth fields of
linear growth on the whole space which near the family are the orthogonal lifts of motions of the
parameter and the projection of half the position to the fibres. -/
theorem IsTameFamily.exists_isLift [FiniteDimensional ℝ B] (h : IsTameFamily G O) {K : Set B}
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (Λ : B × E → B →L[ℝ] E) (Z : B × E → E) (N : Set (B × E)) (C : ℝ), IsLift G N Λ Z ∧ 0 ≤ C ∧
      (∀ p, ‖Λ p‖ ≤ C * (1 + ‖p.2‖)) ∧ (∀ p, ‖Z p‖ ≤ ‖p.2‖) ∧
      ∀ b ∈ K, ∀ y ∈ level G b, (b, y) ∈ N := by
  have hA := contDiff_slope h.contDiff h.differentiable
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := h.contDiff.fderiv_right (by simp)
  let Λ₀ : B × E → B →L[ℝ] E := fun p => -((ContinuousLinearMap.restrictScalarsL ℂ W E ℝ ℝ
    (orthLift (slope G p))).comp ((fderiv ℝ G p).comp (.inl ℝ B E)))
  let Z₀ : B × E → E := fun p =>
    ((1 / 2 : ℝ) : ℂ) • (p.2 - orthLift (slope G p) (slope G p p.2))
  have hΛ₀w : ∀ p w, Λ₀ p w = -orthLift (slope G p) (fderiv ℝ G p (w, 0)) := fun _ _ => rfl
  have hΛ₀ : ∀ p, Surjective (slope G p) → ContDiffAt ℝ ∞ Λ₀ p := fun p hp =>
    (((ContinuousLinearMap.restrictScalarsL ℂ W E ℝ ℝ).contDiff.contDiffAt.comp p
      ((contDiffAt_orthLift hp).comp p hA.contDiffAt)).clm_comp
        (hdG.contDiffAt.clm_comp contDiffAt_const)).neg
  have hZ₀ : ∀ p, Surjective (slope G p) → ContDiffAt ℝ ∞ Z₀ p := fun p hp =>
    contDiffAt_const.smul (contDiffAt_snd.sub (contDiff_apply_complex.contDiffAt.comp p
      (((contDiffAt_orthLift hp).comp p hA.contDiffAt).prodMk
        (contDiff_apply_complex.contDiffAt.comp p (hA.contDiffAt.prodMk contDiffAt_snd)))))
  have hsplit : ∀ p w v, fderiv ℝ G p (w, v) = fderiv ℝ G p (w, 0) + slope G p v := fun p w v => by
    rw [← fderiv_inr h.contDiff h.differentiable, ← map_add]
    simp
  obtain ⟨C, hC⟩ := h.exists_lift K hKO hK
  let N₀ : Set (B × E) := {p | Surjective (slope G p) ∧ ‖Λ₀ p‖ < (|C| + 1) * (1 + ‖p.2‖)}
  have hN₀ : IsOpen N₀ := isOpen_iff_mem_nhds.2 fun p hp => by
    have h1 : ∀ᶠ q in 𝓝 p, Surjective (slope G q) :=
      hA.continuous.continuousAt.eventually ((isOpen_setOf_surjective E W).mem_nhds hp.1)
    have h2 : ∀ᶠ q in 𝓝 p, ‖Λ₀ q‖ < (|C| + 1) * (1 + ‖q.2‖) :=
      (hΛ₀ p hp.1).continuousAt.norm.eventually_lt (by fun_prop) hp.2
    filter_upwards [h1, h2] with q hq hq'
    exact ⟨hq, hq'⟩
  let Z' : Set (B × E) := {p | p.1 ∈ K ∧ G p = 0}
  have hZ' : IsClosed Z' := (hK.isClosed.preimage continuous_fst).inter
    (isClosed_eq h.contDiff.continuous continuous_const)
  have hZN : Z' ⊆ N₀ := fun p hp => by
    have hs : Surjective (slope G p) := h.surjective p.1 (hKO hp.1) p.2 hp.2
    refine ⟨hs, lt_of_le_of_lt (b := |C| * (1 + ‖p.2‖)) ?_ (by nlinarith [norm_nonneg p.2])⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    obtain ⟨v, hv, hv'⟩ := hC p.1 hp.1 p.2 hp.2 w
    have h1 : Λ₀ p w = orthLift (slope G p) (slope G p v) := by
      have h2 : slope G p v = -fderiv ℝ G p (w, 0) :=
        (neg_eq_of_add_eq_zero_right ((hsplit p w v).symm.trans hv)).symm
      rw [h2, map_neg, hΛ₀w]
    rw [h1]
    refine (norm_orthLift_le hs v).trans (hv'.trans ?_)
    have h3 : 0 ≤ (1 + ‖p.2‖) * ‖w‖ := by positivity
    nlinarith [le_abs_self C]
  obtain ⟨χ, hχ, hχr, hχ0, N, hN, hZ'N, hNN₀, hχ1⟩ := exists_closed_cutoff hZ' hN₀ hZN
  have h1 : ∀ p ∈ N, χ p • Λ₀ p = Λ₀ p ∧ χ p • Z₀ p = Z₀ p := fun p hp => by simp [hχ1 p hp]
  have hχn : ∀ p, ‖χ p‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχr p).1]
    exact (hχr p).2
  refine ⟨fun p => χ p • Λ₀ p, fun p => χ p • Z₀ p, N, |C| + 1,
    ⟨hN, contDiff_cutoff_smul hχ hχ0 fun p hp => hΛ₀ p hp.1,
      contDiff_cutoff_smul hχ hχ0 fun p hp => hZ₀ p hp.1, fun p hp => (hNN₀ hp).1,
      fun p hp w => ?_, fun p hp => ?_, fun p hp v hv w => ?_, fun p hp v hv => ?_⟩,
    by positivity, fun p => ?_, fun p => ?_, fun b hb y hy => hZ'N ⟨hb, hy⟩⟩
  · rw [(h1 p hp).1, hsplit, hΛ₀w, map_neg, apply_orthLift (hNN₀ hp).1, add_neg_cancel]
  · simp only [(h1 p hp).2, Z₀, map_smul, map_sub, apply_orthLift (hNN₀ hp).1, sub_self, smul_zero]
  · rw [(h1 p hp).1, hΛ₀w, inner_neg_left, inner_orthLift _ _ hv, neg_zero]
  · have h2 : Z₀ p - ((1 / 2 : ℝ) : ℂ) • p.2 =
        -(((1 / 2 : ℝ) : ℂ) • orthLift (slope G p) (slope G p p.2)) := by
      simp only [Z₀, smul_sub]
      abel
    rw [(h1 p hp).2, h2, inner_neg_left, inner_smul_left, inner_orthLift _ _ hv, mul_zero, neg_zero]
  · rw [norm_smul]
    by_cases hp : p ∈ N₀
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hχn p)).trans hp.2.le
    · rw [(hχ0 p hp).self_of_nhds]
      simp only [Pi.zero_apply, norm_zero, zero_mul]
      positivity
  · rw [norm_smul]
    by_cases hp : p ∈ N₀
    · refine (mul_le_of_le_one_left (norm_nonneg _) (hχn p)).trans ?_
      rw [norm_smul]
      have h2 := norm_sub_le p.2 (orthLift (slope G p) (slope G p p.2))
      have h3 := norm_orthLift_le hp.1 p.2
      have h4 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
        rw [Complex.norm_real]
        norm_num
      rw [h4]
      linarith
    · rw [(hχ0 p hp).self_of_nhds]
      simp

end SeidelSmith.Transport
