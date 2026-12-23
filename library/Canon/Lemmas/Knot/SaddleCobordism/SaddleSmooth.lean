/-
The squeezed saddle with the outside of a link is a smooth surface in the slab.
-/
import Canon.Lemmas.Knot.SaddleCobordism.SaddleModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Smoothness of the squeezed saddle

## Main results

* `Knot.isSlabSurface_saddle`: for a link that meets the unit ball in the squeezed picture `2` and
  crosses the sphere transversally, the squeezed saddle from the picture `2` with the product of
  the part of the link outside the ball is a smooth surface in the slab.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The squeezed saddle from the picture `2` together with the product of the part of the set
`C` outside the ball. -/
def squeezedSaddle (C : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  Prod.map saddleSqueeze id '' saddlePicture 2 ∪ (C \ closedBall 0 1) ×ˢ Icc (0 : ℝ) 1

variable {C : Set (EuclideanSpace ℝ (Fin 3))}

/-- The squeezed saddle lies in the slab, and over the ball it is the squeezed model. -/
theorem squeezedSaddle_subset : squeezedSaddle C ⊆ univ ×ˢ Icc (0 : ℝ) 1 := by
  rintro p (⟨q, hq, rfl⟩ | hp)
  · exact mk_mem_prod (mem_univ _) (saddlePicture_two_subset hq).2
  · exact mk_mem_prod (mem_univ _) hp.2

/-- The points of the squeezed saddle: of the graph, on the four segments, or outside. -/
theorem mem_squeezedSaddle {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} : (x, t) ∈ squeezedSaddle C ↔
    (∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ¬(|a| = 1 ∧ |b| = 1) ∧
        x = saddleSqueeze (twistedRectangle a b) ∧ t = saddleHeight a b) ∨
      ((∃ sa sb : ℝ, sa ^ 2 = 1 ∧ sb ^ 2 = 1 ∧ x = twistedRectangle sa sb) ∧ t ∈ Icc (0 : ℝ) 1) ∨
      (x ∈ C ∧ 1 < ‖x‖ ∧ t ∈ Icc (0 : ℝ) 1) := by
  constructor
  · rintro (⟨⟨y, t'⟩, hy, e⟩ | ⟨⟨hx, hB⟩, ht⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [saddlePicture_two_eq] at hy
      rcases hy with ⟨a, b, ha, hb, hc, e'⟩ | ⟨⟨k, rfl⟩, ht⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact Or.inl ⟨a, b, ha, hb, hc, rfl, rfl⟩
      · obtain ⟨sa, sb, hsa, hsb, e'⟩ := exists_sign_tetraVertex k
        refine Or.inr (Or.inl ⟨⟨sa, sb, hsa, hsb, ?_⟩, ht⟩)
        rw [← e', saddleSqueeze_of_one_le_norm]
        refine le_of_eq ?_
        rw [eq_comm, e', ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
          norm_sq_twistedRectangle, hsa, hsb]
        norm_num
    · rw [mem_closedBall_zero_iff, not_le] at hB
      exact Or.inr (Or.inr ⟨hx, hB, ht⟩)
  · rintro (⟨a, b, ha, hb, hc, rfl, rfl⟩ | ⟨⟨sa, sb, hsa, hsb, rfl⟩, ht⟩ | ⟨hx, hB, ht⟩)
    · exact Or.inl ⟨(_, _), by rw [saddlePicture_two_eq]; exact Or.inl ⟨a, b, ha, hb, hc, rfl⟩, rfl⟩
    · refine Or.inl ⟨(twistedRectangle sa sb, t), ?_, Prod.ext ?_ rfl⟩
      · rw [saddlePicture_two_eq]
        refine Or.inr ⟨?_, ht⟩
        rcases sq_eq_one_iff.1 hsa with rfl | rfl <;> rcases sq_eq_one_iff.1 hsb with rfl | rfl
        · exact ⟨0, by simp [tetraVertex, twistedRectangle]⟩
        · exact ⟨1, by simp [tetraVertex, twistedRectangle]⟩
        · exact ⟨3, by simp [tetraVertex, twistedRectangle]⟩
        · exact ⟨2, by simp [tetraVertex, twistedRectangle]⟩
      · refine saddleSqueeze_of_one_le_norm (le_of_eq ?_)
        rw [eq_comm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
          norm_sq_twistedRectangle, hsa, hsb]
        norm_num
    · exact Or.inr (mk_mem_prod ⟨hx, by rwa [mem_closedBall_zero_iff, not_le]⟩ ht)

/-- The corners are unit vectors. -/
theorem norm_twistedRectangle_corner {sa sb : ℝ} (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) :
    ‖twistedRectangle sa sb‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_sq_twistedRectangle, hsa, hsb]
  norm_num

/-! ### The graph -/

/-- Where `a² + b² < 2` the rectangle lies in the open ball. -/
theorem norm_twistedRectangle_lt_one {a b : ℝ} (h : a ^ 2 + b ^ 2 < 2) :
    ‖twistedRectangle a b‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_twistedRectangle]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < 2),
    sq_nonneg a, sq_nonneg b]

/-- Over the rectangle without its corners the squeezed saddle is parametrised by the parameters
of the rectangle. -/
theorem exists_graphChart {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : ¬(|a| = 1 ∧ |b| = 1)) :
    ∃ (W : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsOpen W ∧ (saddleSqueeze (twistedRectangle a b), saddleHeight a b) ∈ ψ '' W ∧ InjOn ψ W ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ ψ W ∧
        (∀ q ∈ W, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ψ q)) ∧
        (∀ q ∈ W, (ψ q).2 = 0 ∨ (ψ q).2 = 1 → fderiv ℝ (fun q => (ψ q).2) q ≠ 0) ∧
        ∀ W' ⊆ W, IsOpen W' →
          ∃ U, IsOpen U ∧ ψ '' W' ∩ univ ×ˢ Icc (0 : ℝ) 1 = squeezedSaddle C ∩ U := by
  set W : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 2} with hW
  set f : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun q => saddleSqueezeFactor (twistedRectangle q.1 q.2) •
    twistedRectangle q.1 q.2 with hf
  set g : ℝ × ℝ → ℝ := fun q => saddleHeight q.1 q.2 with hg
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hfeq : ∀ q : ℝ × ℝ, f q = saddleSqueeze (twistedRectangle q.1 q.2) := fun q =>
    (saddleSqueeze_eq_smul _).symm
  have hden : ∀ q ∈ W, 0 < 2 - q.1 ^ 2 - q.2 ^ 2 := fun q hq => by
    have hq' : q.1 ^ 2 + q.2 ^ 2 < 2 := hq
    linarith
  have hν : ∀ q ∈ W,
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => saddleSqueezeFactor (twistedRectangle q.1 q.2)) q := fun q hq =>
    ContDiffAt.comp (g := saddleSqueezeFactor) q (contDiffAt_saddleSqueezeFactor (norm_twistedRectangle_lt_one hq))
      contDiff_twistedRectangle.contDiffAt
  have hfs : ∀ q ∈ W, ContDiffAt ℝ ∞ f q := fun q hq =>
    (hν q hq).smul contDiff_twistedRectangle.contDiffAt
  have hgs : ∀ q ∈ W, ContDiffAt ℝ ∞ g q := fun q hq => by
    refine ContDiffAt.div (by fun_prop) (by fun_prop) ?_
    linarith [hden q hq]
  have hid : ∀ q ∈ W, (fun q : ℝ × ℝ => g q * (2 - q.1 ^ 2 - q.2 ^ 2)) =ᶠ[𝓝 q]
      fun q => 1 - q.1 ^ 2 := fun q hq => by
    filter_upwards [hWo.mem_nhds hq] with p hp
    exact saddleHeight_mul (hden p hp).ne'
  -- the equation satisfied by the differential of the height
  have hdg : ∀ q ∈ W, ∀ v : ℝ × ℝ, fderiv ℝ g q v * (2 - q.1 ^ 2 - q.2 ^ 2) -
      2 * g q * (q.1 * v.1 + q.2 * v.2) = -(2 * q.1 * v.1) := fun q hq v => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2) ((2 * q.1 ^ 1) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ 2) ((2 * q.2 ^ 1) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
    have hl := ((hgs q hq).differentiableAt (by simp)).hasFDerivAt.fun_mul
      ((h1.const_sub 2).fun_sub h2)
    have e := (hl.congr_of_eventuallyEq (hid q hq).symm).unique (h1.const_sub 1)
    have e' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) e
    simp only [add_apply, smul_apply, sub_apply, neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, pow_one] at e'
    linarith
  have hsub : ∀ q ∈ W, g q ∈ Icc (0 : ℝ) 1 → |q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ ¬(|q.1| = 1 ∧ |q.2| = 1) := by
    intro q hq hh
    have e := saddleHeight_mul (hden q hq).ne'
    refine ⟨(sq_le_one_iff_abs_le_one _).1 ?_, (sq_le_one_iff_abs_le_one _).1 ?_, ?_⟩
    · nlinarith [mul_nonneg hh.1 (hden q hq).le]
    · nlinarith [mul_le_mul_of_nonneg_right hh.2 (hden q hq).le]
    · rintro ⟨e1, e2⟩
      have e1' : q.1 ^ 2 = 1 := by rw [← sq_abs, e1, one_pow]
      have e2' : q.2 ^ 2 = 1 := by rw [← sq_abs, e2, one_pow]
      linarith [hden q hq]
  refine ⟨W, fun q => (f q, g q), hWo, ⟨(a, b), ?_, Prod.ext (hfeq (a, b)) rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := rectWidth_pos ha hb hc
    show a ^ 2 + b ^ 2 < 2
    linarith
  · intro p hp q hq e
    have e1 : f p = f q := congrArg Prod.fst e
    rw [hfeq, hfeq] at e1
    obtain ⟨h1, h2⟩ := twistedRectangle_inj (saddleSqueeze.injective e1)
    exact Prod.ext h1 h2
  · exact (ContMDiffOn.prodMk (contMDiffOn_iff_contDiffOn.2 fun q hq => (hfs q hq).contDiffWithinAt)
      (contMDiffOn_iff_contDiffOn.2 fun q hq => (hgs q hq).contDiffWithinAt))
  · intro q hq
    refine injective_mfderiv_prod_of_fderiv ((hfs q hq).differentiableAt (by simp))
      ((hgs q hq).differentiableAt (by simp)) fun v hv hv' => ?_
    set μ := saddleSqueezeFactor (twistedRectangle q.1 q.2) with hμ
    set dμ := fderiv ℝ (fun q : ℝ × ℝ => saddleSqueezeFactor (twistedRectangle q.1 q.2)) q v with hdμ
    have hμ0 : 0 < μ := saddleSqueezeFactor_pos _
    have hν' := ((hν q hq).differentiableAt (by simp)).hasFDerivAt
    have comp : ∀ (k : Fin 3) (c : ℝ × ℝ → ℝ) (c' : ℝ × ℝ →L[ℝ] ℝ),
        (∀ p : ℝ × ℝ, twistedRectangle p.1 p.2 k = (√3)⁻¹ * c p) → HasFDerivAt c c' q →
        dμ * c q + μ * c' v = 0 := by
      intro k c c' hk hc'
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q
        ((hfs q hq).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun p => f p k) _ q := h1
      have h3 := (hν'.fun_mul hc').const_mul (√3)⁻¹
      have heq : (fun p => f p k) = fun p : ℝ × ℝ =>
          (√3)⁻¹ * (saddleSqueezeFactor (twistedRectangle p.1 p.2) * c p) := by
        funext p
        simp only [hf, PiLp.smul_apply, smul_eq_mul, hk p]
        ring
      rw [heq] at h2
      have e := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h2.unique h3)
      have hz : fderiv ℝ f q v = 0 := hv
      simp only [ContinuousLinearMap.comp_apply, hz, map_zero, smul_apply, add_apply,
        smul_eq_mul] at e
      have h3' : (√3)⁻¹ ≠ (0 : ℝ) := by positivity
      have := (mul_eq_zero.1 e.symm).resolve_left h3'
      rw [hμ, hdμ]
      linarith
    have e0 : dμ * q.1 + μ * v.1 = 0 :=
      comp 0 _ _ (fun p => (twistedRectangle_coords p.1 p.2).1) hasFDerivAt_fst
    have e2 : dμ * q.2 + μ * v.2 = 0 :=
      comp 2 _ _ (fun p => (twistedRectangle_coords p.1 p.2).2.2) hasFDerivAt_snd
    have e1 : dμ * (q.1 * q.2) + μ * (q.1 * v.2 + q.2 * v.1) = 0 := by
      have := comp 1 _ _ (fun p => (twistedRectangle_coords p.1 p.2).2.1)
        ((hasFDerivAt_fst (p := q)).fun_mul hasFDerivAt_snd)
      simpa using this
    have hab : dμ * (q.1 * q.2) = 0 := by linear_combination q.2 * e0 + q.1 * e2 - e1
    have hhv : g q * (q.1 * v.1 + q.2 * v.2) = q.1 * v.1 := by
      have := hdg q hq v
      rw [show fderiv ℝ g q v = 0 from hv', zero_mul] at this
      linarith
    have hid' : g q * (2 - q.1 ^ 2 - q.2 ^ 2) = 1 - q.1 ^ 2 := saddleHeight_mul (hden q hq).ne'
    have hv12 : v.1 = 0 ∧ v.2 = 0 := by
      rcases mul_eq_zero.1 hab with h | h
      · rw [h, zero_mul, zero_add] at e0 e2
        exact ⟨(mul_eq_zero.1 e0).resolve_left hμ0.ne', (mul_eq_zero.1 e2).resolve_left hμ0.ne'⟩
      · have hq2 : q.1 ^ 2 + q.2 ^ 2 < 2 := hq
        rcases mul_eq_zero.1 h with h | h
        · rw [h] at e0 hhv hid' hq2
          have hva : v.1 = 0 := by
            have : μ * v.1 = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left hμ0.ne'
          refine ⟨hva, ?_⟩
          rcases eq_or_ne q.2 0 with hb0 | hb0
          · rw [hb0, mul_zero, zero_add] at e2
            exact (mul_eq_zero.1 e2).resolve_left hμ0.ne'
          · have hg0 : g q ≠ 0 := by
              intro h0
              rw [h0] at hid'
              norm_num at hid'
            have : g q * (q.2 * v.2) = 0 := by simpa using hhv
            exact ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hg0)).resolve_left hb0)
        · rw [h] at e2 hhv hid' hq2
          have hvb : v.2 = 0 := by
            have : μ * v.2 = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left hμ0.ne'
          refine ⟨?_, hvb⟩
          rcases eq_or_ne q.1 0 with ha0 | ha0
          · rw [ha0, mul_zero, zero_add] at e0
            exact (mul_eq_zero.1 e0).resolve_left hμ0.ne'
          · have hg1 : g q - 1 ≠ 0 := by
              intro h1
              rw [sub_eq_zero] at h1
              rw [h1] at hid'
              norm_num at hid'
            have : (g q - 1) * (q.1 * v.1) = 0 := by
              rw [zero_mul, add_zero] at hhv
              linarith
            exact ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hg1)).resolve_left ha0)
    exact Prod.ext hv12.1 hv12.2
  · intro q hq hh
    show fderiv ℝ g q ≠ 0
    intro h0
    have hid' : g q * (2 - q.1 ^ 2 - q.2 ^ 2) = 1 - q.1 ^ 2 := saddleHeight_mul (hden q hq).ne'
    have k1 := hdg q hq (1, 0)
    have k2 := hdg q hq (0, 1)
    simp only [h0, zero_apply, mul_zero, mul_one, add_zero, zero_add, zero_mul, zero_sub] at k1 k2
    have hh' : g q = 0 ∨ g q = 1 := hh
    rcases hh' with h | h <;> rw [h] at k1 k2 hid'
    · have ha' : q.1 = 0 := by linarith
      rw [ha'] at hid'
      norm_num at hid'
    · have hb' : q.2 = 0 := by linarith
      rw [hb'] at hid'
      norm_num at hid'
  · refine exists_isOpen_image_inter_slab ?_ ?_
    · rintro _ ⟨⟨q, hq, rfl⟩, -, hh⟩
      obtain ⟨h1, h2, h3⟩ := hsub q hq hh
      exact mem_squeezedSaddle.2 (Or.inl ⟨q.1, q.2, h1, h2, h3, hfeq q, rfl⟩)
    · intro q hq hh V hV
      set π : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ × ℝ := fun p =>
        (√3 * saddleSqueeze.symm p.1 0, √3 * saddleSqueeze.symm p.1 2) with hπ
      have hs3 : √3 * (√3)⁻¹ = (1 : ℝ) := mul_inv_cancel₀ (by positivity)
      have hπc : Continuous π := by fun_prop
      have hπeq : ∀ (a b t : ℝ), π (saddleSqueeze (twistedRectangle a b), t) = (a, b) := by
        intro a b t
        obtain ⟨c0, -, c2⟩ := twistedRectangle_coords a b
        simp only [hπ, Homeomorph.symm_apply_apply, c0, c2, ← mul_assoc, hs3, one_mul]
      refine ⟨{p | ‖p.1‖ < 1} ∩ π ⁻¹' interior V,
        (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_interior.preimage hπc),
        ⟨?_, ?_⟩, ?_⟩
      · show ‖f q‖ < 1
        rw [hfeq]
        exact norm_saddleSqueeze_lt_one (norm_twistedRectangle_lt_one hq)
      · show π (f q, g q) ∈ interior V
        rw [hfeq, hπeq]
        exact mem_interior_iff_mem_nhds.2 hV
      · rintro ⟨x, t⟩ ⟨hp, hx, hpV⟩
        rcases mem_squeezedSaddle.1 hp with
          ⟨a', b', -, -, -, rfl, rfl⟩ | ⟨⟨sa, sb, hsa, hsb, rfl⟩, -⟩ | ⟨-, h1, -⟩
        · rw [mem_preimage, hπeq] at hpV
          exact ⟨⟨(a', b'), interior_subset hpV, Prod.ext (hfeq (a', b')) rfl⟩,
            squeezedSaddle_subset hp⟩
        · have hx' : ‖twistedRectangle sa sb‖ < 1 := hx
          rw [norm_twistedRectangle_corner hsa hsb] at hx'
          exact absurd hx' (lt_irrefl 1)
        · exact absurd (hx : ‖x‖ < 1) (not_lt.2 h1.le)

/-! ### The segments over the corners -/

variable {m : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- Near the segment over a corner the squeezed saddle is parametrised by the parameter of the
link and the height. -/
private theorem exists_cornerChart (hK : K.carrier ∩ closedBall 0 1 = ballSqueeze '' tetraEdgePair)
    (hd : ∀ i s, ‖K i s‖ = 1 → deriv (fun u => ‖K i u‖) s ≠ 0) {sa sb : ℝ} (hsa : sa ^ 2 = 1)
    (hsb : sb ^ 2 = 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ (W : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsOpen W ∧ (twistedRectangle sa sb, t₀) ∈ ψ '' W ∧ InjOn ψ W ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ ψ W ∧
        (∀ q ∈ W, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ψ q)) ∧
        (∀ q ∈ W, (ψ q).2 = 0 ∨ (ψ q).2 = 1 → fderiv ℝ (fun q => (ψ q).2) q ≠ 0) ∧
        ∀ W' ⊆ W, IsOpen W' →
          ∃ U, IsOpen U ∧ ψ '' W' ∩ univ ×ˢ Icc (0 : ℝ) 1 = squeezedSaddle K.carrier ∩ U := by
  have hvn : ‖twistedRectangle sa sb‖ = 1 := norm_twistedRectangle_corner hsa hsb
  obtain ⟨c0, -, c2⟩ := twistedRectangle_coords sa sb
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  -- the corner on the link
  have hvK : twistedRectangle sa sb ∈ K.carrier := by
    have : twistedRectangle sa sb ∈ ballSqueeze '' tetraEdgePair := by
      refine ⟨_, ?_, ballSqueeze_of_one_le_norm hvn.ge⟩
      rcases sq_eq_one_iff.1 hsa with rfl | rfl <;> rcases sq_eq_one_iff.1 hsb with rfl | rfl
      · exact Or.inl (by simpa [twistedRectangle, tetraVertex] using
          left_mem_segment ℝ (tetraVertex 0) (tetraVertex 1))
      · exact Or.inl (by simpa [twistedRectangle, tetraVertex] using
          right_mem_segment ℝ (tetraVertex 0) (tetraVertex 1))
      · exact Or.inr (by simpa [twistedRectangle, tetraVertex] using
          right_mem_segment ℝ (tetraVertex 2) (tetraVertex 3))
      · exact Or.inr (by simpa [twistedRectangle, tetraVertex] using
          left_mem_segment ℝ (tetraVertex 2) (tetraVertex 3))
    rw [← hK] at this
    exact this.1
  obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 hvK
  have hKc : Continuous (K i) := (K.contDiff i).continuous
  set ρ : ℝ → ℝ := fun s => ‖K i s‖ with hρ
  have hρs : ∀ s, K i s ≠ 0 → ContDiffAt ℝ ∞ ρ s := fun s hs => (K.contDiff i).contDiffAt.norm ℝ hs
  have hρ0 : ρ s₀ = 1 := by rw [hρ]; exact (congrArg norm hs₀).trans hvn
  have hK0 : K i s₀ ≠ 0 := fun h => by
    rw [hρ] at hρ0
    simp [h] at hρ0
  have hd0 : deriv ρ s₀ ≠ 0 := hd i s₀ hρ0
  have hne : IsOpen {s | K i s ≠ 0} := isOpen_compl_singleton.preimage hKc
  have hdc : ContinuousAt (deriv ρ) s₀ :=
    (ContDiffOn.continuousOn_deriv_of_isOpen (n := ∞)
      (fun s hs => (hρs s hs).contDiffWithinAt) hne (by simp)).continuousAt (hne.mem_nhds hK0)
  have hcoord : ∀ k : Fin 3, ContinuousAt (fun s => K i s k) s₀ := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hKc).continuousAt
  have hnear : ∀ᶠ s in 𝓝 s₀, K i s ≠ 0 ∧ deriv ρ s ≠ 0 ∧ ρ s ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
      0 < sa * K i s 0 ∧ 0 < sb * K i s 2 := by
    filter_upwards [hne.mem_nhds hK0, hdc.eventually_ne hd0,
      hKc.norm.continuousAt.eventually (Ioo_mem_nhds (a := (3 / 4 : ℝ)) (b := 5 / 4)
        (by show _ < _; simp only [show ‖K i s₀‖ = 1 from hρ0]; norm_num)
        (by show _ < _; simp only [show ‖K i s₀‖ = 1 from hρ0]; norm_num)),
      (continuousAt_const.mul (hcoord 0)).eventually (lt_mem_nhds (a := (0 : ℝ))
        (b := sa * K i s₀ 0) (by
          rw [hs₀, c0, ← mul_assoc, mul_comm sa, mul_assoc, ← pow_two, hsa, mul_one]; exact h3)),
      (continuousAt_const.mul (hcoord 2)).eventually (lt_mem_nhds (a := (0 : ℝ))
        (b := sb * K i s₀ 2) (by
          rw [hs₀, c2, ← mul_assoc, mul_comm sb, mul_assoc, ← pow_two, hsb, mul_one]; exact h3))]
      with s h1 h2 h3' h4 h5 using ⟨h1, h2, h3', h4, h5⟩
  obtain ⟨ε, hε, hεJ⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  rw [Real.ball_eq_Ioo] at hεJ
  set J := Ioo (s₀ - ε) (s₀ + ε) with hJ
  have hinjρ : InjOn ρ J := by
    have key : ∀ s ∈ J, ∀ s' ∈ J, s < s' → ρ s ≠ ρ s' := by
      intro s hs s' hs' hlt e
      have hsub : Icc s s' ⊆ J := fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt hs'.2⟩
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt hKc.norm.continuousOn e
      exact (hεJ c (hsub (Ioo_subset_Icc_self hc))).2.1 hc0
    intro s hs s' hs' e
    rcases lt_trichotomy s s' with h | h | h
    · exact absurd e (key s hs s' hs' h)
    · exact h
    · exact absurd e.symm (key s' hs' s hs h)
  -- the link inside the ball and on the sphere near the corner
  have hA : ∀ s ∈ J, ρ s ≤ 1 → ρ s < 1 ∧ K i s = ρ s • cornerPoint sa sb (saddleDefect (ρ s)) 0 ∨
      ρ s = 1 ∧ K i s = twistedRectangle sa sb := by
    intro s hs hle
    obtain ⟨-, -, hr, hpa, hpb⟩ := hεJ s hs
    have hm : K i s ∈ ballSqueeze '' tetraEdgePair := by
      rw [← hK]
      exact ⟨mem_iUnion.2 ⟨i, s, rfl⟩, mem_closedBall_zero_iff.2 hle⟩
    obtain ⟨y, hy, e⟩ := hm
    have e' : saddleSqueeze y = K i s := by
      rw [saddleSqueeze_eq_ballSqueeze (half_le_norm_of_mem_tetraEdgePair hy), e]
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_side_of_mem_tetraEdgePair hy
    obtain ⟨d0, -, d2⟩ := twistedRectangle_coords a b
    have hμ := saddleSqueezeFactor_pos (twistedRectangle a b)
    have hpa' : 0 < sa * a := by
      rw [← e', saddleSqueeze_eq_smul, PiLp.smul_apply, smul_eq_mul, d0, ← mul_assoc, ← mul_assoc,
        mul_comm sa, mul_assoc, mul_assoc] at hpa
      have := (mul_pos_iff_of_pos_left hμ).1 hpa
      nlinarith
    have hpb' : 0 < sb * b := by
      rw [← e', saddleSqueeze_eq_smul, PiLp.smul_apply, smul_eq_mul, d2, ← mul_assoc, ← mul_assoc,
        mul_comm sb, mul_assoc, mul_assoc] at hpb
      have := (mul_pos_iff_of_pos_left hμ).1 hpb
      nlinarith
    have hrr : 3 / 4 < ‖saddleSqueeze (twistedRectangle a b)‖ := by
      rw [e']
      exact hr.1
    by_cases hb1 : |b| = 1
    · refine Or.inr ⟨?_, ?_⟩
      · have hn1 := norm_twistedRectangle_corner ha (show b ^ 2 = 1 by rw [← sq_abs, hb1, one_pow])
        rw [hρ]
        show ‖K i s‖ = 1
        rw [← e', saddleSqueeze_of_one_le_norm hn1.ge, hn1]
      · have hb2 : b ^ 2 = 1 := by rw [← sq_abs, hb1, one_pow]
        have ea : a = sa := by
          rcases sq_eq_one_iff.1 ha with rfl | rfl <;> rcases sq_eq_one_iff.1 hsa with rfl | rfl <;>
            linarith
        have eb : b = sb := by
          rcases sq_eq_one_iff.1 hb2 with rfl | rfl <;>
            rcases sq_eq_one_iff.1 hsb with rfl | rfl <;> linarith
        rw [← e', ea, eb, saddleSqueeze_of_one_le_norm hvn.ge]
    · obtain ⟨hlt, he⟩ := saddleSqueeze_graph hsa hsb (le_of_eq (abs_eq_one_of_sq ha)) hb
        (fun h => hb1 h.2) hpa' hpb' hrr
      rw [saddleHeight, ha, sub_self, zero_div, e'] at he
      rw [e'] at hlt
      exact Or.inl ⟨hlt, he⟩
  obtain ⟨UK, hUK, hvU, hUKsub⟩ := K.exists_isOpen_inter_carrier_subset i s₀ hε
  set D : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun p => cornerMove sa sb p.1 p.2 with hD
  set Ω : Set (ℝ × ℝ) := Ioi (3 / 4 : ℝ) ×ˢ Ioo (-(1 : ℝ) / 2) (3 / 2) with hΩ
  set W : Set (ℝ × ℝ) := (J ∩ K i ⁻¹' UK) ×ˢ Ioo (-(1 : ℝ) / 2) (3 / 2) with hW
  have hWo : IsOpen W := (isOpen_Ioo.inter (hUK.preimage hKc)).prod isOpen_Ioo
  set f : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun q => K i q.1 + D (ρ q.1, q.2) with hf
  -- the values of the parametrisation
  have hval : ∀ q ∈ W, (ρ q.1 < 1 → f q = ρ q.1 • cornerPoint sa sb (saddleDefect (ρ q.1)) q.2) ∧
      (1 ≤ ρ q.1 → f q = K i q.1) ∧ ‖f q‖ = ρ q.1 ∧ 0 < sa * f q 0 ∧ 0 < sb * f q 2 := by
    rintro ⟨s, t⟩ ⟨⟨hs, -⟩, ht⟩
    obtain ⟨-, -, hr, hpa, hpb⟩ := hεJ s hs
    have v1 : ρ s < 1 → f (s, t) = ρ s • cornerPoint sa sb (saddleDefect (ρ s)) t := by
      intro hlt
      rcases hA s hs hlt.le with ⟨-, e⟩ | ⟨e, -⟩
      · show K i s + cornerMove sa sb (ρ s) t = _
        rw [e, cornerMove, smul_sub]
        abel
      · exact absurd e hlt.ne
    have v2 : 1 ≤ ρ s → f (s, t) = K i s := by
      intro hge
      show K i s + cornerMove sa sb (ρ s) t = _
      rw [cornerMove_of_one_le hge, add_zero]
    have hδ := saddleDefect_nonneg (ρ s)
    have hδ' := saddleDefect_lt hr.1
    have hr0 : 0 < ρ s := lt_trans (by norm_num) hr.1
    rcases lt_or_ge (ρ s) 1 with h | h
    · refine ⟨v1, v2, ?_, ?_⟩
      · rw [v1 h, norm_smul, norm_cornerPoint hsa hsb hδ hδ' ht, mul_one,
          Real.norm_of_nonneg hr0.le]
      · rw [v1 h]
        exact cornerPoint_sign hsa hsb hδ hδ' ht hr0
    · refine ⟨v1, v2, by rw [v2 h], ?_⟩
      rw [v2 h]
      exact ⟨hpa, hpb⟩
  have hρW : ∀ q ∈ W, (ρ q.1, q.2) ∈ Ω := fun q hq => ⟨(hεJ q.1 hq.1.1).2.2.1.1, hq.2⟩
  have hfs : ∀ q ∈ W, ContDiffAt ℝ ∞ f q := by
    intro q hq
    have h2 : ContDiffAt ℝ ∞ D (ρ q.1, q.2) :=
      (contDiffOn_cornerMove sa sb).contDiffAt (isOpen_cornerDomain.mem_nhds (hρW q hq))
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (ρ p.1, p.2)) q :=
      ((hρs q.1 (hεJ q.1 hq.1.1).1).comp q contDiffAt_fst).prodMk contDiffAt_snd
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => D (ρ p.1, p.2)) q :=
      ContDiffAt.comp (g := D) (f := fun p : ℝ × ℝ => (ρ p.1, p.2)) q h2 h1
    exact ((K.contDiff i).comp contDiff_fst).contDiffAt.add h4
  refine ⟨W, fun q => (f q, q.2), hWo, ⟨(s₀, t₀), ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine mk_mem_prod ⟨⟨by linarith, by linarith⟩, hvU⟩ ⟨?_, ?_⟩ <;> linarith [ht₀.1, ht₀.2]
  · show (f (s₀, t₀), t₀) = _
    have hm : (s₀, t₀) ∈ W := by
      refine mk_mem_prod ⟨⟨by linarith, by linarith⟩, hvU⟩ ⟨?_, ?_⟩ <;> linarith [ht₀.1, ht₀.2]
    rw [(hval _ hm).2.1 hρ0.ge, hs₀]
  · intro p hp q hq e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have := (hval p hp).2.2.1.symm.trans ((congrArg norm e1).trans (hval q hq).2.2.1)
    exact Prod.ext (hinjρ hp.1.1 hq.1.1 this) e2
  · exact (contMDiffOn_iff_contDiffOn.2 fun q hq => (hfs q hq).contDiffWithinAt).prodMk
      contDiff_snd.contMDiff.contMDiffOn
  · intro q hq
    refine injective_mfderiv_prod_of_fderiv ((hfs q hq).differentiableAt (by simp))
      differentiableAt_snd fun v hv hv' => ?_
    rw [fderiv_snd] at hv'
    have hv2 : v.2 = 0 := hv'
    have hf0 : f q ≠ 0 := fun h => by
      have := (hval q hq).2.2.1
      rw [h, norm_zero] at this
      linarith [(hρW q hq).1.out]
    have hn := ((contDiffAt_norm ℝ (n := ∞) hf0).differentiableAt (by simp)).hasFDerivAt.comp q
      ((hfs q hq).differentiableAt (by simp)).hasFDerivAt
    have hr := ((hρs q.1 (hεJ q.1 hq.1.1).1).differentiableAt (by simp)).hasDerivAt
      |>.hasFDerivAt.comp q hasFDerivAt_fst
    have e := hr.congr_of_eventuallyEq (f₁ := fun p => ‖f p‖)
      (by filter_upwards [hWo.mem_nhds hq] with p hp; exact (hval p hp).2.2.1)
    have e' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (hn.unique e)
    have hz : fderiv ℝ f q v = 0 := hv
    simp only [ContinuousLinearMap.comp_apply, hz, map_zero] at e'
    have hv1 : v.1 * deriv ρ q.1 = 0 := by simpa using e'.symm
    exact Prod.ext ((mul_eq_zero.1 hv1).resolve_right (hεJ q.1 hq.1.1).2.1) hv2
  · intro q _ _ h0
    have h1 : fderiv ℝ (fun q : ℝ × ℝ => q.2) q (0, 1) = 0 := by
      rw [show fderiv ℝ (fun q : ℝ × ℝ => q.2) q = 0 from h0]
      rfl
    rw [fderiv_snd] at h1
    exact one_ne_zero h1
  · refine exists_isOpen_image_inter_slab ?_ ?_
    · rintro _ ⟨⟨⟨s, t⟩, hq, rfl⟩, -, (ht : t ∈ Icc (0 : ℝ) 1)⟩
      obtain ⟨v1, v2, -, -⟩ := hval _ hq
      show (f (s, t), t) ∈ _
      rcases lt_trichotomy (ρ s) 1 with h | h | h
      · rw [v1 h]
        exact Or.inl (smul_cornerPoint_mem hsa hsb (hρW _ hq).1 h ht)
      · rw [v2 h.ge]
        rcases hA s hq.1.1 h.le with ⟨h', -⟩ | ⟨-, e⟩
        · exact absurd h h'.ne
        · exact mem_squeezedSaddle.2 (Or.inr (Or.inl ⟨⟨sa, sb, hsa, hsb, e⟩, ht⟩))
      · rw [v2 h.le]
        exact mem_squeezedSaddle.2 (Or.inr (Or.inr ⟨mem_iUnion.2 ⟨i, s, rfl⟩, h, ht⟩))
    · rintro ⟨s, t⟩ hq - V hV
      obtain ⟨A, hA', B, hB, hAB⟩ := mem_nhds_prod_iff.1 hV
      have hstrict : HasStrictDerivAt ρ (deriv ρ s) s :=
        (hρs s (hεJ s hq.1.1).1).hasStrictDerivAt (by simp)
      have himg : ρ '' (A ∩ J) ∈ 𝓝 (ρ s) := by
        rw [← hstrict.map_nhds_eq (hεJ s hq.1.1).2.1]
        exact image_mem_map (inter_mem hA' (isOpen_Ioo.mem_nhds hq.1.1))
      set O : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 3 / 4 < ‖p.1‖ ∧ p.2 ∈ Ioo (-(1 :
          ℝ) / 2) (3 / 2) ∧
        ‖p.1‖ ∈ interior (ρ '' (A ∩ J)) ∧ p.2 ∈ interior B ∧ 0 < sa * p.1 0 ∧ 0 < sb * p.1 2}
        with hO
      have hOo : IsOpen O := by
        have c : ∀ k : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 k := fun k =>
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst
        simp only [hO, ofPred_and]
        exact (isOpen_lt continuous_const continuous_fst.norm).inter
          ((isOpen_Ioo.preimage continuous_snd).inter
            ((isOpen_interior.preimage continuous_fst.norm).inter
              ((isOpen_interior.preimage continuous_snd).inter
                ((isOpen_lt continuous_const (continuous_const.mul (c 0))).inter
                  (isOpen_lt continuous_const (continuous_const.mul (c 2)))))))
      have hGc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 - D (‖p.1‖, p.2)) O :=
        continuousOn_fst.sub ((contDiffOn_cornerMove sa sb).continuousOn.comp
          (continuousOn_fst.norm.prodMk continuousOn_snd) fun p hp => ⟨hp.1, hp.2.1⟩)
      refine ⟨O ∩ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 - D (‖p.1‖, p.2)) ⁻¹' UK,
        hGc.isOpen_inter_preimage hOo hUK, ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨-, -, hn, hsign⟩ := hval _ hq
        show 3 / 4 < ‖f (s, t)‖ ∧ _
        rw [hn]
        exact ⟨(hρW _ hq).1, hq.2, mem_interior_iff_mem_nhds.2 himg,
          mem_interior_iff_mem_nhds.2 hB, hsign⟩
      · show f (s, t) - D (‖f (s, t)‖, t) ∈ UK
        rw [(hval _ hq).2.2.1]
        show K i s + D (ρ s, t) - D (ρ s, t) ∈ UK
        rw [add_sub_cancel_right]
        exact hq.1.2
      · rintro ⟨x, t'⟩ ⟨hp, ⟨hx, htI, hxi, htB, hpa, hpb⟩, hxU⟩
        have ht' : t' ∈ Icc (0 : ℝ) 1 := (squeezedSaddle_subset hp).2
        obtain ⟨s', ⟨hsA, hsJ⟩, hs'⟩ := interior_subset hxi
        refine ⟨⟨(s', t'), hAB (mk_mem_prod hsA (interior_subset htB)), ?_⟩, mem_univ _, ht'⟩
        show (f (s', t'), t') = (x, t')
        refine Prod.ext ?_ rfl
        show K i s' + D (ρ s', t') = x
        rw [show ρ s' = ‖x‖ from hs']
        rcases mem_squeezedSaddle.1 hp with
          ⟨a, b, ha, hb, hc, ex, et⟩ | ⟨⟨a, b, ha, hb, ex⟩, -⟩ | ⟨hxK, hx1, -⟩
        · obtain ⟨d0, -, d2⟩ := twistedRectangle_coords a b
          have hμ := saddleSqueezeFactor_pos (twistedRectangle a b)
          have hpa' : 0 < sa * a := by
            have h := hpa
            simp only [ex, saddleSqueeze_eq_smul, PiLp.smul_apply, smul_eq_mul, d0] at h
            have : 0 < saddleSqueezeFactor (twistedRectangle a b) * ((√3)⁻¹ * (sa * a)) := by linarith
            exact (mul_pos_iff_of_pos_left h3).1 ((mul_pos_iff_of_pos_left hμ).1 this)
          have hpb' : 0 < sb * b := by
            have h := hpb
            simp only [ex, saddleSqueeze_eq_smul, PiLp.smul_apply, smul_eq_mul, d2] at h
            have : 0 < saddleSqueezeFactor (twistedRectangle a b) * ((√3)⁻¹ * (sb * b)) := by linarith
            exact (mul_pos_iff_of_pos_left h3).1 ((mul_pos_iff_of_pos_left hμ).1 this)
          have hg := saddleSqueeze_graph hsa hsb ha hb hc hpa' hpb' (ex ▸ hx)
          rw [← ex, ← et] at hg
          obtain ⟨hlt, he⟩ := hg
          rcases hA s' hsJ ((hs'.trans_lt hlt).le) with ⟨-, e⟩ | ⟨e, -⟩
          · rw [e, hs', hD]
            show ‖x‖ • cornerPoint sa sb (saddleDefect ‖x‖) 0 + cornerMove sa sb ‖x‖ t' = x
            rw [cornerMove, smul_sub, add_sub_cancel]
            exact he.symm
          · exact absurd (e.symm.trans hs') hlt.ne'
        · have hx1 : ‖x‖ = 1 := by rw [ex, norm_twistedRectangle_corner ha hb]
          have hx' : x = twistedRectangle sa sb := by
            obtain ⟨d0, -, d2⟩ := twistedRectangle_coords a b
            have hpa' := hpa
            have hpb' := hpb
            simp only [ex, d0, d2] at hpa' hpb'
            have ea : a = sa := by
              rcases sq_eq_one_iff.1 ha with rfl | rfl <;>
                rcases sq_eq_one_iff.1 hsa with rfl | rfl <;> linarith
            have eb : b = sb := by
              rcases sq_eq_one_iff.1 hb with rfl | rfl <;>
                rcases sq_eq_one_iff.1 hsb with rfl | rfl <;> linarith
            rw [ex, ea, eb]
          show K i s' + cornerMove sa sb ‖x‖ t' = x
          rw [cornerMove_of_one_le hx1.ge, add_zero]
          rcases hA s' hsJ (hs'.trans hx1).le with ⟨h, -⟩ | ⟨-, e⟩
          · exact absurd (hs'.trans hx1) h.ne
          · rw [e, hx']
        · show K i s' + cornerMove sa sb ‖x‖ t' = x
          rw [cornerMove_of_one_le hx1.le, add_zero]
          have hxU' : x ∈ UK := by
            have : x - cornerMove sa sb ‖x‖ t' ∈ UK := hxU
            rwa [cornerMove_of_one_le hx1.le, sub_zero] at this
          obtain ⟨s'', hs'', rfl⟩ := hUKsub ⟨hxK, hxU'⟩
          rw [hinjρ hsJ hs'' hs']

/-! ### The surface -/

/-- **The smooth saddle.**  If a link meets the closed unit ball in the squeezed picture `2` and
its distance from the origin has a non-zero derivative where it crosses the sphere, then the
squeezed saddle from the picture `2`, with the product of the part of the link outside the ball
and `[0, 1]`, is a smooth surface in the slab. -/
theorem isSlabSurface_saddle (hK : K.carrier ∩ closedBall 0 1 = ballSqueeze '' tetraEdgePair)
    (hd : ∀ i s, ‖K i s‖ = 1 → deriv (fun u => ‖K i u‖) s ≠ 0) :
    IsSlabSurface (𝓡 3) (squeezedSaddle K.carrier) := by
  refine ⟨squeezedSaddle_subset, ?_⟩
  rintro ⟨x, t⟩ hp
  rcases mem_squeezedSaddle.1 hp with
    ⟨a, b, ha, hb, hc, rfl, rfl⟩ | ⟨⟨sa, sb, hsa, hsb, rfl⟩, ht⟩ | ⟨hx, hx1, ht⟩
  · exact exists_graphChart ha hb hc
  · exact exists_cornerChart hK hd hsa hsb ht
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    have hO : IsOpen ((closedBall (0 :
        EuclideanSpace ℝ (Fin 3)) 1)ᶜ) := isClosed_closedBall.isOpen_compl
    obtain ⟨W, hWo, hs, hinj, hsm, him, htr, hop⟩ := K.exists_prodChart i s hO
      (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le]) t
    refine ⟨W, _, hWo, ⟨(s, t), hs, rfl⟩, hinj, hsm, him, fun q hq _ => htr q hq, fun W' h h' => ?_⟩
    obtain ⟨U, hU, hUO, e⟩ := hop W' h h'
    refine ⟨U, hU, e.trans (Set.ext fun ⟨y, u⟩ => ?_)⟩
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨Or.inr (mk_mem_prod ⟨hy.1, (hUO hyU).1⟩ hy.2), hyU⟩
    · rintro ⟨hy, hyU⟩
      rcases hy with ⟨q, hq, eq⟩ | hy
      · refine absurd ?_ (hUO hyU).1
        rw [← congrArg Prod.fst eq, mem_closedBall_zero_iff]
        exact norm_saddleSqueeze_le_one (mem_closedBall_zero_iff.1 (saddlePicture_two_subset hq).1)
      · exact ⟨mk_mem_prod hy.1.1 hy.2, hyU⟩

end Knot
