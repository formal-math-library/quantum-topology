/-
The value of a circle in the annular Bar-Natan category.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GeneratorRelations
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Torus

/-!
# The value of a circle

A cup with the cap above it is a torus around the axis.  So it has the value `2`.

## Main definitions

* `FurtherNotions.AnnularCobordism.Block.ring`: the closed strand.

## Main results

* `FurtherNotions.AnnularCobordism.genMor_circle`: the value.
-/

open Set TopologicalSpace Function FoamCat
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

namespace Block

/-! ### A closed strand -/

/-- The squared radius of a closed strand, which becomes that of an ellipse. -/
def ringSq (s t : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * zigSq t + Real.smoothTransition s * (1 / 4 - 4 * (t - 1 / 2) ^ 2)

/-- The squared radius of a closed strand is smooth in the parameter and the level. -/
theorem contDiff_ringSq : ContDiff ℝ ∞ fun p : ℝ × ℝ => ringSq p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub h1).mul (contDiff_zigSq.comp contDiff_snd)).add
    (h1.mul (contDiff_const.sub (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2))))

/-- Between the levels `1 / 8` and `7 / 8` the half width of a zigzag is `1`. -/
theorem zigWidth_eq_one {t : ℝ} (h : t ∈ Icc (1 / 8 : ℝ) (7 / 8)) : zigWidth t = 1 := by
  rw [zigWidth_of_le h.2, cupWidth_of_ge (by linarith [h.1])]

/-- The squared radius of a closed strand is less than its half width minus `1 / 4`. -/
theorem ringSq_lt (s t : ℝ) : ringSq s t < zigWidth t - 1 / 4 := by
  have h1 := smoothTransition_mem s
  have h2 := zigSq_lt t
  have h3 : 1 / 4 - 4 * (t - 1 / 2) ^ 2 < zigWidth t - 1 / 4 := by
    by_cases h : t ∈ Icc (1 / 8 : ℝ) (7 / 8)
    · rw [zigWidth_eq_one h]
      nlinarith [sq_nonneg (t - 1 / 2)]
    · have h4 : 9 / 64 ≤ (t - 1 / 2) ^ 2 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h <;> nlinarith
      linarith [(zigWidth_mem t).1]
  rw [ringSq]
  nlinarith [mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 h1.2),
    mul_le_mul_of_nonneg_left h3.le h1.1]

/-- The squared radius of a closed strand is symmetric about the level `1 / 2`. -/
theorem ringSq_one_sub (s t : ℝ) : ringSq s (1 - t) = ringSq s t := by
  rw [ringSq, ringSq, zigSq_one_sub]
  ring

/-- Up to the level `17 / 64` the squared radius of a closed strand is a mean of a linear and a
quadratic function of the level. -/
theorem ringSq_of_le (s : ℝ) {t : ℝ} (h : t ≤ 17 / 64) : ringSq s t =
    (1 - Real.smoothTransition s) * (8 * t - 2) +
      Real.smoothTransition s * (1 / 4 - 4 * (t - 1 / 2) ^ 2) := by
  rw [ringSq, zigSq_of_le (by linarith), cupSq_of_le (by linarith)]
  ring

/-- A closed strand turns at the levels `1 / 4` and `3 / 4`. -/
theorem deriv_ringSq_ne_zero {s t : ℝ} (h : ringSq s t = 0) : deriv (ringSq s) t ≠ 0 := by
  have h1 := smoothTransition_mem s
  have hsum : ∀ {x y : ℝ}, 0 < x → 0 < y →
      0 < (1 - Real.smoothTransition s) * x + Real.smoothTransition s * y := fun {x y} hx hy => by
    rcases h1.1.eq_or_lt with h2 | h2
    · rw [← h2]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1.2) hx.le) (mul_pos h2 hy)
  have key : ∀ {t : ℝ}, t ≤ 1 / 2 → ringSq s t = 0 → t = 1 / 4 := fun {t} ht h => by
    rcases lt_trichotomy t (1 / 4) with h2 | h2 | h2
    · have h3 := hsum (x := 2 - 8 * t) (y := 4 * (t - 1 / 2) ^ 2 - 1 / 4) (by linarith)
        (by nlinarith)
      rw [ringSq_of_le s (by linarith)] at h
      linarith
    · exact h2
    · have h3 := hsum (x := cupSq (2 * t)) (y := 1 / 4 - 4 * (t - 1 / 2) ^ 2)
        (cupSq_pos (by linarith)) (by nlinarith)
      rw [ringSq, zigSq_of_le (by linarith)] at h
      exact absurd h h3.ne'
  have hd : HasDerivAt (ringSq s)
      ((1 - Real.smoothTransition s) * 8 + Real.smoothTransition s * 2) (1 / 4) := by
    have h2 := ((((hasDerivAt_id (1 / 4 : ℝ)).const_mul 8).sub_const 2).const_mul
      (1 - Real.smoothTransition s)).fun_add ((((((hasDerivAt_id (1 / 4 : ℝ)).sub_const
        (1 / 2)).fun_pow 2).const_mul 4).const_sub (1 / 4)).const_mul (Real.smoothTransition s))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp
      ring
    · filter_upwards [Iio_mem_nhds (show (1 / 4 : ℝ) < 17 / 64 by norm_num)] with t ht
      exact ringSq_of_le s ht.le
  have hpos := hsum (x := 8) (y := 2) (by norm_num) (by norm_num)
  rcases le_total t (1 / 2) with ht | ht
  · rw [key ht h, hd.deriv]
    exact hpos.ne'
  · have h2 : 1 - t = 1 / 4 := key (by linarith) (by rw [ringSq_one_sub, h])
    have h3 : HasDerivAt (fun t => ringSq s (1 - t)) _ t := (h2 ▸ hd).comp_const_sub 1 t
    simp only [ringSq_one_sub] at h3
    rw [h3.deriv]
    exact neg_ne_zero.2 hpos.ne'

/-- Near the bottom and near the top the half width of a zigzag is `0`. -/
theorem zigWidth_eq_zero {t : ℝ} (h : t ≤ 1 / 16 ∨ 15 / 16 ≤ t) : zigWidth t = 0 := by
  rcases h with h | h
  · rw [zigWidth_of_le (by linarith), cupWidth_of_le (by linarith)]
  · rw [← zigWidth_one_sub, zigWidth_of_le (by linarith), cupWidth_of_le (by linarith)]

/-- The closed strand at a fixed parameter. -/
def ringAt (s : ℝ) : Block :=
  turning 0 0 zigWidth (ringSq s) contDiff_zigWidth
    (contDiff_ringSq.comp (contDiff_const.prodMk contDiff_id)) (fun t => (zigWidth_mem t).1)
    (ringSq_lt s) (fun _ => deriv_ringSq_ne_zero) ⟨1 / 16, by norm_num, fun t => by
      have h1 := ringSq_lt s t
      constructor
      · intro ht
        rw [zigWidth_eq_zero (Or.inl ht.le)] at h1 ⊢
        exact Or.inl ⟨rfl, rfl, by linarith⟩
      · intro ht
        rw [zigWidth_eq_zero (Or.inr (by linarith))] at h1 ⊢
        exact Or.inl ⟨rfl, rfl, by linarith⟩⟩

/-- A closed strand, which becomes an ellipse at the parameter `1`. -/
def ring : Block where
  dom := 0
  cod := 0
  width _ t := 2 * zigWidth t
  fn s t x := (x - zigWidth t) ^ 2 - ringSq s t
  contDiff_width := contDiff_const.mul (contDiff_zigWidth.comp contDiff_snd)
  contDiff_fn := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    exact (((contDiff_snd.comp contDiff_snd).sub (contDiff_zigWidth.comp h1)).pow 2).sub
      (contDiff_ringSq.comp (contDiff_fst.prodMk h1))
  width_nonneg _ t := mul_nonneg zero_le_two (zigWidth_mem t).1
  mem_Ioo s := (ringAt s).mem_Ioo 0
  regular s := (ringAt s).regular 0
  exists_collar := by
    refine ⟨1 / 16, by norm_num, fun s t => ?_⟩
    have key : zigWidth t = 0 → 2 * zigWidth t = (0 : ℕ) ∧
        ∀ x, (x - zigWidth t) ^ 2 - ringSq s t = 0 ↔ ∃ i < 0, x = ((i : ℕ) : ℝ) + 1 / 2 := by
      intro h0
      have h1 := ringSq_lt s t
      rw [h0] at h1 ⊢
      refine ⟨by simp, fun x => iff_of_false ?_ (by simp)⟩
      nlinarith [sq_nonneg (x - 0)]
    exact ⟨fun ht => key (zigWidth_eq_zero (Or.inl ht.le)),
      fun ht => key (zigWidth_eq_zero (Or.inr (by linarith)))⟩

/-- The room of a closed strand, which disappears at the parameter `1`. -/
def gap : Block where
  dom := 0
  cod := 0
  width s t := 2 * ((1 - Real.smoothTransition s) * zigWidth t)
  fn _ _ _ := 1
  contDiff_width := contDiff_const.mul ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    contDiff_fst)).mul (contDiff_zigWidth.comp contDiff_snd))
  contDiff_fn := contDiff_const
  width_nonneg s t := mul_nonneg zero_le_two
    (mul_nonneg (sub_nonneg.2 (smoothTransition_mem s).2) (zigWidth_mem t).1)
  mem_Ioo _ _ _ h := absurd h one_ne_zero
  regular _ _ _ h := absurd h one_ne_zero
  exists_collar := ⟨1 / 16, by norm_num, fun s t =>
    ⟨fun ht => by simp [zigWidth_eq_zero (Or.inl ht.le)],
      fun ht => by simp [zigWidth_eq_zero (t := t) (Or.inr (by linarith))]⟩⟩

/-- The lower half of a closed strand looks like a cup. -/
theorem sameSlice_ring_cup {t : ℝ} (ht : t ≤ 1 / 2) : SameSlice [ring] [cup] 0 t 0 (2 * t) := by
  have h1 : ringSq 0 t = cupSq (2 * t) := by
    rw [ringSq, Real.smoothTransition.zero, zigSq_of_le (by linarith)]
    ring
  have h2 := zigWidth_of_le (t := t) (by linarith)
  constructor
  · simp [totalWidth, ring, cup, turning, h2]
  · simp [slice, ring, cup, turning, h1, h2]

/-- The upper half of a closed strand looks like a cap. -/
theorem sameSlice_ring_cap {t : ℝ} (ht : 1 / 2 ≤ t) : SameSlice [ring] [cap] 0 t 0 (2 * t - 1) := by
  have h0 : 1 - (2 * t - 1) = 2 * (1 - t) := by ring
  have h1 : ringSq 0 t = cupSq (2 * (1 - t)) := by
    rw [← ringSq_one_sub, ringSq, Real.smoothTransition.zero, zigSq_of_le (by linarith)]
    ring
  have h2 : zigWidth t = cupWidth (2 * (1 - t)) := by
    rw [← zigWidth_one_sub, zigWidth_of_le (by linarith)]
  constructor
  · simp [totalWidth, ring, cap, turning, h0, h2]
  · simp [slice, ring, cap, turning, h0, h1, h2]

end Block

open Block

variable {k : Type*} [CommRing k] {n m : ℕ}

/-- A cup with the cap above it is a closed strand. -/
theorem comp_genMor_cup_cap (a b : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = n)
    (h₂ : a + DottedTLGen.cup.cod + b = m) (h₃ : a + DottedTLGen.cap.dom + b = m)
    (h₄ : a + DottedTLGen.cap.cod + b = n) :
    comp _ _ _ (genMor k .cup a b h₁ h₂) (genMor k .cap a b h₃ h₄) =
      cls k (picture (layer a ring b) 1 ((dom_layer _ _ _).trans h₁)
        ((cod_layer _ _ _).trans h₄)).surface := by
  rw [← cls_picture_eq]
  exact comp_picture
    (fun t ht => (sameSlice_replicate a _ _ _ _).append
      ((sameSlice_ring_cup ht).append (sameSlice_replicate b _ _ _ _)))
    fun t ht => (sameSlice_replicate a _ _ _ _).append
      ((sameSlice_ring_cap ht).append (sameSlice_replicate b _ _ _ _))

/-- A chart of the half-plane around an ellipse. -/
theorem exists_ellipseChart {c : ℝ} (hc : 1 ≤ c) : ∃ φ σ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ Injective φ ∧
    (∀ z, Bijective (fderiv ℝ φ z)) ∧
      (∀ z, halfPlane (φ z) = ⟨c + (σ z).re / 2, 1 / 2 + (σ z).im / 4⟩) ∧ (∀ z, ‖σ z‖ < 5 / 4) ∧
        (∀ z, ‖σ z‖ = 1 ↔ ‖z‖ = 1) ∧ ∀ z, ‖z‖ = 1 → σ z = z := by
  obtain ⟨σ, hσ, hσi, hσd, hσR, hσ1, hσ2⟩ := exists_shrink (R := 5 / 4) (by norm_num)
  have hre : ∀ z, |(σ z).re| < 5 / 4 := fun z => (Complex.abs_re_le_norm _).trans_lt (hσR z)
  have him : ∀ z, |(σ z).im| < 5 / 4 := fun z => (Complex.abs_im_le_norm _).trans_lt (hσR z)
  have hpos : ∀ z, 0 < c + (σ z).re / 2 := fun z => by linarith [(abs_lt.1 (hre z)).1]
  have hΦ : ∀ z, (⟨c + (σ z).re / 2, 1 / 2 + (σ z).im / 4⟩ : ℂ) ∈ halfSlab := fun z =>
    ⟨hpos z, by show 0 < 1 / 2 + (σ z).im / 4; linarith [(abs_lt.1 (him z)).1],
      by show 1 / 2 + (σ z).im / 4 < 1; linarith [(abs_lt.1 (him z)).2]⟩
  let φ : ℂ → ℂ := fun z => halfPlaneInv ⟨c + (σ z).re / 2, 1 / 2 + (σ z).im / 4⟩
  have hφΦ : ∀ z, halfPlane (φ z) = ⟨c + (σ z).re / 2, 1 / 2 + (σ z).im / 4⟩ := fun z =>
    halfPlane_halfPlaneInv (hΦ z)
  have hφ : ContDiff ℝ ∞ φ := by
    have h1 : ContDiff ℝ ∞ fun z => c + (σ z).re / 2 :=
      contDiff_const.add ((Complex.reCLM.contDiff.comp hσ).div_const 2)
    have h2 : ContDiff ℝ ∞ fun z => π * (1 / 2 + (σ z).im / 4 - 1 / 2) :=
      contDiff_const.mul ((contDiff_const.add
        ((Complex.imCLM.contDiff.comp hσ).div_const 4)).sub contDiff_const)
    refine Complex.equivRealProdCLM.symm.contDiff.comp ((h1.log fun z => (hpos z).ne').prodMk ?_)
    rw [contDiff_iff_contDiffAt]
    intro z
    refine ContDiffAt.comp (g := Real.tan) z (Real.contDiffAt_tan.2 ?_) h2.contDiffAt
    refine (Real.cos_pos_of_mem_Ioo ?_).ne'
    have h3 := abs_lt.1 (him z)
    constructor <;> nlinarith [Real.pi_pos]
  refine ⟨φ, σ, hφ, fun z w h => hσi ?_, fun z => ?_, hφΦ, hσR, hσ1, hσ2⟩
  · have h1 := (hφΦ z).symm.trans ((congrArg halfPlane h).trans (hφΦ w))
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp only at h2 h3
    exact Complex.ext (by linarith) (by linarith)
  · -- the differential of the chart divides an injective one
    have h1 : Differentiable ℝ halfPlane :=
      (Complex.equivRealProdCLM.symm.contDiff.comp ((Real.contDiff_exp.comp
        Complex.reCLM.contDiff).prodMk (contDiff_level.comp Complex.imCLM.contDiff))).differentiable
          (n := ∞) (by simp)
    let L : ℂ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((1 / 2 : ℝ) • Complex.reCLM).prod ((1 / 4 : ℝ) • Complex.imCLM))
    have h2 : halfPlane ∘ φ = fun z => (⟨c, 1 / 2⟩ : ℂ) + L (σ z) := funext fun z => by
      rw [comp_apply, hφΦ]
      apply Complex.ext <;> simp [L] <;> ring
    have h3 : (fderiv ℝ halfPlane (φ z)).comp (fderiv ℝ φ z) = L.comp (fderiv ℝ σ z) := by
      rw [← fderiv_comp z (h1 _) (hφ.differentiable (by simp) z), h2]
      exact ((L.hasFDerivAt.comp z (hσ.differentiable (by simp) z).hasFDerivAt).const_add _).fderiv
    have h4 : Injective L := fun v w h => by
      have h5 := congrArg Complex.re h
      have h6 := congrArg Complex.im h
      simp only [L, ContinuousLinearMap.comp_apply] at h5 h6
      refine Complex.ext ?_ ?_
      · simpa using h5
      · simpa using h6
    have h5 : Injective (fderiv ℝ φ z) := by
      have h6 : Injective (L.comp (fderiv ℝ σ z)) := h4.comp (hσd z).1
      rw [← h3] at h6
      exact Injective.of_comp h6
    exact ⟨h5, (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ))).1 h5⟩

/-- **The value of a circle.** -/
theorem genMor_circle (a b : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = n)
    (h₂ : a + DottedTLGen.cup.cod + b = m) (h₃ : a + DottedTLGen.cap.dom + b = m)
    (h₄ : a + DottedTLGen.cap.cod + b = n) :
    comp _ _ _ (genMor k .cup a b h₁ h₂) (genMor k .cap a b h₃ h₄) =
      (2 : k) • cls k (DottedSurface.cylinder (roundCurve n)) := by
  have hn : a + 0 + b = n := h₁
  have hs0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have hs1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  have hring : ∀ t x, ring.fn 1 t x = (x - zigWidth t) ^ 2 - (1 / 4 - 4 * (t - 1 / 2) ^ 2) :=
    fun t x => by simp [ring, ringSq, hs1]
  have hwidth : ∀ t, ring.width 1 t = 2 * zigWidth t ∧ gap.width 0 t = 2 * zigWidth t := fun t =>
    ⟨rfl, by simp [gap, hs0]⟩
  -- the strands beside the gap become vertical
  have hV : cls k (picture (layer a gap b) 0 ((dom_layer _ _ _).trans hn)
      ((cod_layer _ _ _).trans hn)).surface = cls k (DottedSurface.cylinder (roundCurve n)) := by
    rw [cls_picture_eq]
    congr 1
    refine DottedSurface.ext (ext fun q => ?_) rfl
    show ‖q.1‖ - 1 / 2 ∈ slice (layer a gap b) 1 q.2 ↔ q ∈ circles n ×ˢ univ
    have hw : gap.width 1 q.2 = 0 := by simp [gap, hs1]
    rw [mem_slice_layer, mem_prod, and_iff_left (mem_univ _), hw, sub_zero]
    constructor
    · rintro (⟨i, hi, h⟩ | h | ⟨i, hi, h⟩)
      exacts [⟨i, by omega, by linarith⟩, absurd h one_ne_zero,
        ⟨a + i, by omega, by push_cast; linarith⟩]
    · rintro ⟨i, hi, h⟩
      rcases lt_or_ge i a with h5 | h5
      · exact Or.inl ⟨i, h5, by linarith⟩
      · exact Or.inr (Or.inr ⟨i - a, by omega, by rw [Nat.cast_sub h5]; linarith⟩)
  rw [comp_genMor_cup_cap, ← hV]
  obtain ⟨φ, σ, hφ, hφi, hφd, hφσ, hσ, hσ1, hσ2⟩ := exists_ellipseChart (c := a + 3 / 2)
    (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  have hw1 : ∀ z, zigWidth (1 / 2 + (σ z).im / 4) = 1 := fun z => by
    have h := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hσ z))
    exact zigWidth_eq_one ⟨by linarith [h.1], by linarith [h.2]⟩
  -- near the ellipse there are no strands
  have hslice : ∀ (B : Block) (s θ : ℝ) (z : ℂ), (∀ t, B.width s t = 2 * zigWidth t) →
      (profile (polar (θ, φ z)) ∈ {p : ℂ | p.re - 1 / 2 ∈ slice (layer a B b) s p.im} ↔
        B.fn s (1 / 2 + (σ z).im / 4) (1 + (σ z).re / 2) = 0) := by
    intro B s θ z hB
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hσ z))
    have e : profile (polar (θ, φ z)) = ⟨a + 3 / 2 + (σ z).re / 2, 1 / 2 + (σ z).im / 4⟩ :=
      (profile_polar _).trans (hφσ z)
    have e' : (a + 3 / 2 + (σ z).re / 2 - 1 / 2 - a : ℝ) = 1 + (σ z).re / 2 := by ring
    rw [e, mem_ofPred_eq, mem_slice_layer, hB, hw1, e', or_iff_right, or_iff_left]
    · rintro ⟨i, -, h⟩
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · rintro ⟨i, hi, h⟩
      have : (i : ℝ) + 1 ≤ a := by exact_mod_cast hi
      linarith
  refine cls_eq_two_smul_of_torus hφ hφi hφd (fun θ z => ?_) (fun θ z => ?_) (fun q hq => ?_) rfl
    rfl
  · refine (hslice ring 1 θ z fun t => (hwidth t).1).trans ?_
    rw [hring, hw1, ← hσ1, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    constructor <;> intro h <;> linarith
  · exact fun h => one_ne_zero ((hslice gap 0 θ z fun t => (hwidth t).2).1 h)
  · show ‖q.1‖ - 1 / 2 ∈ slice (layer a ring b) 1 q.2 ↔ ‖q.1‖ - 1 / 2 ∈ slice (layer a gap b) 0 q.2
    rw [mem_slice_layer, mem_slice_layer, (hwidth _).1, (hwidth _).2]
    refine or_congr_right (or_congr_left (iff_of_false (fun h => ?_) one_ne_zero))
    -- the point of the ellipse lies in the chart
    rw [hring] at h
    have h1 := sq_nonneg (‖q.1‖ - 1 / 2 - a - zigWidth q.2)
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (show (q.2 - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 by linarith)
      (by norm_num))
    rw [zigWidth_eq_one ⟨by linarith [h2.1], by linarith [h2.2]⟩] at h
    have h3 : 0 < ‖q.1‖ := by
      have h4 := abs_le.1 (abs_le_of_sq_le_sq (show (‖q.1‖ - 1 / 2 - a - 1) ^ 2 ≤ (1 / 2) ^ 2 by
        linarith [sq_nonneg (q.2 - 1 / 2)]) (by norm_num))
      linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), h4.1]
    obtain ⟨θ, y, hy⟩ := exists_polar (q := q)
      ⟨norm_pos_iff.1 h3, by linarith [h2.1], by linarith [h2.2]⟩
    let w : ℂ := ⟨2 * (‖q.1‖ - 1 / 2 - a - 1), 4 * (q.2 - 1 / 2)⟩
    have hw : ‖w‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [w]
      linear_combination 4 * h
    refine hq θ w ?_
    have h4 : halfPlane (φ w) = halfPlane y := by
      rw [hφσ, hσ2 w hw, show halfPlane y = profile q from hy ▸ (profile_polar (θ, y)).symm]
      apply Complex.ext
      · simp only [w, profile_re]
        ring
      · simp only [w, profile_im]
        ring
    rw [← halfPlaneInv_halfPlane (φ w), h4, halfPlaneInv_halfPlane, hy]

end FurtherNotions.AnnularCobordism
