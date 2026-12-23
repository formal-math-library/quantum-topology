/-
Standard capsules and their markings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Model
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation

/-!
# Capsules

The capsule over an interval of heights is the solid cylinder over it closed by the two caps. It
has a marking affine in the height and radial in the plane, smooth in the interval and turned
over with it; the puck is a capsule. The turn of the plane of a real and the vertical axis makes
the flip isotopic to the identity on the unit ball. A model push stretches the capsule above the
neck to the one through it.

## Main definitions and results

* `HandleCalculus.Gamma4.capsule`, `HandleCalculus.Gamma4.capsuleMap`,
  `HandleCalculus.Gamma4.flipSpace`
* `HandleCalculus.Gamma4.capsule_eq_puckBall`, `HandleCalculus.Gamma4.frontier_capsule`
* `HandleCalculus.Gamma4.markingEquiv_flipSpace_trans`,
  `HandleCalculus.Gamma4.IsPushModel.markingEquiv_capsuleMap`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm capProfile capFactor cylinder capAbove capBelow roundSphere)

/-- The solid cylinder over `[a, b]` closed by the caps. -/
def capsule (a b : ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ^ 2 ≤ capProfile (a - p.2) * capProfile (p.2 - b)}

/-- The radial factor of the marking of a capsule. -/
def capsuleRadius (a b z : ℝ) : ℝ :=
  ((b - a) / 2 + 1) * √(capFactor (a - z) * capFactor (z - b))

/-- The radial factor is positive. -/
theorem capsuleRadius_pos {a b : ℝ} (h : a ≤ b) (z : ℝ) : 0 < capsuleRadius a b z :=
  mul_pos (by linarith) (Real.sqrt_pos.2
    (mul_pos (Canon.Alexander.capFactor_pos _) (Canon.Alexander.capFactor_pos _)))

/-- The radial factor is smooth. -/
theorem contDiff_capsuleRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b z : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun e => capsuleRadius (a e) (b e) (z e) :=
  (((hb.sub ha).div_const 2).add contDiff_const).mul
    (((Canon.Alexander.contDiff_capFactor.comp (ha.sub hz)).mul
      (Canon.Alexander.contDiff_capFactor.comp (hz.sub hb))).sqrt fun _ =>
        (mul_pos (Canon.Alexander.capFactor_pos _) (Canon.Alexander.capFactor_pos _)).ne')

/-- The standard marking of a capsule. -/
def capsuleMap (a b : ℝ) (h : a ≤ b) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv :=
    { toFun := fun u => (capsuleRadius a b ((a + b) / 2 + ((b - a) / 2 + 1) * u.2) • u.1,
        (a + b) / 2 + ((b - a) / 2 + 1) * u.2)
      invFun := fun p => ((capsuleRadius a b p.2)⁻¹ • p.1,
        (p.2 - (a + b) / 2) / ((b - a) / 2 + 1))
      left_inv := fun u => Prod.ext (inv_smul_smul₀ (capsuleRadius_pos h _).ne' _) (by
        show ((a + b) / 2 + ((b - a) / 2 + 1) * u.2 - (a + b) / 2) / ((b - a) / 2 + 1) = u.2
        rw [add_sub_cancel_left, mul_div_cancel_left₀]
        linarith)
      right_inv := fun p => by
        have h1 : (a + b) / 2 + ((b - a) / 2 + 1) *
            ((p.2 - (a + b) / 2) / ((b - a) / 2 + 1)) = p.2 := by
          rw [mul_div_cancel₀ _ (by linarith : ((b - a) / 2 + 1) ≠ 0), add_sub_cancel]
        refine Prod.ext ?_ h1
        show capsuleRadius a b ((a + b) / 2 + ((b - a) / 2 + 1) *
            ((p.2 - (a + b) / 2) / ((b - a) / 2 + 1))) • (capsuleRadius a b p.2)⁻¹ • p.1 = p.1
        rw [h1, smul_inv_smul₀ (capsuleRadius_pos h _).ne'] }
  contMDiff_toFun := (((contDiff_capsuleRadius contDiff_const contDiff_const
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).smul contDiff_fst).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff
  contMDiff_invFun := ((((contDiff_capsuleRadius contDiff_const contDiff_const contDiff_snd).inv
    fun p => (capsuleRadius_pos h _).ne').smul contDiff_fst).prodMk
      ((contDiff_snd.sub contDiff_const).div_const _)).contMDiff

/-- The height of the standard marking. -/
theorem capsuleMap_snd {a b : ℝ} (h : a ≤ b) (u : ℂ × ℝ) :
    (capsuleMap a b h u).2 = (a + b) / 2 + ((b - a) / 2 + 1) * u.2 := rfl

/-- The plane part of the standard marking. -/
theorem capsuleMap_fst {a b : ℝ} (h : a ≤ b) (u : ℂ × ℝ) :
    (capsuleMap a b h u).1 = capsuleRadius a b (capsuleMap a b h u).2 • u.1 := rfl

/-- A smooth family of intervals gives a path of markings. -/
theorem isDiffeoPath_capsuleMap {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ∀ t, a t ≤ b t) : IsDiffeoPath fun t => capsuleMap (a t) (b t) (h t) := by
  have ha' : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => a q.1 := ha.comp contDiff_fst
  have hb' : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => b q.1 := hb.comp contDiff_fst
  have hm := (ha'.add hb').div_const 2
  have hl : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (b q.1 - a q.1) / 2 + 1 :=
    ((hb'.sub ha').div_const 2).add contDiff_const
  have hz := hm.add (hl.mul (contDiff_snd.comp contDiff_snd))
  exact ⟨((contDiff_capsuleRadius ha' hb' hz).smul (contDiff_fst.comp contDiff_snd)).prodMk hz,
    (((contDiff_capsuleRadius ha' hb' (contDiff_snd.comp contDiff_snd)).inv
      fun q => (capsuleRadius_pos (h q.1) _).ne').smul (contDiff_fst.comp contDiff_snd)).prodMk
        (((contDiff_snd.comp contDiff_snd).sub hm).div hl fun q => by linarith [h q.1])⟩

/-- The two sides of the profile of a capsule in a point of the marking. -/
theorem profile_capsuleMap {a b : ℝ} (h : a ≤ b) (u : ℂ × ℝ) :
    ‖(capsuleMap a b h u).1‖ ^ 2 = (((b - a) / 2 + 1) ^ 2 *
        (capFactor (a - (capsuleMap a b h u).2) * capFactor ((capsuleMap a b h u).2 - b))) *
          ‖u.1‖ ^ 2 ∧
      capProfile (a - (capsuleMap a b h u).2) * capProfile ((capsuleMap a b h u).2 - b) =
        (((b - a) / 2 + 1) ^ 2 *
          (capFactor (a - (capsuleMap a b h u).2) * capFactor ((capsuleMap a b h u).2 - b))) *
            (1 - u.2 ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [capsuleMap_fst, norm_smul, Real.norm_of_nonneg (capsuleRadius_pos h _).le, mul_pow,
      capsuleRadius, mul_pow, Real.sq_sqrt (mul_pos (Canon.Alexander.capFactor_pos _)
        (Canon.Alexander.capFactor_pos _)).le]
  · rw [Canon.Alexander.capProfile_eq_mul, Canon.Alexander.capProfile_eq_mul, capsuleMap_snd]
    ring

/-- The standard marking marks the capsule. -/
theorem capsuleMap_mem_iff {a b : ℝ} (h : a ≤ b) (u : ℂ × ℝ) :
    (capsuleMap a b h u ∈ capsule a b ↔ u ∈ unitBall) ∧
      (‖(capsuleMap a b h u).1‖ ^ 2 = capProfile (a - (capsuleMap a b h u).2) *
        capProfile ((capsuleMap a b h u).2 - b) ↔ u ∈ roundSphere) := by
  obtain ⟨e1, e2⟩ := profile_capsuleMap h u
  have hk : 0 < ((b - a) / 2 + 1) ^ 2 *
      (capFactor (a - (capsuleMap a b h u).2) * capFactor ((capsuleMap a b h u).2 - b)) :=
    mul_pos (pow_pos (by linarith) 2)
      (mul_pos (Canon.Alexander.capFactor_pos _) (Canon.Alexander.capFactor_pos _))
  constructor
  · show ‖(capsuleMap a b h u).1‖ ^ 2 ≤ _ ↔ ‖u.1‖ ^ 2 + u.2 ^ 2 ≤ 1
    rw [e1, e2, mul_le_mul_iff_of_pos_left hk, le_sub_iff_add_le]
  · show _ ↔ ‖u.1‖ ^ 2 + u.2 ^ 2 = 1
    rw [e1, e2, mul_right_inj' hk.ne', eq_sub_iff_add_eq]

/-- The image of the unit ball. -/
theorem image_capsuleMap {a b : ℝ} (h : a ≤ b) :
    capsuleMap a b h '' unitBall = capsule a b := by
  ext p
  obtain ⟨u, rfl⟩ := (capsuleMap a b h).surjective p
  exact ⟨fun ⟨u', hu', e⟩ => (capsuleMap a b h).injective e ▸
    (capsuleMap_mem_iff h u').1.2 hu', fun hp => ⟨u, (capsuleMap_mem_iff h u).1.1 hp, rfl⟩⟩

/-- The product of the two profiles is one of them on each side. -/
theorem capsule_profile_eq (a b z : ℝ) :
    (z ≤ b → capProfile (a - z) * capProfile (z - b) = capProfile (a - z)) ∧
      (a ≤ z → capProfile (a - z) * capProfile (z - b) = capProfile (z - b)) :=
  ⟨fun hz => by rw [Canon.Alexander.capProfile_of_nonpos (sub_nonpos.2 hz), mul_one],
    fun hz => by rw [Canon.Alexander.capProfile_of_nonpos (sub_nonpos.2 hz), one_mul]⟩

/-- The puck is a capsule. -/
theorem capsule_eq_puckBall : capsule (-3) (-2) = puckBall := by
  ext p
  rw [capsule, puckBall, mem_ofPred_eq, mem_ofPred_eq, sub_neg_eq_add]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have h0 : 0 ≤ capProfile (-3 - p.2) * capProfile (p.2 + 2) := (sq_nonneg _).trans h
  constructor <;> by_contra hc <;> rw [not_le] at hc
  · rw [Canon.Alexander.capProfile_of_nonpos (by linarith : p.2 + 2 ≤ 0), mul_one,
      Canon.Alexander.capProfile_eq_mul] at h0
    exact h0.not_gt (mul_neg_of_neg_of_pos (by linarith) (Canon.Alexander.capFactor_pos _))
  · rw [Canon.Alexander.capProfile_of_nonpos (by linarith : -3 - p.2 ≤ 0), one_mul,
      Canon.Alexander.capProfile_eq_mul] at h0
    exact h0.not_gt (mul_neg_of_neg_of_pos (by linarith) (Canon.Alexander.capFactor_pos _))

/-- The marking of the puck ball is a puck. -/
theorem isPuck_capsuleMap : IsPuck (capsuleMap (-3) (-2) (by norm_num)) :=
  ⟨fun p => by rw [capsuleMap_snd]; norm_num,
    fun p => ⟨_, capsuleRadius_pos (by norm_num) _, capsuleMap_fst _ p⟩,
    (image_capsuleMap _).trans capsule_eq_puckBall⟩

/-- The boundary of a capsule: the cylinder and the two caps. -/
theorem frontier_capsule {a b : ℝ} (h : a ≤ b) :
    frontier (capsule a b) = capBelow a ∪ cylinder (Icc a b) ∪ capAbove b := by
  rw [← image_capsuleMap h, frontier_image]
  ext p
  obtain ⟨u, rfl⟩ : ∃ u, capsuleMap a b h u = p := (capsuleMap a b h).surjective p
  refine (capsuleMap a b h).injective.mem_set_image.trans ?_
  rw [← (capsuleMap_mem_iff h u).2]
  set p := capsuleMap a b h u
  obtain ⟨hlo, hhi⟩ := capsule_profile_eq a b p.2
  constructor
  · intro he
    rcases le_or_gt p.2 a with h1 | h1
    · exact Or.inl (Or.inl ⟨h1, he.trans (hlo (h1.trans h))⟩)
    rcases le_or_gt b p.2 with h2 | h2
    · exact Or.inr ⟨h2, he.trans (hhi h1.le)⟩
    · rw [hhi h1.le, Canon.Alexander.capProfile_of_nonpos (by linarith),
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at he
      exact Or.inl (Or.inr ⟨he, h1.le, h2.le⟩)
  · rintro ((⟨h1, he⟩ | ⟨he, h1, h2⟩) | ⟨h1, he⟩)
    · exact he.trans (hlo (h1.trans h)).symm
    · rw [hhi h1, Canon.Alexander.capProfile_of_nonpos (by linarith), he, one_pow]
    · exact he.trans (hhi (h.trans h1)).symm

/-- The flip of space turning the two caps of a cut into each other. -/
def flipSpace : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv :=
    { toFun := Cut.flipPoint
      invFun := Cut.flipPoint
      left_inv := Cut.flipPoint_flipPoint
      right_inv := Cut.flipPoint_flipPoint }
  contMDiff_toFun :=
    ((Cut.conjPlane.contDiff.comp contDiff_fst).prodMk contDiff_snd.neg).contMDiff
  contMDiff_invFun :=
    ((Cut.conjPlane.contDiff.comp contDiff_fst).prodMk contDiff_snd.neg).contMDiff

/-- It is the flip of points. -/
@[simp] theorem flipSpace_apply (p : ℂ × ℝ) : flipSpace p = Cut.flipPoint p := rfl

/-- The flip turns a capsule over. -/
theorem image_flipSpace_capsule (a b : ℝ) : flipSpace '' capsule a b = capsule (-b) (-a) := by
  show Cut.flipPoint '' capsule a b = _
  rw [image_eq_preimage_of_inverse Cut.flipPoint_flipPoint Cut.flipPoint_flipPoint]
  ext p
  simp only [capsule, Cut.flipPoint, Cut.conjPlane, mem_preimage, mem_ofPred_eq]
  rw [show a - -p.2 = p.2 - -a by ring, show -p.2 - b = -b - p.2 by ring]
  simp [mul_comm]

/-- The standard markings turn over with their intervals. -/
theorem capsuleMap_flip {a b : ℝ} (h : a ≤ b) (u : ℂ × ℝ) :
    flipSpace (capsuleMap a b h u) = capsuleMap (-b) (-a) (neg_le_neg h) (flipSpace u) := by
  have hs : (capsuleMap (-b) (-a) (neg_le_neg h) (flipSpace u)).2 = -(capsuleMap a b h u).2 := by
    rw [capsuleMap_snd, capsuleMap_snd]
    simp only [flipSpace_apply, Cut.flipPoint]
    ring
  refine Prod.ext ?_ hs.symm
  show Cut.conjPlane (capsuleMap a b h u).1 = _
  rw [capsuleMap_fst, capsuleMap_fst, hs]
  have hr : capsuleRadius (-b) (-a) (-(capsuleMap a b h u).2) =
      capsuleRadius a b (capsuleMap a b h u).2 := by
    simp only [capsuleRadius]
    rw [mul_comm (capFactor (-b - -(capsuleMap a b h u).2))]
    ring_nf
  rw [hr]
  exact map_smul Complex.conjCLE _ _

/-- On the unit ball the flip is isotopic to the identity. -/
theorem exists_flip_path : ∃ F : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath F ∧
    (∀ t, F t '' unitBall = unitBall) ∧ F 0 = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ ∧
      F 1 = flipSpace := by
  set f : ℝ → ℂ × ℝ → ℂ × ℝ := fun θ p =>
    ((p.1.re : ℂ) + ((Real.cos θ * p.1.im - Real.sin θ * p.2 : ℝ) : ℂ) * Complex.I,
      Real.sin θ * p.1.im + Real.cos θ * p.2)
  have hf : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => f q.1 q.2 := by
    have hre : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.1.re :=
      Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have him : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.1.im :=
      Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hs := Real.contDiff_sin (n := ∞).comp (contDiff_fst (F := ℂ × ℝ))
    have hc := Real.contDiff_cos (n := ∞).comp (contDiff_fst (F := ℂ × ℝ))
    exact ((Complex.ofRealCLM.contDiff.comp hre).add ((Complex.ofRealCLM.contDiff.comp
      ((hc.mul him).sub (hs.mul (contDiff_snd.comp contDiff_snd)))).mul contDiff_const)).prodMk
      ((hs.mul him).add (hc.mul (contDiff_snd.comp contDiff_snd)))
  have hfθ : ∀ θ, ContDiff ℝ ∞ (f θ) := fun θ => hf.comp (contDiff_const.prodMk contDiff_id)
  have hinv : ∀ θ p, f (-θ) (f θ p) = p := fun θ p => by
    obtain ⟨x, z⟩ := p
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [f]
    · simp [f, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      linear_combination x.im * Real.sin_sq_add_cos_sq θ
    · simp [f, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      linear_combination z * Real.sin_sq_add_cos_sq θ
  let R : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toFun := f (Real.pi * t)
      invFun := f (-(Real.pi * t))
      left_inv := hinv _
      right_inv := fun p => by simpa using hinv (-(Real.pi * t)) p
      contMDiff_toFun := (hfθ _).contMDiff
      contMDiff_invFun := (hfθ _).contMDiff }
  refine ⟨R, ⟨hf.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd),
    hf.comp ((contDiff_const.mul contDiff_fst).neg.prodMk contDiff_snd)⟩, fun t => ?_,
    Diffeomorph.ext fun p => ?_, Diffeomorph.ext fun p => ?_⟩
  · have key : ∀ θ p, sqNorm (f θ p) = sqNorm p := fun θ p => by
      simp [sqNorm, f, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
      linear_combination (p.1.im ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq θ
    ext q
    obtain ⟨p, rfl⟩ := (R t).surjective q
    show R t p ∈ _ '' unitBall ↔ sqNorm (f _ p) ≤ 1
    rw [key]
    exact (R t).injective.mem_set_image
  · show f (Real.pi * 0) p = p
    exact Prod.ext (Complex.ext (by simp [f]) (by simp [f])) (by simp [f])
  · show f (Real.pi * 1) p = Cut.flipPoint p
    simp only [Cut.flipPoint, Cut.conjPlane]
    exact Prod.ext (Complex.ext (by simp [f]) (by simp [f])) (by simp [f])

/-- Flipping first does not change the class of a marking. -/
theorem markingEquiv_flipSpace_trans (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    MarkingEquiv (flipSpace.trans φ) φ := by
  obtain ⟨F, hF, himg, h0, h1⟩ := exists_flip_path
  have h := MarkingEquiv.of_path (hF.trans_const φ) fun t _ => by
    rw [image_trans, image_trans, himg, himg]
  rw [h0, h1] at h
  exact h.symm.trans (.of_eqOn fun _ _ => rfl)

/-- The profile is below its value at a depth exactly beyond it. -/
theorem capProfile_le_iff {y w : ℝ} (hy : 0 ≤ y) : capProfile y ≤ capProfile w ↔ w ≤ y := by
  refine ⟨fun h => not_lt.1 fun hlt => h.not_gt ?_, fun h =>
    Canon.Alexander.antitone_capProfile h⟩
  exact strictAntiOn_of_deriv_neg (convex_Ici 0)
    Canon.Alexander.contDiff_capProfile.continuous.continuousOn
    (fun x hx => Canon.Alexander.deriv_capProfile_neg (by simpa using hx)) hy (hy.trans hlt.le) hlt

/-- **A model push stretches the capsule above the neck to the one through it.** -/
theorem IsPushModel.markingEquiv_capsuleMap {χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hχ : IsPushModel χ) :
    MarkingEquiv ((capsuleMap 2 3 (by norm_num)).trans χ) (capsuleMap (-3) 3 (by norm_num)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  obtain ⟨X, hX, hXfst, hXm, -, hX0, hX1, hXsnd⟩ :=
    exists_verticalPath (χ₀ := Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (fun _ => rfl) h1
      (fun _ => strictMono_id) h2 (fun _ _ => rfl) h3
  set σ := Real.smoothTransition
  have ha : ∀ t, 2 - 5 * σ t ≤ 3 := fun t => by linarith [Real.smoothTransition.nonneg t]
  have himg : ∀ t, X t '' capsule 2 3 = capsule (2 - 5 * σ t) 3 := fun t => by
    have key : ∀ p, X t p ∈ capsule (2 - 5 * σ t) 3 ↔ p ∈ capsule 2 3 := fun ⟨x, z⟩ => by
      have hz : (X t (x, z)).2 = (1 - σ t) * z + σ t * (χ (x, z)).2 := hXsnd t (x, z)
      -- from height five halves up nothing moves
      have htop : ∀ w : ℝ, 5 / 2 ≤ w → X t (x, w) = (x, w) := fun w hw => Prod.ext (hXfst t _) (by
        rw [hXsnd, h3 (x, w) fun hm => not_lt.2 hw hm.2.2]
        show (1 - σ t) * w + σ t * w = w
        ring)
      have hbelow : z ≤ 5 / 2 → (X t (x, z)).2 ≤ 5 / 2 := fun hle => by
        have : (X t (x, z)).2 ≤ (X t (x, 5 / 2)).2 := (hXm t x).monotone hle
        rwa [htop _ le_rfl] at this
      have mem : ∀ {a w : ℝ}, a ≤ 3 → ((x, w) ∈ capsule a 3 ↔
          ‖x‖ ^ 2 ≤ capProfile (a - w) ∧ ‖x‖ ^ 2 ≤ capProfile (w - 3)) := fun {a w} ha' => by
        show ‖x‖ ^ 2 ≤ _ ↔ _
        rcases le_or_gt w 3 with hw | hw
        · rw [(capsule_profile_eq a 3 w).1 hw,
            Canon.Alexander.capProfile_of_nonpos (sub_nonpos.2 hw)]
          exact ⟨fun hh => ⟨hh, hh.trans (Canon.Alexander.capProfile_le_one _)⟩, And.left⟩
        · rw [(capsule_profile_eq a 3 w).2 (ha'.trans hw.le),
            Canon.Alexander.capProfile_of_nonpos (by linarith : a - w ≤ 0)]
          exact ⟨fun hh => ⟨hh.trans (Canon.Alexander.capProfile_le_one _), hh⟩, And.right⟩
      rw [show X t (x, z) = (x, (X t (x, z)).2) from Prod.ext (hXfst t _) rfl, mem (ha t),
        mem (by norm_num)]
      refine and_congr ?_ ?_
      · rcases le_or_gt (‖x‖ ^ 2) 1 with hx | hx
        swap
        · exact iff_of_false (fun hh => hx.not_ge (hh.trans (Canon.Alexander.capProfile_le_one _)))
            fun hh => hx.not_ge (hh.trans (Canon.Alexander.capProfile_le_one _))
        -- the lowered cap is met at the lowered height
        obtain ⟨y, hy, hxy⟩ := intermediate_value_Icc' zero_le_one
          Canon.Alexander.contDiff_capProfile.continuous.continuousOn
          (show ‖x‖ ^ 2 ∈ Icc (capProfile 1) (capProfile 0) from
            ⟨by simp [Canon.Alexander.capProfile_eq_mul], by
              rwa [Canon.Alexander.capProfile_of_nonpos le_rfl]⟩)
        have hlo : X t (x, 2 - y) = (x, 2 - y - 5 * σ t) := Prod.ext (hXfst t _) (by
          rw [hXsnd, h4 (x, 2 - y) ((sq_le_one_iff₀ (norm_nonneg _)).1 hx)
            ⟨by linarith [hy.2], by linarith [hy.1]⟩]
          show (1 - σ t) * (2 - y) + σ t * (2 - y - 5) = _
          ring)
        rw [← hxy, capProfile_le_iff hy.1, capProfile_le_iff hy.1]
        have hmono := (hXm t x).le_iff_le (a := 2 - y) (b := z)
        simp only [hlo] at hmono
        constructor <;> intro hh
        · linarith [hmono.1 (by linarith)]
        · linarith [hmono.2 (by linarith)]
      · rcases le_or_gt z (5 / 2) with hle | hgt
        · rw [Canon.Alexander.capProfile_of_nonpos (by linarith [hbelow hle]),
            Canon.Alexander.capProfile_of_nonpos (by linarith)]
        · rw [htop z hgt.le]
    ext q
    obtain ⟨p, rfl⟩ := (X t).surjective q
    exact (X t).injective.mem_set_image.trans (key p).symm
  have := markingEquiv_of_paths
    (hX.const_trans (capsuleMap 2 3 (by norm_num)))
    (isDiffeoPath_capsuleMap (a := fun t => 2 - 5 * σ t) (b := fun _ => 3)
      (contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)) contDiff_const ha)
    (fun t _ => by rw [image_trans, image_capsuleMap, himg, image_capsuleMap])
    (.of_eqOn fun u _ => by
      show X 0 (capsuleMap 2 3 _ u) = capsuleMap (2 - 5 * σ 0) 3 _ u
      simp [hX0, σ])
  rw [hX1] at this
  simpa [σ, show (2 : ℝ) - 5 = -3 by norm_num] using this

end HandleCalculus.Gamma4

end
