/-
The complement of the Hopf link as a collar of tori, filled at both ends.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.TightWeb.Shell
import Canon.Lemmas.FurtherProofs.TightWeb.SolidTube
import Canon.Lemmas.FurtherProofs.TightWeb.TorusCut
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry.Tubes

/-!
# The complement of the Hopf link

The three-sphere without the Hopf link is the product of a torus and a line.  Two solid tori fill
its ends.

## Main results

* `FurtherProofs.TightWeb.range_hopfCollar`: the collar is the complement.
* `FurtherProofs.TightWeb.preserves_hopfCollar`: it keeps the orientation.
* `FurtherProofs.TightWeb.exists_hopfTubes`: the two solid tori.
* `FurtherProofs.TightWeb.exists_disjoint_hopfTubes`: disjoint solid tori.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff
open Knot.SphereTube (zCoord wCoord)
open SeibergWitten.TorsionSide (isLocalDiffeomorph_apply_arg isLocalDiffeomorph_punctMap
  punctMap_injective)
open SeibergWitten.TorsionSide.Unknot

namespace FurtherProofs.TightWeb

theorem mem_hopfLink_iff {x : S3} : x ∈ hopfLink ↔
    zCoord (x : EuclideanSpace ℝ (Fin 4)) = 0 ∨ wCoord (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  simp [hopfLink, zCoord, wCoord, Complex.ext_iff]

/-- The collar of the complement of the Hopf link, as a part of the tube of one of its circles. -/
theorem hopfCollar_eq_linePoint : hopfCollar = linePoint := by
  funext ⟨⟨a, b⟩, s⟩
  have h1 : √(Real.exp s ^ 2 + 1) = Real.exp s * √(1 + Real.exp (-s) ^ 2) := by
    have h : Real.exp s ^ 2 + 1 = Real.exp s ^ 2 * (1 + Real.exp (-s) ^ 2) := by
      rw [mul_add, mul_one, ← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow]
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos s).le]
  have h2 : (√(Real.exp s ^ 2 + 1))⁻¹ * Real.exp s = (√(1 + Real.exp (-s) ^ 2))⁻¹ := by
    rw [h1]
    field_simp
  have h3 : (√(Real.exp s ^ 2 + 1))⁻¹ = (√(1 + Real.exp (-s) ^ 2))⁻¹ * Real.exp (-s) := by
    rw [← h2, Real.exp_neg]
    field_simp
  refine ext_coord ?_ ?_
  · rw [zCoord_punctMap, ← h2]
    apply Complex.ext <;> simp [hopfCollar, zCoord, mul_assoc, Complex.exp_ofReal_re]
  · rw [wCoord_punctMap, ← h3]
    apply Complex.ext <;> simp [hopfCollar, wCoord]

theorem isLocalDiffeomorph_hopfCollar :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ hopfCollar :=
  hopfCollar_eq_linePoint ▸ isLocalDiffeomorph_punctMap (Knot.SphereTube.tube 0) 0

theorem injective_hopfCollar : Injective hopfCollar :=
  hopfCollar_eq_linePoint ▸ fun _ _ h => (punctMap_injective (Knot.SphereTube.tube 0) h).2

theorem range_hopfCollar : range hopfCollar = hopfLinkᶜ := by
  ext x
  rw [hopfCollar_eq_linePoint, mem_compl_iff, mem_hopfLink_iff, not_or]
  refine ⟨?_, fun h => exists_punctMap_eq h.1 h.2⟩
  rintro ⟨p, rfl⟩
  exact ⟨zCoord_punctMap_ne_zero p, wCoord_punctMap_ne_zero p⟩

/-- The collar keeps the orientation. -/
theorem preserves_hopfCollar : (Surface.torusOrientation.prod Manifold3.realLine).Preserves
    (Manifold.sphereOrientation 3) hopfCollar := by
  have h1 : hopfCollar = shell (Knot.SphereTube.tube 0) id 0 := by
    rw [hopfCollar_eq_linePoint]
    funext p
    exact congrArg (fun z => Knot.SphereTube.tube 0 0 (Complex.arg p.1.1, z)) Complex.real_smul
  rw [h1]
  exact preserves_shell (Knot.SphereTube.preservesOrientation_tube 0) contDiff_id (by simp) 0

/-- The sum of two coordinates in the collar. -/
theorem coe_hopfCollar_add (a b : Circle) (x : ℝ) :
    (hopfCollar ((a, b), x) : EuclideanSpace ℝ (Fin 4)) 0 +
      (hopfCollar ((a, b), x) : EuclideanSpace ℝ (Fin 4)) 2 =
        (Real.exp x * (a : ℂ).re + (b : ℂ).re) / √(Real.exp x ^ 2 + 1) := by
  simp only [hopfCollar, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_add, div_eq_inv_mul]
  rfl

/-- The tori near the two circles lie off the small ball. -/
theorem hopfCollar_mem_hopfCap {x : ℝ} (hx : 1 < |x|) (z : Circle × Circle) :
    hopfCollar (z, x) ∈ hopfCap := by
  obtain ⟨a, b⟩ := z
  have hre (z : Circle) : -1 ≤ (z : ℂ).re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z))
  have ht := Real.exp_pos x
  have h1 : 0 < √(Real.exp x ^ 2 + 1) := by positivity
  have h2 : Real.exp x + 1 < 7 / 5 * √(Real.exp x ^ 2 + 1) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rcases lt_abs.1 hx with h | h
    · nlinarith [Real.add_one_le_exp x]
    · have h3 := Real.add_one_le_exp (-x)
      have h4 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
  change (-(7 / 5) : ℝ) < _
  rw [coe_hopfCollar_add, lt_div_iff₀ h1]
  nlinarith [hre a, hre b]

/-- The small ball contains a part of the collar. -/
theorem hopfCollar_notMem_hopfCap {s t x : ℝ} (hs : |s| ≤ 1 / 16) (ht : |t| ≤ 1 / 16)
    (hx : |x| ≤ 1 / 16) :
    hopfCollar ((Circle.exp (s + Real.pi), Circle.exp (t + Real.pi)), x) ∉ hopfCap := by
  have hcos : ∀ s : ℝ, |s| ≤ 1 / 16 → (Circle.exp (s + Real.pi) : ℂ).re ≤ -(511 / 512) :=
    fun s hs => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi]
      have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
      have h2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
      linarith
  have h0 := Real.exp_pos x
  have h1 : 0 < √(Real.exp x ^ 2 + 1) := by positivity
  rw [abs_le] at hx
  have h2 : 15 / 16 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h3 : Real.exp x ≤ 16 / 15 := by
    have h3 := Real.add_one_le_exp (-x)
    have h4 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have h4 : 7 / 5 * √(Real.exp x ^ 2 + 1) ≤ 511 / 512 * (Real.exp x + 1) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  change ¬(-(7 / 5) : ℝ) < _
  rw [coe_hopfCollar_add, not_lt, div_le_iff₀ h1]
  nlinarith [hcos s hs, hcos t ht]

/-- **The complement of the Hopf link** is a collar of tori.  Two solid tori fill its ends. -/
theorem exists_hopfTubes : ∃ C : Bool → Circle × ℂ → S3, IsFilled hopfCollar (C true) ∧
    IsFilled (fun p => hopfCollar (p.1.swap, -p.2)) (C false) ∧
    (⋃ k, range fun a => C k (a, 0)) = hopfLink ∧ ∀ a b, C true (a, 0) ≠ C false (b, 0) := by
  set T := Knot.SphereTube.tube 0
  let D : Circle × ℂ → S3 := fun q => T 0 (Complex.arg q.1, q.2)
  have hD : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ D := isLocalDiffeomorph_apply_arg T 0
  have hDi : Injective D := fun p q h => by
    obtain ⟨-, hw, m, hm⟩ := T.injective h
    refine Prod.ext ?_ hw
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have hDl : ∀ (a b : Circle) (s : ℝ), D (a, Real.exp (-s) * b) = linePoint ((a, b), s) :=
    fun a b s => congrArg (fun z => T 0 (Complex.arg a, z)) (Complex.real_smul).symm
  have hDz : ∀ q, zCoord (D q : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun q => zCoord_tubeMap_ne_zero _ _
  have hDw : ∀ a, wCoord (D (a, 0) : EuclideanSpace ℝ (Fin 4)) = 0 := fun a =>
    (wCoord_tubeMap _ _).trans (mul_zero _)
  rw [hopfCollar_eq_linePoint]
  refine ⟨fun k => bif k then D else exchange ∘ D, ⟨hD, hDi, hDl⟩,
    ⟨exchange.isLocalDiffeomorph.comp' hD, exchange.injective.comp hDi, fun a b s =>
      (congrArg exchange (hDl a b s)).trans (exchange_punctMap a b s)⟩, ?_, fun a b h => ?_⟩
  · ext x
    rw [mem_hopfLink_iff, mem_iUnion]
    have key : ∀ x : S3, wCoord (x : EuclideanSpace ℝ (Fin 4)) = 0 → ∃ a, D (a, 0) = x :=
      fun x hx => by
        obtain ⟨t, v, rfl⟩ := exists_tubeMap_eq (x := x) fun hz => by
          simpa [hx, hz] using norm_sq_add_norm_sq x
        rw [wCoord_tubeMap] at hx
        obtain rfl := (mul_eq_zero.1 hx).resolve_left (Complex.ofReal_ne_zero.2 (by positivity))
        exact ⟨Circle.exp t, T.apply_arg_exp 0 t 0⟩
    constructor
    · rintro ⟨_ | _, a, rfl⟩
      · exact Or.inl ((zCoord_exchange _).trans (hDw a))
      · exact Or.inr (hDw a)
    · rintro (hx | hx)
      · obtain ⟨a, ha⟩ := key (exchange x) ((wCoord_exchange x).trans hx)
        exact ⟨false, a, (congrArg exchange ha).trans (exchange_exchange x)⟩
      · obtain ⟨a, ha⟩ := key x hx
        exact ⟨true, a, ha⟩
  · exact hDz (a, 0) ((congrArg (fun x : S3 => zCoord (x : EuclideanSpace ℝ (Fin 4))) h).trans
      ((zCoord_exchange _).trans (hDw b)))

/-- A change of the heights of the tori, which squeezes an interval. -/
theorem exists_heights : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s, 0 < deriv g s) ∧ Surjective g ∧
    (∀ s ∈ Icc (-4 : ℝ) (-1), |g s| ≤ 1 / 16) ∧ (∀ s, s ≤ -5 + Real.log 2 → g s = s + 3) ∧
      ∀ s, -Real.log 2 ≤ s → g s = s + 2 := by
  have h2 := Real.log_two_lt_d9
  obtain ⟨g₁, h1, h1d, h1a, h1b⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := -5 + Real.log 2) (b := -4) (α₀ := 1) (β₀ := 3) (α₁ := 1 / 24) (β₁ := 5 / 48) (by linarith)
    one_pos (by norm_num) (by linarith)
  obtain ⟨g₂, h2, h2d, h2a, h2b⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 1 / 16) (b := (5 / 2 - Real.log 2) / 24) (α₀ := 1) (β₀ := 0) (α₁ := 24) (β₁ := -(1 / 2))
    (by linarith) one_pos (by norm_num) (by linarith)
  have hd (s : ℝ) : HasDerivAt (g₂ ∘ g₁) (deriv g₂ (g₁ s) * deriv g₁ s) s :=
    ((h2.differentiable (by simp)) _).hasDerivAt.comp s ((h1.differentiable (by simp)) s).hasDerivAt
  have hlow : ∀ s, s ≤ -5 + Real.log 2 → (g₂ ∘ g₁) s = s + 3 := fun s hs => by
    rw [comp_apply, h1a s hs, h2a _ (by linarith)]
    ring
  have hhigh : ∀ s, -Real.log 2 ≤ s → (g₂ ∘ g₁) s = s + 2 := fun s hs => by
    rw [comp_apply, h1b s (by linarith), h2b _ (by linarith)]
    ring
  refine ⟨g₂ ∘ g₁, h2.comp h1, fun s => (hd s).deriv ▸ mul_pos (h2d _) (h1d _), ?_, fun s hs => ?_,
    hlow, hhigh⟩
  · refine (h2.comp h1).continuous.surjective
      ((Filter.tendsto_atTop_add_const_right _ 2 Filter.tendsto_id).congr' ?_)
      ((Filter.tendsto_atBot_add_const_right _ 3 Filter.tendsto_id).congr' ?_)
    · filter_upwards [Filter.eventually_ge_atTop (-Real.log 2)] with s hs using (hhigh s hs).symm
    · filter_upwards [Filter.eventually_le_atBot (-5 + Real.log 2)] with s hs using (hlow s hs).symm
  · have h3 : g₁ s = 1 / 24 * s + 5 / 48 := h1b s hs.1
    have h4 : g₁ s ≤ 1 / 16 := by linarith [hs.2]
    rw [comp_apply, h2a _ h4, one_mul, add_zero, abs_le]
    constructor <;> linarith [hs.1]

/-- **Disjoint tubes of the Hopf link.**  The tori in the collar `c` of its complement which have
heights from `-4` to `-1` lie off the tubes. -/
theorem exists_disjoint_hopfTubes :
    ∃ (g : ℝ → ℝ) (c : (Circle × Circle) × ℝ → S3) (W : Bool → Circle × ℂ → S3),
      (∀ p, c p = hopfCollar (p.1, g p.2)) ∧ Surjective g ∧
      (∀ s ∈ Icc (-4 : ℝ) (-1), |g s| ≤ 1 / 16) ∧
      (IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧ Injective c ∧
        range c = hopfLinkᶜ ∧ (Surface.torusOrientation.prod Manifold3.realLine).Preserves
          (Manifold.sphereOrientation 3) c) ∧
      (∀ k, IsOpenEmbedding (W k) ∧ IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (W k)) ∧
      (∀ k k' p q, W k p = W k' q → k = k') ∧ (⋃ k, range fun a => W k (a, 0)) = hopfLink ∧
      (∀ k q p, p.2 ∈ Icc (-4) (-1) → W k q ≠ c p) ∧
      (∀ (a b : Circle) (r : ℝ), 0 < r → r ≤ 2 → W false (a, r * b) = c ((b, a), -5 + Real.log r) ∧
        W true (a, r * b) = c ((a, b), -Real.log r)) ∧
      ∀ k (a b : Circle) (r : ℝ), 0 < r →
        ∃ x, 1 < |x| ∧ W k (a, r * b) = hopfCollar (if k then (a, b) else (b, a), x) := by
  obtain ⟨D, hDt, hDf, hDh, hDd⟩ := exists_hopfTubes
  obtain ⟨g, hg, hgd, hgs, hg1, hga, hgb⟩ := exists_heights
  obtain ⟨Wt, hte, htd, ht0, htr, hts⟩ := hDt.exists_tube 2
  obtain ⟨Wf, hfe, hfd, hf0, hfr, hfs⟩ := hDf.exists_tube 2
  let W : Bool → Circle × ℂ → S3 := fun k => bif k then Wt else Wf
  have hW0 : ∀ k a, W k (a, 0) = D k (a, 0) := by
    rintro (_ | _) a
    exacts [hf0 a, ht0 a]
  have harg : ∀ (b : Circle) (r : ℝ), 0 < r → Circle.exp (Complex.arg (r * b)) = b ∧
      (r * b : ℂ) ≠ 0 := fun b r hr => by
    rw [Complex.arg_real_mul _ hr, Circle.exp_arg]
    exact ⟨rfl, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero b)⟩
  have hWx : ∀ k (a b : Circle) (r : ℝ), 0 < r → ∃ x : ℝ, (if k then 1 < x else x < -1) ∧
      W k (a, r * b) = hopfCollar (if k then (a, b) else (b, a), x) := by
    rintro (_ | _) a b r hr
    · obtain ⟨s, hs, h1⟩ := hfs (a, r * b) (harg b r hr).2
      rw [(harg b r hr).1] at h1
      exact ⟨-s, by simp; linarith, h1⟩
    · obtain ⟨s, hs, h1⟩ := hts (a, r * b) (harg b r hr).2
      rw [(harg b r hr).1] at h1
      exact ⟨s, by simp; linarith, h1⟩
  have hW : ∀ k q, (q.2 = 0 ∧ W k q = D k (q.1, 0)) ∨
      ∃ z x, (if k then 1 < x else x < -1) ∧ W k q = hopfCollar (z, x) := fun k ⟨a, x⟩ => by
    by_cases h0 : x = 0
    · exact Or.inl ⟨h0, h0 ▸ hW0 k a⟩
    · obtain ⟨y, hy, h1⟩ := hWx k a (Circle.exp (Complex.arg x)) ‖x‖ (norm_pos_iff.2 h0)
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at h1
      exact Or.inr ⟨_, y, hy, h1⟩
  have hDc : ∀ k a p, D k (a, 0) ≠ hopfCollar p := fun k a p h =>
    range_hopfCollar.le (mem_range_self p) (hDh ▸ mem_iUnion.2 ⟨k, a, h⟩)
  let c : (Circle × Circle) × ℝ → S3 := hopfCollar ∘ Prod.map id g
  have hgp : (Surface.torusOrientation.prod Manifold3.realLine).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine) (Prod.map id g) :=
    Skein.Height.preserves_prodMap_id _ _ (hg.differentiable (by simp)) hgd
  have hgm : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map id g : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) :=
    contMDiff_id.prodMap hg.contMDiff
  have hcr : range c = hopfLinkᶜ := by
    rw [← range_hopfCollar]
    exact (surjective_id.prodMap hgs).range_comp _
  refine ⟨g, c, W, fun p => rfl, hgs, hg1,
    ⟨isLocalDiffeomorph_hopfCollar.comp' (hgp.isLocalDiffeomorph hgm),
      injective_hopfCollar.comp (injective_id.prodMap (strictMono_of_deriv_pos hgd).injective), hcr,
      fun p => (preserves_hopfCollar _).comp (hgp p)
        ((isLocalDiffeomorph_hopfCollar _).contMDiffAt.mdifferentiableAt (by simp))
        ((hgm p).mdifferentiableAt (by simp))⟩, ?_, fun k k' p q h => ?_, ?_,
    fun k q p hp h => ?_, fun a b r hr hr2 => ⟨(hfr a b r hr hr2).trans ?_,
      (htr a b r hr hr2).trans ?_⟩, fun k a b r hr => ?_⟩
  · rintro (_ | _)
    exacts [⟨hfe, hfd⟩, ⟨hte, htd⟩]
  · obtain ⟨-, h1⟩ | ⟨z, x, hx, h1⟩ := hW k p <;> obtain ⟨-, h2⟩ | ⟨z', x', hx', h2⟩ := hW k' q <;>
      rw [h1, h2] at h
    · cases k <;> cases k'
      · rfl
      · exact absurd h.symm (hDd _ _)
      · exact absurd h (hDd _ _)
      · rfl
    · exact absurd h (hDc _ _ _)
    · exact absurd h.symm (hDc _ _ _)
    · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (injective_hopfCollar h)
      cases k <;> cases k' <;> simp at hx hx' ⊢ <;> linarith
  · rw [← hDh]
    exact iUnion_congr fun k => congrArg range (funext (hW0 k))
  · obtain ⟨-, h1⟩ | ⟨z, x, hx, h1⟩ := hW k q
    · exact hDc _ _ _ (h1.symm.trans h)
    · have h2 := (Prod.ext_iff.1 (injective_hopfCollar (h1.symm.trans h))).2
      have h3 := abs_le.1 (hg1 _ hp)
      cases k <;> simp at hx h2 <;> linarith
  · refine congrArg (fun s => hopfCollar ((b, a), s)) ?_
    rw [hga _ (add_le_add_right (Real.log_le_log hr hr2) _)]
    ring
  · refine congrArg (fun s => hopfCollar ((a, b), s)) ?_
    rw [hgb _ (neg_le_neg (Real.log_le_log hr hr2))]
    ring
  · obtain ⟨x, hx, h1⟩ := hWx k a b r hr
    refine ⟨x, lt_abs.2 ?_, h1⟩
    cases k
    · exact Or.inr (by simp at hx; linarith)
    · exact Or.inl (by simpa using hx)

end FurtherProofs.TightWeb

end
