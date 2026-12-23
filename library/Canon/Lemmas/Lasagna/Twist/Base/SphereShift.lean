/-
Diffeomorphisms of the sphere that move the split centres and push into caps.
-/
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Shifts and pushes of the three-sphere

The direction in which a point of the unit sphere is seen from a point `c` inside it is a
diffeomorphism of the sphere, and so is the direction of its image under a stretch of the first
coordinate.  Both are smoothly isotopic to the identity.  Stretched enough, the points off a
neighbourhood of the equator `x₀ = 0` lie in the caps `1/2 < |x₀|`.

## Main results

* `Lasagna.exists_centreShift`: the sphere seen from an inner point.
* `Lasagna.exists_capPush`: the stretch into the caps.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

local instance factFinrankShift : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The direction of a nonzero vector has norm one. -/
theorem norm_inv_norm_smul {x : E4} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- A vector of the unit sphere is the direction of its positive multiples. -/
theorem inv_norm_smul_smul {q : E4} (hq : ‖q‖ = 1) {t : ℝ} (ht : 0 < t) :
    ‖t • q‖⁻¹ • t • q = q := by
  rw [norm_smul, hq, mul_one, Real.norm_of_nonneg ht.le, inv_smul_smul₀ ht.ne']

/-- A map of the sphere given by a smooth family of nonzero vectors of `ℝ⁴` is smooth. -/
theorem contMDiff_direction {F : ℝ → E4 → E4} (hF : ContDiff ℝ ∞ fun p : ℝ × E4 => F p.1 p.2)
    (hne : ∀ s (q : S3), F s q ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 =>
      (⟨‖F p.1 p.2‖⁻¹ • F p.1 p.2,
        mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul (hne p.1 p.2))⟩ : S3) := by
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E4) ∞
      fun p : ℝ × S3 => (p.1, (p.2 : E4)) :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd)
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      fun p : ℝ × S3 => ‖F p.1 p.2‖⁻¹ • F p.1 p.2 := fun p => by
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × E4 => ‖F x.1 x.2‖⁻¹ • F x.1 x.2) (p.1, (p.2 : E4)) :=
      ((hF.contDiffAt.norm ℝ (hne p.1 p.2)).inv (norm_ne_zero_iff.2 (hne p.1 p.2))).smul
        hF.contDiffAt
    exact (h1.contMDiffAt.comp p (hpair p) :)
  exact h.codRestrict_sphere _

/-- Each map of such a family is smooth. -/
theorem contMDiff_direction_slice {F : ℝ → E4 → E4}
    (hF : ContDiff ℝ ∞ fun p : ℝ × E4 => F p.1 p.2) (hne : ∀ s (q : S3), F s q ≠ 0) (s : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun q : S3 =>
      (⟨‖F s q‖⁻¹ • F s q,
        mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul (hne s q))⟩ : S3) := by
  have hsl : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun q : S3 => (s, q) :=
    contMDiff_const.prodMk contMDiff_id
  exact ((contMDiff_direction hF hne).comp hsl :)

/-- A family of diffeomorphisms of the sphere from two smooth families of nonzero vectors whose
directions are inverse, the identity at time zero, gives an isotopy from the identity. -/
theorem exists_directionDiffeo {F G : ℝ → E4 → E4}
    (hF : ContDiff ℝ ∞ fun p : ℝ × E4 => F p.1 p.2) (hG : ContDiff ℝ ∞ fun p : ℝ × E4 => G p.1 p.2)
    (hFne : ∀ s (q : S3), F s q ≠ 0) (hGne : ∀ s (q : S3), G s q ≠ 0)
    (hGF : ∀ s (q : S3), ‖G s (‖F s q‖⁻¹ • F s q)‖⁻¹ • G s (‖F s q‖⁻¹ • F s q) = (q : E4))
    (hFG : ∀ s (q : S3), ‖F s (‖G s q‖⁻¹ • G s q)‖⁻¹ • F s (‖G s q‖⁻¹ • G s q) = (q : E4))
    (h0 : ∀ q : S3, ‖F 0 q‖⁻¹ • F 0 q = (q : E4)) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ q : S3, (g q : E4) = ‖F 1 q‖⁻¹ • F 1 q := by
  let Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun s =>
    { toFun := fun q =>
        ⟨‖F s q‖⁻¹ • F s q, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul (hFne s q))⟩
      invFun := fun q =>
        ⟨‖G s q‖⁻¹ • G s q, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul (hGne s q))⟩
      left_inv := fun q => Subtype.ext (hGF s q)
      right_inv := fun q => Subtype.ext (hFG s q)
      contMDiff_toFun := contMDiff_direction_slice hF hFne s
      contMDiff_invFun := contMDiff_direction_slice hG hGne s }
  exact ⟨Ψ 1, .of_family (Ψ := Ψ) (contMDiff_direction hF hFne) (fun q => Subtype.ext (h0 q))
    fun _ => rfl, fun _ => rfl⟩

/-- The distance from `c` to the unit sphere in a direction. -/
def reach (c p : E4) : ℝ := -⟪c, p⟫ + Real.sqrt (⟪c, p⟫ ^ 2 + (1 - ‖c‖ ^ 2))

theorem reach_pos {c : E4} (hc : ‖c‖ < 1) (p : E4) : 0 < reach c p := by
  have hpos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have h : |⟪c, p⟫| < Real.sqrt (⟪c, p⟫ ^ 2 + (1 - ‖c‖ ^ 2)) :=
    (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hpos)
  rw [reach]
  exact neg_lt_iff_pos_add.1 (neg_lt_neg ((le_abs_self ⟪c, p⟫).trans_lt h))

theorem norm_add_reach_smul {c : E4} (hc : ‖c‖ < 1) {p : E4} (hp : ‖p‖ = 1) :
    ‖c + reach c p • p‖ = 1 := by
  have hpos : 0 ≤ ⟪c, p⟫ ^ 2 + (1 - ‖c‖ ^ 2) := by
    nlinarith [norm_nonneg c, sq_nonneg ⟪c, p⟫]
  have hs := Real.sq_sqrt hpos
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, real_inner_smul_right, norm_smul,
    hp, mul_one, Real.norm_eq_abs, sq_abs, reach]
  linear_combination hs

/-- On a ray from an inner point only one positive length reaches the sphere. -/
theorem eq_reach {c : E4} (hc : ‖c‖ < 1) {p : E4} (hp : ‖p‖ = 1) {t : ℝ} (ht : 0 < t)
    (h : ‖c + t • p‖ = 1) : t = reach c p := by
  have h' := norm_add_reach_smul hc hp
  have e : ∀ u : ℝ, ‖c + u • p‖ ^ 2 = ‖c‖ ^ 2 + 2 * u * ⟪c, p⟫ + u ^ 2 := fun u => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have e1 := e t
  have e2 := e (reach c p)
  rw [h] at e1
  rw [h'] at e2
  have hr := reach_pos hc p
  have hfac : (t - reach c p) * (2 * ⟪c, p⟫ + t + reach c p) = 0 := by
    linear_combination -e1 + e2
  rcases mul_eq_zero.1 hfac with h1 | h1
  · exact sub_eq_zero.1 h1
  · nlinarith [mul_pos ht hr, norm_nonneg c]

/-- **The sphere seen from an inner point.** -/
theorem exists_centreShift {c : E4} (hc : ‖c‖ < 1) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ q : S3, (g q : E4) = ‖(q : E4) - c‖⁻¹ • ((q : E4) - c) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, ‖σ s • c‖ < 1 := fun s => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg c)
      (Real.smoothTransition.le_one _)) hc
  let F : ℝ → E4 → E4 := fun s q => q - σ s • c
  let G : ℝ → E4 → E4 := fun s p => σ s • c + reach (σ s • c) p • p
  have hσc : ContDiff ℝ ∞ fun x : ℝ × E4 => σ x.1 • c :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const
  have hFd : ContDiff ℝ ∞ fun x : ℝ × E4 => F x.1 x.2 := contDiff_snd.sub hσc
  have hGd : ContDiff ℝ ∞ fun x : ℝ × E4 => G x.1 x.2 := by
    have hin : ContDiff ℝ ∞ fun x : ℝ × E4 => ⟪σ x.1 • c, x.2⟫ := hσc.inner ℝ contDiff_snd
    have hr : ContDiff ℝ ∞ fun x : ℝ × E4 => reach (σ x.1 • c) x.2 := by
      refine hin.neg.add (((hin.pow 2).add (contDiff_const.sub (hσc.norm_sq ℝ))).sqrt fun x => ?_)
      have := hσ x.1
      nlinarith [norm_nonneg (σ x.1 • c), sq_nonneg ⟪σ x.1 • c, x.2⟫]
    exact hσc.add (hr.smul contDiff_snd)
  have hFne : ∀ s (q : S3), F s q ≠ 0 := fun s q h => by
    have := hσ s
    rw [← sub_eq_zero.1 h, norm_eq_of_mem_sphere] at this
    exact lt_irrefl _ this
  have hG1 : ∀ s (p : E4), ‖p‖ = 1 → ‖G s p‖ = 1 := fun s p hp =>
    norm_add_reach_smul (hσ s) hp
  have hGne : ∀ s (q : S3), G s q ≠ 0 := fun s q h => by
    have := hG1 s q (norm_eq_of_mem_sphere q)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hGF : ∀ s (q : S3),
      ‖G s (‖F s q‖⁻¹ • F s q)‖⁻¹ • G s (‖F s q‖⁻¹ • F s q) = (q : E4) := fun s q => by
    set v := F s (q : E4)
    have hv : ‖v‖⁻¹ • v ∈ sphere (0 : E4) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul (hFne s q))
    have ht : ‖v‖ = reach (σ s • c) (‖v‖⁻¹ • v) := by
      refine eq_reach (hσ s) (mem_sphere_zero_iff_norm.1 hv) (norm_pos_iff.2 (hFne s q)) ?_
      rw [smul_inv_smul₀ (norm_ne_zero_iff.2 (hFne s q))]
      simp [v, F, norm_eq_of_mem_sphere]
    have e : G s (‖v‖⁻¹ • v) = (q : E4) := by
      simp only [G]
      rw [← ht, smul_inv_smul₀ (norm_ne_zero_iff.2 (hFne s q))]
      simp [v, F]
    rw [e, norm_eq_of_mem_sphere, inv_one, one_smul]
  have hFG : ∀ s (q : S3),
      ‖F s (‖G s q‖⁻¹ • G s q)‖⁻¹ • F s (‖G s q‖⁻¹ • G s q) = (q : E4) := fun s q => by
    rw [hG1 s q (norm_eq_of_mem_sphere q), inv_one, one_smul]
    simp only [F, G, add_sub_cancel_left]
    exact inv_norm_smul_smul (norm_eq_of_mem_sphere q) (reach_pos (hσ s) _)
  obtain ⟨g, hg, hge⟩ := exists_directionDiffeo hFd hGd hFne hGne hGF hFG
    fun q => by simp [F, σ, norm_eq_of_mem_sphere, Real.smoothTransition.zero]
  exact ⟨g, hg, fun q => by rw [hge]; simp [F, σ, Real.smoothTransition.one]⟩

/-- The stretch of the first coordinate. -/
def stretch (a : ℝ) (x : E4) : E4 := x + ((a - 1) * x 0) • EuclideanSpace.single 0 1

theorem stretch_apply_zero (a : ℝ) (x : E4) : stretch a x 0 = a * x 0 := by
  simp [stretch]
  ring

theorem stretch_stretch (a b : ℝ) (x : E4) : stretch a (stretch b x) = stretch (a * b) x := by
  rw [stretch, stretch_apply_zero, stretch, stretch]
  module

theorem stretch_smul (a t : ℝ) (x : E4) : stretch a (t • x) = t • stretch a x := by
  simp only [stretch, PiLp.smul_apply, smul_eq_mul]
  module

theorem norm_sq_stretch (a : ℝ) (x : E4) :
    ‖stretch a x‖ ^ 2 = ‖x‖ ^ 2 + (a ^ 2 - 1) * x 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_four]
  simp [stretch]
  ring

/-- **The stretch into the caps.** -/
theorem exists_capPush {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ q : S3, (δ ≤ (q : E4) 0 → 1 / 2 < (g q : E4) 0) ∧
        ((q : E4) 0 ≤ -δ → (g q : E4) 0 < -(1 / 2)) := by
  let a : ℝ := 1 + δ⁻¹
  have ha : 0 < a := by positivity
  let F : ℝ → E4 → E4 := fun s q => stretch (Real.exp (s * Real.log a)) q
  let G : ℝ → E4 → E4 := fun s q => stretch (Real.exp (-(s * Real.log a))) q
  have hd : ∀ {u : ℝ × E4 → ℝ}, ContDiff ℝ ∞ u →
      ContDiff ℝ ∞ fun x : ℝ × E4 => stretch (u x) x.2 := fun {u} hu =>
    contDiff_snd.add (((hu.sub contDiff_const).mul
      ((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.comp contDiff_snd)).smul
        contDiff_const)
  have hne : ∀ (b : ℝ), 0 < b → ∀ q : S3, stretch b (q : E4) ≠ 0 := fun b hb q h => by
    have h1 : stretch b⁻¹ (stretch b (q : E4)) = q := by
      rw [stretch_stretch, inv_mul_cancel₀ hb.ne']
      simp [stretch]
    rw [h] at h1
    exact ne_zero_of_mem_unit_sphere q (h1.symm.trans (by simp [stretch]))
  have hinv : ∀ b b' : ℝ, 0 < b → b' * b = 1 → ∀ q : S3,
      ‖stretch b' (‖stretch b (q : E4)‖⁻¹ • stretch b q)‖⁻¹ •
        stretch b' (‖stretch b (q : E4)‖⁻¹ • stretch b q) = (q : E4) := fun b b' hb hbb q => by
    rw [stretch_smul, stretch_stretch, hbb, show stretch 1 (q : E4) = q by simp [stretch]]
    exact inv_norm_smul_smul (norm_eq_of_mem_sphere q)
      (inv_pos.2 (norm_pos_iff.2 (hne b hb q)))
  obtain ⟨g, hg, hge⟩ := exists_directionDiffeo (F := F) (G := G)
    (hd (contDiff_fst.mul contDiff_const).exp)
    (hd (contDiff_fst.mul contDiff_const).neg.exp) (fun s => hne _ (Real.exp_pos _))
    (fun s => hne _ (Real.exp_pos _))
    (fun s => hinv _ _ (Real.exp_pos _) (by rw [← Real.exp_add]; simp))
    (fun s => hinv _ _ (Real.exp_pos _) (by rw [← Real.exp_add]; simp))
    (fun q => by simp [F, stretch, norm_eq_of_mem_sphere])
  refine ⟨g, hg, fun q => ?_⟩
  have e : F 1 (q : E4) = stretch a q := by simp [F, Real.exp_log ha]
  have hn : 0 < ‖stretch a (q : E4)‖ := norm_pos_iff.2 (hne a ha q)
  have hg0 : (g q : E4) 0 = a * (q : E4) 0 / ‖stretch a (q : E4)‖ := by
    rw [hge, e, PiLp.smul_apply, stretch_apply_zero, smul_eq_mul, inv_mul_eq_div]
  have hsq := norm_sq_stretch a (q : E4)
  rw [norm_eq_of_mem_sphere] at hsq
  have key : δ ≤ |(q : E4) 0| → ‖stretch a (q : E4)‖ < 2 * (a * |(q : E4) 0|) := fun h => by
    have h1 : 1 < a * |(q : E4) 0| := by
      have : a * δ = δ + 1 := by simp only [a]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left h ha.le]
    have h2 : |(q : E4) 0| ^ 2 = (q : E4) 0 ^ 2 := sq_abs _
    nlinarith [mul_pos (zero_lt_one.trans h1) (zero_lt_one.trans h1)]
  rw [hg0]
  constructor <;> intro h
  · have k := key (le_trans h (le_abs_self _))
    rw [abs_of_pos (hδ.trans_le h)] at k
    rw [lt_div_iff₀ hn]
    linarith
  · have k := key (le_trans (le_neg_of_le_neg h) (neg_le_abs _))
    rw [abs_of_neg (lt_of_le_of_lt h (neg_neg_of_pos hδ))] at k
    rw [div_lt_iff₀ hn]
    linarith

end Lasagna

end
