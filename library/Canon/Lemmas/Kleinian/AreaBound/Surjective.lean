/-
Barycentres of the images of the centres of a cover fill the disc.
-/
import Canon.Lemmas.Port.Topology.CircleInjective
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# The hulls of the centres of a cover fill the disc

A continuous map of the closed disc to itself that is injective on the circle into the circle is
given, and a cover of the open disc by open sets with centres in the closed disc, such that the
centres of the sets about a point tend to a point of the circle with it.  By a partition of unity
some continuous map sends each point into the convex hull of the images of the centres of the sets
about it; it extends the boundary map, so by Brouwer's theorem it is onto the open disc.

## Main results

* `Kleinian.AreaBound.subset_image_of_eqOn_sphere`: maps injective on the circle are onto.
* `Kleinian.AreaBound.exists_mem_convexHull`: the hulls fill the disc.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Kleinian.AreaBound

/-- A map of the closed disc to itself that is injective on the circle into the circle is onto
the open disc. -/
theorem subset_image_of_eqOn_sphere {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (hsph : MapsTo f (sphere 0 1) (sphere 0 1)) (hinj : InjOn f (sphere 0 1)) :
    ball (0 : ℂ) 1 ⊆ f '' closedBall 0 1 := by
  classical
  intro w hw
  by_contra hmiss
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hne : ∀ x ∈ closedBall (0 : ℂ) 1, f x - w ≠ 0 := fun x hx h =>
    hmiss ⟨x, hx, sub_eq_zero.1 h⟩
  let dir : ℂ → ℂ := fun p => p / (‖p‖ : ℂ)
  have hdir : ∀ p : ℂ, p ≠ 0 → ‖dir p‖ = 1 := fun p hp => by simp [dir, hp]
  have hD : ContinuousOn (fun x => dir (f x - w)) (closedBall 0 1) :=
    (hf.sub continuousOn_const).div
      (Complex.continuous_ofReal.comp_continuousOn (hf.sub continuousOn_const).norm)
      fun x hx => by exact_mod_cast (norm_ne_zero_iff.2 (hne x hx))
  -- the radial projection is injective on the circle
  have hray : ∀ a ∈ sphere (0 : ℂ) 1, ∀ b ∈ sphere (0 : ℂ) 1, dir (a - w) = dir (b - w) → a = b := by
    intro a ha b hb h
    rw [mem_sphere_zero_iff_norm] at ha hb
    have hap : 0 < ‖a - w‖ := norm_pos_iff.2 fun e => by
      rw [sub_eq_zero.1 e] at ha; linarith
    have hbp : 0 < ‖b - w‖ := norm_pos_iff.2 fun e => by
      rw [sub_eq_zero.1 e] at hb; linarith
    set k : ℝ := ‖a - w‖ / ‖b - w‖
    have hk : 0 < k := div_pos hap hbp
    have hab : a - w = (k : ℂ) * (b - w) := by
      have h1 : (‖a - w‖ : ℂ) ≠ 0 := by exact_mod_cast hap.ne'
      have h2 : (‖b - w‖ : ℂ) ≠ 0 := by exact_mod_cast hbp.ne'
      simp only [dir] at h
      rw [div_eq_div_iff h1 h2] at h
      simp only [k, Complex.ofReal_div]
      field_simp
      linear_combination h
    have hka : a = (k : ℂ) * b + (1 - k : ℝ) * w := by
      push_cast
      linear_combination hab
    -- equal norms force `k = 1`
    have hA : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha, one_pow]
    have hB : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb, one_pow]
    have hW : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have hexp : Complex.normSq a = k ^ 2 * Complex.normSq b + (1 - k) ^ 2 * Complex.normSq w +
        2 * (k * (1 - k)) * (b.re * w.re + b.im * w.im) := by
      rw [hka]
      simp [Complex.normSq_apply]
      ring
    have hcs : b.re * w.re + b.im * w.im < 1 := by
      have hBW := Complex.normSq_nonneg (b - w)
      simp [Complex.normSq_apply] at hBW hB hW
      nlinarith
    have hk1 : k = 1 := by
      by_contra hk1
      rw [hA, hB] at hexp
      have hz : (1 - k) * ((1 - k) * Complex.normSq w +
          2 * k * (b.re * w.re + b.im * w.im) - (1 + k)) = 0 := by linear_combination -hexp
      have hz' := (mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 (Ne.symm hk1))
      have hBW := Complex.normSq_nonneg (b - w)
      have hBW' := Complex.normSq_nonneg (b + w)
      simp [Complex.normSq_apply] at hBW hBW' hB hW hz'
      rcases le_total 1 k with hk' | hk'
      · nlinarith
      · nlinarith
    rw [hk1] at hka
    simpa using hka
  have hmem : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  let ψ : Circle → Circle := fun u => ⟨dir (f u - w),
    mem_sphere_zero_iff_norm.2 (hdir _ (hne _ (sphere_subset_closedBall (hmem u))))⟩
  have hψ : Continuous ψ := (hD.comp_continuous continuous_subtype_val
    fun u => sphere_subset_closedBall (hmem u)).subtype_mk _
  have hψi : Function.Injective ψ := fun u v h =>
    Subtype.ext (hinj (hmem u) (hmem v) (hray _ (hsph (hmem u)) _ (hsph (hmem v))
      (congrArg Subtype.val h)))
  let e := hψ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ
    ⟨hψi, Port.surjective_of_injective_circle hψ hψi⟩)
  let P : closedBall (0 : ℂ) 1 → Circle := fun x => ⟨dir (f x - w), mem_sphere_zero_iff_norm.2 (hdir _ (hne _ x.2))⟩
  let F : ℂ → ℂ := fun x =>
    if hx : x ∈ closedBall (0 : ℂ) 1 then -((e.symm (P ⟨x, hx⟩) : Circle) : ℂ) else 0
  have hF : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_neg.comp (continuous_subtype_val.comp (e.symm.continuous.comp
      ((hD.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk fun x => ?_)))).congr
      fun x => ?_
    · exact (P x).2
    · simp only [F, P, domRestrict, dif_pos x.2]
      rfl
  obtain ⟨x, hx, hfix⟩ := Port.exists_fixedPoint_closedBall hF fun x hx => by
    rw [mem_closedBall_zero_iff]
    simp only [F, dif_pos hx, norm_neg, Circle.norm_coe, le_refl]
  have hxn : ‖x‖ = 1 := by
    rw [← hfix]
    simp only [F, dif_pos hx, norm_neg, Circle.norm_coe]
  have he : e.symm (P ⟨x, hx⟩) = ⟨x, by simpa [Submonoid.unitSphere] using hxn⟩ :=
    e.symm_apply_eq.2 (Subtype.ext rfl)
  simp only [F, dif_pos hx, he] at hfix
  have : x = 0 := by linear_combination -(1 / 2 : ℂ) * hfix
  simp [this] at hxn

variable {A : Type*} {S : A → Set ℂ} {s : A → ℂ} {Φ : ℂ → ℂ}

/-- **The hulls fill the disc.**  Each point of the open disc is in the convex hull of the images
of the centres of the sets of the cover about some point. -/
theorem exists_mem_convexHull (hΦ : ContinuousOn Φ (closedBall 0 1))
    (hmaps : MapsTo Φ (closedBall 0 1) (closedBall 0 1))
    (hsph : MapsTo Φ (sphere 0 1) (sphere 0 1)) (hinj : InjOn Φ (sphere 0 1))
    (hs : ∀ a, s a ∈ closedBall (0 : ℂ) 1) (hS : ∀ a, IsOpen (S a))
    (hcover : ball (0 : ℂ) 1 ⊆ ⋃ a, S a)
    (hlim : ∀ ξ ∈ sphere (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < δ →
      ∀ a, z ∈ S a → dist (s a) ξ < ε)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ z ∈ ball (0 : ℂ) 1, w ∈ convexHull ℝ ((Φ ∘ s) '' {a | z ∈ S a}) := by
  classical
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const (X := ball (0 : ℂ) 1)
    (t := fun z => convexHull ℝ ((Φ ∘ s) '' {a | (z : ℂ) ∈ S a}))
    (fun z => convex_convexHull ℝ _) fun z => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover z.2)
      refine ⟨Φ (s a), ?_⟩
      filter_upwards [((hS a).preimage continuous_subtype_val).mem_nhds ha] with y hy
      exact subset_convexHull ℝ _ ⟨a, hy, rfl⟩
  let f : ℂ → ℂ := fun x => if hx : x ∈ ball (0 : ℂ) 1 then g ⟨x, hx⟩ else Φ x
  have hfΦ : EqOn f Φ (sphere 0 1) := fun x hx => by
    simp [f, mem_sphere_zero_iff_norm.1 hx]
  have hball : ∀ x (hx : x ∈ ball (0 : ℂ) 1), g ⟨x, hx⟩ ∈ closedBall (0 : ℂ) 1 := fun x hx =>
    convexHull_min (by rintro _ ⟨a, -, rfl⟩; exact hmaps (hs a)) (convex_closedBall _ _)
      (hg ⟨x, hx⟩)
  have hf : ContinuousOn f (closedBall 0 1) := by
    intro x hx
    by_cases hxb : x ∈ ball (0 : ℂ) 1
    · refine (ContinuousOn.continuousAt (s := ball 0 1) ?_
        (isOpen_ball.mem_nhds hxb)).continuousWithinAt
      rw [continuousOn_iff_continuous_domRestrict]
      exact g.continuous.congr fun y => by simp only [f, domRestrict, dif_pos y.2]
    have hxs : x ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      rw [mem_closedBall_zero_iff] at hx
      rw [mem_ball_zero_iff] at hxb
      linarith
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.1 (hΦ x hx) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hlim x hxs δ₁ hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy hyd => ?_⟩
    rw [hfΦ hxs]
    by_cases hyb : y ∈ ball (0 : ℂ) 1
    · simp only [f, dif_pos hyb]
      refine lt_of_le_of_lt (mem_closedBall.1 ?_) (half_lt_self hε)
      refine convexHull_min ?_ (convex_closedBall _ _) (hg ⟨y, hyb⟩)
      rintro _ ⟨a, ha, rfl⟩
      exact (h₁ (hs a) (h₂ y hyb (hyd.trans_le (min_le_right _ _)) a ha)).le
    · simp only [f, dif_neg hyb]
      exact (h₁ hy (hyd.trans_le (min_le_left _ _))).trans (half_lt_self hε)
  obtain ⟨x, hx, rfl⟩ := subset_image_of_eqOn_sphere hf (fun x hx => hfΦ hx ▸ hsph hx)
    (fun a ha b hb h => hinj ha hb (by rwa [hfΦ ha, hfΦ hb] at h)) hw
  by_cases hxb : x ∈ ball (0 : ℂ) 1
  · exact ⟨x, hxb, by simpa only [f, dif_pos hxb] using hg ⟨x, hxb⟩⟩
  · have hxs : x ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      rw [mem_closedBall_zero_iff] at hx
      rw [mem_ball_zero_iff] at hxb
      linarith
    have := mem_sphere_zero_iff_norm.1 (hsph hxs)
    rw [← hfΦ hxs] at this
    exact absurd (mem_ball_zero_iff.1 hw) this.ge.not_gt

end Kleinian.AreaBound
