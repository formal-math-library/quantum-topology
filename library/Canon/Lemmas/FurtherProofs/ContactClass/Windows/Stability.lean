/-
Flat graphs in a window under small moves.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Passage
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Small moves of flat graphs

A set that is a flat graph in a window of a surface remains one, over a slightly shorter interval,
under diffeomorphisms of the surface close to the identity.

## Main results

* `FurtherProofs.ContactClass.eventually_exists_graph`: zero sets that remain graphs.
* `FurtherProofs.ContactClass.IsGraphOn.eventually_exists`: flat graphs in a window.
-/

open Set Filter Metric Topology
open Complex (I)
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Zero sets that remain graphs.**  The zeros of a function that increases in the last variable
are, for small values of the first variable, the graph of a function of the middle one. -/
theorem eventually_exists_graph {F : E × ℝ × ℝ → ℝ} {b r r' : ℝ} (hb : 0 < b) (hbr : b ≤ r')
    (hr : r' < r) (hF : ∀ p : ℝ × ℝ, |p.1| < r → |p.2| < r →
      ContDiffAt ℝ 1 F (0, p) ∧ 0 < fderiv ℝ F (0, p) (0, 0, 1))
    (hx : ∀ x, |x| < r → 0 < F (0, x, b) ∧ F (0, x, -b) < 0) :
    ∀ᶠ τ in 𝓝 (0 : E), ∃ g : ℝ → ℝ, ∀ x ∈ Icc (-r') r', ContDiffAt ℝ 1 g x ∧ |g x| < b ∧
      ∀ y ∈ Icc (-r') r', F (τ, x, y) = 0 ↔ y = g x := by
  obtain ⟨r₁, h1, h2⟩ := exists_between hr
  have hlt : ∀ {x}, x ∈ Icc (-r₁) r₁ → |x| < r := fun hx => (abs_le.2 hx).trans_lt h2
  have hbm : b ∈ Icc (-r₁) r₁ ∧ -b ∈ Icc (-r₁) r₁ := by
    constructor <;> constructor <;> linarith
  have e1 : ∀ᶠ τ in 𝓝 (0 : E), ∀ p ∈ Icc (-r₁) r₁ ×ˢ Icc (-r₁) r₁,
      ContDiffAt ℝ 1 F (τ, p) ∧ 0 < fderiv ℝ F (τ, p) (0, 0, 1) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => ?_
    obtain ⟨hc, hd⟩ := hF p (hlt hp.1) (hlt hp.2)
    exact (hc.eventually (by simp)).and
      ((((hc.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
        continuousAt_const).eventually_const_lt hd)
  have e2 : ∀ᶠ τ in 𝓝 (0 : E), ∀ x ∈ Icc (-r₁) r₁, 0 < F (τ, x, b) ∧ F (τ, x, -b) < 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hxm => ?_
    have hc : ∀ y ∈ Icc (-r₁) r₁, ContinuousAt (fun q : E × ℝ => F (q.1, q.2, y)) (0, x) :=
      fun y hy => ContinuousAt.comp (f := fun q : E × ℝ => (q.1, q.2, y))
        (hF (x, y) (hlt hxm) (hlt hy)).1.continuousAt (by fun_prop)
    exact ((hc b hbm.1).eventually_const_lt (hx x (hlt hxm)).1).and
      ((hc (-b) hbm.2).eventually_lt_const (hx x (hlt hxm)).2)
  filter_upwards [e1, e2] with τ h₁ h₂
  have hmono : ∀ x ∈ Icc (-r₁) r₁, ContinuousOn (fun y => F (τ, x, y)) (Icc (-r₁) r₁) ∧
      StrictMonoOn (fun y => F (τ, x, y)) (Icc (-r₁) r₁) := fun x hxm => by
    have hder : ∀ y ∈ Icc (-r₁) r₁,
        HasDerivAt (fun y => F (τ, x, y)) (fderiv ℝ F (τ, x, y) (0, 0, 1)) y := fun y hy =>
      ((h₁ (x, y) ⟨hxm, hy⟩).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y τ).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))
    have hcont : ContinuousOn (fun y => F (τ, x, y)) (Icc (-r₁) r₁) :=
      fun y hy => (hder y hy).continuousAt.continuousWithinAt
    refine ⟨hcont, strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun y hy => ?_⟩
    have hy := interior_subset hy
    rw [(hder y hy).deriv]
    exact (h₁ (x, y) ⟨hxm, hy⟩).2
  have hex : ∀ x, ∃ y, x ∈ Icc (-r₁) r₁ → |y| < b ∧ F (τ, x, y) = 0 := fun x => by
    by_cases hxm : x ∈ Icc (-r₁) r₁
    · obtain ⟨y, hy, h0⟩ := intermediate_value_Ioo (show -b ≤ b by linarith)
        ((hmono x hxm).1.mono (Icc_subset_Icc hbm.2.1 hbm.1.2)) ⟨(h₂ x hxm).2, (h₂ x hxm).1⟩
      exact ⟨y, fun _ => ⟨abs_lt.2 hy, h0⟩⟩
    · exact ⟨0, fun h => absurd h hxm⟩
  choose g hg using hex
  have hgm : ∀ x ∈ Icc (-r₁) r₁, g x ∈ Icc (-r₁) r₁ := fun x hxm =>
    abs_le.1 (((hg x hxm).1.le.trans hbr).trans h1.le)
  have huniq : ∀ x ∈ Icc (-r₁) r₁, ∀ y ∈ Icc (-r₁) r₁, F (τ, x, y) = 0 ↔ y = g x :=
    fun x hxm y hy => ⟨fun h => (hmono x hxm).2.injOn hy (hgm x hxm) (h.trans (hg x hxm).2.symm),
      fun h => h ▸ (hg x hxm).2⟩
  have hsub : Icc (-r') r' ⊆ Icc (-r₁) r₁ := Icc_subset_Icc (by linarith) h1.le
  refine ⟨g, fun x hxm' => ⟨?_, (hg x (hsub hxm')).1, fun y hy => huniq x (hsub hxm') y (hsub hy)⟩⟩
  have hxm := hsub hxm'
  have h := h₁ (x, g x) ⟨hxm, hgm x hxm⟩
  have hc : ContDiffAt ℝ 1 (fun v : ℝ × ℝ => F (τ, v)) (x, g x) :=
    ContDiffAt.comp (g := F) (f := fun v : ℝ × ℝ => (τ, v)) _ h.1 (by fun_prop)
  have hinv : (fderiv ℝ (fun v : ℝ × ℝ => F (τ, v)) (x, g x) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ h.2.ne'), ContinuousLinearMap.ext_ring ?_⟩
    have h3 : HasFDerivAt (fun v : ℝ × ℝ => F (τ, v)) _ (x, g x) :=
      (h.1.differentiableAt (by simp)).hasFDerivAt.comp (x, g x)
        (hasFDerivAt_prodMk_right τ (x, g x))
    simp [h3.fderiv]
  have hcd := hc.contDiffAt_implicitFunction one_ne_zero hinv
  have h5 : Icc (-r₁) r₁ ∈ 𝓝 (hc.implicitFunction one_ne_zero hinv x) := by
    obtain ⟨h3, h4⟩ := abs_lt.1 (hg x hxm).1
    rw [hc.implicitFunction_apply_self one_ne_zero hinv]
    exact Icc_mem_nhds (by linarith) (by linarith)
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_apply_implicitFunction one_ne_zero hinv,
    Icc_mem_nhds (show -r₁ < x by linarith [hxm'.1]) (show x < r₁ by linarith [hxm'.2]),
    hcd.continuousAt.eventually_mem h5] with x' h3 h4 h4'
  exact ((huniq x' h4 _ h4').1 (h3.trans (hg x hxm).2)).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {C : Set S}
  {Ψ : OpenPartialHomeomorph S ℂ} {ζ : ℂ} {r r' : ℝ} {g : ℝ → ℝ}

/-- **Flat graphs in a window** remain flat graphs under small moves `e τ`. -/
theorem IsGraphOn.eventually_exists (h : IsGraphOn Ψ ζ r C g) (hΨ : IsWindow Ψ) (hζ : ‖ζ‖ = 1)
    (h4 : 1 / 4 ≤ r') (hrr : r' < r) (hr : r ≤ 7 / 10) {e : E → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (he : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1 fun p : E × S => (e p.1).symm p.2)
    (h0 : ∀ z, e 0 z = z) : ∀ᶠ τ in 𝓝 (0 : E), ∃ g', IsGraphOn Ψ ζ r' (e τ '' C) g' := by
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  set P : E × ℝ × ℝ → S := fun q => (e q.1).symm (Ψ.symm (ζ * (q.2.1 + q.2.2 * I)))
  set Θ : E × ℝ × ℝ → ℂ := fun q => ζ⁻¹ * Ψ (P q)
  have hball : ∀ p : ℝ × ℝ, |p.1| < r → |p.2| < r → ζ * (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 :=
    fun p h1 h2 => mem_ball_of_abs_le hζ (h1.le.trans hr) (h2.le.trans hr)
  have hsymm0 : ∀ z, (e 0).symm z = z := fun z =>
    (e 0).injective (((e 0).apply_symm_apply z).trans (h0 z).symm)
  have hP0 : ∀ p, P (0, p) = Ψ.symm (ζ * (p.1 + p.2 * I)) := fun p => hsymm0 _
  have hΘ0 : ∀ p : ℝ × ℝ, |p.1| < r → |p.2| < r → Θ (0, p) = p.1 + p.2 * I := fun p h1 h2 => by
    simp only [Θ, hP0]
    rw [Ψ.right_inv (hΨ.target_eq ▸ hball p h1 h2), inv_mul_cancel_left₀ hζ0]
  have hlin : ContDiff ℝ 1 fun q : E × ℝ × ℝ => ζ * ((q.2.1 : ℂ) + q.2.2 * I) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).mul contDiff_const))
  have hPc : ∀ p : ℝ × ℝ, |p.1| < r → |p.2| < r →
      ContMDiffAt 𝓘(ℝ, E × ℝ × ℝ) 𝓘(ℝ, ℂ) 1 P (0, p) := fun p h1 h2 => by
    have h3 : ContMDiffAt 𝓘(ℝ, E × ℝ × ℝ) 𝓘(ℝ, ℂ) 1
        (fun q : E × ℝ × ℝ => Ψ.symm (ζ * (q.2.1 + q.2.2 * I))) (0, p) :=
      ContMDiffAt.comp (g := Ψ.symm) (f := fun q : E × ℝ × ℝ => ζ * ((q.2.1 : ℂ) + q.2.2 * I)) _
        (hΨ.contMDiffOn_symm.contMDiffAt (isOpen_ball.mem_nhds (hball p h1 h2)))
        hlin.contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := fun q : E × S => (e q.1).symm q.2) _
      he.contMDiffAt (contDiff_fst.contMDiff.contMDiffAt.prodMk h3)
  have hsrc : ∀ p : ℝ × ℝ, |p.1| < r → |p.2| < r → P (0, p) ∈ Ψ.source := fun p h1 h2 => by
    rw [hP0]
    exact Ψ.map_target (hΨ.target_eq ▸ hball p h1 h2)
  have hΘc : ∀ p : ℝ × ℝ, |p.1| < r → |p.2| < r → ContDiffAt ℝ 1 Θ (0, p) := fun p h1 h2 =>
    contDiffAt_const.mul (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := Ψ) _
      (hΨ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hsrc p h1 h2))) (hPc p h1 h2)))
  -- the moved set as a set of zeros
  have e1 := eventually_exists_graph (F := fun q => (Θ q).im - g (Θ q).re) (by norm_num) h4 hrr
    (fun p h1 h2 => ?_) fun x hx => ?_
  have e2 : ∀ᶠ τ in 𝓝 (0 : E), ∀ p ∈ Icc (-r') r' ×ˢ Icc (-r') r',
      P (τ, p) ∈ Ψ.source ∧ |(Θ (τ, p)).re| < r ∧ |(Θ (τ, p)).im| < r := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => ?_
    have h1 := (abs_le.2 hp.1).trans_lt hrr
    have h2 := (abs_le.2 hp.2).trans_lt hrr
    have h3 := (hΘc p h1 h2).continuousAt
    refine ((hPc p h1 h2).continuousAt.eventually_mem (Ψ.open_source.mem_nhds (hsrc p h1 h2))).and
      (((Complex.continuous_re.continuousAt.comp h3).abs.eventually_lt_const ?_).and
      ((Complex.continuous_im.continuousAt.comp h3).abs.eventually_lt_const ?_))
    · simpa [hΘ0 p h1 h2]
    · simpa [hΘ0 p h1 h2]
  · filter_upwards [e1, e2] with τ ⟨g', h1⟩ h2
    refine ⟨g', fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2.1, fun x hx y hy => ?_⟩
    obtain ⟨h3, h5, h6⟩ := h2 (x, y) ⟨hx, hy⟩
    rw [← (h1 x hx).2.2 y hy, sub_eq_zero, ← h.mem_iff _ (abs_le.1 h5.le) _ (abs_le.1 h6.le),
      Complex.re_add_im, mul_inv_cancel_left₀ hζ0, Ψ.left_inv h3]
    exact (e τ).toEquiv.image_eq_preimage_symm C ▸ Iff.rfl
  · have hc : ContDiffAt ℝ 1 (fun q => (Θ q).im - g (Θ q).re) (0, p) :=
      (Complex.imCLM.contDiff.contDiffAt.comp _ (hΘc p h1 h2)).sub
        (ContDiffAt.comp (g := g) (f := fun q => (Θ q).re) _
          (h.contDiffAt _ (abs_le.1 (by simpa [hΘ0 p h1 h2] using h1.le)))
          (Complex.reCLM.contDiff.contDiffAt.comp _ (hΘc p h1 h2)))
    have hin : HasDerivAt (fun y => ((0 : E), p.1, y)) (0, 0, 1) p.2 :=
      (hasDerivAt_const p.2 0).prodMk ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    refine ⟨hc, lt_of_lt_of_eq one_pos (HasDerivAt.unique ?_
      ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2 hin))⟩
    refine ((hasDerivAt_id p.2).sub_const (g p.1)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const h2] with y hy
    simp [hΘ0 (p.1, y) h1 hy]
  · have hx1 := _root_.abs_lt.1 (h.abs_lt x (abs_le.1 hx.le))
    have h5 : |(1 / 4 : ℝ)| < r := by rw [abs_of_pos (by norm_num)]; exact h4.trans_lt hrr
    have h6 : |(-(1 / 4) : ℝ)| < r := by rwa [abs_neg]
    constructor
    · simp only [hΘ0 (x, 1 / 4) hx h5]
      simpa using hx1.2
    · simp only [hΘ0 (x, -(1 / 4)) hx h6]
      simpa using hx1.1

end FurtherProofs.ContactClass
