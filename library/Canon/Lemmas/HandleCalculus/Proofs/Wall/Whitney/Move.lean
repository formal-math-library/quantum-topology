/-
The move of a sphere across a disc in a chart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Crossed
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Moving a sphere across a disc

Let a model of two spheres hold the whole disc between the traces of the two sheets. Lowering
the second sheet over the disc by a family of embedded spheres, an ambient isotopy removes the
two crossings at the corners and changes the spheres near no other.

## Main results

* `HandleCalculus.Wall.exists_move`: the isotopy.
-/

open Set Manifold Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point over `a` at height `u` over `s` on the imaginary axis. -/
private def point (a u s : ℝ) : ℂ × ℂ :=
  (⟨a, u⟩, ⟨0, s⟩)

/-- Points close to the disc lie in a given open set about it. -/
private theorem exists_collar {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (hD : (whitneyDisc ×ˢ {(0 : ℂ)}) ⊆ N) :
    ∃ η > 0, ∀ a u s : ℝ, |a| ≤ 1 + η → u ∈ Icc (-η) (1 - a ^ 2) → |s| ≤ η → point a u s ∈ N := by
  have hK : IsCompact (whitneyDisc ×ˢ {(0 : ℂ)}) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le
        Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2)))).prod
        isClosed_singleton
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 2)).subset fun z hz => ?_
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      rw [mem_singleton_iff] at h3
      have hre : |z.1.re| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
      have him : |z.1.im| ≤ 1 := by rw [abs_of_nonneg h1]; nlinarith [sq_nonneg z.1.re]
      rw [mem_closedBall_zero_iff, Prod.norm_def, h3, norm_zero]
      exact max_le ((Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)) (by norm_num)
  obtain ⟨ε, hε, hεN⟩ := hK.exists_thickening_subset_open hN hD
  refine ⟨ε / 3, by positivity, fun a u s ha hu hs => hεN (mem_thickening_iff.2 ?_)⟩
  set a₀ := max (-1) (min 1 a)
  set u₀ := max 0 (min (1 - a₀ ^ 2) u)
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have ha₀ : |a₀| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hsq : 0 ≤ 1 - a₀ ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 ha₀)
  have hda : |a - a₀| ≤ ε / 3 ∧ a₀ ^ 2 ≤ a ^ 2 := by
    rcases le_total a (-1) with h | h
    · rw [show a₀ = -1 by simp [a₀, h]]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith⟩
    rcases le_total a 1 with h' | h'
    · rw [show a₀ = a by simp [a₀, h, h']]
      exact ⟨by simp [hε.le, div_nonneg], le_rfl⟩
    · rw [show a₀ = 1 by simp [a₀, h']]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith⟩
  have hu₀ : |u - u₀| ≤ ε / 3 := by
    have hu' : u ≤ 1 - a₀ ^ 2 := by linarith [hu.2, hda.2]
    rw [show u₀ = max 0 u by simp [u₀, hu']]
    rcases le_total 0 u with h | h
    · simp [h, hε.le, div_nonneg]
    · rw [max_eq_left h, sub_zero, abs_of_nonpos h]
      linarith [hu.1]
  refine ⟨point a₀ u₀ 0, ⟨⟨le_max_left _ _, max_le hsq (min_le_left _ _)⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, Prod.norm_def]
  refine max_lt ?_ ?_
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    show |a - a₀| + |u - u₀| < ε
    linarith [hda.1]
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    show |(0 : ℝ) - 0| + |s - 0| < ε
    simp
    linarith

/-- A drop, vanishing off a narrow rectangle, which takes the parabola below zero over the
middle line. -/
private theorem exists_drop {η : ℝ} (hη : 0 < η) :
    ∃ f : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry f) ∧ (∀ a s, 0 ≤ f a s) ∧
      (∀ a s, f a s ≠ 0 → |a| ≤ 1 + η ∧ |s| ≤ η) ∧
      (∀ a s, f a s ≠ 0 → -η ≤ 1 - a ^ 2 - f a s) ∧ ∀ a, 1 - a ^ 2 - f a 0 ≠ 0 := by
  set δ := min η 1
  have hδ : 0 < δ := lt_min hη one_pos
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 1 + δ / 3, one_pos, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by positivity, by linarith⟩
  set b : ℝ → ℝ := fun a => χ a * (1 - a ^ 2 + η)
  have hχ : ∀ {a}, χ a ≠ 0 → |a| < 1 + δ / 3 := fun {a} h => by
    have : a ∈ Function.support χ := h
    rwa [χ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at this
  have hpos : ∀ {a}, χ a ≠ 0 → 0 < 1 - a ^ 2 + η := fun {a} h => by
    have h1 := hχ h
    have h2 : a ^ 2 ≤ (1 + δ / 3) ^ 2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg a) h1.le 2
    nlinarith [min_le_left η 1, min_le_right η 1]
  have hb : ∀ a, 0 ≤ b a := fun a => by
    by_cases h : χ a = 0
    · simp [b, h]
    · exact mul_nonneg χ.nonneg (hpos h).le
  refine ⟨fun a s => b a * β s, ?_, fun a s => mul_nonneg (hb a) β.nonneg, fun a s h => ?_,
    fun a s h => ?_, fun a => ?_⟩
  · exact ((χ.contDiff.comp contDiff_fst).mul ((contDiff_const.sub (contDiff_fst.pow 2)).add
      contDiff_const)).mul (β.contDiff.comp contDiff_snd)
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have h3 : s ∈ Function.support β := h2
    rw [β.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h3
    exact ⟨by linarith [hχ (left_ne_zero_of_mul h1), min_le_left η 1], h3.le⟩
  · have hp := hpos (left_ne_zero_of_mul (mul_ne_zero_iff.1 h).1)
    have : b a * β s ≤ 1 * (1 - a ^ 2 + η) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right χ.le_one hp.le)
        β.le_one β.nonneg (by simpa using hp.le)
    show -η ≤ 1 - a ^ 2 - b a * β s
    linarith
  · have hβ : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    show 1 - a ^ 2 - b a * β 0 ≠ 0
    rw [hβ, mul_one]
    refine ne_of_lt ?_
    rcases le_or_gt |a| 1 with h | h
    · have : χ a = 1 := χ.one_of_mem_closedBall (by simpa using h)
      simp only [b, this]
      linarith
    · have : 1 < a ^ 2 := by rw [← sq_abs a]; nlinarith
      linarith [hb a]

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- **Two crossings are removed across the disc** of a model which holds it. -/
theorem exists_move {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → M.carrier}
    {N : Set (ℂ × ℂ)} (hm : IsWhitneyModel F F' p q Θ N) (hD : whitneyDisc ×ˢ {0} ⊆ N)
    (hF₂ : IsSphereTube M F') :
    ∃ Φ, IsAmbientIsotopy M univ Φ ∧
      sphereCore F ∩ sphereCore (W := M) (Φ 1 ∘ F') =
        (sphereCore F ∩ sphereCore F') \ {F (p, 0), F (q, 0)} ∧
      ∀ y ∈ (sphereCore F ∩ sphereCore F') \ {F (p, 0), F (q, 0)}, ∃ U, IsOpen U ∧ y ∈ U ∧
        sphereCore (W := M) (Φ 1 ∘ F') ∩ U = sphereCore F' ∩ U := by
  classical
  obtain ⟨hN, -, hΘ, hinj, hF, hF', hp, hq⟩ := hm
  obtain ⟨η, hη, hcol⟩ := exists_collar hN hD
  obtain ⟨f, hf, hf0, hfbox, hflow, hfzero⟩ := exists_drop hη
  set μ : ℝ → ℂ × ℂ → ℂ × ℂ := fun t z =>
    (z.1 - ((t * f z.1.re z.2.im : ℝ) : ℂ) * Complex.I, z.2)
  have hre : ∀ t z, (μ t z).1.re = z.1.re ∧ (μ t z).1.im = z.1.im - t * f z.1.re z.2.im :=
    fun t z => by simp [μ]
  have hμinv : ∀ t z, μ (-t) (μ t z) = z := fun t z => by
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [μ]
  have hμ : ContDiff ℝ ∞ fun w : ℝ × (ℂ × ℂ) => μ w.1 w.2 :=
    ((contDiff_fst.comp contDiff_snd).sub ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
      (hf.comp ((Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)))))).mul
          contDiff_const)).prodMk (contDiff_snd.comp contDiff_snd)
  -- the moved part of the plane stays in the chart
  have hmem : ∀ z ∈ N, z.1.im = 1 - z.1.re ^ 2 → z.2.re = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      μ t z ∈ N := by
    intro z hz h1 h2 t ht
    by_cases hfz : f z.1.re z.2.im = 0
    · simpa [μ, hfz] using hz
    obtain ⟨ha, hs'⟩ := hfbox _ _ hfz
    have e : μ t z = point z.1.re (z.1.im - t * f z.1.re z.2.im) z.2.im := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [μ, point, h2]
    rw [e]
    refine hcol _ _ _ ha ⟨?_, ?_⟩ hs' <;> rw [h1]
    · nlinarith [hflow _ _ hfz, hf0 z.1.re z.2.im, ht.1, ht.2]
    · nlinarith [hf0 z.1.re z.2.im, ht.1]
  set W := Θ '' N
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hd := hΘ z hz
    filter_upwards [hd.localInverse_eventuallyEq_right,
      hd.localInverse_contMDiffAt.continuousAt.eventually_mem
        (hN.mem_nhds (show hd.localInverse (Θ z) ∈ N by
          rwa [hd.localInverse_left_inv hd.localInverse_mem_target]))]
      with x hx hxN
    exact ⟨_, hxN, hx⟩
  set inv := invFunOn Θ N
  have hinvΘ : ∀ z ∈ N, inv (Θ z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hinv : ∀ y ∈ W, inv y ∈ N ∧ Θ (inv y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hinvd : ∀ y ∈ W, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ inv y := by
    rintro _ ⟨z, hz, rfl⟩
    have hd := hΘ z hz
    refine hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse_eventuallyEq_right,
      hd.localInverse_contMDiffAt.continuousAt.eventually_mem
        (hN.mem_nhds (show hd.localInverse (Θ z) ∈ N by
          rwa [hd.localInverse_left_inv hd.localInverse_mem_target]))]
      with x hx hxN
    conv_lhs => rw [show x = Θ (hd.localInverse x) from hx.symm]
    exact hinvΘ _ hxN
  set c : S2 → M.carrier := fun x => F' (x, 0)
  have hc : ∀ x, c x ∈ sphereCore F' := fun x => ⟨(x, 0), rfl, rfl⟩
  have hplane : ∀ x, c x ∈ W → inv (c x) ∈ N ∧ (inv (c x)).1.im = 1 - (inv (c x)).1.re ^ 2 ∧
      (inv (c x)).2.re = 0 := fun x hx =>
    ⟨(hinv _ hx).1, (hF' _ (hinv _ hx).1).1 (by rw [(hinv _ hx).2]; exact hc x)⟩
  -- off a compact part of the chart nothing moves
  set P := {w : ℝ × ℝ × ℝ | |w.1| ≤ 1 + η ∧ -η ≤ w.2.1 ∧ w.2.1 ≤ 1 - w.1 ^ 2 ∧ |w.2.2| ≤ η}
  set R := (fun w : ℝ × ℝ × ℝ => Θ (point w.1 w.2.1 w.2.2)) '' P
  have hP : ∀ w ∈ P, point w.1 w.2.1 w.2.2 ∈ N := fun w hw =>
    hcol _ _ _ hw.1 ⟨hw.2.1, hw.2.2.1⟩ hw.2.2.2
  have hRW : R ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem Θ (hP w hw)
  have hR : IsClosed R := by
    refine (IsCompact.image_of_continuousOn ?_ ?_).isClosed
    · have h1 : Continuous fun w : ℝ × ℝ × ℝ => |w.1| := continuous_fst.abs
      have h2 : Continuous fun w : ℝ × ℝ × ℝ => w.2.1 := continuous_fst.comp continuous_snd
      have h3 : Continuous fun w : ℝ × ℝ × ℝ => |w.2.2| :=
        (continuous_snd.comp continuous_snd).abs
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le h1 continuous_const).inter ((isClosed_le continuous_const h2).inter
          ((isClosed_le h2 (continuous_const.sub (continuous_fst.pow 2))).inter
            (isClosed_le h3 continuous_const))))
        ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := 1 + η)).subset fun w hw => ?_)
      obtain ⟨h1, h2, h3, h4⟩ := hw
      simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact ⟨h1, abs_le.2 ⟨by linarith, by nlinarith⟩, by linarith⟩
    · intro w hw
      have hpt : Continuous fun w : ℝ × ℝ × ℝ => point w.1 w.2.1 w.2.2 :=
        (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
      exact (ContinuousAt.comp (g := Θ) (f := fun w : ℝ × ℝ × ℝ => point w.1 w.2.1 w.2.2)
        (hΘ _ (hP w hw)).contMDiffAt.continuousAt
        hpt.continuousAt).continuousWithinAt
  have hstill : ∀ x, c x ∈ W → c x ∉ R → f (inv (c x)).1.re (inv (c x)).2.im = 0 := by
    intro x hx hxR
    obtain ⟨-, h1, h2⟩ := hplane x hx
    by_contra hne
    obtain ⟨ha, hu⟩ := hfbox _ _ hne
    refine hxR ⟨((inv (c x)).1.re, (inv (c x)).1.im, (inv (c x)).2.im),
      ⟨ha, ?_, h1.le, hu⟩, ?_⟩
    · rw [h1]
      exact (hflow _ _ hne).trans (sub_le_self _ (hf0 _ _))
    · show Θ (point (inv (c x)).1.re (inv (c x)).1.im (inv (c x)).2.im) = c x
      rw [show point (inv (c x)).1.re (inv (c x)).1.im (inv (c x)).2.im = inv (c x) by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [point, h2]]
      exact (hinv _ hx).2
  -- the family of spheres
  set G : ℝ × S2 → M.carrier := fun w =>
    if c w.2 ∈ W then Θ (μ w.1 (inv (c w.2))) else c w.2
  have hGin : ∀ {t x}, c x ∈ W → G (t, x) = Θ (μ t (inv (c x))) := fun hx => if_pos hx
  have hGstill : ∀ {t x}, c x ∉ R → G (t, x) = c x := fun {t x} hx => by
    by_cases hW : c x ∈ W
    · rw [hGin hW, show μ t (inv (c x)) = inv (c x) by simp [μ, hstill x hW hx], (hinv _ hW).2]
    · exact if_neg hW
  have hG0 : ∀ x, G (0, x) = c x := fun x => by
    by_cases hW : c x ∈ W
    · rw [hGin hW, show μ 0 (inv (c x)) = inv (c x) by simp [μ], (hinv _ hW).2]
    · exact if_neg hW
  have hGW : ∀ {t x}, t ∈ Icc (0 : ℝ) 1 → c x ∈ W → μ t (inv (c x)) ∈ N := fun ht hx =>
    hmem _ (hplane _ hx).1 (hplane _ hx).2.1 (hplane _ hx).2.2 _ ht
  have hcs : ∀ x, ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ c x := fun x => hF₂.contMDiff_core x
  have hGs : ∀ w : ℝ × S2, w.1 ∈ Icc (0 : ℝ) 1 →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ G w := by
    rintro ⟨t, x⟩ ht
    have hcsnd : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ (fun w : ℝ × S2 => c w.2) (t, x) :=
      (hcs x).comp (f := Prod.snd) (t, x) contMDiffAt_snd
    by_cases hW : c x ∈ W
    · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ) ∞
          (fun w : ℝ × S2 => μ w.1 (inv (c w.2))) (t, x) :=
        hμ.contMDiff.contMDiffAt.comp (f := fun w : ℝ × S2 => (w.1, inv (c w.2))) (t, x)
          (contMDiffAt_fst.prodMk_space
            ((hinvd _ hW).comp (f := fun w : ℝ × S2 => c w.2) (t, x) hcsnd))
      refine ((hΘ _ (hGW ht hW)).contMDiffAt.comp (t, x) h1).congr_of_eventuallyEq ?_
      filter_upwards [hcsnd.continuousAt.eventually_mem (hWo.mem_nhds hW)] with w hw
      exact if_pos hw
    · refine hcsnd.congr_of_eventuallyEq ?_
      filter_upwards [hcsnd.continuousAt.eventually_mem
        (hR.isOpen_compl.mem_nhds fun hR' => hW (hRW hR'))] with w hw
      exact hGstill hw
  have hGinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => G (t, x)) univ := by
    intro t ht x _ y _ hxy
    change G (t, x) = G (t, y) at hxy
    apply hF₂.injective_core
    show c x = c y
    by_cases hx : c x ∈ W <;> by_cases hy : c y ∈ W
    · rw [hGin hx, hGin hy] at hxy
      have h2 := congrArg (μ (-t)) (hinj (hGW ht hx) (hGW ht hy) hxy)
      rw [hμinv, hμinv] at h2
      rw [← (hinv _ hx).2, h2, (hinv _ hy).2]
    · rw [hGin hx, show G (t, y) = c y from if_neg hy] at hxy
      exact absurd (hxy ▸ mem_image_of_mem Θ (hGW ht hx)) hy
    · rw [hGin hy, show G (t, x) = c x from if_neg hx] at hxy
      exact absurd (hxy.symm ▸ mem_image_of_mem Θ (hGW ht hy)) hx
    · rwa [show G (t, x) = c x from if_neg hx, show G (t, y) = c y from if_neg hy] at hxy
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (univ : Set S2),
      Injective (mfderiv (𝓡 2) (𝓡∂ 4) (fun y => G (t, y)) x) := by
    intro t ht x _
    have hGt : ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ (fun y => G (t, y)) x :=
      (hGs (t, x) ht).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    by_cases hW : c x ∈ W
    · set H : M.carrier → M.carrier := fun y => Θ (μ (-t) (inv y))
      have hGx : G (t, x) ∈ W := hGin hW ▸ mem_image_of_mem Θ (hGW ht hW)
      have hHG : H ∘ (fun y => G (t, y)) =ᶠ[𝓝 x] c := by
        filter_upwards [(hcs x).continuousAt.eventually_mem (hWo.mem_nhds hW)] with y hy
        show Θ (μ (-t) (inv (G (t, y)))) = c y
        rw [hGin hy, hinvΘ _ (hGW ht hy), hμinv, (hinv _ hy).2]
      have hH : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ H (G (t, x)) := by
        have hz : μ (-t) (inv (G (t, x))) ∈ N := by
          rw [hGin hW, hinvΘ _ (hGW ht hW), hμinv]
          exact (hinv _ hW).1
        exact (hΘ _ hz).contMDiffAt.comp (f := fun y => μ (-t) (inv y)) (G (t, x))
          (hμ.contMDiff.contMDiffAt.comp (f := fun y => (-t, inv y)) (G (t, x))
            (contMDiffAt_const.prodMk_space (hinvd _ hGx)))
      have hi := hF₂.injective_mfderiv_core x
      rw [← hHG.mfderiv_eq, mfderiv_comp x (hH.mdifferentiableAt (by simp))
        (hGt.mdifferentiableAt (by simp))] at hi
      exact Injective.of_comp (f := mfderiv (𝓡∂ 4) (𝓡∂ 4) H (G (t, x))) hi
    · have he : (fun y => G (t, y)) =ᶠ[𝓝 x] c := by
        filter_upwards [(hcs x).continuousAt.eventually_mem
          (hR.isOpen_compl.mem_nhds fun hR' => hW (hRW hR'))] with y hy
        exact hGstill hy
      rw [he.mfderiv_eq]
      exact hF₂.injective_mfderiv_core x
  obtain ⟨Φ, σ, hΦ, -, -, hσ1, -, hΦG⟩ := exists_ambientIsotopy_of_family (Z := M) isOpen_univ
    (fun w hw => (hGs w hw.1).contMDiffWithinAt) isCompact_univ Subset.rfl hGinj himm isOpen_univ
    fun t _ x _ => mem_univ _
  refine ⟨Φ, hΦ, ?_⟩
  have hΦc : ∀ x, Φ 1 (c x) = G (1, x) := fun x => by
    rw [← hG0 x, hΦG 1 x (mem_univ _), hσ1]
  have hcore : sphereCore (W := M) (Φ 1 ∘ F') = range fun x => G (1, x) := by
    rw [sphereCore_comp]
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨x, v⟩, hv, rfl⟩, rfl⟩
      obtain rfl : v = 0 := hv
      exact ⟨x, (hΦc x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c x, hc x, hΦc x⟩
  -- crossings in the chart are the two corners
  have hcorner : ∀ y ∈ W, y ∈ sphereCore F → y ∈ sphereCore F' →
      y = F (p, 0) ∨ y = F (q, 0) := by
    intro y hW hy hy'
    obtain ⟨hzN, hz⟩ := hinv _ hW
    obtain ⟨h1, h2⟩ := (hF _ hzN).1 (hz.symm ▸ hy)
    obtain ⟨h3, h4⟩ := (hF' _ hzN).1 (hz.symm ▸ hy')
    have h5 : ((inv y).1.re - 1) * ((inv y).1.re + 1) = 0 := by rw [h1] at h3; linarith
    have heq : inv y = ((1 : ℂ), (0 : ℂ)) ∨ inv y = ((-1 : ℂ), (0 : ℂ)) := by
      rcases mul_eq_zero.1 h5 with h5 | h5
      · refine .inl (Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)) <;> simp [h1, h2, h4]
        linarith
      · refine .inr (Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)) <;> simp [h1, h2, h4]
        linarith
    rcases heq with e | e <;> rw [← hz, e]
    exacts [.inr hq, .inl hp]
  have hpW : F (p, 0) ∈ W :=
    hp ▸ mem_image_of_mem Θ (hD ⟨⟨by simp, by simp⟩, rfl⟩)
  have hqW : F (q, 0) ∈ W :=
    hq ▸ mem_image_of_mem Θ (hD ⟨⟨by simp, by simp⟩, rfl⟩)
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Subset.antisymm ?_ ?_, fun y hy => ⟨Rᶜ, hR.isOpen_compl, fun hR' => hy.2
    (hcorner y (hRW hR') hy.1.1 hy.1.2), ?_⟩⟩
  · rw [hcore]
    rintro _ ⟨hyF, x, rfl⟩
    by_cases hW : c x ∈ W
    · exfalso
      obtain ⟨-, h2, -⟩ := hplane x hW
      obtain ⟨h3, h4⟩ := (hF _ (hGW h1' hW)).1 (hGin hW ▸ hyF)
      have h5 : (inv (c x)).2.im = 0 := h4
      rw [(hre 1 _).2, h2, h5, one_mul] at h3
      exact hfzero _ h3
    · rw [show (fun x => G (1, x)) x = c x from if_neg hW] at hyF ⊢
      refine ⟨⟨hyF, hc x⟩, ?_⟩
      rintro (e | e)
      exacts [hW (e ▸ hpW), hW (e ▸ hqW)]
  · rintro y ⟨⟨hyF, ⟨x, v⟩, hv, rfl⟩, hy⟩
    obtain rfl : v = 0 := hv
    refine ⟨hyF, hcore ▸ ⟨x, ?_⟩⟩
    exact if_neg fun hW => hy (hcorner _ hW hyF (hc x))
  · rw [hcore]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨x, rfl⟩, hzR⟩
      by_cases hR' : c x ∈ R
      · refine absurd ?_ hzR
        obtain ⟨hzN, h2, h3⟩ := hplane x (hRW hR')
        obtain ⟨w, hw, hwx⟩ := hR'
        have e : inv (c x) = point w.1 w.2.1 w.2.2 := by rw [← hwx, hinvΘ _ (hP w hw)]
        simp only [e, point] at h2
        refine ⟨(w.1, w.2.1 - f w.1 w.2.2, w.2.2), ⟨hw.1, ?_, ?_, hw.2.2.2⟩, ?_⟩
        · show -η ≤ w.2.1 - f w.1 w.2.2
          by_cases hfz : f w.1 w.2.2 = 0
          · linarith [hw.2.1]
          · rw [h2]; exact hflow _ _ hfz
        · show w.2.1 - f w.1 w.2.2 ≤ 1 - w.1 ^ 2
          linarith [hf0 w.1 w.2.2]
        · show Θ (point w.1 (w.2.1 - f w.1 w.2.2) w.2.2) = G (1, x)
          rw [hGin (hRW ⟨w, hw, hwx⟩), e]
          congr 1
          refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [μ, point]
      · rw [show (fun x => G (1, x)) x = c x from hGstill hR'] at hzR ⊢
        exact ⟨hc x, hzR⟩
    · rintro ⟨⟨⟨x, v⟩, hv, rfl⟩, hzR⟩
      obtain rfl : v = 0 := hv
      exact ⟨⟨x, hGstill hzR⟩, hzR⟩

end HandleCalculus.Wall

end
