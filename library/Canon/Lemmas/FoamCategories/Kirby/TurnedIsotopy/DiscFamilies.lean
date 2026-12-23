/-
Motions of disc and time that follow families of curves.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnedIsotopy.DiscMotion
import Canon.Lemmas.Tangle.RigidCollar

/-!
# Families of curves in disc and time

A smooth family of disjointly embedded regular curves in disc coordinate and time, constant near
the times `0` and `1` and outside, is followed by a motion of disc and time.

## Main results

* `FoamCat.KirbyColour.exists_discMotion`: a smooth family of diffeomorphisms that is still
  outside a compact set of times between `0` and `1` is a motion.
* `FoamCat.KirbyColour.exists_discMotion_of_curves`: isotopy extension in disc and time.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FoamCat.KirbyColour

/-- A smooth family of diffeomorphisms of disc coordinate and time that starts at the identity and
is still outside a compact set of times in `(0, 1)` is a motion. -/
theorem exists_discMotion {H : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hH : IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℂ × ℝ)) H) {K : Set (ℂ × ℝ)}
    (hK : IsCompact K) (htime : ∀ p ∈ K, 0 < p.2 ∧ p.2 < 1) (hfix : ∀ u, ∀ p ∉ K, H u p = p) :
    ∃ φ : DiscMotion, φ.toFun = H := by
  have hsm := hH.1
  choose J hJ hl hr using fun u => (hH.2.2 u).1
  set F : ℝ × (ℂ × ℝ) → ℝ × (ℂ × ℝ) := fun q => (q.1, H q.1 q.2) with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hsm
  have hFinj : Function.Injective F := by
    rintro ⟨u, p⟩ ⟨v, q⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((hl u).injective h2)
  have hinj : ∀ q, Function.Injective (fderiv ℝ F q) := by
    intro q
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hav
    have hd : fderiv ℝ F q = (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
        (fderiv ℝ (fun r : ℝ × (ℂ × ℝ) => H r.1 r.2) q) :=
      (hasFDerivAt_fst.prodMk (hsm.differentiable (by simp) q).hasFDerivAt).fderiv
    rw [hd] at hav
    obtain ⟨rfl, h2⟩ : a = 0 ∧ fderiv ℝ (fun r : ℝ × (ℂ × ℝ) => H r.1 r.2) q (a, v) = 0 := by
      simpa using hav
    have h3 : fderiv ℝ (H q.1) q.2 v = 0 := by
      have h4 := ((hsm.differentiable (by simp) q).hasFDerivAt).comp q.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
      rw [show H q.1 = (fun r : ℝ × (ℂ × ℝ) => H r.1 r.2) ∘ fun p => (q.1, p) from rfl, h4.fderiv]
      simpa using h2
    have hHu : DifferentiableAt ℝ (H q.1) q.2 :=
      (hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2
    have h5 := fderiv_comp q.2 ((hJ q.1).differentiable (by simp) (H q.1 q.2)) hHu
    rw [show J q.1 ∘ H q.1 = id from funext (hl q.1), fderiv_id] at h5
    have h6 : v = 0 := by
      have := DFunLike.congr_fun h5 v
      simp only [ContinuousLinearMap.comp_apply, h3, map_zero] at this
      exact this
    rw [h6]
    rfl
  have hinv : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => J q.1 q.2 := by
    rw [contDiff_iff_contDiffAt]
    intro q
    set r : ℝ × (ℂ × ℝ) := (q.1, J q.1 q.2) with hrdef
    have hFr : F r = q := Prod.ext rfl (hr q.1 q.2)
    obtain ⟨g, -, hg, hgF⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      (hF.contMDiff r) (by
        rw [mfderiv_eq_fderiv]
        exact ⟨hinj r, (LinearMap.injective_iff_surjective (f :=
          (fderiv ℝ F r : ℝ × (ℂ × ℝ) →ₗ[ℝ] ℝ × (ℂ × ℝ)))).1 (hinj r)⟩)
    rw [hFr] at hg hgF
    refine (contDiffAt_snd.comp q (contMDiffAt_iff_contDiffAt.1 hg)).congr_of_eventuallyEq ?_
    filter_upwards [hgF] with y hy
    have : g y = (y.1, J y.1 y.2) := hFinj (hy.trans (Prod.ext rfl (hr y.1 y.2).symm))
    rw [Function.comp_apply, this]
  exact ⟨⟨H, J, hsm, hinv, fun u p => hl u p, fun u p => hr u p, hH.2.1, K, hK, htime, hfix⟩, rfl⟩

/-- **Isotopy extension in disc and time.**  A smooth family `c x s` of regular curves, embedded
disjointly for each `s` in `[0, 1]`, which moves no point of a time outside `[δ, 1 - δ]` and
whose points of large parameter have times outside this interval, is followed by a motion. -/
theorem exists_discMotion_of_curves {X : Type*} [Finite X] (c : X → ℝ → ℝ → ℂ × ℝ)
    (hc : ∀ x, ContDiff ℝ ∞ fun q : ℝ × ℝ => c x q.1 q.2)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y u v, c x s u = c y s v → x = y ∧ u = v)
    (hreg : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, deriv (c x s) u ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ x u, ∀ s ∈ Icc (0 : ℝ) 1, (c x s u).2 ∉ Icc δ (1 - δ) →
      ∀ s' ∈ Icc (0 : ℝ) 1, c x s' u = c x s u)
    {R : ℝ} (hR : ∀ x u, R ≤ |u| → ∀ s ∈ Icc (0 : ℝ) 1, (c x s u).2 ∉ Icc (δ / 2) (1 - δ / 2)) :
    ∃ φ : DiscMotion, ∀ x u, φ.toFun 1 (c x 0 u) = c x 1 u := by
  cases nonempty_fintype X
  let e : ℝ → ℝ := Real.smoothTransition
  have he : ∀ s, e s ∈ Icc (0 : ℝ) 1 :=
    fun s => ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set c' : X → ℝ → ℝ → ℂ × ℝ := fun x s u => c x (e s) u with hc'def
  have hc' : ∀ x, ContDiff ℝ ∞ fun q : ℝ × ℝ => c' x q.1 q.2 := fun x =>
    (hc x).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hcc : ∀ x s, Continuous (c' x s) := fun x s =>
    (hc' x).continuous.comp (continuous_const.prodMk continuous_id)
  let D : X → Set ℝ := fun _ => Icc (-R) R
  have hcompact : ∀ s, IsCompact (⋃ x, c' x s '' D x) := fun s =>
    isCompact_iUnion fun x => isCompact_Icc.image (hcc x s)
  -- a cut-off that is one on all moving points
  set P : Set (ℂ × ℝ) := ⋃ x, (fun q : ℝ × ℝ => c x q.1 q.2) '' (Icc 0 1 ×ˢ Icc (-R) R)
  have hP : IsCompact P :=
    isCompact_iUnion fun x => (isCompact_Icc.prod isCompact_Icc).image (hc x).continuous
  obtain ⟨M, hM⟩ := (hP.image continuous_fst).isBounded.subset_closedBall 0
  set lam : ℂ × ℝ → ℝ := fun p => Real.smoothTransition (2 - ‖p.1‖ ^ 2 / (M ^ 2 + 1)) *
    (Real.smoothTransition ((p.2 - δ / 2) / (δ / 2)) *
      Real.smoothTransition ((1 - δ / 2 - p.2) / (δ / 2))) with hlamdef
  have hlam : ContDiff ℝ ∞ lam :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((contDiff_norm_sq ℝ).comp contDiff_fst).div_const _))).mul
      ((Real.smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_snd).div_const _)))
  have hsep : ∀ s₀ x, ∀ t₁ ∈ D x, ∀ ε > 0, ∃ U ∈ 𝓝 (c' x s₀ t₁), ∀ x', ∀ t' ∈ D x',
      c' x' s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c' x' s t' = c' x s t := by
    intro s₀ x t₁ ht₁ ε hε
    classical
    set Q : Set (ℂ × ℝ) := ⋃ x', c' x' s₀ ''
      (Icc (-R) R \ if x' = x then Metric.ball t₁ ε else ∅)
    have hQ : IsCompact Q := isCompact_iUnion fun x' => by
      refine (isCompact_Icc.diff ?_).image (hcc x' s₀)
      split_ifs
      · exact Metric.isOpen_ball
      · exact isOpen_empty
    refine ⟨Qᶜ, hQ.isClosed.isOpen_compl.mem_nhds fun h => ?_, fun x' t' ht' hU => ?_⟩
    · obtain ⟨x', t', ⟨-, ht''⟩, he'⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := hinj _ (he s₀) x' x t' t₁ he'
      simp [hε] at ht''
    · by_contra hcon
      push Not at hcon
      refine hU (mem_iUnion.2 ⟨x', t', ⟨ht', fun hb => ?_⟩, rfl⟩)
      split_ifs at hb with hx
      · subst hx
        obtain ⟨s, hs⟩ := hcon t' (by simpa [Real.dist_eq] using hb)
        exact hs rfl
      · exact hb
  have hlamfix : ∀ s₀ x, ∀ t ∈ D x, lam (c' x s₀ t) ≠ 1 → ∀ s, c' x s t = c' x s₀ t := by
    intro s₀ x t ht hne s
    refine hfix x t (e s₀) (he s₀) (fun h => hne ?_) (e s) (he s)
    have h1 : ‖(c x (e s₀) t).1‖ ≤ M := by
      simpa using hM ⟨_, mem_iUnion.2 ⟨x, (e s₀, t), ⟨he s₀, ht⟩, rfl⟩, rfl⟩
    have hM0 : (0 : ℝ) < M ^ 2 + 1 := by positivity
    have h3 : ‖(c x (e s₀) t).1‖ ^ 2 / (M ^ 2 + 1) ≤ 1 := by
      rw [div_le_one hM0]
      nlinarith [norm_nonneg (c x (e s₀) t).1]
    simp only [hlamdef, hc'def]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ (by linarith)]; linarith [h.1]),
      Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ (by linarith)]; linarith [h.2]), one_mul, one_mul]
  obtain ⟨H, hH, hZ, hcarry⟩ := IsotopyExtension.exists_isAmbientIsotopyRel_of_family_of_cutoff
    D c' hc' hcompact hsep (fun s₀ x t _ => hreg x _ (he s₀) t) hlam hlamfix
  -- the support
  set K : Set (ℂ × ℝ) := Metric.closedBall 0 (2 * (|M| + 1)) ×ˢ Icc (δ / 2) (1 - δ / 2)
  have hzero : ∀ p ∉ K, lam p = 0 := by
    intro p hp
    simp only [K, mem_prod, mem_Icc, mem_closedBall_zero_iff, not_and_or, not_le] at hp
    simp only [hlamdef]
    rcases hp with h | (h | h)
    all_goals first
      | rw [Real.smoothTransition.zero_of_nonpos (x := (p.2 - δ / 2) / (δ / 2))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul, mul_zero]
      | rw [Real.smoothTransition.zero_of_nonpos (x := (1 - δ / 2 - p.2) / (δ / 2))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, mul_zero]
      | rw [Real.smoothTransition.zero_of_nonpos (x := 2 - ‖p.1‖ ^ 2 / (M ^ 2 + 1)) (by
          rw [sub_nonpos, le_div_iff₀ (by positivity)]
          nlinarith [sq_abs M, abs_nonneg M]), zero_mul]
  obtain ⟨φ, hφ⟩ := exists_discMotion hH ((isCompact_closedBall 0 _).prod isCompact_Icc)
    (fun p (hp : p ∈ K) => ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    (fun u p hp => hZ u p (hzero p hp))
  refine ⟨φ, fun x u => ?_⟩
  have h0 : c' x 0 u = c x 0 u := by simp [hc'def, e, Real.smoothTransition.zero]
  have h1 : c' x 1 u = c x 1 u := by simp [hc'def, e, Real.smoothTransition.one]
  rw [hφ]
  by_cases hu : u ∈ D x
  · rw [← h0, ← h1]
    exact hcarry x u hu
  · have hu' : R ≤ |u| := by
      by_contra h
      exact hu (abs_le.1 (not_le.1 h).le)
    have hout := hR x u hu' 0 ⟨le_rfl, zero_le_one⟩
    rw [hZ 1 _ (hzero _ fun hp => hout hp.2)]
    refine (hfix x u 0 ⟨le_rfl, zero_le_one⟩ (fun h => hout ?_) 1 ⟨zero_le_one, le_rfl⟩).symm
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end FoamCat.KirbyColour

end
