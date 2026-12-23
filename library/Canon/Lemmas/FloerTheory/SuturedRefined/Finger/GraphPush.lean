/-
An isotopy of the surface that carries the graphs of one family of small functions to another.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.Fingers

/-!
# Pushing graphs in bands

The convex combinations of two families of small functions have graphs that are disjoint circles
in their bands.  An isotopy of compact support carries the first graphs to the second through
them point by point, so a point keeps its first coordinate and its track is known.

## Main results

* `FarFloer.Sutured.exists_graphPush`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real
open FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FarFloer.Sutured

/-- A family of small functions: smooth, of period a turn, less than one with their slopes. -/
def IsSmallFamily {n : ℕ} (f : Fin n → ℝ → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (f i) ∧ Periodic (f i) (2 * π) ∧ (∀ v, |f i v| < 1) ∧ ∀ v, |deriv (f i) v| < 1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {n : ℕ} {G : Fin n → ℝ × ℝ → S} {K : Set S}

/-- The graphs of small functions are disjoint circles in the bands. -/
theorem IsSmallFamily.isCircleSystem {f : Fin n → ℝ → ℝ} (hf : IsSmallFamily f)
    (hG : IsBandFamily K G) : IsCircleSystem K fun i v => G i (v, f i v) :=
  hG.isCircleSystem le_rfl fun i => ⟨id, f i, contDiff_id, fun θ => by simp, fun θ => rfl,
    (hf i).1, (hf i).2.1, (hf i).2.2.1, (hf i).2.2.2, fun θ => rfl⟩

/-- **Pushing graphs.**  An isotopy of compact support carries the graphs of one small family to
those of another, each point along the segment over its first coordinate. -/
theorem exists_graphPush [SigmaCompactSpace S] (hG : IsBandFamily K G) {f g : Fin n → ℝ → ℝ}
    (hf : IsSmallFamily f) (hg : IsSmallFamily g) :
    ∃ L : Set S, IsCompact L ∧ ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      (∀ i v, A.map 1 (G i (v, f i v)) = G i (v, g i v)) ∧
      ∀ σ : ℝ, ∃ θ ∈ Icc (0 : ℝ) 1, ∀ i v,
        A.map σ (G i (v, f i v)) = G i (v, f i v + θ * (g i v - f i v)) := by
  obtain ⟨b, hb, hfb, hgb⟩ : ∃ b < (1 : ℝ), (∀ i v, |f i v| ≤ b) ∧ ∀ i v, |g i v| ≤ b := by
    have hbound : ∀ h : Fin n → ℝ → ℝ, IsSmallFamily h →
        ∀ i, ∃ b < (1 : ℝ), ∀ v, |h i v| ≤ b := fun h hh i => by
      obtain ⟨v₀, -, hv₀⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.2 Real.two_pi_pos.le) (hh i).1.continuous.abs.continuousOn
      refine ⟨|h i v₀|, (hh i).2.2.1 v₀, fun v => ?_⟩
      obtain ⟨w, hw, he⟩ := (hh i).2.1.exists_mem_Ico₀ Real.two_pi_pos v
      exact he ▸ hv₀ (Ico_subset_Icc_self hw)
    choose bf hbf hbf' using hbound f hf
    choose bg hbg hbg' using hbound g hg
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨0, one_pos, isEmptyElim, isEmptyElim⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => max (bf i) (bg i)
    exact ⟨max (bf j) (bg j), max_lt (hbf j) (hbg j),
      fun i v => (hbf' i v).trans ((le_max_left _ _).trans (hj i)),
      fun i v => (hbg' i v).trans ((le_max_right _ _).trans (hj i))⟩
  set L : Set S := ⋃ i, G i '' (Icc (0 : ℝ) (2 * π) ×ˢ Icc (-((b + 1) / 2)) ((b + 1) / 2))
  have hL : IsCompact L := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hG.isBand i).contMDiff.continuous
  have hint : ∀ i θ y, |y| ≤ b → G i (θ, y) ∈ interior L := fun i θ y hy => by
    have hyb : |y| < (b + 1) / 2 := by linarith
    obtain ⟨Φ, hmem, heq⟩ := (hG.isBand i).isLocalDiffeomorphAt (θ, y) (by linarith)
    refine mem_interior.2 ⟨Φ '' (Φ.source ∩ {p : ℝ × ℝ | |p.2| < (b + 1) / 2}), ?_,
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Φ.open_source.inter (isOpen_lt (continuous_snd.abs) continuous_const))
        inter_subset_left, ⟨(θ, y), ⟨hmem, hyb⟩, (heq hmem).symm⟩⟩
    rintro _ ⟨p, ⟨hps, hpb⟩, rfl⟩
    rw [show Φ p = G i p from (heq hps).symm]
    have hper : Periodic (fun u => G i (u, p.2)) (2 * π) := fun u => (hG.isBand i).periodic u p.2
    obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
    exact mem_iUnion.2 ⟨i, (u, p.2), ⟨Ico_subset_Icc_self hu, abs_le.1 hpb.le⟩, he.symm⟩
  -- the moving circles
  set m : Fin n → ℝ → ℝ → ℝ := fun i t v => f i v + Real.smoothTransition t * (g i v - f i v)
  have hconv : ∀ {t a c r : ℝ}, t ∈ Icc (0 : ℝ) 1 → |a| ≤ r → |c| ≤ r →
      |a + t * (c - a)| ≤ r := fun {t a c r} ht ha hc => by
    rw [abs_le] at ha hc ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  have hθ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hmb : ∀ i t v, |m i t v| ≤ b := fun i t v => hconv (hθ t) (hfb i v) (hgb i v)
  have hm : ∀ t, IsSmallFamily fun i => m i t := fun t i => by
    refine ⟨(hf i).1.add (contDiff_const.mul ((hg i).1.sub (hf i).1)), fun v => ?_,
      fun v => (hmb i t v).trans_lt hb, fun v => ?_⟩
    · show m i t (v + 2 * π) = m i t v
      simp only [m, (hf i).2.1 v, (hg i).2.1 v]
    · have hd : HasDerivAt (m i t)
          (deriv (f i) v + Real.smoothTransition t * (deriv (g i) v - deriv (f i) v)) v :=
        ((hf i).1.differentiable (by simp) v).hasDerivAt.add
          ((((hg i).1.differentiable (by simp) v).hasDerivAt.sub
            ((hf i).1.differentiable (by simp) v).hasDerivAt).const_mul _)
      rw [hd.deriv]
      have h1 := (hf i).2.2.2 v
      have h2 := (hg i).2.2.2 v
      have h3 := hconv (hθ t) (le_max_left |deriv (f i) v| |deriv (g i) v|)
        (le_max_right |deriv (f i) v| |deriv (g i) v|)
      exact h3.trans_lt (max_lt h1 h2)
  set F : Fin n → ℝ → Circle → S := fun i t =>
    Manifold.circleDescent fun v => G i (v, m i t v)
  have hsys : ∀ t, IsCircleSystem K fun i v => G i (v, m i t v) := fun t =>
    (hm t).isCircleSystem hG
  have hexp : ∀ i t v, F i t (Circle.exp v) = G i (v, m i t v) := fun i t v =>
    Manifold.circleDescent_exp ((hsys t).periodic i) v
  have hinj : ∀ t i j u v, F i t u = F j t v → i = j ∧ u = v := fun t i j u v huv => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    obtain ⟨y, rfl⟩ := Circle.exp_surjective v
    rw [hexp, hexp] at huv
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 ((hsys t).disjoint hne) (mem_range_self x) ⟨y, huv.symm⟩
    obtain ⟨k, hk⟩ := (hsys t).injective i x y huv
    exact ⟨rfl, Circle.exp_eq_exp.2 ⟨k, by linarith⟩⟩
  have hoff : ∀ i t u, F i t u ∉ (interior L)ᶜ := fun i t u h => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [hexp] at h
    exact h (hint i x _ (hmb i t x))
  have hsheet : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (BP.sheet (F i)) := fun i => by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, m i q.1 q.2) :=
      contDiff_snd.prodMk (((hf i).1.comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (((hg i).1.comp contDiff_snd).sub ((hf i).1.comp contDiff_snd))))
    exact ((hG.isBand i).contMDiff.comp h.contMDiff).congr fun q => hexp i q.1 q.2
  have hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ' => BP.sheet (F i) (t, θ')) θ (1 : ℝ) ≠ 0 :=
    fun i t θ => by
      have h := (hsys t).velocity_ne_zero i θ
      rwa [show (fun v => G i (v, m i t v)) = fun θ' => BP.sheet (F i) (t, θ') from
        funext fun θ' => (hexp i t θ').symm] at h
  obtain ⟨Ψ, hΨ, hΨ', hΨ0, hfix, hcarry⟩ := BP.exists_diffeotopy_of_movingCircles
    isOpen_interior.isClosed_compl hL (by rw [compl_compl]; exact interior_subset) hsheet hne hinj
    hoff
  have hstart : ∀ i v, F i 0 (Circle.exp v) = G i (v, f i v) := fun i v => by
    rw [hexp]
    simp [m, Real.smoothTransition.zero_of_nonpos le_rfl]
  refine ⟨L, hL, ⟨Ψ, hΨ, hΨ', hΨ0,
    fun t z hz => hfix t z fun h => hz (interior_subset h)⟩, fun i v => ?_,
    fun σ => ⟨_, hθ (Real.smoothTransition σ), fun i v => ?_⟩⟩
  · show Ψ 1 (G i (v, f i v)) = _
    rw [← hstart i v, hcarry i 1, hexp]
    simp [m, Real.smoothTransition.one_of_one_le le_rfl]
  · show Ψ σ (G i (v, f i v)) = _
    rw [← hstart i v, hcarry i σ, hexp]

end FarFloer.Sutured

end
