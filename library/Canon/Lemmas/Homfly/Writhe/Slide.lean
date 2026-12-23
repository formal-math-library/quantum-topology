/-
The writhe is unchanged by slides of three-space.
-/
import Canon.Lemmas.Homfly.Writhe.Basic
import Canon.Lemmas.Homfly.Writhe.Loops
import Canon.Lemmas.Skein.BallStandard

/-!
# The writhe under slides

A slide `J` of three-space moves the link of the two pushes of every component to an isotopic
link, and the images of the two pushes are deformed, within the images of the band, to the
pushes of the image curves along the images of the fields.

## Main results

* `Homfly.Writhe.IsFramed.map`: images of framed curves under immersive injections are framed.
* `Homfly.Writhe.writhe_slide`: a slide keeps the writhe.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter GaussLinking Knot
open scoped ContDiff Topology Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {c v : Fin n → ℝ → R3}

/-- The derivative of the image of a curve under a differentiable map. -/
theorem deriv_map {J : R3 → R3} (hJ : Differentiable ℝ J) {γ : ℝ → R3} (hγ : Differentiable ℝ γ)
    (t : ℝ) : deriv (fun s => J (γ s)) t = fderiv ℝ J (γ t) (deriv γ t) :=
  ((hJ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv

/-- The image of framed curves under a smooth injection with injective differentials. -/
theorem IsFramed.map (h : IsFramed c v) {J : R3 → R3} (hJ : ContDiff ℝ ∞ J) (hinj : Injective J)
    (hd : ∀ p, Injective (fderiv ℝ J p)) :
    IsFramed (fun i t => J (c i t)) fun i t => fderiv ℝ J (c i t) (v i t) := by
  refine ⟨fun i => hJ.comp (h.contDiff i),
    fun i => ((hJ.fderiv_right le_rfl).comp (h.contDiff i)).clm_apply (h.contDiff_field i),
    fun i t => by simp [h.periodic i t],
    fun i t => by simp [h.periodic i t, h.periodic_field i t],
    fun i j s t e => h.inj i j s t (hinj e), fun i t => ?_⟩
  rw [deriv_map (hJ.differentiable (by simp)) ((h.contDiff i).differentiable (by simp)),
    LinearIndependent.pair_iff]
  intro a b hab
  rw [← map_smul, ← map_smul, ← map_add] at hab
  exact LinearIndependent.pair_iff.1 (h.indep i t) a b (hd _ (by rw [hab, map_zero]))

/-- The link of the pushes by `-ε` and by `ε` of all curves. -/
theorem exists_sideLink (h : IsFramed c v) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ K : Knot.Link (𝓡 3) R3 (n + n), ∀ k s, K k s =
      Sum.elim (fun i t => c i t + (-ε) • v i t) (fun i t => c i t + ε • v i t)
        (finSumFinEquiv.symm k) (s / (2 * Real.pi)) := by
  obtain ⟨ε₁, hε₁, hne⟩ := exists_pos_forall_band_eq
    (fun i p => c i p.2.1 + p.2.2 • v i p.2.1)
    (fun i => (((h.contDiff i).of_le (by norm_cast)).comp (by fun_prop)).add
      ((contDiff_snd.comp contDiff_snd).smul
        (((h.contDiff_field i).of_le (by norm_cast)).comp (by fun_prop))))
    (fun i u t a => by simp [h.periodic i t, h.periodic_field i t])
    (fun u _ i j s t e => h.inj i j s t (by simpa using e))
    (fun u _ i t => by
      have e : deriv (fun a : ℝ => c i t + a • v i t) 0 = v i t :=
        (((hasDerivAt_id' (0 : ℝ)).smul_const (v i t)).const_add (c i t)).deriv.trans
          (one_smul ℝ _)
      simpa [e] using h.indep i t)
  obtain ⟨ε₂, hε₂, hli⟩ := NormalBand.exists_pos_forall_linearIndependent (c := c) (v := v)
    one_pos (fun i => (h.contDiff i).of_le (by norm_cast))
    (fun i => (h.contDiff_field i).of_le (by norm_cast)) h.periodic h.periodic_field h.indep
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
  have ha : |ε| ≤ min ε₁ ε₂ ∧ |-ε| ≤ min ε₁ ε₂ := by
    rw [abs_neg, abs_of_pos hε.1]; exact ⟨hε.2, hε.2⟩
  set amt : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => -ε) fun _ => ε with hamt
  set idx : Fin n ⊕ Fin n → Fin n := Sum.elim id id with hidx
  have e : ∀ x, Sum.elim (fun i t => c i t + (-ε) • v i t) (fun i t => c i t + ε • v i t) x =
      fun t => c (idx x) t + amt x • v (idx x) t := by
    rintro (i | i) <;> rfl
  have hamt' : ∀ x, |amt x| ≤ min ε₁ ε₂ := by rintro (i | i); exacts [ha.2, ha.1]
  refine ⟨loopLink (fun k t => c (idx (finSumFinEquiv.symm k)) t +
    amt (finSumFinEquiv.symm k) • v (idx (finSumFinEquiv.symm k)) t) ?_ ?_ ?_ ?_,
    fun k s => by rw [loopLink_apply, e (finSumFinEquiv.symm k)]⟩
  · exact fun k => (h.contDiff _).add ((h.contDiff_field _).const_smul _)
  · exact fun k t => by simp [h.periodic _ t, h.periodic_field _ t]
  · intro k t h0
    have hd : HasDerivAt
        (fun t => c (idx (finSumFinEquiv.symm k)) t +
          amt (finSumFinEquiv.symm k) • v (idx (finSumFinEquiv.symm k)) t)
        (deriv (c (idx (finSumFinEquiv.symm k))) t +
          amt (finSumFinEquiv.symm k) • deriv (v (idx (finSumFinEquiv.symm k))) t) t :=
      ((h.contDiff _).differentiable (by simp) t).hasDerivAt.add
        (((h.contDiff_field (idx (finSumFinEquiv.symm k))).differentiable (by simp) t).hasDerivAt.fun_const_smul (amt (finSumFinEquiv.symm k)))
    rw [hd.deriv] at h0
    exact (hli _ t _ ((hamt' _).trans (min_le_right _ _))).ne_zero 0 (by simpa using h0)
  · intro k l s t e'
    obtain ⟨hi, hab, hk⟩ := hne 0 ⟨le_rfl, zero_le_one⟩ _ _ s t _ _
      ((hamt' _).trans (min_le_left _ _)) ((hamt' _).trans (min_le_left _ _)) e'
    refine ⟨finSumFinEquiv.symm.injective ?_, hk⟩
    have := hε.1
    rcases hx : finSumFinEquiv.symm k with i | i <;> rcases hy : finSumFinEquiv.symm l with j | j <;>
      simp only [hx, hy, hamt, hidx, Sum.elim_inl, Sum.elim_inr, id_eq] at hi hab <;>
      first | (subst hi; rfl) | linarith

/-- A slide keeps the writhe. -/
theorem writhe_slide (h : IsFramed c v) {J : R3 → R3} (hJ : Skein.BallStandard.IsSlide J) :
    writhe (fun i t => J (c i t)) (fun i t => fderiv ℝ J (c i t) (v i t)) = writhe c v := by
  have hd : ∀ p, Injective (fderiv ℝ J p) := fun p =>
    LinearMap.ker_eq_bot.1 (by
      by_contra hne
      exact (hJ.2.2.1 p).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne))
  have hJc := hJ.1
  have h' := h.map hJc hJ.2.1 hd
  -- the images of the band and their linearisation along the core
  set F : Fin n → ℝ × ℝ × ℝ → R3 := fun i p => J (c i p.2.1) +
    ((1 - p.1) * p.2.2) • fderiv ℝ J (c i p.2.1) (v i p.2.1) +
    p.1 • (J (c i p.2.1 + p.2.2 • v i p.2.1) - J (c i p.2.1)) with hF
  have hFc : ∀ i, ContDiff ℝ 2 (F i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => c i p.2.1 := (h.contDiff i).comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => v i p.2.1 :=
      (h.contDiff_field i).comp (by fun_prop)
    exact ((((hJc.comp h1).add (((contDiff_const.sub contDiff_fst).mul
      (contDiff_snd.comp contDiff_snd)).smul ((h'.contDiff_field i).comp
        (contDiff_fst.comp contDiff_snd)))).add (contDiff_fst.smul
      ((hJc.comp (h1.add ((contDiff_snd.comp contDiff_snd).smul h2))).sub
        (hJc.comp h1))))).of_le (by norm_cast)
  have hFp : ∀ i u t a, F i (u, t + 1, a) = F i (u, t, a) := fun i u t a => by
    simp [hF, h.periodic i t, h.periodic_field i t]
  have hF0 : ∀ i u t, F i (u, t, 0) = J (c i t) := fun i u t => by simp [hF]
  obtain ⟨ε₁, hε₁, hne⟩ := exists_pos_forall_band_eq F (fun i => (hFc i).of_le (by norm_num)) hFp
    (fun u _ i j s t e => h'.inj i j s t (by simpa [hF0] using e))
    (fun u _ i t => by
      have e : HasDerivAt (fun a => F i (u, t, a)) (fderiv ℝ J (c i t) (v i t)) 0 := by
        have h1 : HasDerivAt (fun a : ℝ => J (c i t + a • v i t))
            (fderiv ℝ J (c i t) (v i t)) 0 := by
          have h2 : HasFDerivAt J (fderiv ℝ J (c i t)) (c i t + (0 : ℝ) • v i t) := by
            simpa using (hJc.differentiable (by simp) (c i t)).hasFDerivAt
          have h3 := h2.comp_hasDerivAt 0
            (((hasDerivAt_id' (0 : ℝ)).smul_const (v i t)).const_add (c i t))
          simp only [one_smul] at h3
          exact h3
        refine (((((hasDerivAt_id' (0 : ℝ)).const_mul (1 - u)).smul_const
          (fderiv ℝ J (c i t) (v i t))).const_add (J (c i t))).add
            ((h1.sub_const (J (c i t))).const_smul u)).congr_deriv ?_
        module
      rw [e.deriv, funext fun t' => hF0 i u t']
      exact h'.indep i t)
  obtain ⟨ε₂, hε₂, hK⟩ := exists_sideLink h
  refine writhe_eq ?_
  filter_upwards [h.eventually_bandLinking, Ioc_mem_nhdsGT hε₁, Ioc_mem_nhdsGT hε₂]
    with ε hε hm₁ hm₂
  rw [← hε]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hεa : |ε| ≤ ε₁ ∧ |-ε| ≤ ε₁ := by rw [abs_neg, abs_of_pos hm₁.1]; exact ⟨hm₁.2, hm₁.2⟩
  -- from the pushes of the image curves to the images of the pushes
  have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun u s => coords3 (F i (u, s, -ε))) (c₂ := fun u t => coords3 (F j (u, t, ε)))
    (coords3.contDiff.comp ((hFc i).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))))
    (coords3.contDiff.comp ((hFc j).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))))
    (fun u s => congrArg coords3 (hFp i u s _)) (fun u t => congrArg coords3 (hFp j u t _))
    (u := 0) (u' := 1) (fun u hu s t e => by
      rw [uIcc_of_le zero_le_one] at hu
      have := (hne u hu i j s t _ _ hεa.2 hεa.1 (coords3_injective e)).2.1
      linarith [hm₁.1])
  obtain ⟨K, hKe⟩ := hK ε hm₂
  obtain ⟨G, hG, hG0, hG1⟩ := hJ.isotopic_mapLink K
  have key' := Knot.linkingIntegral_eq_of_contMDiff_family (F := fun u k => G u k) hG
    (fun u k => (G u).periodic k) (fun u k l s t e => ((G u).injective e).1)
    (i := finSumFinEquiv (Sum.inl i)) (j := finSumFinEquiv (Sum.inr j))
    (by simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, not_false_eq_true]) 1 0
  rw [hG0, hG1] at key'
  have hscale : ∀ f g : ℝ → ℝ × ℝ × ℝ, gaussLinking (2 * Real.pi)
      (fun s => f (s / (2 * Real.pi))) (fun t => g (t / (2 * Real.pi))) = gaussLinking 1 f g := by
    intro f g
    have := gaussLinking_comp_mul_left
      (show (2 * Real.pi)⁻¹ ≠ 0 by positivity) 1 f g
    rw [div_inv_eq_mul, one_mul] at this
    simpa [div_eq_inv_mul] using this
  have hcK : ∀ x s, coords3 (K (finSumFinEquiv x) s) = coords3
      (Sum.elim (fun i t => c i t + (-ε) • v i t) (fun i t => c i t + ε • v i t) x
        (s / (2 * Real.pi))) := fun x s => by rw [hKe, Equiv.symm_apply_apply]
  calc gaussLinking 1 (sideCurve _ _ (-ε) i) (sideCurve _ _ ε j)
      = gaussLinking 1 (fun s => coords3 (J (c i s + (-ε) • v i s)))
          (fun t => coords3 (J (c j t + ε • v j t))) := by
        refine Eq.trans ?_ (key.trans ?_)
        · congr 1 <;> funext s <;> simp [sideCurve, hF]
        · congr 1 <;> funext s <;> simp [hF]
    _ = linkingIntegral (hJ.mapLink K (finSumFinEquiv (Sum.inl i)))
          (hJ.mapLink K (finSumFinEquiv (Sum.inr j))) := by
        rw [← hscale]
        unfold linkingIntegral
        congr 1 <;> funext s <;>
          simp only [Skein.BallStandard.IsSlide.mapLink_apply, hKe, Equiv.symm_apply_apply,
            Sum.elim_inl, Sum.elim_inr]
    _ = linkingIntegral (K (finSumFinEquiv (Sum.inl i))) (K (finSumFinEquiv (Sum.inr j))) := key'
    _ = gaussLinking 1 (sideCurve c v (-ε) i) (sideCurve c v ε j) := by
        rw [← hscale]
        unfold linkingIntegral
        simp only [hcK, Sum.elim_inl, Sum.elim_inr]
        rfl

end Homfly.Writhe
