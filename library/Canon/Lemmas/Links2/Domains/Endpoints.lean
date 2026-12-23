/-
Rules for the end points of the boundary of a two-chain.
-/
import Canon.Lemmas.Links2.Domains.OrientedCharts

/-!
# End points of two-chains

## Main results

* `Published2.Domains.exists_chart_of_isStraightening`: a smooth positive chart in which two sets of
  curves are the axes is one that the corner condition may use.
* `Published2.Domains.isConnectingDomain_indicator_iff`: the domains that a function gives when its
  values on the curves are replaced by zero.
* `Published2.Domains.HasEndpoints.add`: end points add up.
* `Published2.Domains.HasEndpoints.swap`: on the other set of curves the end points are the
  opposite.
* `Published2.Domains.hasEndpoints_zero_iff`: without end points a two-chain is a periodic domain.
-/

noncomputable section

open Set Metric Filter Topology Complex

open FloerAnalysis FloerAnalysis.CornerChart Manifold3

namespace Published2.Domains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A B : Set S} {f g : S → ℤ} {p : S}

/-- A smooth positive chart in which the two sets of curves are the axes is a crossing chart that
keeps the orientation. -/
theorem exists_chart_of_isStraightening {n : ℕ∞} (hn : n ≠ 0) {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening n p Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)) :
    IsCrossingChart univ A B p (onUniv Ψ) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => chartAt ℂ p ((onUniv Ψ).symm z : S)) L 0 ∧ 0 < L.det :=
  ⟨isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax, _,
    ((hΨ.contDiffOn.differentiableOn (by exact_mod_cast hn)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt,
        hΨ.det_pos 0 (mem_ball_self one_pos)⟩

open Classical in
/-- A function gives a domain from `x` to `y`, when its values on the curves are replaced by zero,
exactly if it is constant on the regions, zero at the basepoints off the curves, and has the end
points of such a domain. -/
theorem isConnectingDomain_indicator_iff {d : ℕ} {a b : Fin d → Set S} {w : Set S}
    {x y : SymmetricProductSpace S d} :
    IsConnectingDomain a b w x y ((curveUnion a ∪ curveUnion b)ᶜ.indicator f) ↔
      (∀ p ∉ curveUnion a ∪ curveUnion b,
        ∀ q ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ p, f q = f p) ∧
      (∀ p ∈ w, p ∉ curveUnion a ∪ curveUnion b → f p = 0) ∧
      HasEndpoints (curveUnion a) (curveUnion b) f fun p =>
        (SymmetricProductSpace.points y).count p - (SymmetricProductSpace.points x).count p := by
  refine and_congr isTwoChain_indicator_iff (and_congr (forall₂_congr fun p _ => ?_)
    (hasEndpoints_congr fun p hp => indicator_of_mem hp f))
  rw [indicator_apply_eq_zero]
  rfl

/-- The end points of a sum of two-chains are the sum of the end points. -/
theorem HasEndpoints.add {c d : S → ℤ}
    (hg : ∀ p ∉ A ∪ B, ∀ q ∈ connectedComponentIn (A ∪ B)ᶜ p, g q = g p) (hc : HasEndpoints A B f c)
    (hd : HasEndpoints A B g d) : HasEndpoints A B (f + g) (c + d) := by
  refine ⟨fun p hp => by simp [hc.1 p hp, hd.1 p hp], fun p hp => ?_⟩
  obtain ⟨χ, hχ, hL, e⟩ := hc.2 p hp
  obtain ⟨χ', hχ', hL', e'⟩ := hd.2 p hp
  refine ⟨χ, hχ, hL, ?_⟩
  rw [Pi.add_apply, e, e', endpoint_eq hg hχ' hχ hL' hL]
  simp only [Pi.add_apply]
  ring

/-- The quarter turn that carries the imaginary axis to the real one. -/
def quarterTurn : ℂ ≃ₜ ℂ where
  toFun z := -I * z
  invFun z := I * z
  left_inv z := by simp [← mul_assoc]
  right_inv z := by simp [← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- On the other set of curves the end points are the opposite ones. -/
theorem HasEndpoints.swap {c : S → ℤ} (h : HasEndpoints A B f c) : HasEndpoints B A f (-c) := by
  refine ⟨fun p hp => by rw [Pi.neg_apply, h.1 p fun hq => hp ⟨hq.2, hq.1⟩, neg_zero],
    fun p hp => ?_⟩
  obtain ⟨χ, hχ, ⟨L, hL, hd⟩, e⟩ := h.2 p ⟨hp.2, hp.1⟩
  set χ' := χ.trans quarterTurn.toOpenPartialHomeomorph with hχ'
  have hsymm : ∀ z, χ'.symm z = χ.symm (I * z) := fun _ => rfl
  have hball : ∀ z : ℂ, I * z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_I, one_mul]
  refine ⟨χ', ⟨?_, ?_, fun z hz => ?_⟩, ⟨L.comp (I • ContinuousLinearMap.id ℝ ℂ), ?_, ?_⟩, ?_⟩
  · ext z
    have : z ∈ χ'.target ↔ I * z ∈ χ.target := by
      rw [hχ', OpenPartialHomeomorph.trans_target]
      exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [this, hχ.1, hball]
  · rw [hsymm, mul_zero, hχ.2.1]
  · have := hχ.2.2 _ ((hball z).2 hz)
    rw [hsymm, this.1, this.2]
    simp
  · have h1 : HasFDerivAt (fun z : ℂ => I * z) (I • ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_mul I
    exact HasFDerivAt.comp (0 : ℂ) (f := fun z => I * z) (g := fun z => chartAt ℂ p (χ.symm z : S))
      (by rw [mul_zero]; exact hL) h1
  · show 0 < LinearMap.det ((L : ℂ →ₗ[ℝ] ℂ) ∘ₗ
      ((I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    refine mul_pos hd ?_
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  · have q (j : ZMod 4) : quadrantPoint χ' j = quadrantPoint χ (j + 1) := by
      unfold quadrantPoint
      rw [hsymm]
      congr 2
      have : ∀ j : ZMod 4, I * I ^ j.val = I ^ (j + 1).val := fun j => by
        fin_cases j
        · exact (mul_one _).trans (pow_one _).symm
        · exact (congrArg (I * ·) (pow_one I)).trans (pow_two I).symm
        · exact (pow_succ' I 2).symm
        · exact (pow_succ' I 3).symm.trans Complex.I_pow_four
      rw [← this]
      ring
    rw [q, q, q, q, Pi.neg_apply, e, show (1 : ZMod 4) + 1 = 2 from rfl,
      show (3 : ZMod 4) + 1 = 0 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl]
    ring

/-- Where the curves cross in charts that keep the orientation, the two-chains without end points
that avoid the basepoints are the periodic domains, when these are taken to be zero on the
curves. -/
theorem hasEndpoints_zero_iff {w : Set S} (hex : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart univ A B p c ∧
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0 ∧ 0 < L.det) :
    (IsTwoChain (A ∪ B) f ∧ (∀ p ∈ w, f p = 0) ∧ HasEndpoints A B f 0) ↔
      (∀ p ∈ A ∪ B, f p = 0) ∧ IsPeriodicDomain univ A B w f := by
  unfold IsPeriodicDomain
  rw [← compl_eq_univ_sdiff, IsTwoChain, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hf => and_congr_right fun _ => ?_
  have hsum (g : ZMod 4 → ℤ) : ∑ j : ZMod 4, (-1) ^ j.val * g j = g 0 - g 1 + g 2 - g 3 := by
    refine (Fin.sum_univ_four fun j : Fin 4 => (-1) ^ (ZMod.val (n := 4) j) * g j).trans ?_
    change (-1) ^ 0 * g 0 + (-1) ^ 1 * g 1 + (-1) ^ 2 * g 2 + (-1) ^ 3 * g 3 = _
    ring
  have hq {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ} (hc : IsCrossingChart univ A B p c)
      {q : ZMod 4 → S} (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) :
      ∑ j : ZMod 4, (-1) ^ j.val * f (q j) = alternatingSum f c := by
    have e (j : ZMod 4) : f (q j) = f (quadrantPoint c j) := by
      obtain ⟨z, hz, hzq⟩ := hq j
      rw [← hzq]
      exact apply_eq_quadrantPoint hf hc hz
    rw [hsum fun j => f (q j), e, e, e, e, alternatingSum]
  constructor
  · rintro ⟨-, h⟩ p hp c hc q hqc
    obtain ⟨χ, hχ, -, e⟩ := h p hp
    have h0 : alternatingSum f χ = 0 := by
      rw [alternatingSum]
      rw [Pi.zero_apply] at e
      linarith
    rw [hq hc hqc]
    rcases alternatingSum_eq_or_neg hf hc hχ with h | h <;> rw [h, h0]
    exact neg_zero
  · refine fun h => ⟨fun _ _ => rfl, fun p hp => ?_⟩
    obtain ⟨χ, hχ, hL⟩ := hex p hp
    have := h p hp χ hχ (quadrantPoint χ) fun j => ⟨_, middle_mem_sector j, rfl⟩
    rw [hsum fun j => f (quadrantPoint χ j)] at this
    exact ⟨χ, hχ, hL, by rw [Pi.zero_apply]; linarith⟩

end Published2.Domains
