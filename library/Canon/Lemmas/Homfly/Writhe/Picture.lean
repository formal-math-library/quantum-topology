/-
Pictures of two arcs in the standard cube and the passages of closed curves through them.
-/
import Canon.Lemmas.Homfly.Writhe.Lift
import Canon.Skein.Module

/-!
# Passages of closed curves through a picture of two arcs

A picture consists of two arcs of the standard cube with a side vector along each, leaving the
cube transversally. Closed curves with side vectors that show the picture in the cube pass
through it over two parameter intervals, and their small pushes along the side vectors stay
outside the cube between the passages.

## Main definitions

* `Homfly.Writhe.IsPicture β M`: the arcs `β r` with side vectors `M r` form a picture.
* `Homfly.Writhe.Shows β M c N`: the curves `c` with side vectors `N` show the picture.
* `Homfly.Writhe.Agree c N c' N'`: outside the cube the first curves are found among the second.

## Main results

* `Homfly.Writhe.Shows.exists_passages`: the two passages.
* `Homfly.Writhe.eventually_forall_notMem`: small pushes of an outside arc stay outside.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter Skein
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Two disjoint simple arcs of the standard cube over `[-3, 3]`, leaving it transversally at both
ends, with a side vector along each that is tangent to the faces there. -/
structure IsPicture (β M : Fin 2 → ℝ → R3) : Prop where
  /-- The arcs are smooth. -/
  contDiff : ∀ r, ContDiff ℝ ∞ (β r)
  /-- The arcs are immersed. -/
  deriv_ne : ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, deriv (β r) x ≠ 0
  /-- The arcs are simple and disjoint. -/
  inj : ∀ r r', ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, β r x = β r' y → r = r' ∧ x = y
  /-- The arcs lie in the cube. -/
  mem : ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, β r x ∈ standardBall
  /-- At the end an arc leaves the cube transversally. -/
  exit : ∀ r, ∃ ℓ : R3 →L[ℝ] ℝ, (∀ p ∈ standardBall, ℓ p ≤ 3) ∧ ℓ (β r 3) = 3 ∧
    0 < ℓ (deriv (β r) 3) ∧ ℓ (M r 3) = 0
  /-- At the start an arc enters the cube transversally. -/
  entry : ∀ r, ∃ ℓ : R3 →L[ℝ] ℝ, (∀ p ∈ standardBall, ℓ p ≤ 3) ∧ ℓ (β r (-3)) = 3 ∧
    ℓ (deriv (β r) (-3)) < 0 ∧ ℓ (M r (-3)) = 0

variable {n : ℕ}

/-- The curves `c` with side vectors `N` meet the cube exactly in the picture, with its directions
and side vectors. -/
structure Shows (β M : Fin 2 → ℝ → R3) (c N : Fin n → ℝ → R3) : Prop where
  /-- A point of the curves in the cube is a point of the picture. -/
  mem : ∀ j u, c j u ∈ standardBall → ∃ r, ∃ x ∈ Icc (-3 : ℝ) 3, c j u = β r x
  /-- A point of the picture is a point of the curves, with its direction and side vector. -/
  exists_eq : ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, ∃ j u, c j u = β r x ∧
    (∃ p > (0 : ℝ), deriv (c j) u = p • deriv (β r) x) ∧ N j u = M r x

/-- Outside the cube every point of the curves `c` is a point of the curves `c'` with the same
direction and side vector. -/
def Agree {n' : ℕ} (c N : Fin n → ℝ → R3) (c' N' : Fin n' → ℝ → R3) : Prop :=
  ∀ j u, c j u ∉ standardBall → ∃ j' u', c j u = c' j' u' ∧
    (∃ p > (0 : ℝ), deriv (c j) u = p • deriv (c' j') u') ∧ N j u = N' j' u'

/-- The parameter `-3 + 6 σ(v)`, which runs through `[-3, 3]` for `v` in the unit interval. -/
def passageParam (v : ℝ) : ℝ :=
  -3 + 6 * Real.smoothTransition v

/-- The parameter of a passage stays in `[-3, 3]`. -/
theorem passageParam_mem (v : ℝ) : passageParam v ∈ Icc (-3 : ℝ) 3 :=
  ⟨by linarith [Real.smoothTransition.nonneg v, passageParam.eq_def v],
    by linarith [Real.smoothTransition.le_one v, passageParam.eq_def v]⟩

/-- The parameter of a passage starts at `-3`. -/
@[simp]
theorem passageParam_zero : passageParam 0 = -3 := by
  simp [passageParam, Real.smoothTransition.zero]

/-- The parameter of a passage ends at `3`. -/
@[simp]
theorem passageParam_one : passageParam 1 = 3 := by
  simp [passageParam, Real.smoothTransition.one]
  norm_num

/-- The parameter of a passage is smooth. -/
theorem contDiff_passageParam : ContDiff ℝ ∞ passageParam :=
  contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)

/-- Every parameter of `[-3, 3]` is met over the unit interval. -/
theorem exists_passageParam_eq {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    ∃ v ∈ Icc (0 : ℝ) 1, passageParam v = x :=
  intermediate_value_Icc zero_le_one contDiff_passageParam.continuous.continuousOn
    (by rwa [passageParam_zero, passageParam_one])

/-- **The passages.** Curves showing a picture pass through each of its arcs once, over an
interval shorter than a period, and meet the cube nowhere else. -/
theorem Shows.exists_passages {β M : Fin 2 → ℝ → R3} {c N : Fin n → ℝ → R3} (h : IsFramed c N)
    (hβ : IsPicture β M) (hs : Shows β M c N) :
    ∃ (idx : Fin 2 → Fin n) (θ : Fin 2 → ℝ → ℝ), (∀ r, ContDiff ℝ ∞ (θ r)) ∧
      (∀ r v, c (idx r) (θ r v) = β r (passageParam v)) ∧
      (∀ r v, N (idx r) (θ r v) = M r (passageParam v)) ∧
      (∀ r, θ r 0 < θ r 1 ∧ θ r 1 < θ r 0 + 1) ∧
      (∀ r, MapsTo (θ r) (Icc 0 1) (Icc (θ r 0) (θ r 1))) ∧
      (∀ j u, c j u ∈ standardBall ↔
        ∃ r, idx r = j ∧ ∃ k : ℤ, u + k ∈ Icc (θ r 0) (θ r 1)) ∧
      ∀ r r', r ≠ r' → idx r = idx r' → ∀ s ∈ Icc (θ r 0) (θ r 1),
        ∀ s' ∈ Icc (θ r' 0) (θ r' 1), ∀ k : ℤ, s - s' ≠ k := by
  choose idx θ hθ hlift using fun r => h.exists_lift ((hβ.contDiff r).comp contDiff_passageParam)
    fun v => by
      obtain ⟨j, u, e, -⟩ := hs.exists_eq r _ (passageParam_mem v)
      exact ⟨j, u, e.symm⟩
  simp only [Function.comp_apply] at hlift
  have hN : ∀ r v, N (idx r) (θ r v) = M r (passageParam v) := fun r v => by
    obtain ⟨j, u, e, -, e'⟩ := hs.exists_eq r _ (passageParam_mem v)
    rw [← e']
    exact (h.eq_of_eq ((hlift r v).symm.trans e.symm)).2.2.1
  have hmono : ∀ r, Monotone (θ r) := fun r =>
    monotone_of_deriv_nonneg ((hθ r).differentiable (by simp)) fun v => by
      obtain ⟨j, u, e, ⟨p, hp, e'⟩, -⟩ := hs.exists_eq r _ (passageParam_mem v)
      obtain ⟨hj, hd, -⟩ := h.eq_of_eq ((hlift r v).symm.trans e.symm)
      subst hj
      have h1 := h.deriv_lift (hθ r) (hlift r) v
      have h2 : deriv (fun v => β r (passageParam v)) v =
          deriv passageParam v • deriv (β r) (passageParam v) :=
        (((hβ.contDiff r).differentiable (by simp) _).hasDerivAt.scomp v
          (contDiff_passageParam.differentiable (by simp) v).hasDerivAt).deriv
      rw [h2, hd, e', smul_smul] at h1
      have h3 := smul_left_injective ℝ (hβ.deriv_ne r _ (passageParam_mem v)) h1
      have h4 : 0 ≤ deriv passageParam v :=
        (show Monotone passageParam from fun x y hxy => by
          have := Real.smoothTransition.monotone hxy
          simp only [passageParam]
          linarith).deriv_nonneg
      by_contra hc
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hc) hp]
  have hsep : ∀ r, θ r 0 < θ r 1 ∧ θ r 1 < θ r 0 + 1 := by
    intro r
    have hne : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, θ r v = θ r 0 + k → v = 0 := by
      intro v hv k hk
      have e : β r (passageParam v) = β r (passageParam 0) := by
        rw [hlift r v, hlift r 0, hk]
        simpa using (h.periodic (idx r)).int_mul k (θ r 0)
      have h1 := (hβ.inj r r _ (passageParam_mem v) _ (passageParam_mem 0) e).2
      by_contra hv0
      have := Real.smoothTransition.pos_of_pos (lt_of_le_of_ne hv.1 (Ne.symm hv0))
      rw [passageParam_zero, passageParam] at h1
      linarith
    refine ⟨lt_of_le_of_ne (hmono r zero_le_one) fun e =>
      one_ne_zero (hne 1 ⟨zero_le_one, le_rfl⟩ 0 (by simpa using e.symm)), ?_⟩
    by_contra hc
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc zero_le_one (hθ r).continuous.continuousOn
      (show θ r 0 + 1 ∈ Icc (θ r 0) (θ r 1) from ⟨by linarith, not_lt.1 hc⟩)
    have := hne v hv 1 (by simpa using hve)
    subst this
    linarith
  have hinv : ∀ r, ∀ u ∈ Icc (θ r 0) (θ r 1), ∃ v ∈ Icc (0 : ℝ) 1, θ r v = u := fun r u hu =>
    intermediate_value_Icc zero_le_one (hθ r).continuous.continuousOn hu
  refine ⟨idx, θ, hθ, fun r v => (hlift r v).symm, hN, hsep,
    fun r v hv => ⟨hmono r hv.1, hmono r hv.2⟩, fun j u => ⟨fun hu => ?_, ?_⟩, ?_⟩
  · obtain ⟨r, x, hx, e⟩ := hs.mem j u hu
    obtain ⟨v, hv, rfl⟩ := exists_passageParam_eq hx
    obtain ⟨hj, -, -, k, hk⟩ := h.eq_of_eq (e.trans (hlift r v))
    refine ⟨r, hj.symm, -k, ?_⟩
    rw [show u + ((-k : ℤ) : ℝ) = θ r v by push_cast; linarith]
    exact ⟨hmono r hv.1, hmono r hv.2⟩
  · rintro ⟨r, rfl, k, hk⟩
    obtain ⟨v, hv, hve⟩ := hinv r _ hk
    have e : c (idx r) u = β r (passageParam v) := by
      rw [hlift r v, hve]
      simpa using ((h.periodic (idx r)).int_mul k u).symm
    rw [e]
    exact hβ.mem r _ (passageParam_mem v)
  · intro r r' hr he s hs' s' hs'' k hk
    obtain ⟨v, -, rfl⟩ := hinv r s hs'
    obtain ⟨v', -, rfl⟩ := hinv r' s' hs''
    refine hr (hβ.inj r r' _ (passageParam_mem v) _ (passageParam_mem v') ?_).1
    rw [hlift r v, hlift r' v', he, show θ r v = θ r' v' + k by linarith]
    simpa using (h.periodic (idx r')).int_mul k (θ r' v')

/-- A curve leaving the cube transversally, with a side vector tangent to the face, has its small
pushes outside the cube just after the exit. -/
theorem exists_eventually_notMem_right {γ N : ℝ → R3} (hγ : ContDiff ℝ 1 γ)
    (hN : ContDiff ℝ 1 N) {ℓ : R3 →L[ℝ] ℝ} {b : ℝ} (hℓ : ∀ p ∈ standardBall, ℓ p ≤ 3)
    (h0 : ℓ (γ b) = 3) (h1 : 0 < ℓ (deriv γ b)) (h2 : ℓ (N b) = 0) :
    ∃ η > 0, ∀ᶠ e : ℝ in 𝓝 0, ∀ u ∈ Ioc b (b + η), γ u + e • N u ∉ standardBall := by
  have hc : Continuous fun p : ℝ × ℝ => ℓ (deriv γ p.2 + p.1 • deriv N p.2) :=
    ℓ.continuous.comp (((hγ.continuous_deriv le_rfl).comp continuous_snd).add
      (continuous_fst.smul ((hN.continuous_deriv le_rfl).comp continuous_snd)))
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, b), 0 < ℓ (deriv γ p.2 + p.1 • deriv N p.2) :=
    (hc.tendsto (0, b)).eventually (lt_mem_nhds (by simpa using h1))
  rw [nhds_prod_eq, eventually_prod_iff] at hpos
  obtain ⟨pe, hpe, pu, hpu, hp⟩ := hpos
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hpu
  refine ⟨η / 2, by positivity, hpe.mono fun e he u hu hmem => ?_⟩
  have hd : ∀ w, HasDerivAt (fun w => ℓ (γ w + e • N w))
      (ℓ (deriv γ w + e • deriv N w)) w := fun w =>
    ℓ.hasFDerivAt.comp_hasDerivAt w ((hγ.differentiable one_ne_zero w).hasDerivAt.add
      ((hN.differentiable one_ne_zero w).hasDerivAt.fun_const_smul e))
  have hmono : StrictMonoOn (fun w => ℓ (γ w + e • N w)) (Icc b (b + η / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun w _ => (hd w).continuousAt.continuousWithinAt) fun w hw => by
        rw [interior_Icc] at hw
        rw [(hd w).deriv]
        refine hp he (hball ?_)
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2]
  have := hmono ⟨le_rfl, by linarith⟩ ⟨hu.1.le, hu.2⟩ hu.1
  simp only [map_add, map_smul, h0, h2, smul_eq_mul, mul_zero, add_zero] at this
  have := hℓ _ hmem
  simp only [map_add, map_smul, smul_eq_mul] at this
  linarith

/-- The small pushes of an arc outside the cube that leaves it and returns transversally stay
outside. -/
theorem eventually_forall_notMem {γ N : ℝ → R3} (hγ : ContDiff ℝ 1 γ) (hN : ContDiff ℝ 1 N)
    {b d : ℝ} (hout : ∀ u ∈ Ioo b d, γ u ∉ standardBall) {ℓ ℓ' : R3 →L[ℝ] ℝ}
    (hℓ : ∀ p ∈ standardBall, ℓ p ≤ 3) (h0 : ℓ (γ b) = 3) (h1 : 0 < ℓ (deriv γ b))
    (h2 : ℓ (N b) = 0) (hℓ' : ∀ p ∈ standardBall, ℓ' p ≤ 3) (h0' : ℓ' (γ d) = 3)
    (h1' : ℓ' (deriv γ d) < 0) (h2' : ℓ' (N d) = 0) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ u ∈ Ioo b d, γ u + e • N u ∉ standardBall := by
  obtain ⟨η, hη, hA⟩ := exists_eventually_notMem_right hγ hN hℓ h0 h1 h2
  obtain ⟨η', hη', hB⟩ := exists_eventually_notMem_right (γ := fun u => γ (-u))
    (N := fun u => N (-u)) (hγ.comp contDiff_neg) (hN.comp contDiff_neg) (b := -d) hℓ'
    (by simpa using h0') (by rw [deriv_comp_neg, neg_neg, map_neg]; linarith) (by simpa using h2')
  have hcl : IsClosed standardBall := by
    simp only [standardBall, ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
  have hmid : ∀ᶠ e : ℝ in 𝓝 0, ∀ u ∈ Icc (b + η) (d - η'), γ u + e • N u ∉ standardBall := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hc : Continuous fun q : ℝ × ℝ => γ q.2 + q.1 • N q.2 :=
      (hγ.continuous.comp continuous_snd).add
        (continuous_fst.smul (hN.continuous.comp continuous_snd))
    exact (hc.tendsto (0, u)).eventually (hcl.isOpen_compl.mem_nhds
      (by simpa using hout u ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  filter_upwards [hA, hB, hmid] with e hA hB hmid u hu
  by_cases hu1 : u ≤ b + η
  · exact hA u ⟨hu.1, hu1⟩
  by_cases hu2 : d - η' ≤ u
  · simpa using hB (-u) ⟨by linarith [hu.2], by linarith⟩
  exact hmid u ⟨(not_le.1 hu1).le, (not_le.1 hu2).le⟩

end Homfly.Writhe
