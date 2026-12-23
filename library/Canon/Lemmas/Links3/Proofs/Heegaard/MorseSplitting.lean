import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.HeightSplitting

/-!
# The Heegaard splitting of a self-indexing Morse function

On a closed oriented three-manifold the level `3 / 2` of a self-indexing Morse function with a
gradient-like field is a Heegaard surface, whose genus is read off from the numbers of critical
points of index zero and one. The manifold is connected as soon as this level is.

## Main results

* `Published3.Links.MorseDiagram.isHeegaardSplitting`: the splitting.
* `Published3.Links.MorseDiagram.connectedSpace`: a criterion for connectedness.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.MorseDiagram

open Canon

variable {M : ClosedOrientedManifold 3} {f : M.carrier → ℝ}
  {X : M.carrier → EuclideanSpace ℝ (Fin 3)}

/-- No critical point of a self-indexing function lies on the level `3 / 2`. -/
theorem ne_of_isCriticalPoint (hf : IsSelfIndexing 3 f) {p : M.carrier}
    (hp : IsCriticalPoint (𝓡 3) f p) : f p ≠ 3 / 2 := fun h => by
  obtain ⟨i, -, hi⟩ := hf.2 p hp
  have h2 : ((2 * i : ℕ) : ℝ) = (3 : ℕ) := by push_cast; linarith
  have := Nat.cast_injective h2
  omega

/-- The index of a critical point of a self-indexing function is at most one exactly below the
level `3 / 2`. -/
theorem isLowCritical_iff (hf : IsSelfIndexing 3 f) {p : M.carrier}
    (hp : IsCriticalPoint (𝓡 3) f p) : IsLowCritical f p ↔ f p < 3 / 2 := by
  obtain ⟨i, ⟨-, φ, hφ⟩, hi⟩ := hf.2 p hp
  rw [hφ.isLowCritical_iff (hf.1.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), hi]
  constructor
  · intro h
    have : (i : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · intro h
    by_contra h'
    have : (2 : ℝ) ≤ i := by exact_mod_cast not_le.1 h'
    linarith

/-- The level `3 / 2` of a self-indexing function is a splitting of it. -/
theorem isSplitting (hf : IsSelfIndexing 3 f) (hX : IsGradientLike f X) :
    IsSplitting f X fun x => f x - 3 / 2 := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.1
  refine ⟨⟨hX.1, fun p hp => hX.field_eq_zero hp, hX.2.1⟩,
    ⟨hf.1.1.sub contMDiff_const, fun x hx => ?_⟩, fun p hp => ?_⟩
  · refine lt_of_lt_of_eq (hX.2.1 x fun hc => ne_of_isCriticalPoint hf hc (sub_eq_zero.1 hx))
      (hφ.differential_eq_of_hasDerivAt (hf.1.1.sub contMDiff_const) ?_).symm
    have hd := (hφ.hasDerivAt_comp (hf.1.1.mdifferentiable (by simp)) x 0).sub_const (3 / 2)
    rwa [hφ.map_zero] at hd
  · rw [sub_neg, isLowCritical_iff hf hp]

/-- The genus of the splitting is the number of critical points of index one less the number of
those of index zero, plus one. -/
theorem splittingGenus_eq (hf : IsSelfIndexing 3 f) :
    splittingGenus f = (Nat.card {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 1} : ℤ) -
      Nat.card {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 0} + 1 := by
  have hfin := hf.1.finite_setOf_isCriticalPoint
  have h0 : {p | IsCriticalPoint (𝓡 3) f p ∧ ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p v v} =
      {p | IsCriticalPoint (𝓡 3) f p ∧ f p = 0} := by
    ext p
    refine and_congr_right fun hp => ?_
    obtain ⟨i, ⟨-, φ, hφ⟩, hi⟩ := hf.2 p hp
    rw [hφ.forall_pos_iff, hi, Nat.cast_eq_zero]
  have h1 : {p | IsLowCritical f p} = {p | IsCriticalPoint (𝓡 3) f p ∧ f p = 0} ∪
      {p | IsCriticalPoint (𝓡 3) f p ∧ f p = 1} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, -, hi⟩ := hf.2 p hp.1
      have hlt := (isLowCritical_iff hf hp.1).1 hp
      rw [hi] at hlt
      have : i < 2 := by
        by_contra h'
        have : (2 : ℝ) ≤ i := by exact_mod_cast not_lt.1 h'
        linarith
      interval_cases i
      · exact Or.inl ⟨hp.1, by simpa using hi⟩
      · exact Or.inr ⟨hp.1, by simpa using hi⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> refine (isLowCritical_iff hf hp).2 ?_ <;> rw [h] <;> norm_num
  rw [splittingGenus, h0, h1, ncard_union_eq (disjoint_left.2 fun p h h' => by
    simpa using h.2.symm.trans h'.2) (hfin.subset fun p h => h.1) (hfin.subset fun p h => h.1)]
  simp only [← Nat.card_coe_set_eq, coe_ofPred]
  push_cast
  ring

/-- **The level of a self-indexing function is a Heegaard surface.**  On a connected
three-manifold the parts of a self-indexing Morse function below and above `3 / 2` are
handlebodies, of genus the number of critical points of index one less the number of those of
index zero, plus one. -/
theorem isHeegaardSplitting [ConnectedSpace M.carrier] (hf : IsSelfIndexing 3 f)
    (hX : IsGradientLike f X) {g : ℕ}
    (hg : (g : ℤ) = (Nat.card {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 1} : ℤ) -
      Nat.card {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 0} + 1) :
    Manifold3.IsHeegaardSplitting g {x | f x ≤ 3 / 2} {x | 3 / 2 ≤ f x} := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.1
  have hs := isSplitting hf hX
  obtain ⟨H, m, hmove, hgenus⟩ := IsSplittingSet.exists_middleSurface hf.1 ⟨X, _, hs, rfl⟩
  obtain ⟨d, -, hd⟩ := hmove.exists_diffeomorph
  have hsplit := ((⟨H, m⟩ : SplittingNode M).isHeegaardSplitting_lowSide).image
    d.toHomeomorph.symm
  have hback : d.toHomeomorph.symm '' m.lowSide = {x | f x - 3 / 2 < 0} := by
    rw [← hd]
    exact d.toHomeomorph.symm_image_image _
  have hcl : d.toHomeomorph.symm '' closure m.lowSide = {x | f x ≤ 3 / 2} := by
    rw [d.toHomeomorph.symm.image_closure, hback, hs.cut.closure_setOf_neg hφ]
    simp
  have hco : d.toHomeomorph.symm '' m.lowSideᶜ = {x | 3 / 2 ≤ f x} := by
    rw [image_compl_eq d.toHomeomorph.symm.bijective, hback]
    ext x
    simp
  rw [hcl, hco] at hsplit
  have e : (⟨H, m⟩ : SplittingNode M).genus = g := by
    have := SplittingNode.coe_genus (⟨H, m⟩ : SplittingNode M)
    rw [show (⟨H, m⟩ : SplittingNode M).flow = H from rfl, hgenus, splittingGenus_eq hf,
      ← hg] at this
    exact_mod_cast this
  exact e ▸ Bridge.isHeegaardSplitting_ofOther hsplit

/-- Every component of the manifold contains a minimum of `s f`, where all signs in the Morse charts
are those of `s`. -/
theorem exists_extremum (hf : IsSelfIndexing 3 f) (hX : IsGradientLike f X) {s : ℝ} (hs : s ≠ 0)
    (x : M.carrier) : ∃ p ∈ connectedComponent x, ∃ i : ℕ, f p = i ∧ i ≤ 3 ∧
      ∀ l : Fin 3, 0 < s * morseSign i l := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.1
  obtain ⟨p, hp, hmin⟩ := isClosed_connectedComponent.isCompact.exists_isMinOn
    (f := fun y => s * f y) ⟨x, mem_connectedComponent⟩
    (continuous_const.mul hf.1.1.continuous).continuousOn
  have hlow : ∀ γ : ℝ → M.carrier, ContinuousOn γ (Icc 0 1) → γ 0 = p → s * f p ≤ s * f (γ 1) :=
    fun γ hγ h0 => hmin <| by
      have h := (isPreconnected_Icc.image γ hγ).subset_connectedComponent
        (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))
      rw [h0, ← connectedComponent_eq hp] at h
      exact h (mem_image_of_mem γ (right_mem_Icc.2 zero_le_one))
  have hpc : IsCriticalPoint (𝓡 3) f p := by
    by_contra hc
    have h := hlow (fun t => φ (-(s * t)) p) (hφ.continuous.comp
      (by fun_prop : Continuous fun t : ℝ => (-(s * t), p))).continuousOn (by simp [hφ.map_zero])
    have hmono := hX.strictMono_height hφ hf.1.1 hc
    rcases hs.lt_or_gt with hs | hs
    · have h1 := hmono (show (0 : ℝ) < -(s * 1) by linarith)
      simp only [hφ.map_zero] at h1
      exact h.not_gt (mul_lt_mul_of_neg_left h1 hs)
    · have h1 := hmono (show -(s * 1) < (0 : ℝ) by linarith)
      simp only [hφ.map_zero] at h1
      exact h.not_gt (mul_lt_mul_of_pos_left h1 hs)
  obtain ⟨i, ⟨hi3, χ, hat, hpχ, h0, hχ⟩, hi⟩ := hf.2 p hpc
  refine ⟨p, hp, i, hi, hi3, fun l => ?_⟩
  by_contra! hneg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 χ.open_target 0 (h0 ▸ χ.map_source hpχ)
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single l (r / 2)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ χ.target := fun t ht => hball <| by
    rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (by positivity)]
    nlinarith [ht.2]
  have h1 := hlow (fun t => χ.symm (t • v))
    (χ.continuousOn_symm.comp (by fun_prop) hv) (by simp [← h0, χ.left_inv hpχ])
  have hv1 := hv 1 (right_mem_Icc.2 zero_le_one)
  rw [hχ _ (χ.map_target hv1), χ.right_inv hv1, Finset.sum_eq_single l (fun k _ hk => by
    simp [v, hk]) (fun h => (h (Finset.mem_univ l)).elim)] at h1
  have hne : s * morseSign i l ≠ 0 := mul_ne_zero hs (by
    rcases morseSign_eq_or i l with h | h <;> simp [h])
  have hr2 : 0 < (r / 2) ^ 2 := by positivity
  simp only [v, one_smul, PiLp.single_apply, if_true] at h1
  nlinarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne hneg hne) hr2]

/-- A three-manifold is connected if the level `3 / 2` of a self-indexing function is, because every
component contains a minimum and a maximum. -/
theorem connectedSpace (hf : IsSelfIndexing 3 f) (hX : IsGradientLike f X)
    (hS : IsConnected {x | f x = 3 / 2}) : ConnectedSpace M.carrier := by
  obtain ⟨y, hy⟩ := hS.nonempty
  refine connectedSpace_iff_connectedComponent.2 ⟨y, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨p, hp, i, hi, -, hpos⟩ := exists_extremum hf hX one_ne_zero x
  obtain ⟨q, hq, j, hj, hj3, hneg⟩ := exists_extremum hf hX (neg_ne_zero.2 one_ne_zero) x
  have hi0 : i = 0 := by
    by_contra h
    have := hpos 0
    simp [morseSign, Nat.pos_of_ne_zero h] at this
    linarith
  have hj3 : j = 3 := hj3.antisymm <| by
    by_contra h
    have := hneg 2
    simp [morseSign, show ¬ 2 < j by omega] at this
    linarith
  obtain ⟨z, hz, hfz⟩ := isPreconnected_connectedComponent.intermediate_value hp hq
    hf.1.1.continuous.continuousOn (show (3 / 2 : ℝ) ∈ Icc (f p) (f q) by
      rw [hi, hj, hi0, hj3]
      constructor <;> norm_num)
  rw [connectedComponent_eq (hS.isPreconnected.subset_connectedComponent hy hfz),
    ← connectedComponent_eq hz]
  exact mem_connectedComponent

end Published3.Links.MorseDiagram
