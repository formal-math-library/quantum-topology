/-
The turns of lifts round the rim of a disc do not depend on the frame.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.CapTurning
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.FloerAnalysis.SpinClass.PuncturedTurns

/-!
# The frame does not matter on a disc

A lift of a field over a disc turns round the rim against a vector off the field by a number
which stays the same when field and vector are read in another frame of the same orientation, as
the change of frame over the disc is joined to the identity by isomorphisms.  So the turns along
circles which bound discs can be compared for fields of two manifolds with a common part.

## Main results

* `FloerTheory.NegativeDefinite.winds_normal_of_family`: along a family of isomorphisms.
* `FloerTheory.NegativeDefinite.winds_normal_frameChange`: in another frame.
-/

open Set Metric Function PoleDegree EulerVect FloerAnalysis.SpinClass
open scoped Real

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {f : ℂ → ℝ × ℂ} {s s' : ℂ → ℂ × ℂ} {Y : ℝ → ℝ × ℂ}

/-- Along a family of isomorphisms over the disc the turns round the rim stay the same. -/
theorem winds_normal_of_family (hf : ContinuousOn f (closedBall 0 1))
    (hf0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) {A : ℝ → ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ}
    (hA : ContinuousOn (uncurry A) (Icc 0 1 ×ˢ closedBall 0 1))
    (hAi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1, Injective (A t z))
    (hs : ContinuousOn s (closedBall 0 1))
    (hsp : ∀ z ∈ closedBall (0 : ℂ) 1, IsSpinor (A 0 z (f z)) (s z) ∧ s z ≠ 0)
    (hs' : ContinuousOn s' (closedBall 0 1))
    (hsp' : ∀ z ∈ closedBall (0 : ℂ) 1, IsSpinor (A 1 z (f z)) (s' z) ∧ s' z ≠ 0)
    (hY : Continuous Y) (hYp : Periodic Y (2 * π)) (hYn : ∀ θ, ∀ r : ℝ, Y θ ≠ r • f (rim θ))
    {n : ℤ} (h : Winds (fun θ => normal (s (rim θ)) (A 0 (rim θ) (Y θ))) n) :
    Winds (fun θ => normal (s' (rim θ)) (A 1 (rim θ) (Y θ))) n := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hrim : ∀ θ, rim θ ∈ closedBall (0 : ℂ) 1 := fun θ => by
    simp [norm_rim]
  have hrc : Continuous rim := by unfold rim; fun_prop
  -- lifts of the family
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1),
      ((1 - p.1) * p.2.1 + p.1, p.2.2) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun p hp =>
    ⟨⟨by nlinarith [hp.1.1, hp.1.2, hp.2.1.1], by nlinarith [hp.1.1, hp.1.2, hp.2.1.2]⟩, hp.2.2⟩
  obtain ⟨S, hS, hSp, hS1⟩ := exists_lift_rel (K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (f := fun p => A ((1 - p.1) * p.2.1 + p.1) p.2.2 (f p.2.2))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
    ((hA.comp (f := fun p : ℝ × ℝ × ℂ => ((1 - p.1) * p.2.1 + p.1, p.2.2))
      (Continuous.continuousOn (by fun_prop)) hmem).clm_apply
        (hf.comp (Continuous.continuousOn (by fun_prop)) fun p hp => hp.2.2))
    (fun p hp e => hf0 _ hp.2.2 (hAi _ (hmem p hp).1 _ hp.2.2 (e.trans (map_zero _).symm)))
    (s₁ := fun p => s' p.2) (hs'.comp continuous_snd.continuousOn fun p hp => hp.2)
    fun p hp => by simpa using hsp' p.2 hp.2
  have hSt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1,
      IsSpinor (A t z (f z)) (S (t, z)) ∧ S (t, z) ≠ 0 := fun t ht z hz => by
    simpa using hSp (t, z) ⟨ht, hz⟩
  have hend : ∀ z ∈ closedBall (0 : ℂ) 1, S (1, z) = s' z := fun z hz =>
    hS1 (1, z) ⟨h1, hz⟩ fun t _ => by simp
  -- the turns along the family
  set G : ℝ → ℝ → ℂ := fun t θ => normal (S (t, rim θ)) (A t (rim θ) (Y θ)) with hG
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1, rim p.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) := fun p hp => ⟨hp.1, hrim p.2⟩
  have hpc : Continuous fun p : ℝ × ℝ => (p.1, rim p.2) :=
    continuous_fst.prodMk (hrc.comp continuous_snd)
  have hSG : ContinuousOn (fun p : ℝ × ℝ => S (p.1, rim p.2)) (Icc 0 1 ×ˢ univ) :=
    hS.comp hpc.continuousOn hmap
  have hAG : ContinuousOn (fun p : ℝ × ℝ => uncurry A (p.1, rim p.2)) (Icc 0 1 ×ˢ univ) :=
    hA.comp hpc.continuousOn hmap
  have hYG : ContinuousOn (fun p : ℝ × ℝ => uncurry A (p.1, rim p.2) (Y p.2)) (Icc 0 1 ×ˢ univ) :=
    hAG.clm_apply (hY.comp continuous_snd).continuousOn
  have hGc : ContinuousOn (uncurry G) (Icc 0 1 ×ˢ univ) :=
    Continuous.comp_continuousOn (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun p : ℝ × ℝ => (S (p.1, rim p.2), uncurry A (p.1, rim p.2) (Y p.2)))
      continuous_normal (hSG.prodMk hYG)
  have hG0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, G t θ ≠ 0 := fun t ht θ =>
    normal_ne_zero (fun e => hf0 _ (hrim θ) (hAi t ht _ (hrim θ) (e.trans (map_zero _).symm)))
      (hSt t ht _ (hrim θ)).1 (hSt t ht _ (hrim θ)).2 fun r e =>
        hYn θ r (hAi t ht _ (hrim θ) (e.trans (map_smul _ _ _).symm))
  have hGp : ∀ t ∈ Icc (0 : ℝ) 1, Periodic (G t) (2 * π) := fun t _ θ => by
    simp only [hG, periodic_rim θ, hYp θ]
  -- the change of the lift at the time zero
  set μ : ℂ → ℂ := fun z => spinorFactor (s z) (S (0, z)) with hμ
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, A 0 z (f z) ≠ 0 := fun z hz e =>
    hf0 z hz (hAi 0 h0 z hz (e.trans (map_zero _).symm))
  have hμc : ContinuousOn μ (closedBall 0 1) :=
    continuousOn_spinorFactor hs (hS.comp (Continuous.continuousOn (by fun_prop)) fun z hz =>
      ⟨h0, hz⟩) fun z hz => (hsp z hz).2
  have hμ0 : ∀ z ∈ closedBall (0 : ℂ) 1, μ z ≠ 0 := fun z hz =>
    spinorFactor_ne_zero (hne z hz) (hsp z hz).1 (hsp z hz).2 (hSt 0 h0 z hz).1 (hSt 0 h0 z hz).2
  have hw := winds_zero_of_convex (convex_closedBall (0 : ℂ) 1) (μ := fun z => μ z ^ 2)
    (hμc.pow 2) (fun z hz => pow_ne_zero 2 (hμ0 z hz)) hrc hrim periodic_rim
  have hstart : Winds (G 0) n := by
    have hwh := hw.mul h
    rw [zero_add] at hwh
    have hG' : G 0 = fun θ => μ (rim θ) ^ 2 * normal (s (rim θ)) (A 0 (rim θ) (Y θ)) := by
      funext θ
      rw [← normal_mul, hμ]
      simp only [hG]
      rw [← eq_spinorFactor (hne _ (hrim θ)) (hsp _ (hrim θ)).1 (hsp _ (hrim θ)).2
        (hSt 0 h0 _ (hrim θ)).1]
    rw [hG']
    exact hwh
  have hG1 : G 1 = fun θ => normal (s' (rim θ)) (A 1 (rim θ) (Y θ)) := funext fun θ => by
    simp only [hG, hend _ (hrim θ)]
  rw [← hG1]
  exact winds_of_homotopy hGc hG0 hGp hstart

/-- **The frame does not matter.**  Field and vector read in a frame of the same orientation have
lifts with the same turns round the rim of a disc. -/
theorem winds_normal_frameChange (hf : ContinuousOn f (closedBall 0 1))
    (hf0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) {g : ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ}
    (hg : ContinuousOn g (closedBall 0 1))
    (hdet : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < LinearMap.det (g z).toLinearMap)
    (hs : ContinuousOn s (closedBall 0 1))
    (hsp : ∀ z ∈ closedBall (0 : ℂ) 1, IsSpinor (f z) (s z) ∧ s z ≠ 0)
    (hs' : ContinuousOn s' (closedBall 0 1))
    (hsp' : ∀ z ∈ closedBall (0 : ℂ) 1, IsSpinor (g z (f z)) (s' z) ∧ s' z ≠ 0)
    (hY : Continuous Y) (hYp : Periodic Y (2 * π)) (hYn : ∀ θ, ∀ r : ℝ, Y θ ≠ r • f (rim θ))
    {n : ℤ} (h : Winds (fun θ => normal (s (rim θ)) (Y θ)) n) :
    Winds (fun θ => normal (s' (rim θ)) (g (rim θ) (Y θ))) n := by
  obtain ⟨γ, hγc, hγ0, hγ1, hγi⟩ :=
    exists_path_of_det_pos (g 0) (hdet 0 (mem_closedBall_self zero_le_one))
  let A : ℝ → ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun t z =>
    if t ≤ 1 / 2 then γ (2 * t) else g (((2 * t - 1 : ℝ) : ℂ) * z)
  have hin : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → ∀ z ∈ closedBall (0 : ℂ) 1,
      ((2 * t - 1 : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun t ht ht' z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) hz
  have hgi : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (g z) := fun z hz => by
    have := (LinearMap.equivOfDetNeZero (g z).toLinearMap (hdet z hz).ne').injective
    exact this
  have hA0 : ∀ z v, A 0 z v = v := fun z v => by simp [A, hγ0]
  have hA1 : ∀ z v, A 1 z v = g z v := fun z v => by norm_num [A]
  suffices Winds (fun θ => normal (s' (rim θ)) (A 1 (rim θ) (Y θ))) n by simpa only [hA1] using this
  refine winds_normal_of_family hf hf0 ?_ (fun t ht z hz => ?_) hs
    (fun z hz => by rw [hA0]; exact hsp z hz) hs' (fun z hz => by rw [hA1]; exact hsp' z hz)
    hY hYp hYn (by simpa only [hA0] using h)
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨-, hp⟩
      have hp' : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp
      simp [hp', hγ1]
    · exact (hγc.comp (continuous_const.mul continuous_fst)).continuousOn
    · refine hg.comp (Continuous.continuousOn (by fun_prop)) ?_
      rintro p ⟨⟨ht, hz⟩, hp⟩
      exact hin _ (closure_lt_subset_le continuous_const continuous_fst
        (by simpa only [not_le] using hp)) ht.2 _ hz
  · simp only [A]
    split_ifs with hle
    · exact hγi _
    · exact hgi _ (hin t (le_of_not_ge hle) ht.2 z hz)

end FloerTheory.NegativeDefinite

end
